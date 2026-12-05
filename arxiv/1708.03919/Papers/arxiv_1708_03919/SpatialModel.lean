module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahra Mobini, Mohammadali Mohammadi, Himal
   A. Suraweera, Zhiguo Ding, "Full-duplex Multi-Antenna Relay Assisted Cooperative
   Non-Orthogonal Multiple Access", arXiv:1708.03919 (v1), https://arxiv.org/abs/1708.03919.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03919.SystemModel
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Distributions and Canonical Planar Uniform Measures

This module formalizes the radial probability densities, cumulative distribution functions, planar
Lebesgue volumes, and canonical uniform probability measures with polar-coordinate integration
formulas used in Sections II–IV of `arXiv:1708.03919v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1708_03919.uniformDiscRadialPDF`,
  `Papers.arxiv_1708_03919.uniformDiscRadialCDF`, `Papers.arxiv_1708_03919.b₃`, `b₃_def`,
  `Papers.arxiv_1708_03919.uniformRingRadialPDF`,
  `Papers.arxiv_1708_03919.uniformRingRadialCDF`: uniform radial densities and CDFs on $D_n$ and
  $D_f$.
* `Papers.arxiv_1708_03919.upsilonNear`, `Papers.arxiv_1708_03919.nearestNearRadialPDF`,
  `Papers.arxiv_1708_03919.nearestNearRadialCDF`, `Papers.arxiv_1708_03919.upsilonFar`,
  `Papers.arxiv_1708_03919.nearestFarRadialPDF`,
  `Papers.arxiv_1708_03919.nearestFarRadialCDF`: truncated Rayleigh nearest-user densities and
  CDFs for homogeneous 2D PPPs conditioned on non-emptiness.
* `Papers.arxiv_1708_03919.volume_nearUserDisc`, `Papers.arxiv_1708_03919.volume_farUserRing`,
  `Papers.arxiv_1708_03919.uniformDiscMeasure`, `Papers.arxiv_1708_03919.uniformRingMeasure`,
  `Papers.arxiv_1708_03919.uniformAngleMeasure`,
  `Papers.arxiv_1708_03919.integral_uniformDiscMeasure_eq_polar`,
  `Papers.arxiv_1708_03919.integral_uniformRingMeasure_eq_polar`,
  `Papers.arxiv_1708_03919.integral_uniformRingMeasure_radial`: planar uniform probability
  measures and polar integration formulas.

## Source correspondence

* Section II (lines 346–356): planar regions $D_n$ and $D_f$, volumes, and uniform measures
  (`volume_nearUserDisc`, `volume_farUserRing`, `uniformDiscMeasure`, `uniformRingMeasure`,
  `uniformAngleMeasure`).
* Section III-A & III-B (lines 525–627): uniform radial densities (`uniformDiscRadialPDF`,
  `uniformRingRadialPDF`, `b₃`) and polar integrals (`integral_uniformDiscMeasure_eq_polar`,
  `integral_uniformRingMeasure_eq_polar`, `integral_uniformRingMeasure_radial`).
* Section IV-A & IV-B (lines 670–752): nearest-user PPP radial densities and CDFs (`upsilonNear`,
  `nearestNearRadialPDF`, `nearestNearRadialCDF`, `upsilonFar`, `nearestFarRadialPDF`,
  `nearestFarRadialCDF`).
-/

public section

namespace Papers.arxiv_1708_03919

open MeasureTheory Filter Topology
open scoped ENNReal Real

/-! ### Section 1: Radial PDFs and CDFs -/

/-- Radial PDF $f_{D_n}(r) = 2 r / R_1^2$ of a uniformly distributed user in the disc $D_n$. -/
noncomputable def uniformDiscRadialPDF (R₁ r : ℝ) : ℝ := 2 * r / R₁ ^ 2

theorem uniformDiscRadialPDF_def (R₁ r : ℝ) :
    uniformDiscRadialPDF R₁ r = 2 * r / R₁ ^ 2 := by rfl

/-- Radial CDF $F_{D_n}(r) = r^2 / R_1^2$ of a uniformly distributed user in the disc $D_n$. -/
noncomputable def uniformDiscRadialCDF (R₁ r : ℝ) : ℝ := r ^ 2 / R₁ ^ 2

theorem uniformDiscRadialCDF_def (R₁ r : ℝ) :
    uniformDiscRadialCDF R₁ r = r ^ 2 / R₁ ^ 2 := by rfl

@[simp, grind =]
theorem uniformDiscRadialCDF_zero (R₁ : ℝ) : uniformDiscRadialCDF R₁ 0 = 0 := by
  simp [uniformDiscRadialCDF]

@[simp, grind =]
theorem uniformDiscRadialCDF_self {R₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    uniformDiscRadialCDF R₁ R₁ = 1 := by
  simp [uniformDiscRadialCDF, pow_ne_zero 2 hR₁]

/-- Annular normalization constant $b_3 = 2 / (R_3^2 - R_2^2)$ for the far-user ring $D_f$. -/
noncomputable def b₃ (R₂ R₃ : ℝ) : ℝ := 2 / (R₃ ^ 2 - R₂ ^ 2)

theorem b₃_def (R₂ R₃ : ℝ) : b₃ R₂ R₃ = 2 / (R₃ ^ 2 - R₂ ^ 2) := by rfl

/-- Radial PDF $f_{D_f}(r) = 2 r / (R_3^2 - R_2^2)$ of a uniformly distributed user in the far-user
ring $D_f$. -/
noncomputable def uniformRingRadialPDF (R₂ R₃ r : ℝ) : ℝ := 2 * r / (R₃ ^ 2 - R₂ ^ 2)

theorem uniformRingRadialPDF_def (R₂ R₃ r : ℝ) :
    uniformRingRadialPDF R₂ R₃ r = 2 * r / (R₃ ^ 2 - R₂ ^ 2) := by rfl

theorem uniformRingRadialPDF_eq_b₃_mul (R₂ R₃ r : ℝ) :
    uniformRingRadialPDF R₂ R₃ r = b₃ R₂ R₃ * r := by
  unfold uniformRingRadialPDF b₃; ring

/-- Radial CDF $F_{D_f}(r) = (r^2 - R_2^2) / (R_3^2 - R_2^2)$ of a uniformly distributed user in
the far-user ring $D_f$. -/
noncomputable def uniformRingRadialCDF (R₂ R₃ r : ℝ) : ℝ := (r ^ 2 - R₂ ^ 2) / (R₃ ^ 2 - R₂ ^ 2)

theorem uniformRingRadialCDF_def (R₂ R₃ r : ℝ) :
    uniformRingRadialCDF R₂ R₃ r = (r ^ 2 - R₂ ^ 2) / (R₃ ^ 2 - R₂ ^ 2) := by rfl

@[simp, grind =]
theorem uniformRingRadialCDF_left (R₂ R₃ : ℝ) : uniformRingRadialCDF R₂ R₃ R₂ = 0 := by
  simp [uniformRingRadialCDF]

@[simp, grind =]
theorem uniformRingRadialCDF_right {R₂ R₃ : ℝ} (h : R₃ ^ 2 - R₂ ^ 2 ≠ 0) :
    uniformRingRadialCDF R₂ R₃ R₃ = 1 := by
  simp [uniformRingRadialCDF, h]

/-- Normalization factor $\upsilon_n = 2 \pi \lambda_n / (1 - e^{-\pi \lambda_n R_1^2})$ for the
nearest near-user distance distribution conditioned on at least one user in $D_n$. -/
noncomputable def upsilonNear (lam_n R₁ : ℝ) : ℝ :=
  2 * Real.pi * lam_n / (1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2))

theorem upsilonNear_def (lam_n R₁ : ℝ) :
    upsilonNear lam_n R₁ =
      2 * Real.pi * lam_n / (1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2)) := by rfl

/-- Radial PDF $f_{n^*}(r) = \upsilon_n r e^{-\pi \lambda_n r^2}$ of the nearest near user in
$D_n$. -/
noncomputable def nearestNearRadialPDF (lam_n R₁ r : ℝ) : ℝ :=
  upsilonNear lam_n R₁ * r * Real.exp (-Real.pi * lam_n * r ^ 2)

theorem nearestNearRadialPDF_def (lam_n R₁ r : ℝ) :
    nearestNearRadialPDF lam_n R₁ r =
      upsilonNear lam_n R₁ * r * Real.exp (-Real.pi * lam_n * r ^ 2) := by rfl

/-- Radial CDF $F_{n^*}(r) = (1 - e^{-\pi \lambda_n r^2}) / (1 - e^{-\pi \lambda_n R_1^2})$ of
the nearest near user in $D_n$. -/
noncomputable def nearestNearRadialCDF (lam_n R₁ r : ℝ) : ℝ :=
  (1 - Real.exp (-Real.pi * lam_n * r ^ 2)) / (1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2))

theorem nearestNearRadialCDF_def (lam_n R₁ r : ℝ) :
    nearestNearRadialCDF lam_n R₁ r =
      (1 - Real.exp (-Real.pi * lam_n * r ^ 2)) /
        (1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2)) := by rfl

@[simp, grind =]
theorem nearestNearRadialCDF_zero (lam_n R₁ : ℝ) : nearestNearRadialCDF lam_n R₁ 0 = 0 := by
  simp [nearestNearRadialCDF]

@[simp, grind =]
theorem nearestNearRadialCDF_self {lam_n R₁ : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    nearestNearRadialCDF lam_n R₁ R₁ = 1 := by
  unfold nearestNearRadialCDF
  have hlt : Real.exp (-Real.pi * lam_n * R₁ ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < Real.pi * lam_n * R₁ ^ 2 := by positivity
    linarith
  exact div_self (sub_ne_zero.mpr hlt.ne')

/-- Normalization factor $\upsilon_f = 2 \pi \lambda_f / (1 - e^{-\pi \lambda_f (R_3^2 - R_2^2)})$
for the nearest far-user distance distribution conditioned on at least one user in $D_f$. -/
noncomputable def upsilonFar (lam_f R₂ R₃ : ℝ) : ℝ :=
  2 * Real.pi * lam_f / (1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)))

theorem upsilonFar_def (lam_f R₂ R₃ : ℝ) :
    upsilonFar lam_f R₂ R₃ =
      2 * Real.pi * lam_f / (1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2))) := by rfl

/-- Radial PDF $f_{f^*}(r) = \upsilon_f r e^{-\pi \lambda_f (r^2 - R_2^2)}$ of the nearest far
user in $D_f$. -/
noncomputable def nearestFarRadialPDF (lam_f R₂ R₃ r : ℝ) : ℝ :=
  upsilonFar lam_f R₂ R₃ * r * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))

theorem nearestFarRadialPDF_def (lam_f R₂ R₃ r : ℝ) :
    nearestFarRadialPDF lam_f R₂ R₃ r =
      upsilonFar lam_f R₂ R₃ * r * Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2)) := by rfl

/-- Radial CDF $F_{f^*}(r) = (1 - e^{-\pi \lambda_f (r^2 - R_2^2)}) /
(1 - e^{-\pi \lambda_f (R_3^2 - R_2^2)})$ of the nearest far user in $D_f$. -/
noncomputable def nearestFarRadialCDF (lam_f R₂ R₃ r : ℝ) : ℝ :=
  (1 - Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) /
    (1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)))

theorem nearestFarRadialCDF_def (lam_f R₂ R₃ r : ℝ) :
    nearestFarRadialCDF lam_f R₂ R₃ r =
      (1 - Real.exp (-Real.pi * lam_f * (r ^ 2 - R₂ ^ 2))) /
        (1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2))) := by rfl

@[simp, grind =]
theorem nearestFarRadialCDF_left (lam_f R₂ R₃ : ℝ) : nearestFarRadialCDF lam_f R₂ R₃ R₂ = 0 := by
  simp [nearestFarRadialCDF]

@[simp, grind =]
theorem nearestFarRadialCDF_right {lam_f R₂ R₃ : ℝ} (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂)
    (hR : R₂ < R₃) : nearestFarRadialCDF lam_f R₂ R₃ R₃ = 1 := by
  unfold nearestFarRadialCDF
  have hdiff : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  have hlt : Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hpos : 0 < Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) := by positivity
    linarith
  exact div_self (sub_ne_zero.mpr hlt.ne')

/-- Positivity of the annular normalization constant $b_3 = 2 / (R_3^2 - R_2^2)$ for
$0 \le R_2 < R_3$. -/
theorem b₃_pos {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) : 0 < b₃ R₂ R₃ := by
  unfold b₃
  have hdiff : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  positivity

/-- Nonnegativity of `uniformDiscRadialPDF` for $r \ge 0$. -/
theorem uniformDiscRadialPDF_nonneg {R₁ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ uniformDiscRadialPDF R₁ r := by
  unfold uniformDiscRadialPDF; positivity

/-- Nonnegativity of `uniformRingRadialPDF` for $0 \le R_2 < R_3$ and $r \ge 0$. -/
theorem uniformRingRadialPDF_nonneg {R₂ R₃ r : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) (hr : 0 ≤ r) :
    0 ≤ uniformRingRadialPDF R₂ R₃ r := by
  rw [uniformRingRadialPDF_eq_b₃_mul]
  exact mul_nonneg (le_of_lt (b₃_pos hR₂ hR)) hr

/-- Positivity of $\upsilon_n$ for $\lambda_n > 0$ and $R_1 > 0$. -/
theorem upsilonNear_pos {lam_n R₁ : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    0 < upsilonNear lam_n R₁ := by
  unfold upsilonNear
  have hden : 0 < 1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have hpos : 0 < Real.pi * lam_n * R₁ ^ 2 := by positivity
    linarith
  have hnum : 0 < 2 * Real.pi * lam_n := by positivity
  exact div_pos hnum hden

/-- Positivity of $\upsilon_f$ for $\lambda_f > 0$ and $0 \le R_2 < R_3$. -/
theorem upsilonFar_pos {lam_f R₂ R₃ : ℝ} (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    0 < upsilonFar lam_f R₂ R₃ := by
  unfold upsilonFar
  have hdiff : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  have hden : 0 < 1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    have hpos : 0 < Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2) := by positivity
    linarith
  have hnum : 0 < 2 * Real.pi * lam_f := by positivity
  exact div_pos hnum hden

/-- Nonnegativity of `nearestNearRadialPDF` for $\lambda_n > 0$, $R_1 > 0$, and $r \ge 0$. -/
theorem nearestNearRadialPDF_nonneg {lam_n R₁ r : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁)
    (hr : 0 ≤ r) : 0 ≤ nearestNearRadialPDF lam_n R₁ r := by
  unfold nearestNearRadialPDF
  have hu := le_of_lt (upsilonNear_pos hlam hR₁)
  positivity

/-- Nonnegativity of `nearestFarRadialPDF` for $\lambda_f > 0$, $0 \le R_2 < R_3$, and $r \ge 0$. -/
theorem nearestFarRadialPDF_nonneg {lam_f R₂ R₃ r : ℝ} (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂)
    (hR : R₂ < R₃) (hr : 0 ≤ r) : 0 ≤ nearestFarRadialPDF lam_f R₂ R₃ r := by
  unfold nearestFarRadialPDF
  have hu := le_of_lt (upsilonFar_pos hlam hR₂ hR)
  positivity

/-- Derivative of `uniformDiscRadialCDF` equals `uniformDiscRadialPDF`. -/
theorem hasDerivAt_uniformDiscRadialCDF (R₁ r : ℝ) :
    HasDerivAt (uniformDiscRadialCDF R₁) (uniformDiscRadialPDF R₁ r) r := by
  unfold uniformDiscRadialCDF uniformDiscRadialPDF
  have h := (hasDerivAt_pow 2 r).div_const (R₁ ^ 2)
  convert h using 1; ring

/-- Derivative of `uniformRingRadialCDF` equals `uniformRingRadialPDF`. -/
theorem hasDerivAt_uniformRingRadialCDF (R₂ R₃ r : ℝ) :
    HasDerivAt (uniformRingRadialCDF R₂ R₃) (uniformRingRadialPDF R₂ R₃ r) r := by
  unfold uniformRingRadialCDF uniformRingRadialPDF
  have h := ((hasDerivAt_pow 2 r).sub_const (R₂ ^ 2)).div_const (R₃ ^ 2 - R₂ ^ 2)
  convert h using 1; ring

/-- Derivative of `nearestNearRadialCDF` equals `nearestNearRadialPDF`. -/
theorem hasDerivAt_nearestNearRadialCDF (lam_n R₁ r : ℝ) :
    HasDerivAt (nearestNearRadialCDF lam_n R₁) (nearestNearRadialPDF lam_n R₁ r) r := by
  unfold nearestNearRadialCDF nearestNearRadialPDF upsilonNear
  have harg : HasDerivAt (fun x : ℝ ↦ -Real.pi * lam_n * x ^ 2)
      (-Real.pi * lam_n * (2 * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (-Real.pi * lam_n)
  have hexp := harg.exp
  have hsub := hexp.const_sub 1
  have hdiv := hsub.div_const (1 - Real.exp (-Real.pi * lam_n * R₁ ^ 2))
  convert hdiv using 1; ring

/-- Derivative of `nearestFarRadialCDF` equals `nearestFarRadialPDF`. -/
theorem hasDerivAt_nearestFarRadialCDF (lam_f R₂ R₃ r : ℝ) :
    HasDerivAt (nearestFarRadialCDF lam_f R₂ R₃) (nearestFarRadialPDF lam_f R₂ R₃ r) r := by
  unfold nearestFarRadialCDF nearestFarRadialPDF upsilonFar
  have harg : HasDerivAt (fun x : ℝ ↦ -Real.pi * lam_f * (x ^ 2 - R₂ ^ 2))
      (-Real.pi * lam_f * (2 * r ^ (2 - 1))) r :=
    ((hasDerivAt_pow 2 r).sub_const (R₂ ^ 2)).const_mul (-Real.pi * lam_f)
  have hexp := harg.exp
  have hsub := hexp.const_sub 1
  have hdiv := hsub.div_const (1 - Real.exp (-Real.pi * lam_f * (R₃ ^ 2 - R₂ ^ 2)))
  convert hdiv using 1; ring

/-- Partial integral of `uniformDiscRadialPDF` on $[0, r]$ equals `uniformDiscRadialCDF`. -/
theorem integral_uniformDiscRadialPDF_Icc (R₁ r : ℝ) :
    ∫ t in (0 : ℝ)..r, uniformDiscRadialPDF R₁ t = uniformDiscRadialCDF R₁ r := by
  have hcont : Continuous (uniformDiscRadialPDF R₁) := by unfold uniformDiscRadialPDF; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_uniformDiscRadialCDF R₁ x) (hcont.intervalIntegrable 0 r),
    uniformDiscRadialCDF_zero, sub_zero]

/-- `uniformDiscRadialPDF` integrates to $1$ over $[0, R_1]$ for $R_1 \ne 0$. -/
theorem integral_uniformDiscRadialPDF {R₁ : ℝ} (hR₁ : R₁ ≠ 0) :
    ∫ r in (0 : ℝ)..R₁, uniformDiscRadialPDF R₁ r = 1 := by
  rw [integral_uniformDiscRadialPDF_Icc, uniformDiscRadialCDF_self hR₁]

/-- Partial integral of `uniformRingRadialPDF` on $[R_2, r]$ equals `uniformRingRadialCDF`. -/
theorem integral_uniformRingRadialPDF_Icc (R₂ R₃ r : ℝ) :
    ∫ t in R₂..r, uniformRingRadialPDF R₂ R₃ t = uniformRingRadialCDF R₂ R₃ r := by
  have hcont : Continuous (uniformRingRadialPDF R₂ R₃) := by unfold uniformRingRadialPDF; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_uniformRingRadialCDF R₂ R₃ x) (hcont.intervalIntegrable R₂ r),
    uniformRingRadialCDF_left, sub_zero]

/-- `uniformRingRadialPDF` integrates to $1$ over $[R_2, R_3]$ for $0 \le R_2 < R_3$. -/
theorem integral_uniformRingRadialPDF {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    ∫ r in R₂..R₃, uniformRingRadialPDF R₂ R₃ r = 1 := by
  rw [integral_uniformRingRadialPDF_Icc, uniformRingRadialCDF_right (by nlinarith)]

/-- Partial integral of `nearestNearRadialPDF` on $[0, r]$ equals `nearestNearRadialCDF`. -/
theorem integral_nearestNearRadialPDF_Icc (lam_n R₁ r : ℝ) :
    ∫ t in (0 : ℝ)..r, nearestNearRadialPDF lam_n R₁ t = nearestNearRadialCDF lam_n R₁ r := by
  have hcont : Continuous (nearestNearRadialPDF lam_n R₁) := by
    unfold nearestNearRadialPDF; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_nearestNearRadialCDF lam_n R₁ x) (hcont.intervalIntegrable 0 r),
    nearestNearRadialCDF_zero, sub_zero]

/-- `nearestNearRadialPDF` integrates to $1$ over $[0, R_1]$ for $\lambda_n > 0$ and $R_1 > 0$. -/
theorem integral_nearestNearRadialPDF {lam_n R₁ : ℝ} (hlam : 0 < lam_n) (hR₁ : 0 < R₁) :
    ∫ r in (0 : ℝ)..R₁, nearestNearRadialPDF lam_n R₁ r = 1 := by
  rw [integral_nearestNearRadialPDF_Icc, nearestNearRadialCDF_self hlam hR₁]

/-- Partial integral of `nearestFarRadialPDF` on $[R_2, r]$ equals `nearestFarRadialCDF`. -/
theorem integral_nearestFarRadialPDF_Icc (lam_f R₂ R₃ r : ℝ) :
    ∫ t in R₂..r, nearestFarRadialPDF lam_f R₂ R₃ t = nearestFarRadialCDF lam_f R₂ R₃ r := by
  have hcont : Continuous (nearestFarRadialPDF lam_f R₂ R₃) := by
    unfold nearestFarRadialPDF; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_nearestFarRadialCDF lam_f R₂ R₃ x) (hcont.intervalIntegrable R₂ r),
    nearestFarRadialCDF_left, sub_zero]

/-- `nearestFarRadialPDF` integrates to $1$ over $[R_2, R_3]$ for $\lambda_f > 0$ and
$0 \le R_2 < R_3$. -/
theorem integral_nearestFarRadialPDF {lam_f R₂ R₃ : ℝ} (hlam : 0 < lam_f) (hR₂ : 0 ≤ R₂)
    (hR : R₂ < R₃) : ∫ r in R₂..R₃, nearestFarRadialPDF lam_f R₂ R₃ r = 1 := by
  rw [integral_nearestFarRadialPDF_Icc, nearestFarRadialCDF_right hlam hR₂ hR]

/-! ### Section 2: Planar Volumes and Canonical Uniform Measures -/

/-- Planar Lebesgue measure of the near-user disc $D_n$ is $\pi R_1^2$. -/
theorem volume_nearUserDisc {R₁ : ℝ} (hR₁ : 0 ≤ R₁) :
    volume (nearUserDisc R₁) = ENNReal.ofReal (Real.pi * R₁ ^ 2) := by
  rw [nearUserDisc_def, EuclideanSpace.volume_closedBall_fin_two 0 R₁,
    ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR₁, mul_comm]

private theorem farUserRing_eq_diff (R₂ R₃ : ℝ) :
    farUserRing R₂ R₃ = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₃ \ Metric.ball 0 R₂ := by
  ext x
  simp only [mem_farUserRing_iff, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
    dist_zero_right, not_lt]
  exact and_comm

/-- Planar Lebesgue measure of the far-user annulus $D_f$ is $\pi (R_3^2 - R_2^2)$. -/
theorem volume_farUserRing {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ ≤ R₃) :
    volume (farUserRing R₂ R₃) = ENNReal.ofReal (Real.pi * (R₃ ^ 2 - R₂ ^ 2)) := by
  rw [farUserRing_eq_diff,
    measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR))
      measurableSet_ball.nullMeasurableSet (measure_ball_lt_top.ne),
    EuclideanSpace.volume_closedBall_fin_two 0 R₃, EuclideanSpace.volume_ball_fin_two 0 R₂]
  have hR₃ : 0 ≤ R₃ := le_trans hR₂ hR
  rw [← ENNReal.ofReal_pow hR₃, ← ENNReal.ofReal_pow hR₂,
    ← ENNReal.ofReal_mul (sq_nonneg R₃), ← ENNReal.ofReal_mul (sq_nonneg R₂),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg R₂) Real.pi_pos.le)]
  congr 1; ring

/-- Canonical uniform probability measure on the near-user disc $D_n$. -/
noncomputable def uniformDiscMeasure (R₁ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (nearUserDisc R₁))⁻¹ • volume.restrict (nearUserDisc R₁)

theorem uniformDiscMeasure_def (R₁ : ℝ) :
    uniformDiscMeasure R₁ = (volume (nearUserDisc R₁))⁻¹ • volume.restrict (nearUserDisc R₁) := by
  rfl

/-- `uniformDiscMeasure R₁` is a probability measure whenever $R_1 > 0$. -/
theorem isProbabilityMeasure_uniformDiscMeasure {R₁ : ℝ} (hR₁ : 0 < R₁) :
    IsProbabilityMeasure (uniformDiscMeasure R₁) := by
  constructor
  rw [uniformDiscMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_nearUserDisc hR₁.le]
  have hpos : 0 < Real.pi * R₁ ^ 2 := by positivity
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Almost every point under `uniformDiscMeasure R₁` lies in `nearUserDisc R₁`. -/
theorem ae_mem_nearUserDisc_uniformDiscMeasure (R₁ : ℝ) :
    ∀ᵐ x ∂uniformDiscMeasure R₁, x ∈ nearUserDisc R₁ := by
  rw [uniformDiscMeasure_def]
  exact Measure.ae_smul_measure
    (ae_restrict_mem (by rw [nearUserDisc_def]; exact measurableSet_closedBall)) _

/-- Almost every point under `uniformDiscMeasure R₁` lies in the punctured open disc
$0 < \|x\| < R_1$. -/
theorem ae_pos_norm_uniformDiscMeasure (R₁ : ℝ) :
    ∀ᵐ x ∂uniformDiscMeasure R₁, 0 < ‖x‖ ∧ ‖x‖ < R₁ := by
  have hmem : ∀ᵐ x ∂uniformDiscMeasure R₁, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁ \
      {(0 : EuclideanSpace ℝ (Fin 2))} := by
    have hdiff : volume (nearUserDisc R₁ \ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁ \
        {(0 : EuclideanSpace ℝ (Fin 2))})) = 0 := by
      have hsub : nearUserDisc R₁ \ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₁ \
          {(0 : EuclideanSpace ℝ (Fin 2))}) ⊆
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₁ \ Metric.ball 0 R₁) ∪
            {(0 : EuclideanSpace ℝ (Fin 2))} := by
        intro x hx
        simp only [nearUserDisc_def, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff] at hx ⊢
        by_cases h0 : x = 0
        · exact Or.inr h0
        · refine Or.inl ⟨hx.1, fun hb ↦ hx.2 ⟨hb, h0⟩⟩
      refine measure_mono_null hsub (measure_union_null ?_ (measure_singleton 0))
      rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne, EuclideanSpace.volume_closedBall_fin_two,
        EuclideanSpace.volume_ball_fin_two, tsub_self]
    rw [uniformDiscMeasure_def]
    refine Measure.ae_smul_measure ?_ _
    rw [ae_restrict_iff' (by rw [nearUserDisc_def]; exact measurableSet_closedBall)]
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hdiff
    simp only [Set.mem_ofPred_eq, not_imp] at hx
    exact ⟨hx.1, hx.2⟩
  filter_upwards [hmem] with x hx
  simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff] at hx
  exact ⟨norm_pos_iff.mpr hx.2, hx.1⟩

/-- Canonical uniform probability measure on the far-user annulus $D_f$. -/
noncomputable def uniformRingMeasure (R₂ R₃ : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume (farUserRing R₂ R₃))⁻¹ • volume.restrict (farUserRing R₂ R₃)

theorem uniformRingMeasure_def (R₂ R₃ : ℝ) :
    uniformRingMeasure R₂ R₃ =
      (volume (farUserRing R₂ R₃))⁻¹ • volume.restrict (farUserRing R₂ R₃) := by rfl

/-- `uniformRingMeasure R₂ R₃` is a probability measure whenever $0 \le R_2 < R_3$. -/
theorem isProbabilityMeasure_uniformRingMeasure {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃) :
    IsProbabilityMeasure (uniformRingMeasure R₂ R₃) := by
  constructor
  rw [uniformRingMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_farUserRing hR₂ hR.le]
  have hpos : 0 < Real.pi * (R₃ ^ 2 - R₂ ^ 2) := by
    have : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
    positivity
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- The far-user annulus `farUserRing R₂ R₃` is measurable. -/
theorem measurableSet_farUserRing (R₂ R₃ : ℝ) : MeasurableSet (farUserRing R₂ R₃) := by
  rw [farUserRing_eq_diff]; exact measurableSet_closedBall.diff measurableSet_ball

/-- Almost every point under `uniformRingMeasure R₂ R₃` lies in `farUserRing R₂ R₃`. -/
theorem ae_mem_farUserRing_uniformRingMeasure (R₂ R₃ : ℝ) :
    ∀ᵐ x ∂uniformRingMeasure R₂ R₃, R₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₃ := by
  have h : ∀ᵐ x ∂uniformRingMeasure R₂ R₃, x ∈ farUserRing R₂ R₃ := by
    rw [uniformRingMeasure_def]
    exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_farUserRing R₂ R₃))
      (volume (farUserRing R₂ R₃))⁻¹
  filter_upwards [h] with x hx
  exact (mem_farUserRing_iff R₂ R₃ x).mp hx

/-- Canonical uniform probability measure on the angular interval $[-\pi, \pi]$. -/
noncomputable def uniformAngleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi)

theorem uniformAngleMeasure_def :
    uniformAngleMeasure =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi) := by rfl

/-- `uniformAngleMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_uniformAngleMeasure : IsProbabilityMeasure uniformAngleMeasure := by
  constructor
  rw [uniformAngleMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Expectation under `uniformAngleMeasure` is the normalized interval integral over
$[-\pi, \pi]$. -/
theorem integral_uniformAngleMeasure_eq (g : ℝ → ℝ) :
    ∫ θ, g θ ∂uniformAngleMeasure = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ := by
  rw [uniformAngleMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]

private noncomputable def complexToEuc2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]
  invFun x := ⟨x 0, x 1⟩
  left_inv z := by cases z; rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' z w := by ext i; fin_cases i <;> simp
  map_smul' c z := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change √(z.re ^ 2 + z.im ^ 2) = √(z.re * z.re + z.im * z.im)
    ring_nf

private theorem complexToEuc2_polarCoord_symm (p : ℝ × ℝ) :
    complexToEuc2 (Complex.polarCoord.symm p) = polarPoint p.1 p.2 := by
  ext i
  fin_cases i
  · simp [complexToEuc2, polarPoint_apply_zero, Complex.polarCoord_symm_apply,
      Complex.cos_ofReal_re]
  · simp [complexToEuc2, polarPoint_apply_one, Complex.polarCoord_symm_apply,
      Complex.sin_ofReal_re]

private theorem measurePreserving_complexToEuc2 :
    MeasurePreserving complexToEuc2 volume volume := by
  have h1 : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have h2 : MeasurePreserving
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h3 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm
  have hcomp := (h3.comp h2).comp h1
  convert hcomp using 1
  ext z i
  fin_cases i <;> rfl

/-- Polar-coordinate expectation formula on the far-user annulus $D_f$. -/
theorem integral_uniformRingMeasure_eq_polar {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IntegrableOn g (farUserRing R₂ R₃) volume) :
    ∫ x, g x ∂uniformRingMeasure R₂ R₃ =
      (1 / (Real.pi * (R₃ ^ 2 - R₂ ^ 2))) *
        ∫ r in R₂..R₃, (∫ θ in (-Real.pi)..Real.pi, g (polarPoint r θ)) * r := by
  have hdiff : 0 < R₃ ^ 2 - R₂ ^ 2 := by nlinarith
  have hvol_pos : 0 < Real.pi * (R₃ ^ 2 - R₂ ^ 2) := by positivity
  rw [uniformRingMeasure_def, integral_smul_measure, volume_farUserRing hR₂ hR.le,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul, one_div]
  congr 1
  set S : Set ℂ := {z : ℂ | R₂ ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R₃} with hS_def
  have hpre : complexToEuc2 ⁻¹' farUserRing R₂ R₃ = S := by
    ext z
    simp only [Set.mem_preimage, mem_farUserRing_iff, hS_def, Set.mem_ofPred_eq, sub_zero,
      complexToEuc2.norm_map]
  have hset : ∫ x in farUserRing R₂ R₃, g x = ∫ z in S, g (complexToEuc2 z) := by
    rw [← hpre, ← measurePreserving_complexToEuc2.setIntegral_preimage_emb
      complexToEuc2.toHomeomorph.measurableEmbedding g (farUserRing R₂ R₃)]
  rw [hset, ← Complex.integral_comp_polarCoord_symm_Icc (fun z ↦ g (complexToEuc2 z)) 0 hR₂]
  have hS_meas : MeasurableSet S := by
    rw [← hpre]; exact complexToEuc2.continuous.measurable (measurableSet_farUserRing R₂ R₃)
  have hgC : IntegrableOn (fun z ↦ g (complexToEuc2 z)) S volume := by
    rw [← hpre]
    exact (measurePreserving_complexToEuc2.integrableOn_comp_preimage
      complexToEuc2.toHomeomorph.measurableEmbedding).mpr hg
  have hind : Integrable (S.indicator (fun z ↦ g (complexToEuc2 z))) volume :=
    hgC.integrable_indicator hS_meas
  have hpol_ind : IntegrableOn (fun p : ℝ × ℝ ↦
      p.1 • S.indicator (fun z ↦ g (complexToEuc2 z)) (Complex.polarCoord.symm p))
      _root_.polarCoord.target volume :=
    hind.comp_complexPolarCoord_symm
  have hbox : Set.Icc (R₂, -Real.pi) (R₃, Real.pi) =
      Set.Icc R₂ R₃ ×ˢ Set.Icc (-Real.pi) Real.pi :=
        (Set.Icc_prod_Icc R₂ R₃ (-Real.pi) Real.pi).symm
  have hopen_sub : Set.Ioo R₂ R₃ ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ _root_.polarCoord.target := by
    intro p hp
    simp only [Set.mem_prod, Set.mem_Ioo] at hp
    exact ⟨lt_of_le_of_lt hR₂ hp.1.1, hp.2⟩
  have hae_eq : (Set.Ioo R₂ R₃ ×ˢ Set.Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      Set.Icc R₂ R₃ ×ˢ Set.Icc (-Real.pi) Real.pi := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)]
      simp
    · have hsub : (Set.Icc R₂ R₃ ×ˢ Set.Icc (-Real.pi) Real.pi) \
          (Set.Ioo R₂ R₃ ×ˢ Set.Ioo (-Real.pi) Real.pi) ⊆
          (({R₂, R₃} : Set ℝ) ×ˢ Set.Icc (-Real.pi) Real.pi) ∪
            (Set.Icc R₂ R₃ ×ˢ ({-Real.pi, Real.pi} : Set ℝ)) := by
        rintro ⟨r, θ⟩ ⟨⟨⟨hr1, hr2⟩, ⟨hθ1, hθ2⟩⟩, hnot⟩
        simp only [Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with (hr | hr) | (hθ | hθ)
        · exact Or.inl ⟨Or.inl (le_antisymm hr hr1), ⟨hθ1, hθ2⟩⟩
        · exact Or.inl ⟨Or.inr (le_antisymm hr2 hr), ⟨hθ1, hθ2⟩⟩
        · exact Or.inr ⟨⟨hr1, hr2⟩, Or.inl (le_antisymm hθ hθ1)⟩
        · exact Or.inr ⟨⟨hr1, hr2⟩, Or.inr (le_antisymm hθ2 hθ)⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.volume_eq_prod, Measure.prod_prod]
        have hfin : volume ({R₂, R₃} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
        rw [hfin, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod]
        have hfin : volume ({-Real.pi, Real.pi} : Set ℝ) = 0 :=
          (Set.toFinite _).measure_zero volume
        rw [hfin, mul_zero]
  have hpol_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • g (complexToEuc2 (0 + Complex.polarCoord.symm p)))
      (Set.Icc R₂ R₃ ×ˢ Set.Icc (-Real.pi) Real.pi) volume := by
    rw [integrableOn_congr_set_ae hae_eq.symm]
    refine (hpol_ind.mono_set hopen_sub).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)
    simp only [Set.mem_prod, Set.mem_Ioo] at hp
    have hp_mem : Complex.polarCoord.symm p ∈ S := by
      have := TauCeti.add_polarCoord_symm_mem_annulus 0 hR₂
        (show p.1 ∈ Set.Icc R₂ R₃ from ⟨hp.1.1.le, hp.1.2.le⟩)
      simpa only [zero_add] using this
    simp only [zero_add, Set.indicator_of_mem hp_mem]
  rw [hbox, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hpol_int]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR.le]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [zero_add, complexToEuc2_polarCoord_symm, smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  rw [intervalIntegral.integral_const_mul, mul_comm]

/-- Polar-coordinate expectation formula on the near-user disc $D_n$. -/
theorem integral_uniformDiscMeasure_eq_polar {R₁ : ℝ} (hR₁ : 0 < R₁)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : IntegrableOn g (nearUserDisc R₁) volume) :
    ∫ x, g x ∂uniformDiscMeasure R₁ =
      (1 / (Real.pi * R₁ ^ 2)) *
        ∫ r in (0 : ℝ)..R₁, (∫ θ in (-Real.pi)..Real.pi, g (polarPoint r θ)) * r := by
  have heq : nearUserDisc R₁ = farUserRing 0 R₁ := by
    ext x; simp [mem_nearUserDisc_iff, mem_farUserRing_iff, norm_nonneg]
  have hmeas : uniformDiscMeasure R₁ = uniformRingMeasure 0 R₁ := by
    rw [uniformDiscMeasure_def, uniformRingMeasure_def, heq]
  rw [hmeas]
  have hres := integral_uniformRingMeasure_eq_polar le_rfl hR₁ (heq ▸ hg)
  simpa using hres

/-- Radial expectation formula on the far-user annulus $D_f$: integrating a radial function
$g(\|x\|)$ against `uniformRingMeasure R₂ R₃` reduces to integration against
`uniformRingRadialPDF`. -/
theorem integral_uniformRingMeasure_radial {R₂ R₃ : ℝ} (hR₂ : 0 ≤ R₂) (hR : R₂ < R₃)
    {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x‖) (farUserRing R₂ R₃) volume) :
    ∫ x, g ‖x‖ ∂uniformRingMeasure R₂ R₃ = ∫ r in R₂..R₃, g r * uniformRingRadialPDF R₂ R₃ r := by
  rw [integral_uniformRingMeasure_eq_polar hR₂ hR hg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [Set.uIcc_of_le hR.le] at hr
  have hr0 : 0 ≤ r := le_trans hR₂ hr.1
  have hconst : (∫ θ in (-Real.pi)..Real.pi, g ‖polarPoint r θ‖) = 2 * Real.pi * g r := by
    have h1 : ∀ θ, g ‖polarPoint r θ‖ = g r := fun θ ↦ by rw [norm_polarPoint hr0]
    simp_rw [h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst, uniformRingRadialPDF_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end Papers.arxiv_1708_03919
