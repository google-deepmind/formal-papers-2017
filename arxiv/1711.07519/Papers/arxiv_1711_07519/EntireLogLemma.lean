module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef El Haoui, Said Fahlaoui, "Miyachi's
   Theorem for the Quaternion Fourier Transform", arXiv:1711.07519 (v2),
   https://arxiv.org/abs/1711.07519, DOI: https://doi.org/10.1007/s00034-019-01243-6. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Constancy of Entire Functions Under Real-Part Gaussian Growth and `log⁺` Integrability

This module formalizes the complex-analytic constancy lemma underlying Miyachi's uncertainty
principle for the quaternion Fourier transform (due in two complex variables to Chouchene, Daher,
Kawazoe, and Mejjaoli, extending Miyachi's one-dimensional complex lemma). If an entire function on
`ℂ` or `ℂ²` grows at most like `A * exp (B * |Re z|^2)` everywhere and `log⁺ |h|` is integrable on
the real subspace `ℝ` or `ℝ²`, then `h` is constant. The proof is carried out in Lean with standard
axioms via a `C^1` upper-half-plane Herglotz outer multiplier, sectorial Phragmén–Lindelöf
estimates, Liouville's theorem, Fubini slicing, and the identity theorem for analytic functions.

## Main declarations

* `Papers.arxiv_1711_07519.ofRealVec`: canonical isometric `ℝ`-linear inclusion
  `EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2)` (`ofRealVec_def`,
  `ofRealVec_apply`, `norm_ofRealVec`).
* `Papers.arxiv_1711_07519.reVec`, `Papers.arxiv_1711_07519.imVec`: continuous `ℝ`-linear real
  and imaginary coordinate projections `EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)`
  (`reVec_def`, `reVec_apply`, `reVec_ofRealVec`, `norm_reVec_sq`, `imVec_def`, `imVec_apply`,
  `imVec_ofRealVec`, `norm_imVec_sq`, `norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq`).
* `Papers.arxiv_1711_07519.entire_const_of_re_sq_growth_and_posLog_integrable_oneDim`:
  one-dimensional constancy lemma for entire functions `h : ℂ → ℂ` satisfying
  `‖h z‖ ≤ A * exp (B * z.re ^ 2)` and `log⁺ ‖h ·‖ ∈ L¹(ℝ)`.
* `Papers.arxiv_1711_07519.entire_const_of_re_sq_growth_and_posLog_integrable`:
  two-dimensional constancy lemma for entire functions `h : EuclideanSpace ℂ (Fin 2) → ℂ`
  satisfying `‖h z‖ ≤ A * exp (B * ‖reVec z‖ ^ 2)` and `log⁺ ‖h (ofRealVec ·)‖ ∈ L¹(ℝ²)`.
* `Papers.arxiv_1711_07519.entire_re_sq_growth_and_posLog_sharpness`: concrete sharpness
  witnesses `z ↦ exp (-(z 0 ^ 2 + z 1 ^ 2))` and `z ↦ exp (z 0 ^ 2 + z 1 ^ 2)` showing that neither
  hypothesis alone implies constancy.

## Source correspondence

* `main.tex` (`arXiv:1711.07519v2`):
  * Lemma 4.1 (Section 4, lines 273–282):
    `Papers.arxiv_1711_07519.ofRealVec`, `Papers.arxiv_1711_07519.reVec`,
    `Papers.arxiv_1711_07519.imVec`,
    `Papers.arxiv_1711_07519.entire_const_of_re_sq_growth_and_posLog_integrable_oneDim`,
    `Papers.arxiv_1711_07519.entire_const_of_re_sq_growth_and_posLog_integrable`,
    `Papers.arxiv_1711_07519.entire_re_sq_growth_and_posLog_sharpness`.
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ContDiff Interval

namespace Papers.arxiv_1711_07519

/-! ### Coordinate projections and real-subspace inclusion on `ℂ²` -/

/-- Canonical `ℝ`-linear isometric inclusion of `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) into `ℂ²`
(`EuclideanSpace ℂ (Fin 2)`), acting coordinatewise by `Complex.ofReal`. -/
def ofRealVec : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun y := WithLp.toLp 2 fun i ↦ (y i : ℂ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq_abs]

/-- Explicit formula for `ofRealVec`. -/
theorem ofRealVec_def (y : EuclideanSpace ℝ (Fin 2)) :
    ofRealVec y = WithLp.toLp 2 (fun i ↦ (y i : ℂ)) := by
  rfl

@[simp, grind =]
theorem ofRealVec_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ofRealVec y i = (y i : ℂ) := by
  rfl

/-- `ofRealVec` preserves the Euclidean `L²` norm. -/
theorem norm_ofRealVec (y : EuclideanSpace ℝ (Fin 2)) : ‖ofRealVec y‖ = ‖y‖ :=
  ofRealVec.norm_map y

/-- Continuous `ℝ`-linear real-part projection from `ℂ²` (`EuclideanSpace ℂ (Fin 2)`) to `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`). -/
def reVec : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).re
      map_add' := fun z w ↦ by ext i; simp
      map_smul' := fun c z ↦ by ext i; simp }

/-- Explicit formula for `reVec`. -/
theorem reVec_def (z : EuclideanSpace ℂ (Fin 2)) :
    reVec z = WithLp.toLp 2 (fun i ↦ (z i).re) := by
  rfl

@[simp, grind =]
theorem reVec_apply (z : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    reVec z i = (z i).re := by
  rfl

@[simp, grind =]
theorem reVec_ofRealVec (y : EuclideanSpace ℝ (Fin 2)) :
    reVec (ofRealVec y) = y := by
  ext i; simp

/-- Squared Euclidean norm of `reVec z` in terms of the two coordinates of `z`. -/
theorem norm_reVec_sq (z : EuclideanSpace ℂ (Fin 2)) :
    ‖reVec z‖ ^ 2 = (z 0).re ^ 2 + (z 1).re ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Continuous `ℝ`-linear imaginary-part projection from `ℂ²` (`EuclideanSpace ℂ (Fin 2)`) to `ℝ²`
(`EuclideanSpace ℝ (Fin 2)`). -/
def imVec : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).im
      map_add' := fun z w ↦ by ext i; simp
      map_smul' := fun c z ↦ by ext i; simp }

/-- Explicit formula for `imVec`. -/
theorem imVec_def (z : EuclideanSpace ℂ (Fin 2)) :
    imVec z = WithLp.toLp 2 (fun i ↦ (z i).im) := by
  rfl

@[simp, grind =]
theorem imVec_apply (z : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    imVec z i = (z i).im := by
  rfl

@[simp, grind =]
theorem imVec_ofRealVec (y : EuclideanSpace ℝ (Fin 2)) :
    imVec (ofRealVec y) = 0 := by
  ext i; simp

/-- Squared Euclidean norm of `imVec z` in terms of the two coordinates of `z`. -/
theorem norm_imVec_sq (z : EuclideanSpace ℂ (Fin 2)) :
    ‖imVec z‖ ^ 2 = (z 0).im ^ 2 + (z 1).im ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Decomposition of the squared Euclidean norm on `ℂ²` into real and imaginary parts. -/
theorem norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq (z : EuclideanSpace ℂ (Fin 2)) :
    ‖z‖ ^ 2 = ‖reVec z‖ ^ 2 + ‖imVec z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, norm_reVec_sq, norm_imVec_sq,
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

/-! ### Smooth `C^1` logarithmic cutoff -/

private def smoothLogCutoff (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else (1 / 2) * (Real.log s - 1 + s⁻¹)

private def smoothLogCutoffDeriv (s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else (s - 1) / (2 * s ^ 2)

private lemma smoothLogCutoff_nonneg (s : ℝ) : 0 ≤ smoothLogCutoff s := by
  dsimp only [smoothLogCutoff]
  split_ifs with hs
  · exact le_rfl
  · push Not at hs
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr (zero_lt_one.trans hs)
    have hlog := Real.log_le_sub_one_of_pos hsinv_pos
    rw [Real.log_inv] at hlog
    linarith

private lemma smoothLogCutoff_sq_le_posLog {s : ℝ} (hs : 0 ≤ s) :
    smoothLogCutoff (s ^ 2) ≤ Real.posLog s := by
  dsimp only [smoothLogCutoff]
  split_ifs with hs2
  · exact Real.posLog_nonneg
  · push Not at hs2
    have hs1 : 1 < s := by nlinarith
    have hs_pos : 0 < s := zero_lt_one.trans hs1
    rw [Real.posLog_eq_log (by rw [abs_of_pos hs_pos]; exact hs1.le)]
    have hlog : Real.log (s ^ 2) = 2 * Real.log s := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hinv_le : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs2.le
    linarith

private lemma mul_exp_neg_smoothLogCutoff_sq_le {s : ℝ} (hs : 0 ≤ s) :
    s * Real.exp (-smoothLogCutoff (s ^ 2)) ≤ Real.exp (1 / 2) := by
  dsimp only [smoothLogCutoff]
  split_ifs with hs2
  · rw [neg_zero, Real.exp_zero, mul_one]
    have hs1 : s ≤ 1 := by nlinarith
    exact hs1.trans (Real.one_le_exp (by positivity))
  · push Not at hs2
    have hs_pos : 0 < s := by nlinarith
    have hlog : Real.log (s ^ 2) = 2 * Real.log s := by
      rw [Real.log_pow, Nat.cast_ofNat]
    have hinv_nn : 0 ≤ (s ^ 2)⁻¹ := by positivity
    have hexp_le : -(1 / 2 * (Real.log (s ^ 2) - 1 + (s ^ 2)⁻¹)) ≤ -Real.log s + 1 / 2 := by
      linarith
    calc s * Real.exp (-(1 / 2 * (Real.log (s ^ 2) - 1 + (s ^ 2)⁻¹)))
        ≤ s * Real.exp (-Real.log s + 1 / 2) := by gcongr
      _ = s * (Real.exp (-Real.log s) * Real.exp (1 / 2)) := by rw [Real.exp_add]
      _ = s * s⁻¹ * Real.exp (1 / 2) := by rw [Real.exp_neg, Real.exp_log hs_pos, mul_assoc]
      _ = Real.exp (1 / 2) := by rw [mul_inv_cancel₀ hs_pos.ne', one_mul]

private lemma hasDerivAt_smoothLogCutoff (s : ℝ) :
    HasDerivAt smoothLogCutoff (smoothLogCutoffDeriv s) s := by
  rcases lt_trichotomy s 1 with hs | rfl | hs
  · have hev : smoothLogCutoff =ᶠ[𝓝 s] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      exact ite_eq_left (le_of_lt ht)
    rw [show smoothLogCutoffDeriv s = 0 from ite_eq_left hs.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show smoothLogCutoffDeriv 1 = 0 from ite_eq_left le_rfl]
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
      simp [slope, smoothLogCutoff, ht.le]
    · have hg : HasDerivAt (fun t : ℝ ↦ (1 / 2) * (Real.log t - 1 + t⁻¹)) 0 1 := by
        have hd1 : HasDerivAt Real.log (1 : ℝ)⁻¹ 1 := Real.hasDerivAt_log one_ne_zero
        have hd2 : HasDerivAt Inv.inv (-(1 ^ 2)⁻¹) (1 : ℝ) := hasDerivAt_inv one_ne_zero
        have hd := ((hd1.sub_const 1).add hd2).const_mul (1 / 2 : ℝ)
        convert hd using 1
        norm_num
      have hslope := hg.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (1 : ℝ))
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
      have ht_not_le : ¬ t ≤ 1 := not_le.mpr ht
      simp [slope, smoothLogCutoff, ht_not_le]
  · have hs_pos : 0 < s := zero_lt_one.trans hs
    have hev : smoothLogCutoff =ᶠ[𝓝 s] fun t ↦ (1 / 2) * (Real.log t - 1 + t⁻¹) := by
      filter_upwards [Ioi_mem_nhds hs] with t (ht : 1 < t)
      exact ite_eq_right (not_le.mpr ht)
    have hd1 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs_pos.ne'
    have hd2 : HasDerivAt Inv.inv (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs_pos.ne'
    have hd := ((hd1.sub_const 1).add hd2).const_mul (1 / 2 : ℝ)
    rw [show smoothLogCutoffDeriv s = (s - 1) / (2 * s ^ 2) from ite_eq_right (not_le.mpr hs)]
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hs_pos.ne']
    ring

private lemma contDiff_smoothLogCutoff : ContDiff ℝ 1 smoothLogCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_smoothLogCutoff s).differentiableAt, ?_⟩
  have hderiv : deriv smoothLogCutoff = smoothLogCutoffDeriv :=
    funext fun s ↦ (hasDerivAt_smoothLogCutoff s).deriv
  rw [hderiv]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · refine (continuous_id.sub continuous_const).continuousOn.div
      (continuous_const.mul (continuous_id.pow 2)).continuousOn ?_
    intro s hs
    have hs1 : 1 ≤ s := by simpa using hs
    positivity
  · intro s hs
    have hs_eq : s = 1 := hs
    simp [hs_eq]

/-! ### Upper-half-plane Herglotz outer exponent -/

section Herglotz

private def herglotzUHP (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  (Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, (u t : ℂ) / ((t : ℂ) - z)

private def herglotzNear (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ τ in (-1 : ℝ)..1,
    ((u (z.re + τ) - u z.re : ℝ) : ℂ) / ((τ : ℂ) - (z.im : ℂ) * Complex.I)

private def herglotzTail (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Set.indicator {t : ℝ | 1 < |t - z.re|}
    (fun t ↦ (u t : ℂ) / ((t : ℂ) - z)) t

private def herglotzExt (u : ℝ → ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then herglotzUHP u z
  else (u z.re : ℂ) + (Real.pi * Complex.I)⁻¹ * (herglotzNear u z.re + herglotzTail u z.re)

private lemma im_le_norm_ofReal_sub (t : ℝ) (z : ℂ) :
    |z.im| ≤ ‖(t : ℂ) - z‖ := by
  have him : ((t : ℂ) - z).im = -z.im := by simp
  calc |z.im| = |-z.im| := (abs_neg _).symm
    _ = |((t : ℂ) - z).im| := by rw [him]
    _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _

private lemma re_le_norm_ofReal_sub (t : ℝ) (z : ℂ) :
    |t - z.re| ≤ ‖(t : ℂ) - z‖ := by
  have hre : ((t : ℂ) - z).re = t - z.re := by simp
  calc |t - z.re| = |((t : ℂ) - z).re| := by rw [hre]
    _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_re_le_norm _

private lemma ofReal_sub_ne_zero_of_im_ne_zero (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (t : ℂ) - z ≠ 0 := by
  intro h
  have h1 := im_le_norm_ofReal_sub t z
  rw [h, norm_zero] at h1
  exact hz (abs_nonpos_iff.mp h1)

private lemma aestronglyMeasurable_div_complex {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ f x / g x) μ :=
  (hf.aemeasurable.div hg.aemeasurable).aestronglyMeasurable

private lemma integrable_herglotzKernel {u : ℝ → ℝ} (hu_int : Integrable u volume)
    {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun t : ℝ ↦ (u t : ℂ) / ((t : ℂ) - z)) volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (u t : ℂ) / ((t : ℂ) - z)) volume :=
    aestronglyMeasurable_div_complex (Complex.continuous_ofReal.comp_aestronglyMeasurable hu_int.1)
      (Complex.continuous_ofReal.sub continuous_const).aestronglyMeasurable
  refine (hu_int.norm.const_mul z.im⁻¹).mono' hm (.of_forall fun t ↦ ?_)
  rw [norm_div, Complex.norm_real]
  have hden : z.im ≤ ‖(t : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using im_le_norm_ofReal_sub t z
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hz hden

private lemma hasDerivAt_herglotzKernel (u : ℝ → ℝ) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ ↦ (u t : ℂ) / ((t : ℂ) - w))
      ((u t : ℂ) / ((t : ℂ) - z) ^ 2) z := by
  have hne : (t : ℂ) - z ≠ 0 := ofReal_sub_ne_zero_of_im_ne_zero t hz.ne'
  have hsub : HasDerivAt (fun w : ℂ ↦ (t : ℂ) - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (t : ℂ)
  have hinv : HasDerivAt (fun w : ℂ ↦ ((t : ℂ) - w)⁻¹) (-(-1) / ((t : ℂ) - z) ^ 2) z :=
    hsub.inv hne
  simpa [div_eq_mul_inv] using hinv.const_mul (u t : ℂ)

private lemma differentiableOn_herglotzUHP {u : ℝ → ℝ} (hu_int : Integrable u volume) :
    DifferentiableOn ℂ (herglotzUHP u) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.im := hz₀
  let r : ℝ := z₀.im / 2
  have hr_pos : 0 < r := half_pos hz₀_pos
  have hball_im : ∀ z ∈ Metric.ball z₀ r, r ≤ z.im := by
    intro z hz
    have hdist : |z.im - z₀.im| < r := by
      calc |z.im - z₀.im| = |(z - z₀).im| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
        _ < r := by simpa [dist_eq_norm] using hz
    have hleft : -r < z.im - z₀.im := (abs_lt.mp hdist).1
    dsimp only [r] at hleft ⊢
    linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦ (u t : ℂ) / ((t : ℂ) - z)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (u t : ℂ) / ((t : ℂ) - z) ^ 2
  have hd : HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ, F z t) (∫ t : ℝ, F' z₀ t) z₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (s := Metric.ball z₀ r) (Metric.ball_mem_nhds z₀ hr_pos) ?_
      (integrable_herglotzKernel hu_int hz₀_pos) ?_ ?_
      (hu_int.norm.const_mul (r ^ 2)⁻¹) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hr_pos] with z hz
      exact (integrable_herglotzKernel hu_int (hr_pos.trans_le (hball_im z hz))).1
    · exact aestronglyMeasurable_div_complex
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu_int.1)
        ((Complex.continuous_ofReal.sub continuous_const).pow 2).aestronglyMeasurable
    · refine .of_forall fun t z hz ↦ ?_
      have hzim : r ≤ z.im := hball_im z hz
      have hden : r ≤ ‖(t : ℂ) - z‖ :=
        hzim.trans (by simpa [abs_of_pos (hr_pos.trans_le hzim)] using im_le_norm_ofReal_sub t z)
      have hden2 : r ^ 2 ≤ ‖((t : ℂ) - z) ^ 2‖ := by
        rw [norm_pow]
        exact pow_le_pow_left₀ hr_pos.le hden 2
      dsimp only [F']
      rw [norm_div, Complex.norm_real, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr_pos) hden2
    · refine .of_forall fun t z hz ↦ ?_
      exact hasDerivAt_herglotzKernel u t (hr_pos.trans_le (hball_im z hz))
  exact (hd.const_mul (Real.pi * Complex.I)⁻¹).differentiableAt.differentiableWithinAt

private lemma herglotzKernel_re_part (r t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ((Real.pi * Complex.I)⁻¹ * ((r : ℂ) / ((t : ℂ) - z))).re =
      Real.pi⁻¹ * (z.im / ((t - z.re) ^ 2 + z.im ^ 2) * r) := by
  have hns : Complex.normSq ((t : ℂ) - z) = (t - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp [sq]
  have hns_pos : 0 < (t - z.re) ^ 2 + z.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hz)
  rw [mul_inv_rev, Complex.inv_I, div_eq_mul_inv, Complex.inv_def ((t : ℂ) - z), hns]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
  field_simp [Real.pi_ne_zero, hns_pos.ne']
  ring

private lemma re_herglotzUHP {u : ℝ → ℝ} (hu_int : Integrable u volume) {z : ℂ} (hz : 0 < z.im) :
    (herglotzUHP u z).re =
      Real.pi⁻¹ * ∫ t : ℝ, z.im / ((t - z.re) ^ 2 + z.im ^ 2) * u t := by
  have hint := (integrable_herglotzKernel hu_int hz).const_mul (Real.pi * Complex.I)⁻¹
  dsimp only [herglotzUHP]
  rw [← integral_const_mul, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.reCLM_apply]
  exact herglotzKernel_re_part (u t) t hz.ne'

private lemma re_herglotzUHP_nonneg {u : ℝ → ℝ} (hu_int : Integrable u volume)
    (hu_nn : ∀ t, 0 ≤ u t) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (herglotzUHP u z).re := by
  rw [re_herglotzUHP hu_int hz]
  refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun t ↦ ?_)
  exact mul_nonneg (div_nonneg hz.le (by positivity)) (hu_nn t)

private lemma re_herglotzUHP_le_of_one_le_im {u : ℝ → ℝ} (hu_int : Integrable u volume)
    (hu_nn : ∀ t, 0 ≤ u t) {z : ℂ} (hz : 1 ≤ z.im) :
    (herglotzUHP u z).re ≤ Real.pi⁻¹ * ∫ t : ℝ, u t := by
  have hz_pos : 0 < z.im := zero_lt_one.trans_le hz
  rw [re_herglotzUHP hu_int hz_pos]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have hker_int : Integrable (fun t : ℝ ↦ z.im / ((t - z.re) ^ 2 + z.im ^ 2) * u t) volume := by
    refine hu_int.mono' ?_ (.of_forall fun t ↦ ?_)
    · refine ((continuous_const.div ?_ ?_).aestronglyMeasurable).mul hu_int.1
      · exact ((continuous_id.sub continuous_const).pow 2).add continuous_const
      · intro t; positivity
    · have hcoef_nn : 0 ≤ z.im / ((t - z.re) ^ 2 + z.im ^ 2) :=
        div_nonneg hz_pos.le (by positivity)
      have hcoef_le : z.im / ((t - z.re) ^ 2 + z.im ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [sq_nonneg (t - z.re)]
      rw [Real.norm_of_nonneg (mul_nonneg hcoef_nn (hu_nn t))]
      exact mul_le_of_le_one_left (hu_nn t) hcoef_le
  refine integral_mono hker_int hu_int fun t ↦ ?_
  have hcoef_le : z.im / ((t - z.re) ^ 2 + z.im ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (t - z.re)]
  exact mul_le_of_le_one_left (hu_nn t) hcoef_le

private lemma intervalIntegral_const_div_sub_im_I {y : ℝ} (hy : 0 < y) :
    (∫ τ in (-1 : ℝ)..1, (1 : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I)) =
      Complex.I * ((2 * Real.arctan y⁻¹ : ℝ) : ℂ) := by
  have hden_pos : ∀ τ : ℝ, 0 < τ ^ 2 + y ^ 2 := fun τ ↦
    add_pos_of_nonneg_of_pos (sq_nonneg τ) (sq_pos_of_pos hy)
  have hrewrite : ∀ τ : ℝ,
      (1 : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I) =
        ((τ / (τ ^ 2 + y ^ 2) : ℝ) : ℂ) +
          Complex.I * ((y / (τ ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro τ
    have hns_pos : 0 < τ ^ 2 + y ^ 2 := hden_pos τ
    have hne : (τ : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
      intro h
      have him : ((τ : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
      rw [h, Complex.zero_im] at him
      linarith
    rw [div_eq_iff hne]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    · field_simp [hns_pos.ne']; ring
    · field_simp [hns_pos.ne']; ring
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ ((τ / (τ ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Complex.continuous_ofReal.comp (continuous_id.div ?_ fun τ ↦ (hden_pos τ).ne')
    exact (continuous_id.pow 2).add continuous_const
  have hint2 : IntervalIntegrable
      (fun τ : ℝ ↦ Complex.I * ((y / (τ ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-1) 1 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.div ?_ fun τ ↦ (hden_pos τ).ne'))
    exact (continuous_id.pow 2).add continuous_const
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hodd : (∫ τ in (-1 : ℝ)..1, τ / (τ ^ 2 + y ^ 2)) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun τ : ℝ ↦ τ / (τ ^ 2 + y ^ 2)) (a := -1) (b := 1)
    simp only [neg_neg, neg_sq, neg_div] at hneg
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have heven : (∫ τ in (-1 : ℝ)..1, y / (τ ^ 2 + y ^ 2)) = 2 * Real.arctan y⁻¹ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ ↦ Real.arctan (τ / y))
      (f' := fun τ : ℝ ↦ y / (τ ^ 2 + y ^ 2)) (a := -1) (b := 1)
      (fun τ _ ↦ by
        have hd := (Real.hasDerivAt_arctan (τ / y)).comp τ ((hasDerivAt_id τ).div_const y)
        refine hd.congr_deriv ?_
        field_simp [hy.ne']
        ring)
      (Continuous.intervalIntegrable
        (continuous_const.div ((continuous_id.pow 2).add continuous_const)
          fun τ ↦ (hden_pos τ).ne')
        (-1) 1)
    rw [hftc, show (-1 : ℝ) / y = -(y⁻¹) by ring, show (1 : ℝ) / y = y⁻¹ by ring,
      Real.arctan_neg]
    ring
  rw [hodd, heven, Complex.ofReal_zero, zero_add]

private lemma herglotzUHP_eq_decomp {u : ℝ → ℝ} (hu_int : Integrable u volume)
    (hu_cont : Continuous u) {z : ℂ} (hz : 0 < z.im) :
    herglotzUHP u z =
      ((2 * Real.arctan z.im⁻¹ / Real.pi : ℝ) : ℂ) * (u z.re : ℂ) +
        (Real.pi * Complex.I)⁻¹ * (herglotzNear u z + herglotzTail u z) := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hy : 0 < y := hz
  let s : Set ℝ := {t : ℝ | |t - x| ≤ 1}
  have hs_eq : s = Icc (x - 1) (x + 1) := by
    ext t
    simp only [s, mem_ofPred_eq, mem_Icc, abs_sub_le_iff]
    constructor <;> intro h <;> constructor <;> linarith
  have hs_meas : MeasurableSet s := hs_eq ▸ measurableSet_Icc
  have hs_compl : sᶜ = {t : ℝ | 1 < |t - x|} := by
    ext t
    simp [s]
  have hint := integrable_herglotzKernel hu_int hz
  have hsplit : (∫ t : ℝ, (u t : ℂ) / ((t : ℂ) - z)) =
      (∫ t in s, (u t : ℂ) / ((t : ℂ) - z)) + herglotzTail u z := by
    rw [← integral_add_compl hs_meas hint, ← integral_indicator hs_meas.compl, hs_compl]
    rfl
  have hnear_eq : (∫ t in s, (u t : ℂ) / ((t : ℂ) - z)) =
      (u x : ℂ) * (Complex.I * ((2 * Real.arctan y⁻¹ : ℝ) : ℂ)) + herglotzNear u z := by
    rw [hs_eq, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1)]
    have hshift := intervalIntegral.integral_comp_add_left
      (fun t : ℝ ↦ (u t : ℂ) / ((t : ℂ) - z)) x (a := -1) (b := 1)
    have hlin1 : x + -1 = x - 1 := by ring
    rw [hlin1] at hshift
    rw [← hshift]
    have hsub_z : ∀ τ : ℝ, ((x + τ : ℝ) : ℂ) - z = (τ : ℂ) - (y : ℂ) * Complex.I := by
      intro τ
      rw [← Complex.re_add_im z]
      dsimp only [x, y]
      push_cast
      ring
    have halg : ∀ τ : ℝ,
        (u (x + τ) : ℂ) / (((x + τ : ℝ) : ℂ) - z) =
          (u x : ℂ) * ((1 : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I)) +
            ((u (x + τ) - u x : ℝ) : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I) := by
      intro τ
      rw [hsub_z τ]
      push_cast
      ring
    have hi1 : IntervalIntegrable
        (fun τ : ℝ ↦ (u x : ℂ) * ((1 : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I))) volume (-1) 1 := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (continuous_const.div ?_ fun τ ↦ ?_)
      · exact Complex.continuous_ofReal.sub continuous_const
      · intro h
        have him : ((τ : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
        rw [h, Complex.zero_im] at him
        linarith
    have hi2 : IntervalIntegrable
        (fun τ : ℝ ↦ ((u (x + τ) - u x : ℝ) : ℂ) / ((τ : ℂ) - (y : ℂ) * Complex.I))
        volume (-1) 1 := by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (Complex.continuous_ofReal.comp
        ((hu_cont.comp (continuous_const.add continuous_id)).sub
          continuous_const)).div ?_ fun τ ↦ ?_
      · exact Complex.continuous_ofReal.sub continuous_const
      · intro h
        have him : ((τ : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
        rw [h, Complex.zero_im] at him
        linarith
    simp_rw [halg]
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral_const_div_sub_im_I hy]
    rfl
  dsimp only [herglotzUHP]
  rw [hsplit, hnear_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp [hpi, hI]
  ring

private lemma continuous_herglotzNear {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (herglotzNear u) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := z₀.re - 2) (b := z₀.re + 2)).bddAbove_image
    (hu.continuous_deriv le_rfl).norm.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hlip : ∀ z : ℂ, |z.re - z₀.re| ≤ 1 → ∀ τ ∈ Ι (-1 : ℝ) 1,
      ‖((u (z.re + τ) - u z.re : ℝ) : ℂ) / ((τ : ℂ) - (z.im : ℂ) * Complex.I)‖ ≤ M' := by
    intro z hz τ hτ
    have hτ_abs : |τ| ≤ 1 := by
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hτ
      exact abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    by_cases hτ0 : τ = 0
    · simp [hτ0, hM'_nn]
    · have hsub_Icc : segment ℝ z.re (z.re + τ) ⊆ Icc (z₀.re - 2) (z₀.re + 2) := by
        rw [segment_eq_uIcc]
        refine uIcc_subset_Icc ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> linarith [abs_le.mp hz, abs_le.mp hτ_abs]
      have hmvt : ‖u (z.re + τ) - u z.re‖ ≤ M' * ‖(z.re + τ) - z.re‖ := by
        refine (convex_Icc (z₀.re - 2) (z₀.re + 2)).norm_image_sub_le_of_norm_deriv_le
          (fun s _ ↦ (hu.differentiable one_ne_zero).differentiableAt)
          (fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_left M 0))
          ?_ ?_
        · exact hsub_Icc (left_mem_segment ℝ _ _)
        · exact hsub_Icc (right_mem_segment ℝ _ _)
      have hnum : ‖((u (z.re + τ) - u z.re : ℝ) : ℂ)‖ ≤ M' * |τ| := by
        rw [Complex.norm_real]
        simpa [Real.norm_eq_abs] using hmvt
      have hden : |τ| ≤ ‖(τ : ℂ) - (z.im : ℂ) * Complex.I‖ := by
        have hre : ((τ : ℂ) - (z.im : ℂ) * Complex.I).re = τ := by simp
        calc |τ| = |((τ : ℂ) - (z.im : ℂ) * Complex.I).re| := by rw [hre]
          _ ≤ ‖(τ : ℂ) - (z.im : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      have hτ_pos : 0 < |τ| := abs_pos.mpr hτ0
      rw [norm_div]
      calc ‖((u (z.re + τ) - u z.re : ℝ) : ℂ)‖ / ‖(τ : ℂ) - (z.im : ℂ) * Complex.I‖
          ≤ (M' * |τ|) / |τ| := div_le_div₀ (mul_nonneg hM'_nn hτ_pos.le) hnum hτ_pos hden
        _ = M' := mul_div_cancel_right₀ M' hτ_pos.ne'
  have hball_re : ∀ᶠ z : ℂ in 𝓝 z₀, |z.re - z₀.re| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    calc |z.re - z₀.re| = |(z - z₀).re| := by simp
      _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
      _ ≤ 1 := (mem_ball_iff_norm.mp hz).le
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M') ?_ ?_
    intervalIntegrable_const ?_
  · refine .of_forall fun z ↦ ?_
    exact aestronglyMeasurable_div_complex
      ((Complex.continuous_ofReal.comp
        ((hu.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const)).aestronglyMeasurable)
      (Complex.continuous_ofReal.sub continuous_const).aestronglyMeasurable
  · filter_upwards [hball_re] with z hz
    exact .of_forall fun τ hτ ↦ hlip z hz τ hτ
  · have h0 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0] with τ hτ _
    refine ContinuousAt.div ?_ ?_ ?_
    · exact Complex.continuous_ofReal.continuousAt.comp
        (((hu.continuous.comp (Complex.continuous_re.add continuous_const)).sub
          (hu.continuous.comp Complex.continuous_re)).continuousAt)
    · exact (continuous_const.sub
        (Complex.continuous_ofReal.comp Complex.continuous_im |>.mul
          continuous_const)).continuousAt
    · intro h
      have hre : ((τ : ℂ) - (z₀.im : ℂ) * Complex.I).re = τ := by simp
      rw [h, Complex.zero_re] at hre
      exact hτ hre.symm

private lemma norm_herglotzTail_integrand_le (u : ℝ → ℝ) (z : ℂ) (t : ℝ) :
    ‖Set.indicator {t : ℝ | 1 < |t - z.re|}
      (fun t ↦ (u t : ℂ) / ((t : ℂ) - z)) t‖ ≤ ‖u t‖ := by
  by_cases ht : t ∈ {t : ℝ | 1 < |t - z.re|}
  · rw [Set.indicator_of_mem ht, norm_div, Complex.norm_real]
    have ht' : 1 < |t - z.re| := ht
    have hden : 1 ≤ ‖(t : ℂ) - z‖ := ht'.le.trans (re_le_norm_ofReal_sub t z)
    exact div_le_self (norm_nonneg _) hden
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact norm_nonneg _

private lemma continuous_herglotzTail {u : ℝ → ℝ} (hu_int : Integrable u volume) :
    Continuous (herglotzTail u) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  refine continuousAt_of_dominated (bound := fun t ↦ ‖u t‖) ?_ ?_ hu_int.norm ?_
  · refine .of_forall fun z ↦ ?_
    have hm_set : MeasurableSet {t : ℝ | 1 < |t - z.re|} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).abs |>.measurableSet
    exact (aestronglyMeasurable_div_complex
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu_int.1)
      (Complex.continuous_ofReal.sub continuous_const).aestronglyMeasurable).indicator hm_set
  · exact .of_forall fun z ↦ .of_forall fun t ↦ norm_herglotzTail_integrand_le u z t
  · have hae : ∀ᵐ t : ℝ ∂volume, |t - z₀.re| ≠ 1 := by
      have hset : {t : ℝ | ¬ |t - z₀.re| ≠ 1} ⊆ {z₀.re - 1, z₀.re + 1} := by
        intro t ht
        simp only [mem_ofPred_eq, Classical.not_not] at ht
        rcases abs_eq (zero_le_one' ℝ) |>.mp ht with h | h <;>
          simp only [mem_insert_iff, mem_singleton_iff]
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      rw [ae_iff]
      exact measure_mono_null hset
        ((Set.toFinite ({z₀.re - 1, z₀.re + 1} : Set ℝ)).measure_zero volume)
    filter_upwards [hae] with t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hopen : IsOpen {z : ℂ | |t - z.re| < 1} :=
        isOpen_lt (continuous_const.sub Complex.continuous_re).abs continuous_const
      refine (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) z₀).congr ?_
      filter_upwards [hopen.mem_nhds hlt] with z (hz : |t - z.re| < 1)
      have hnot : t ∉ {s : ℝ | 1 < |s - z.re|} := not_lt.mpr hz.le
      exact (Set.indicator_of_notMem hnot (fun s ↦ (u s : ℂ) / ((s : ℂ) - z))).symm
    · have hopen : IsOpen {z : ℂ | 1 < |t - z.re|} :=
        isOpen_lt continuous_const (continuous_const.sub Complex.continuous_re).abs
      have hc : ContinuousAt (fun z : ℂ ↦ (u t : ℂ) / ((t : ℂ) - z)) z₀ := by
        refine continuousAt_const.div (continuousAt_const.sub continuousAt_id) ?_
        intro h
        have h1 := re_le_norm_ofReal_sub t z₀
        rw [h, norm_zero] at h1
        linarith
      refine hc.congr ?_
      filter_upwards [hopen.mem_nhds hgt] with z (hz : 1 < |t - z.re|)
      have hmem : t ∈ {s : ℝ | 1 < |s - z.re|} := hz
      exact (Set.indicator_of_mem hmem (fun s ↦ (u s : ℂ) / ((s : ℂ) - z))).symm

private lemma diffContOnCl_herglotzExt {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (hu_int : Integrable u volume) :
    DiffContOnCl ℂ (herglotzExt u) {z : ℂ | 0 < z.im} := by
  have hcl : closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} :=
    Complex.closure_setOfPred_lt_im 0
  refine ⟨?_, ?_⟩
  · refine (differentiableOn_herglotzUHP hu_int).congr fun z hz ↦ ?_
    exact ite_eq_left hz
  · rw [hcl]
    intro z₀ hz₀
    have hz₀_nn : 0 ≤ z₀.im := hz₀
    rcases hz₀_nn.eq_or_lt with hz₀_eq | hz₀_pos
    · have hz₀_re : (z₀.re : ℂ) = z₀ := by
        apply Complex.ext <;> simp [← hz₀_eq]
      have hz₀_val : herglotzExt u z₀ =
          (u z₀.re : ℂ) + (Real.pi * Complex.I)⁻¹ *
            (herglotzNear u z₀ + herglotzTail u z₀) := by
        dsimp only [herglotzExt]
        rw [ite_eq_right (by linarith), hz₀_re]
      have hsplit_cl : {z : ℂ | 0 ≤ z.im} = {z : ℂ | 0 < z.im} ∪ {z : ℂ | z.im = 0} := by
        ext z
        simp only [mem_ofPred_eq, mem_union]
        exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
      rw [hsplit_cl]
      refine ContinuousWithinAt.union ?_ ?_
      · change Tendsto (herglotzExt u) (𝓝[{z : ℂ | 0 < z.im}] z₀) (𝓝 (herglotzExt u z₀))
        have hlim_atan : Tendsto (fun z : ℂ ↦ ((2 * Real.arctan z.im⁻¹ / Real.pi : ℝ) : ℂ))
            (𝓝[{z : ℂ | 0 < z.im}] z₀) (𝓝 1) := by
          have him_lim : Tendsto Complex.im (𝓝[{z : ℂ | 0 < z.im}] z₀) (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, self_mem_nhdsWithin⟩
            have hc := (Complex.continuous_im.continuousAt (x := z₀)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.im}))
            rwa [← hz₀_eq] at hc
          have hatan : Tendsto (fun y : ℝ ↦ 2 * Real.arctan y⁻¹ / Real.pi) (𝓝[>] 0) (𝓝 1) := by
            have h1 : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
              tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
            have h2 := ((tendsto_const_nhds (x := (2 : ℝ))).mul
              (h1.comp tendsto_inv_nhdsGT_zero)).div_const Real.pi
            have hval : 2 * (Real.pi / 2) / Real.pi = 1 := by field_simp [Real.pi_ne_zero]
            rwa [hval] at h2
          have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto.comp hatan).comp him_lim
          rw [Complex.ofReal_one] at hcomp
          exact hcomp
        have hu_lim : Tendsto (fun z : ℂ ↦ (u z.re : ℂ))
            (𝓝[{z : ℂ | 0 < z.im}] z₀) (𝓝 (u z₀.re : ℂ)) :=
          (Complex.continuous_ofReal.comp (hu.continuous.comp Complex.continuous_re)).continuousAt
            |>.tendsto.mono_left nhdsWithin_le_nhds
        have hnt_lim : Tendsto
            (fun z : ℂ ↦ (Real.pi * Complex.I)⁻¹ * (herglotzNear u z + herglotzTail u z))
            (𝓝[{z : ℂ | 0 < z.im}] z₀)
            (𝓝 ((Real.pi * Complex.I)⁻¹ * (herglotzNear u z₀ + herglotzTail u z₀))) :=
          (continuous_const.mul ((continuous_herglotzNear hu).add
            (continuous_herglotzTail hu_int))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hsum := (hlim_atan.mul hu_lim).add hnt_lim
        rw [one_mul, ← hz₀_val] at hsum
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z.im)
        rw [herglotzExt, ite_eq_left hz, herglotzUHP_eq_decomp hu_int hu.continuous hz]
      · change Tendsto (herglotzExt u) (𝓝[{z : ℂ | z.im = 0}] z₀) (𝓝 (herglotzExt u z₀))
        have hbd_cont : Continuous (fun z : ℂ ↦
            (u z.re : ℂ) + (Real.pi * Complex.I)⁻¹ *
              (herglotzNear u z + herglotzTail u z)) :=
          (Complex.continuous_ofReal.comp (hu.continuous.comp Complex.continuous_re)).add
            (continuous_const.mul ((continuous_herglotzNear hu).add
              (continuous_herglotzTail hu_int)))
        have hlim_bd := hbd_cont.continuousAt (x := z₀) |>.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {z : ℂ | z.im = 0}))
        rw [← hz₀_val] at hlim_bd
        refine hlim_bd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : z.im = 0)
        have hz_re : (z.re : ℂ) = z := by
          apply Complex.ext <;> simp [hz]
        dsimp only [herglotzExt]
        rw [ite_eq_right (by linarith), hz_re]
    · have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have hdiff_at : DifferentiableAt ℂ (herglotzUHP u) z₀ :=
        (differentiableOn_herglotzUHP hu_int).differentiableAt (hopen.mem_nhds hz₀_pos)
      have hcont_at : ContinuousAt (herglotzExt u) z₀ := by
        refine hdiff_at.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds hz₀_pos] with z (hz : 0 < z.im)
        exact (ite_eq_left hz).symm
      exact hcont_at.continuousWithinAt

private lemma re_herglotzExt_ofReal (u : ℝ → ℝ) (x : ℝ) :
    (herglotzExt u (x : ℂ)).re = u x := by
  have him : ((x : ℂ)).im = 0 := Complex.ofReal_im x
  have hre : ((x : ℂ)).re = x := Complex.ofReal_re x
  dsimp only [herglotzExt]
  rw [ite_eq_right (by rw [him]; exact lt_irrefl 0), hre]
  have hnear_real : herglotzNear u (x : ℂ) =
      ((∫ τ in (-1 : ℝ)..1, (u (x + τ) - u x) / τ : ℝ) : ℂ) := by
    dsimp only [herglotzNear]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_zero, zero_mul, sub_zero]
    simp_rw [← Complex.ofReal_div]
    exact intervalIntegral.integral_ofReal
  have htail_real : herglotzTail u (x : ℂ) =
      ((∫ t : ℝ, Set.indicator {t : ℝ | 1 < |t - x|} (fun t ↦ u t / (t - x)) t : ℝ) : ℂ) := by
    dsimp only [herglotzTail]
    simp only [Complex.ofReal_re]
    have hpt : ∀ t : ℝ, Set.indicator {t : ℝ | 1 < |t - x|}
        (fun t ↦ (u t : ℂ) / ((t : ℂ) - (x : ℂ))) t =
        ((Set.indicator {t : ℝ | 1 < |t - x|} (fun t ↦ u t / (t - x)) t : ℝ) : ℂ) := by
      intro t
      by_cases ht : t ∈ {s : ℝ | 1 < |s - x|}
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        push_cast
        rfl
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Complex.ofReal_zero]
    simp_rw [hpt]
    exact integral_ofReal
  rw [hnear_real, htail_real, ← Complex.ofReal_add]
  set S : ℝ := (∫ τ in (-1 : ℝ)..1, (u (x + τ) - u x) / τ) +
    ∫ t : ℝ, Set.indicator {t : ℝ | 1 < |t - x|} (fun t ↦ u t / (t - x)) t
  have hpure : ((Real.pi * Complex.I)⁻¹ * (S : ℂ)).re = 0 := by
    rw [mul_inv_rev, Complex.inv_I]
    simp
  rw [Complex.add_re, Complex.ofReal_re, hpure, add_zero]

private lemma re_herglotzExt_nonneg {u : ℝ → ℝ} (hu_int : Integrable u volume)
    (hu_nn : ∀ t, 0 ≤ u t) {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (herglotzExt u z).re := by
  rcases hz.eq_or_lt with hz_eq | hz_pos
  · have hz_re : (z.re : ℂ) = z := by apply Complex.ext <;> simp [← hz_eq]
    rw [← hz_re, re_herglotzExt_ofReal]
    exact hu_nn z.re
  · dsimp only [herglotzExt]
    rw [ite_eq_left hz_pos]
    exact re_herglotzUHP_nonneg hu_int hu_nn hz_pos

end Herglotz

/-! ### One-dimensional complex constancy lemma -/

section OneDim

private lemma differentiable_conj_comp_conj {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    Differentiable ℂ (fun z : ℂ ↦ starRingEnd ℂ (h (starRingEnd ℂ z))) := by
  intro z
  have hd : HasDerivAt h (deriv h (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hh (starRingEnd ℂ z)).hasDerivAt
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv h (starRingEnd ℂ z))) ?_
  rw [hasDerivAt_iff_tendsto]
  have hlim := (hasDerivAt_iff_tendsto.mp hd).comp
    (Complex.continuous_conj.continuousAt (x := z)).tendsto
  refine hlim.congr fun w ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul]
  have h1 : ‖starRingEnd ℂ w - starRingEnd ℂ z‖ = ‖w - z‖ := by
    rw [← map_sub, Complex.norm_conj]
  have h2 : ‖h (starRingEnd ℂ w) - h (starRingEnd ℂ z) -
      (starRingEnd ℂ w - starRingEnd ℂ z) * deriv h (starRingEnd ℂ z)‖ =
      ‖starRingEnd ℂ (h (starRingEnd ℂ w)) - starRingEnd ℂ (h (starRingEnd ℂ z)) -
        (w - z) * starRingEnd ℂ (deriv h (starRingEnd ℂ z))‖ := by
    rw [← Complex.norm_conj (h (starRingEnd ℂ w) - h (starRingEnd ℂ z) -
      (starRingEnd ℂ w - starRingEnd ℂ z) * deriv h (starRingEnd ℂ z))]
    simp only [map_sub, map_mul, Complex.conj_conj]
  rw [h1, h2]

private lemma contDiff_smoothLogCutoff_norm_sq {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ContDiff ℝ 1 (fun t : ℝ ↦ smoothLogCutoff (‖h t‖ ^ 2)) := by
  have hhC : ContDiff ℂ 1 h :=
    contDiffOn_univ.mp ((hh.differentiableOn.analyticOnNhd isOpen_univ).contDiffOn_of_completeSpace)
  have hhR : ContDiff ℝ 1 (fun t : ℝ ↦ h t) :=
    (hhC.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hnsq : ContDiff ℝ 1 (fun t : ℝ ↦ (h t).re ^ 2 + (h t).im ^ 2) :=
    ((Complex.reCLM.contDiff.comp hhR).pow 2).add ((Complex.imCLM.contDiff.comp hhR).pow 2)
  have heq : (fun t : ℝ ↦ smoothLogCutoff (‖h t‖ ^ 2)) =
      fun t : ℝ ↦ smoothLogCutoff ((h t).re ^ 2 + (h t).im ^ 2) := by
    ext t
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  exact contDiff_smoothLogCutoff.comp hnsq

private lemma norm_cexp_I_mul_sq_mul_le_of_sector {F : ℂ → ℂ}
    (hF_dc : DiffContOnCl ℂ F {w : ℂ | 0 < w.im}) {A B K ε δ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_lt_pi2 : δ < Real.pi / 2)
    (htan_δ : Real.tan δ < 2 * ε / B) (hAK : A ≤ K)
    (hF_growth : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ A * Real.exp (B * w.re ^ 2))
    (hF_real : ∀ x : ℝ, ‖F x‖ ≤ K) {w : ℂ} (hw_re : 0 < w.re) (hw_im : 0 < w.im)
    (hw_arg_le : w.arg ≤ Real.pi / 2 - δ) :
    ‖Complex.exp (Complex.I * (ε : ℂ) * w ^ 2) * F w‖ ≤ K := by
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hw_arg_nn : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw_im.le
  let G : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (ε : ℂ) * z ^ 2) * F z
  have hG_dc : DiffContOnCl ℂ (G ∘ Complex.exp)
      (Complex.im ⁻¹' Ioo 0 (Real.pi / 2 - δ)) := by
    have hmaps : MapsTo Complex.exp (Complex.im ⁻¹' Ioo 0 (Real.pi / 2 - δ))
        {z : ℂ | 0 < z.im} := by
      intro η hη
      simp only [mem_preimage, mem_Ioo] at hη
      simp only [mem_ofPred_eq, Complex.exp_im]
      exact mul_pos (Real.exp_pos _)
        (Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans (by linarith [Real.pi_pos])))
    have hF_exp : DiffContOnCl ℂ (F ∘ Complex.exp)
        (Complex.im ⁻¹' Ioo 0 (Real.pi / 2 - δ)) :=
      hF_dc.comp Complex.differentiable_exp.diffContOnCl hmaps
    have hfac_diff : Differentiable ℂ
        (fun η : ℂ ↦ Complex.exp (Complex.I * (ε : ℂ) * Complex.exp η ^ 2)) :=
      Differentiable.cexp (by fun_prop)
    simpa only [G, Function.comp_def, smul_eq_mul] using
      hfac_diff.diffContOnCl.smul hF_exp
  let ζ : ℂ := Complex.log w
  have hζ0 : 0 ≤ ζ.im := by rw [Complex.log_im]; exact hw_arg_nn
  have hζ1 : ζ.im ≤ Real.pi / 2 - δ := by simpa [ζ, Complex.log_im] using hw_arg_le
  have hstrip : ‖(G ∘ Complex.exp) ζ‖ ≤ K := by
    refine PhragmenLindelof.horizontal_strip hG_dc ?_ ?_ ?_ hζ0 hζ1
    · refine ⟨2, ?_, B, Asymptotics.IsBigO.of_bound A ?_⟩
      · calc (2 : ℝ) = Real.pi / (Real.pi / 2) := by field_simp [Real.pi_ne_zero]
          _ < Real.pi / (Real.pi / 2 - δ - 0) := by
              rw [sub_zero]
              exact div_lt_div_of_pos_left Real.pi_pos (sub_pos.mpr hδ_lt_pi2)
                (sub_lt_self _ hδ_pos)
      · refine eventually_inf_principal.mpr (.of_forall fun η hη ↦ ?_)
        simp only [mem_preimage, mem_Ioo] at hη
        have hcos_nn : 0 ≤ Real.cos η.im :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hη.1], by linarith [hη.2, hδ_pos]⟩
        have hsin_nn : 0 ≤ Real.sin η.im :=
          (Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [Real.pi_pos, hη.2, hδ_pos])).le
        have hexp_im_nn : 0 ≤ (Complex.exp η).im :=
          (Complex.exp_im η).symm ▸ mul_nonneg (Real.exp_pos _).le hsin_nn
        have hexp_re_nn : 0 ≤ (Complex.exp η).re :=
          (Complex.exp_re η).symm ▸ mul_nonneg (Real.exp_pos _).le hcos_nn
        have hI_re_nonpos : (Complex.I * (ε : ℂ) * (Complex.exp η) ^ 2).re ≤ 0 := by
          have hre_eq : (Complex.I * (ε : ℂ) * (Complex.exp η) ^ 2).re =
              -(2 * ε * ((Complex.exp η).re * (Complex.exp η).im)) := by
            simp only [sq, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
              Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [hre_eq, neg_nonpos]
          exact mul_nonneg (mul_nonneg zero_le_two hε.le) (mul_nonneg hexp_re_nn hexp_im_nn)
        have hexp1 : Real.exp (Complex.I * (ε : ℂ) * (Complex.exp η) ^ 2).re ≤ 1 :=
          Real.exp_le_one_iff.mpr hI_re_nonpos
        have hexp_2 : (Complex.exp η).re ^ 2 ≤ Real.exp (2 * |η.re|) := by
          have h1 : |(Complex.exp η).re| ≤ Real.exp η.re :=
            (Complex.abs_re_le_norm _).trans_eq (Complex.norm_exp η)
          calc (Complex.exp η).re ^ 2 = |(Complex.exp η).re| ^ 2 := (sq_abs _).symm
            _ ≤ (Real.exp η.re) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = Real.exp (2 * η.re) := by rw [← Real.exp_nat_mul]; simp
            _ ≤ Real.exp (2 * |η.re|) := by
                rw [Real.exp_le_exp]
                exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
        rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
        dsimp only [G]
        rw [norm_mul, Complex.norm_exp]
        calc Real.exp (Complex.I * (ε : ℂ) * Complex.exp η ^ 2).re * ‖F (Complex.exp η)‖
            ≤ 1 * (A * Real.exp (B * (Complex.exp η).re ^ 2)) :=
              mul_le_mul hexp1 (hF_growth _ hexp_im_nn) (norm_nonneg _) zero_le_one
          _ ≤ A * Real.exp (B * Real.exp (2 * |η.re|)) := by
              rw [one_mul]; gcongr
    · intro η hη
      have hη_eq : Complex.exp η = (Real.exp η.re : ℂ) := by
        rw [← Complex.re_add_im η, hη]; simp [Complex.ofReal_exp]
      rw [Function.comp_apply, hη_eq]
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp]
      have hre0 : (Complex.I * (ε : ℂ) * (Real.exp η.re : ℂ) ^ 2).re = 0 := by simp [sq]
      rw [hre0, Real.exp_zero, one_mul]
      exact hF_real (Real.exp η.re)
    · intro η hη
      let r : ℝ := Real.exp η.re
      have hr_pos : 0 < r := Real.exp_pos _
      have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt_pi2⟩
      have hsin_pos : 0 < Real.sin δ :=
        Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_lt_pi2.trans (by linarith [Real.pi_pos]))
      have hη_exp : Complex.exp η =
          (r : ℂ) * ((Real.sin δ : ℂ) + Complex.I * (Real.cos δ : ℂ)) := by
        rw [← Complex.re_add_im η, hη, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
          Real.sin_pi_div_two_sub, mul_comm _ Complex.I]
      have hexp_im_nn : 0 ≤ (Complex.exp η).im := by
        rw [hη_exp]
        simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, zero_add, one_mul]
        exact mul_nonneg hr_pos.le hcos_pos.le
      have hexp_re_sq : (Complex.exp η).re ^ 2 = r ^ 2 * Real.sin δ ^ 2 := by
        rw [hη_exp]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, sq]
        ring
      have hI_re : (Complex.I * (ε : ℂ) * (Complex.exp η) ^ 2).re =
          -2 * ε * r ^ 2 * Real.sin δ * Real.cos δ := by
        rw [hη_exp]
        simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have htan_ineq : B * Real.sin δ ≤ 2 * ε * Real.cos δ := by
        have h1 : Real.sin δ / Real.cos δ < 2 * ε / B := by
          rwa [← Real.tan_eq_sin_div_cos]
        have h2 : B * (Real.sin δ / Real.cos δ) < 2 * ε := (lt_div_iff₀' hB).mp h1
        have h3 := mul_lt_mul_of_pos_right h2 hcos_pos
        have h4 : B * (Real.sin δ / Real.cos δ) * Real.cos δ = B * Real.sin δ := by
          field_simp [hcos_pos.ne']
        linarith
      rw [Function.comp_apply]
      dsimp only [G]
      rw [norm_mul, Complex.norm_exp, hI_re]
      calc Real.exp (-2 * ε * r ^ 2 * Real.sin δ * Real.cos δ) * ‖F (Complex.exp η)‖
          ≤ Real.exp (-2 * ε * r ^ 2 * Real.sin δ * Real.cos δ) *
              (A * Real.exp (B * (Complex.exp η).re ^ 2)) :=
            mul_le_mul_of_nonneg_left (hF_growth _ hexp_im_nn) (Real.exp_pos _).le
        _ = A * Real.exp (r ^ 2 * Real.sin δ * (B * Real.sin δ - 2 * ε * Real.cos δ)) := by
            rw [hexp_re_sq, mul_left_comm _ A, ← Real.exp_add]
            congr 2; ring
        _ ≤ A * Real.exp 0 := by
            gcongr
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr htan_ineq)
        _ ≤ K := by rw [Real.exp_zero, mul_one]; exact hAK
  have hζ_exp : Complex.exp ζ = w := Complex.exp_log hw_ne
  simpa [G, Function.comp_apply, hζ_exp] using hstrip

private lemma norm_mul_exp_neg_herglotz_le_quadrantI {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖h z‖ ≤ A * Real.exp (B * z.re ^ 2))
    (hlog : Integrable (fun t : ℝ ↦ Real.posLog ‖h t‖) volume)
    {z : ℂ} (hz_re : 0 ≤ z.re) (hz_im : 0 ≤ z.im) :
    ‖h z * Complex.exp (-herglotzExt (fun t : ℝ ↦ smoothLogCutoff (‖h t‖ ^ 2)) z)‖ ≤
      max (Real.exp (1 / 2)) A := by
  let u : ℝ → ℝ := fun t ↦ smoothLogCutoff (‖h t‖ ^ 2)
  have hu_cd : ContDiff ℝ 1 u := contDiff_smoothLogCutoff_norm_sq hh
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦ smoothLogCutoff_nonneg _
  have hu_le : ∀ t, u t ≤ Real.posLog ‖h t‖ :=
    fun t ↦ smoothLogCutoff_sq_le_posLog (norm_nonneg _)
  have hu_int : Integrable u volume :=
    hlog.mono' hu_cd.continuous.aestronglyMeasurable
      (.of_forall fun t ↦ by rw [Real.norm_of_nonneg (hu_nn t)]; exact hu_le t)
  let F : ℂ → ℂ := fun w ↦ h w * Complex.exp (-herglotzExt u w)
  let K : ℝ := max (Real.exp (1 / 2)) A
  have hW_dc : DiffContOnCl ℂ (herglotzExt u) {w : ℂ | 0 < w.im} :=
    diffContOnCl_herglotzExt hu_cd hu_int
  have hF_dc : DiffContOnCl ℂ F {w : ℂ | 0 < w.im} := by
    have hexp_dc : DiffContOnCl ℂ (fun w ↦ Complex.exp (-herglotzExt u w)) {w : ℂ | 0 < w.im} :=
      Complex.differentiable_exp.comp_diffContOnCl hW_dc.neg
    simpa only [F, smul_eq_mul] using hh.diffContOnCl.smul hexp_dc
  have hF_growth : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ A * Real.exp (B * w.re ^ 2) := by
    intro w hw
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    have hre : 0 ≤ (herglotzExt u w).re := re_herglotzExt_nonneg hu_int hu_nn hw
    have hexp_le : Real.exp (-(herglotzExt u w).re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hre)
    exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans (hgrowth w)
  have hF_real : ∀ x : ℝ, ‖F x‖ ≤ K := by
    intro x
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, re_herglotzExt_ofReal]
    exact (mul_exp_neg_smoothLogCutoff_sq_le (norm_nonneg _)).trans (le_max_left _ _)
  have h_open : ∀ w : ℂ, 0 < w.re → 0 < w.im → ‖F w‖ ≤ K := by
    intro w hw_re hw_im
    have hw_arg_lt : w.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    suffices ∀ ε : ℝ, 0 < ε →
        ‖Complex.exp (Complex.I * (ε : ℂ) * w ^ 2) * F w‖ ≤ K by
      have hcont : ContinuousAt
          (fun ε : ℝ ↦ ‖Complex.exp (Complex.I * (ε : ℂ) * w ^ 2) * F w‖) 0 :=
        (((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
          continuousAt_const).cexp.mul continuousAt_const).norm
      have hlim : Tendsto
          (fun ε : ℝ ↦ ‖Complex.exp (Complex.I * (ε : ℂ) * w ^ 2) * F w‖)
          (𝓝[>] 0) (𝓝 ‖F w‖) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact this ε hε
    intro ε hε
    have htan_cont : ContinuousAt Real.tan 0 :=
      Real.continuousAt_tan.mpr (by simp [Real.cos_zero])
    have htan_lim : Tendsto Real.tan (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.tan_zero] using htan_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hmin_pos : 0 < min (Real.pi / 4) ((Real.pi / 2 - w.arg) / 2) :=
      lt_min (by positivity) (by linarith)
    have h2εB_pos : 0 < 2 * ε / B := div_pos (mul_pos zero_lt_two hε) hB
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        0 < δ ∧ δ < min (Real.pi / 4) ((Real.pi / 2 - w.arg) / 2) ∧
          Real.tan δ < 2 * ε / B := by
      filter_upwards [Ioo_mem_nhdsGT hmin_pos,
          htan_lim.eventually (gt_mem_nhds h2εB_pos)]
        with δ hδ_Ioo htan_δ
      exact ⟨hδ_Ioo.1, hδ_Ioo.2, htan_δ⟩
    obtain ⟨δ, hδ_pos, hδ_lt_min, htan_δ⟩ := hsmall.exists
    have hδ_lt_pi2 : δ < Real.pi / 2 :=
      (hδ_lt_min.trans_le (min_le_left _ _)).trans (by linarith [Real.pi_pos])
    have hw_arg_le : w.arg ≤ Real.pi / 2 - δ := by
      have h1 := hδ_lt_min.trans_le (min_le_right _ _)
      linarith
    exact norm_cexp_I_mul_sq_mul_le_of_sector hF_dc hA hB hε hδ_pos hδ_lt_pi2 htan_δ
      (le_max_right _ _) hF_growth hF_real hw_re hw_im hw_arg_le
  have hcl_q1 : z ∈ closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) := by
    rw [Complex.closure_reProdIm, closure_Ioi]
    exact ⟨hz_re, hz_im⟩
  have hcl_uhp : closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) ⊆ closure {w : ℂ | 0 < w.im} :=
    closure_mono fun w hw ↦ hw.2
  have hF_cont_q1 : ContinuousOn (fun w : ℂ ↦ ‖F w‖) (closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ))) :=
    (hF_dc.continuousOn.mono hcl_uhp).norm
  have hclosed : IsClosed (closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) ∩ {w : ℂ | ‖F w‖ ≤ K}) :=
    hF_cont_q1.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hmem := closure_minimal
    (t := closure (Ioi (0 : ℝ) ×ℂ Ioi (0 : ℝ)) ∩ {w : ℂ | ‖F w‖ ≤ K})
    (fun w hw ↦ ⟨subset_closure hw, h_open w hw.1 hw.2⟩) hclosed hcl_q1
  exact hmem.2

private lemma norm_le_of_one_le_im {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖h z‖ ≤ A * Real.exp (B * z.re ^ 2))
    (hlog : Integrable (fun t : ℝ ↦ Real.posLog ‖h t‖) volume)
    {z : ℂ} (hz_im : 1 ≤ z.im) :
    ‖h z‖ ≤ max (Real.exp (1 / 2)) A *
      Real.exp (Real.pi⁻¹ * ∫ t : ℝ, smoothLogCutoff (‖h t‖ ^ 2)) := by
  have h_q1 : ∀ {g : ℂ → ℂ}, Differentiable ℂ g →
      (∀ w : ℂ, ‖g w‖ ≤ A * Real.exp (B * w.re ^ 2)) →
      Integrable (fun t : ℝ ↦ Real.posLog ‖g t‖) volume →
      ∀ {w : ℂ}, 0 ≤ w.re → 1 ≤ w.im →
        ‖g w‖ ≤ max (Real.exp (1 / 2)) A *
          Real.exp (Real.pi⁻¹ * ∫ t : ℝ, smoothLogCutoff (‖g t‖ ^ 2)) := by
    intro g hg hgg hglog w hw_re hw_im
    let ug : ℝ → ℝ := fun t ↦ smoothLogCutoff (‖g t‖ ^ 2)
    have hug_cd : ContDiff ℝ 1 ug := contDiff_smoothLogCutoff_norm_sq hg
    have hug_nn : ∀ t, 0 ≤ ug t := fun t ↦ smoothLogCutoff_nonneg _
    have hug_int : Integrable ug volume :=
      hglog.mono' hug_cd.continuous.aestronglyMeasurable
        (.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hug_nn t)]
          exact smoothLogCutoff_sq_le_posLog (norm_nonneg _))
    have hw_pos : 0 < w.im := zero_lt_one.trans_le hw_im
    have hprod := norm_mul_exp_neg_herglotz_le_quadrantI hg hA hB hgg hglog hw_re hw_pos.le
    have hre_le : (herglotzExt ug w).re ≤ Real.pi⁻¹ * ∫ t : ℝ, ug t := by
      dsimp only [herglotzExt]
      rw [ite_eq_left hw_pos]
      exact re_herglotzUHP_le_of_one_le_im hug_int hug_nn hw_im
    calc ‖g w‖
        = ‖g w * Complex.exp (-herglotzExt ug w)‖ *
            Real.exp (herglotzExt ug w).re := by
          rw [norm_mul, Complex.norm_exp, Complex.neg_re, mul_assoc, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ max (Real.exp (1 / 2)) A * Real.exp (Real.pi⁻¹ * ∫ t : ℝ, ug t) := by
          gcongr
  rcases le_total 0 z.re with hz_re | hz_re
  · exact h_q1 hh hgrowth hlog hz_re hz_im
  · let g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (h (-starRingEnd ℂ w))
    have hg_diff : Differentiable ℂ g := by
      have hneg : Differentiable ℂ (fun w : ℂ ↦ h (-w)) := hh.comp differentiable_neg
      simpa only [g, map_neg] using differentiable_conj_comp_conj hneg
    have hg_growth : ∀ w : ℂ, ‖g w‖ ≤ A * Real.exp (B * w.re ^ 2) := by
      intro w
      dsimp only [g]
      rw [Complex.norm_conj]
      refine (hgrowth (-starRingEnd ℂ w)).trans_eq ?_
      simp
    have hg_norm_real : ∀ t : ℝ, ‖g t‖ = ‖h (-t : ℝ)‖ := by
      intro t
      dsimp only [g]
      rw [Complex.norm_conj, Complex.conj_ofReal, Complex.ofReal_neg]
    have hg_log : Integrable (fun t : ℝ ↦ Real.posLog ‖g t‖) volume := by
      simp_rw [hg_norm_real]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hlog
    let w : ℂ := -starRingEnd ℂ z
    have hw_re : 0 ≤ w.re := by simp [w, hz_re]
    have hw_im : 1 ≤ w.im := by simp [w, hz_im]
    have hgw : ‖g w‖ = ‖h z‖ := by
      dsimp only [g, w]
      rw [Complex.norm_conj, map_neg, Complex.conj_conj, neg_neg]
    have hint_eq : (∫ t : ℝ, smoothLogCutoff (‖g t‖ ^ 2)) =
        ∫ t : ℝ, smoothLogCutoff (‖h t‖ ^ 2) := by
      simp_rw [hg_norm_real]
      exact integral_neg_eq_self (fun t : ℝ ↦ smoothLogCutoff (‖h t‖ ^ 2)) volume
    simpa only [hgw, hint_eq] using h_q1 hg_diff hg_growth hg_log hw_re hw_im

/-- **One-dimensional constancy lemma under real-part Gaussian growth and `log⁺` integrability**:
if an entire function `h : ℂ → ℂ` satisfies `‖h z‖ ≤ A * exp (B * z.re ^ 2)` for all `z : ℂ` (with
`A, B > 0`) and `y ↦ log⁺ ‖h y‖` is Lebesgue integrable on `ℝ`, then `h` is constant. -/
theorem entire_const_of_re_sq_growth_and_posLog_integrable_oneDim
    {h : ℂ → ℂ} (hh : Differentiable ℂ h) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖h z‖ ≤ A * Real.exp (B * z.re ^ 2))
    (hlog : MeasureTheory.Integrable (fun y : ℝ ↦ Real.posLog ‖h y‖) MeasureTheory.volume) :
    ∃ c : ℂ, ∀ z : ℂ, h z = c := by
  let M : ℝ := max (Real.exp (1 / 2)) A *
    Real.exp (Real.pi⁻¹ * ∫ t : ℝ, smoothLogCutoff (‖h t‖ ^ 2))
  have huhp : ∀ z : ℂ, 1 ≤ z.im → ‖h z‖ ≤ M :=
    fun z hz ↦ norm_le_of_one_le_im hh hA hB hgrowth hlog hz
  have hlhp : ∀ z : ℂ, z.im ≤ -1 → ‖h z‖ ≤ M := by
    intro z hz
    let g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (h (starRingEnd ℂ w))
    have hg_diff : Differentiable ℂ g := differentiable_conj_comp_conj hh
    have hg_growth : ∀ w : ℂ, ‖g w‖ ≤ A * Real.exp (B * w.re ^ 2) := by
      intro w
      dsimp only [g]
      rw [Complex.norm_conj]
      simpa using hgrowth (starRingEnd ℂ w)
    have hg_norm_real : ∀ t : ℝ, ‖g t‖ = ‖h t‖ := by
      intro t
      dsimp only [g]
      rw [Complex.norm_conj, Complex.conj_ofReal]
    have hg_log : Integrable (fun t : ℝ ↦ Real.posLog ‖g t‖) volume := by
      simp_rw [hg_norm_real]
      exact hlog
    have hz_conj_im : 1 ≤ (starRingEnd ℂ z).im := by
      simp only [Complex.conj_im]
      linarith
    have hgz := norm_le_of_one_le_im hg_diff hA hB hg_growth hg_log hz_conj_im
    have hnorm_eq : ‖g (starRingEnd ℂ z)‖ = ‖h z‖ := by
      dsimp only [g]
      rw [Complex.norm_conj, Complex.conj_conj]
    simpa only [hnorm_eq, hg_norm_real] using hgz
  have hstrip : ∀ z : ℂ, -1 ≤ z.im → z.im ≤ 1 → ‖h z‖ ≤ M := by
    intro z hz1 hz2
    refine PhragmenLindelof.horizontal_strip hh.diffContOnCl ?_ ?_ ?_ hz1 hz2
    · refine ⟨1, ?_, 2 * B, Asymptotics.IsBigO.of_bound A (.of_forall fun w ↦ ?_)⟩
      · have hpi3 : 3 < Real.pi := Real.pi_gt_three
        norm_num
        linarith
      · rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        refine (hgrowth w).trans ?_
        have hsq_le : w.re ^ 2 ≤ 2 * Real.exp |w.re| := by
          have ht_nn : 0 ≤ |w.re| := abs_nonneg _
          have hquad := Real.sum_le_exp_of_nonneg ht_nn 3
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_zero] at hquad
          simp only [Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at hquad
          have hsq : w.re ^ 2 = |w.re| ^ 2 := (sq_abs _).symm
          have htwo : ((2 : ℕ) : ℝ) = 2 := rfl
          rw [htwo] at hquad
          nlinarith [pow_nonneg ht_nn 3]
        refine mul_le_mul_of_nonneg_left ?_ hA.le
        rw [Real.exp_le_exp]
        linarith [mul_le_mul_of_nonneg_left hsq_le hB.le]
    · exact fun w hw ↦ hlhp w hw.le
    · exact fun w hw ↦ huhp w hw.ge
  have hbdd : Bornology.IsBounded (Set.range h) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    rcases le_or_gt z.im (-1) with h1 | h1
    · exact hlhp z h1
    · rcases le_or_gt 1 z.im with h2 | h2
      · exact huhp z h2
      · exact hstrip z h1.le h2.le
  exact hh.exists_const_forall_eq_of_bounded hbdd

end OneDim

/-! ### Two-dimensional complex constancy lemma and sharpness -/

section TwoDim

private def pairVec (z₀ z₁ : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![z₀, z₁]

private lemma differentiable_pairVec_left (z₁ : ℂ) :
    Differentiable ℂ (fun z₀ : ℂ ↦ pairVec z₀ z₁) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm
  have he : (fun z₀ : ℂ ↦ pairVec z₀ z₁) = fun z₀ ↦ e ![z₀, z₁] := rfl
  rw [he]
  refine e.differentiable.comp (differentiable_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact differentiable_id
  · exact differentiable_const z₁

private lemma differentiable_pairVec_right (z₀ : ℂ) :
    Differentiable ℂ (fun z₁ : ℂ ↦ pairVec z₀ z₁) := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).symm
  have he : (fun z₁ : ℂ ↦ pairVec z₀ z₁) = fun z₁ ↦ e ![z₀, z₁] := rfl
  rw [he]
  refine e.differentiable.comp (differentiable_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact differentiable_const z₀
  · exact differentiable_id

private lemma norm_reVec_pairVec_sq (z₀ z₁ : ℂ) :
    ‖reVec (pairVec z₀ z₁)‖ ^ 2 = z₀.re ^ 2 + z₁.re ^ 2 := by
  rw [norm_reVec_sq]
  rfl

private lemma pairVec_ofReal_eq_ofRealVec (y₀ y₁ : ℝ) :
    pairVec (y₀ : ℂ) (y₁ : ℂ) = ofRealVec (WithLp.toLp 2 ![y₀, y₁]) := by
  ext i
  fin_cases i <;> rfl

/-- **Two-dimensional constancy lemma under real-part Gaussian growth and `log⁺` integrability**:
if an entire function `h : EuclideanSpace ℂ (Fin 2) → ℂ` satisfies
`‖h z‖ ≤ A * exp (B * ‖reVec z‖ ^ 2)` for all `z` (with `A, B > 0`) and
`y ↦ log⁺ ‖h (ofRealVec y)‖` is Lebesgue integrable on `ℝ²`, then `h` is constant. -/
theorem entire_const_of_re_sq_growth_and_posLog_integrable
    {h : EuclideanSpace ℂ (Fin 2) → ℂ} (hh : Differentiable ℂ h) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : EuclideanSpace ℂ (Fin 2), ‖h z‖ ≤ A * Real.exp (B * ‖reVec z‖ ^ 2))
    (hlog : MeasureTheory.Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.posLog ‖h (ofRealVec y)‖)
      MeasureTheory.volume) :
    ∃ c : ℂ, ∀ z : EuclideanSpace ℂ (Fin 2), h z = c := by
  let φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp_φ : MeasurePreserving φ (volume : Measure (ℝ × ℝ)) volume :=
    (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
  have hφ_apply : ∀ p : ℝ × ℝ, φ p = WithLp.toLp 2 ![p.1, p.2] := by
    intro p
    ext i
    fin_cases i <;> rfl
  have hlog_prod : Integrable (fun p : ℝ × ℝ ↦ Real.posLog ‖h (pairVec p.1 p.2)‖)
      (volume.prod volume) := by
    have hcomp := hmp_φ.integrable_comp_of_integrable hlog
    rw [Measure.volume_eq_prod] at hcomp
    refine hcomp.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hφ_apply p, pairVec_ofReal_eq_ofRealVec]
  have hae_y1 : ∀ᵐ y₁ : ℝ ∂volume,
      Integrable (fun y₀ : ℝ ↦ Real.posLog ‖h (pairVec y₀ y₁)‖) volume :=
    hlog_prod.prod_left_ae
  have hconst_ae : ∀ᵐ y₁ : ℝ ∂volume, ∀ z₀ : ℂ, h (pairVec z₀ y₁) = h (pairVec 0 y₁) := by
    filter_upwards [hae_y1] with y₁ hy₁ z₀
    have hh0 : Differentiable ℂ (fun w : ℂ ↦ h (pairVec w y₁)) :=
      hh.comp (differentiable_pairVec_left y₁)
    have hA1 : 0 < A * Real.exp (B * y₁ ^ 2) := mul_pos hA (Real.exp_pos _)
    have hg0 : ∀ w : ℂ, ‖h (pairVec w y₁)‖ ≤
        (A * Real.exp (B * y₁ ^ 2)) * Real.exp (B * w.re ^ 2) := by
      intro w
      refine (hgrowth (pairVec w y₁)).trans_eq ?_
      rw [norm_reVec_pairVec_sq, Complex.ofReal_re, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    obtain ⟨c, hc⟩ :=
      entire_const_of_re_sq_growth_and_posLog_integrable_oneDim hh0 hA1 hB hg0 hy₁
    rw [hc z₀, hc 0]
  have hconst_real : ∀ z₀ : ℂ, ∀ y₁ : ℝ, h (pairVec z₀ y₁) = h (pairVec 0 y₁) := by
    intro z₀
    have hae_eq : (fun y₁ : ℝ ↦ h (pairVec z₀ y₁)) =ᵐ[volume]
        fun y₁ : ℝ ↦ h (pairVec 0 y₁) := by
      filter_upwards [hconst_ae] with y₁ hy₁ using hy₁ z₀
    have hc1 : Continuous (fun y₁ : ℝ ↦ h (pairVec z₀ y₁)) :=
      hh.continuous.comp
        ((differentiable_pairVec_right z₀).continuous.comp Complex.continuous_ofReal)
    have hc2 : Continuous (fun y₁ : ℝ ↦ h (pairVec 0 y₁)) :=
      hh.continuous.comp
        ((differentiable_pairVec_right 0).continuous.comp Complex.continuous_ofReal)
    exact congr_fun (Measure.eq_of_ae_eq hae_eq hc1 hc2)
  have hconst_first : ∀ z₀ z₁ : ℂ, h (pairVec z₀ z₁) = h (pairVec 0 z₁) := by
    intro z₀ z₁
    let g : ℂ → ℂ := fun w ↦ h (pairVec z₀ w) - h (pairVec 0 w)
    have hg_diff : Differentiable ℂ g :=
      (hh.comp (differentiable_pairVec_right z₀)).sub (hh.comp (differentiable_pairVec_right 0))
    have hg_ana : AnalyticOnNhd ℂ g Set.univ := hg_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), g w = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [Metric.mem_nhdsWithin_iff] at hU
      obtain ⟨ε, hε, hball⟩ := hU
      let x : ℝ := ε / 2
      have hx_pos : 0 < x := half_pos hε
      have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) ε ∩ {(0 : ℂ)}ᶜ := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
          exact half_lt_self hε
        · simp [hx_pos.ne']
      exact ⟨(x : ℂ), hball hx_mem, sub_eq_zero.mpr (hconst_real z₀ x)⟩
    have hzero := hg_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ 0) hfreq (mem_univ z₁)
    exact sub_eq_zero.mp hzero
  have hz_eq_pair : ∀ z : EuclideanSpace ℂ (Fin 2), z = pairVec (z 0) (z 1) := by
    intro z
    ext i
    fin_cases i <;> rfl
  obtain ⟨y₀, hy₀⟩ := hlog_prod.prod_right_ae.exists
  have hy₀_zero : Integrable (fun y₁ : ℝ ↦ Real.posLog ‖h (pairVec 0 y₁)‖) volume := by
    refine hy₀.congr (.of_forall fun y₁ ↦ ?_)
    dsimp only
    rw [hconst_real (y₀ : ℂ) y₁]
  have hh1 : Differentiable ℂ (fun z₁ : ℂ ↦ h (pairVec 0 z₁)) :=
    hh.comp (differentiable_pairVec_right 0)
  have hg1 : ∀ z₁ : ℂ, ‖h (pairVec 0 z₁)‖ ≤ A * Real.exp (B * z₁.re ^ 2) := by
    intro z₁
    refine (hgrowth (pairVec 0 z₁)).trans_eq ?_
    rw [norm_reVec_pairVec_sq]
    simp
  obtain ⟨c, hc⟩ :=
    entire_const_of_re_sq_growth_and_posLog_integrable_oneDim hh1 hA hB hg1 hy₀_zero
  refine ⟨c, fun z ↦ ?_⟩
  rw [hz_eq_pair z, hconst_first (z 0) (z 1), hc (z 1)]

/-- **Sharpness of the two hypotheses in the two-dimensional entire constancy lemma**:
1. `h₁ z = exp (-(z 0 ^ 2 + z 1 ^ 2))` is entire with `log⁺ ‖h₁ (ofRealVec ·)‖ = 0 ∈ L¹(ℝ²)`, yet
   `h₁` is nonconstant (violating the `reVec`-only Gaussian growth bound along `i ℝ²`);
2. `h₂ z = exp (z 0 ^ 2 + z 1 ^ 2)` is entire with `‖h₂ z‖ ≤ exp (‖reVec z‖ ^ 2)` for all `z ∈ ℂ²`,
   yet `h₂` is nonconstant (violating `L¹(ℝ²)` integrability of `log⁺ ‖h₂ (ofRealVec ·)‖`). -/
theorem entire_re_sq_growth_and_posLog_sharpness :
    (let h₁ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (-(z 0 ^ 2 + z 1 ^ 2));
      Differentiable ℂ h₁ ∧
        MeasureTheory.Integrable
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.posLog ‖h₁ (ofRealVec y)‖)
          MeasureTheory.volume ∧
        ¬ ∃ c : ℂ, ∀ z : EuclideanSpace ℂ (Fin 2), h₁ z = c) ∧
    (let h₂ : EuclideanSpace ℂ (Fin 2) → ℂ := fun z ↦ Complex.exp (z 0 ^ 2 + z 1 ^ 2);
      Differentiable ℂ h₂ ∧
        (∀ z : EuclideanSpace ℂ (Fin 2), ‖h₂ z‖ ≤ 1 * Real.exp (1 * ‖reVec z‖ ^ 2)) ∧
        ¬ ∃ c : ℂ, ∀ z : EuclideanSpace ℂ (Fin 2), h₂ z = c) := by
  let proj : Fin 2 → EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap
  have hproj_diff : ∀ i : Fin 2, Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z i) :=
    fun i ↦ (proj i).differentiable
  constructor
  · intro h₁
    refine ⟨?_, ?_, ?_⟩
    · exact Differentiable.cexp (((hproj_diff 0).pow 2).add ((hproj_diff 1).pow 2)).neg
    · have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.posLog ‖h₁ (ofRealVec y)‖) =
          fun _ ↦ 0 := by
        ext y
        dsimp only [h₁]
        rw [Complex.norm_exp]
        have hre : (-((ofRealVec y 0) ^ 2 + (ofRealVec y 1) ^ 2)).re = -(y 0 ^ 2 + y 1 ^ 2) := by
          simp [sq]
        rw [hre, Real.posLog_eq_zero_iff, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      rw [hzero]
      exact integrable_zero _ _ _
    · rintro ⟨c, hc⟩
      have h0 := hc (pairVec 0 0)
      have h1 := hc (pairVec 1 0)
      dsimp only [h₁, pairVec] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero,
        one_pow, add_zero, neg_zero, Complex.exp_zero] at h0 h1
      have hexp : ‖Complex.exp (-1 : ℂ)‖ = ‖(1 : ℂ)‖ := congr_arg norm (h1.trans h0.symm)
      rw [Complex.norm_exp, norm_one] at hexp
      have hre : (-1 : ℂ).re = -1 := by norm_num
      rw [hre] at hexp
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  · intro h₂
    refine ⟨?_, ?_, ?_⟩
    · exact Differentiable.cexp (((hproj_diff 0).pow 2).add ((hproj_diff 1).pow 2))
    · intro z
      dsimp only [h₂]
      rw [Complex.norm_exp, one_mul, one_mul, Real.exp_le_exp, norm_reVec_sq]
      have hre : (z 0 ^ 2 + z 1 ^ 2).re =
          (z 0).re ^ 2 - (z 0).im ^ 2 + ((z 1).re ^ 2 - (z 1).im ^ 2) := by
        simp only [sq, Complex.add_re, Complex.mul_re]
      rw [hre]
      nlinarith [sq_nonneg (z 0).im, sq_nonneg (z 1).im]
    · rintro ⟨c, hc⟩
      have h0 := hc (pairVec 0 0)
      have h1 := hc (pairVec 1 0)
      dsimp only [h₂, pairVec] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero,
        one_pow, add_zero, Complex.exp_zero] at h0 h1
      have hexp : ‖Complex.exp (1 : ℂ)‖ = ‖(1 : ℂ)‖ := congr_arg norm (h1.trans h0.symm)
      rw [Complex.norm_exp, Complex.one_re, norm_one] at hexp
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

end TwoDim

end Papers.arxiv_1711_07519
