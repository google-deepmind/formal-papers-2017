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

public import Papers.arxiv_1711_07519.QuaternionQFT
public import Papers.arxiv_1711_07519.ComplexFourierLaplace
public import Papers.arxiv_1711_07519.SubcriticalHermite

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Continuous

/-!
# Miyachi's Uncertainty Theorem for the Two-Sided Quaternion Fourier Transform

This module formalizes Theorem 4.2 of Y. El Haoui and S. Fahlaoui,
*Miyachi's Theorem for the Quaternion Fourier Transform* (`arXiv:1711.07519v2`), in Lean with
standard axioms.

Given positive parameters `α, β > 0`, a scale `ρ > 0`, and a signal `f : ℝ² → ℍ` satisfying the
`L¹ + L^∞` Gaussian decay condition `exp (α ‖x‖²) • f ∈ L¹(ℝ², ℍ) + L^∞(ℝ², ℍ)` and the
logarithmic Fourier integrability condition `∫ log⁺ (‖𝓕_Q{f}(y) exp (β ‖y‖²)‖ / ρ) dy < ∞`,
Miyachi's theorem establishes the sharp trichotomy:
1. **Supercritical regime (`α * β > π²`)**: `f = 0` almost everywhere (`miyachi_qft_supercritical`).
2. **Critical regime (`α * β = π²`)**: `f(x) = C exp (-α ‖x‖²)` almost everywhere (and
   everywhere when `f` is continuous) for a constant quaternion `C : ℍ` (`miyachi_qft_critical`,
   `miyachi_qft_critical_of_continuous`, with the normalized case `α = β = π` in `miyachi_qft_pi`).
3. **Subcritical regime (`α * β < π²`)**: there exists a linearly independent infinite family of
   quaternion-valued signals satisfying both conditions for every `ρ > 0`
   (`miyachi_qft_subcritical`).

## Main declarations

* `Papers.arxiv_1711_07519.miyachi_qft_pi`: critical Miyachi characterization at `α = β = π`.
* `Papers.arxiv_1711_07519.miyachi_qft_critical`: critical Miyachi characterization for general
  `α * β = π²` via dilation scaling.
* `Papers.arxiv_1711_07519.miyachi_qft_critical_of_continuous`: pointwise equality for continuous
  signals in the critical regime `α * β = π²`.
* `Papers.arxiv_1711_07519.miyachi_qft_supercritical`: almost-everywhere vanishing in the
  supercritical regime `α * β > π²`.
* `Papers.arxiv_1711_07519.miyachi_qft_subcritical`: linearly independent infinite family in the
  subcritical regime `α * β < π²`.
* `Papers.arxiv_1711_07519.miyachi_theorem_qft`: combined Theorem 4.2 covering all three regimes.
* `Papers.arxiv_1711_07519.miyachi_qft_critical_gaussian_witness`: non-vacuity witness on a
  non-real quaternion Gaussian in the critical regime.

## Source correspondence

* `main.tex` (`arXiv:1711.07519v2`):
  * Section 4, Theorem 4.2 (lines 286–442):
    * Critical case `α = β = π` (lines 329–399): `Papers.arxiv_1711_07519.miyachi_qft_pi`.
    * Critical case `α * β = π²` (lines 307–328): `Papers.arxiv_1711_07519.miyachi_qft_critical`,
      `Papers.arxiv_1711_07519.miyachi_qft_critical_of_continuous`.
    * Supercritical case `α * β > π²` (lines 400–414):
      `Papers.arxiv_1711_07519.miyachi_qft_supercritical`.
    * Subcritical case `α * β < π²` (lines 415–441):
      `Papers.arxiv_1711_07519.miyachi_qft_subcritical`.
    * Full trichotomy statement (lines 286–304): `Papers.arxiv_1711_07519.miyachi_theorem_qft`.
-/

public section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace ENNReal

namespace Papers.arxiv_1711_07519

/-! ### 1. Private norm, scaling, and measure helpers -/

private lemma norm_splitPlusCLM_le (q : ℍ) : ‖Quaternion.splitPlusCLM q‖ ≤ ‖q‖ := by
  have hsq : ‖Quaternion.splitPlusCLM q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    linarith [Quaternion.norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq q,
      sq_nonneg ‖Quaternion.splitMinusCLM q‖]
  nlinarith [norm_nonneg (Quaternion.splitPlusCLM q), norm_nonneg q]

private lemma norm_splitMinusCLM_le (q : ℍ) : ‖Quaternion.splitMinusCLM q‖ ≤ ‖q‖ := by
  have hsq : ‖Quaternion.splitMinusCLM q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
    linarith [Quaternion.norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq q,
      sq_nonneg ‖Quaternion.splitPlusCLM q‖]
  nlinarith [norm_nonneg (Quaternion.splitMinusCLM q), norm_nonneg q]

private lemma norm_mul_coe_exp (q : ℍ) (t : ℝ) :
    ‖q * (Real.exp t : ℍ)‖ = ‖q‖ * Real.exp t := by
  rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos t).le]

private lemma coe_real_comm (r : ℝ) (b : ℍ) : (r : ℍ) * b = b * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma coe_complex_mul_real_mul_basis (c : ℂ) (r : ℝ) (b : ℍ) :
    (((c * (r : ℂ) : ℂ)) : ℍ) * b = (c : ℍ) * b * (r : ℍ) := by
  have hcoe : (((c * (r : ℂ) : ℂ)) : ℍ) = (c : ℍ) * (r : ℍ) := by
    ext <;> simp
  rw [hcoe, mul_assoc, coe_real_comm r b, ← mul_assoc]

private lemma continuous_coe_quat : Continuous (fun r : ℝ ↦ (r : ℍ)) :=
  (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
    simp [Algebra.linearMap_apply]).continuous

private lemma integrable_quat_const_mul_gaussian {α : ℝ} (hα : 0 < α) (C : ℍ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) volume := by
  have hreal : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-α * ‖x‖ ^ 2)) volume := by
    refine (Complex.reCLM.integrable_comp (by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (α : ℂ)) (by simpa using hα) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, show -((α : ℂ) * ↑‖x‖ ^ 2) = ((-α * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcoe : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) volume :=
    (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
      simp [Algebra.linearMap_apply]).integrable_comp hreal
  exact ((ContinuousLinearMap.mul ℝ ℍ) C).integrable_comp hcoe

private lemma twoSidedQFT_gaussian_pi_const (C : ℍ) (ω : EuclideanSpace ℝ (Fin 2)) :
    Quaternion.twoSidedQFT
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)) ω =
      C * (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℍ) := by
  rw [twoSidedQFT_isotropicGaussian Real.pi_pos C ω]
  congr 1
  refine congrArg Quaternion.coe ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma volume_compl_ball_eq_top (R : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ = ⊤ := by
  by_contra hne
  have hlt : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hballR : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) < ⊤ :=
    measure_ball_lt_top
  let U : ℝ≥0∞ :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) +
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ
  have hU_lt : U < ⊤ := ENNReal.add_lt_top.mpr ⟨hballR, hlt⟩
  let B₁ : ℝ≥0∞ :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hB₁_pos : 0 < B₁ :=
    Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hB₁_lt : B₁ < ⊤ := measure_ball_lt_top
  have hB₁_real : 0 < B₁.toReal := ENNReal.toReal_pos hB₁_pos.ne' hB₁_lt.ne
  let r : ℝ := max 1 ((U.toReal + 1) / B₁.toReal + 1)
  have hr_one : 1 ≤ r := le_max_left 1 _
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_one
  have hr_sq : r ≤ r ^ 2 := by nlinarith
  have hball_r_le :
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ U := by
    calc
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
        ≤ (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∪
              (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ) := by
          rw [Set.union_compl_self]
          exact measure_mono (Set.subset_univ _)
      _ ≤ U := measure_union_le _ _
  have hball_r_eq :
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) =
      ENNReal.ofReal (r ^ 2) * B₁ := by
    rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 2)) hr_pos.le,
      finrank_euclideanSpace_fin]
  rw [hball_r_eq] at hball_r_le
  have hreal_le : r ^ 2 * B₁.toReal ≤ U.toReal := by
    have htr := ENNReal.toReal_mono hU_lt.ne hball_r_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)] at htr
  have hr_gt : (U.toReal + 1) / B₁.toReal < r := by
    have h1 : (U.toReal + 1) / B₁.toReal + 1 ≤ r := le_max_right 1 _
    linarith
  have hprod_gt : U.toReal + 1 < r ^ 2 * B₁.toReal := by
    have hmul : U.toReal + 1 < r * B₁.toReal := (div_lt_iff₀ hB₁_real).mp hr_gt
    nlinarith
  linarith

/-! ### 2. Critical Miyachi theorem at `α = β = π` -/

/-- Critical Miyachi theorem for the two-sided QFT in the normalized regime `α = β = π`:
if `exp (π ‖x‖²) • f ∈ L¹(ℝ², ℍ) + L^∞(ℝ², ℍ)` and
`y ↦ log⁺ (‖𝓕_Q{f}(y) exp (π ‖y‖²)‖ / ρ)` is integrable on `ℝ²` for some `ρ > 0`, then
`f(x) = C exp (-π ‖x‖²)` almost everywhere for some constant quaternion `C : ℍ`. -/
theorem miyachi_qft_pi {ρ : ℝ} (hρ : 0 < ρ) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • f x))
    (hf₂ : MeasureTheory.Integrable
      (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (Real.pi * ‖y‖ ^ 2) : ℍ)‖ / ρ))
      MeasureTheory.volume) :
    ∃ C : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  have hf_int : Integrable f volume :=
    integrable_of_exp_sq_smul_memL1AddLInfty Real.pi_pos hf₁
  let φP : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Quaternion.splitPlusCLM (f x)
  let φM : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Quaternion.splitMinusCLM (f x)
  have hφP₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φP x) := by
    have hcomp := hf₁.comp_clm Quaternion.splitPlusCLM
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Quaternion.splitPlusCLM (Real.exp (Real.pi * ‖x‖ ^ 2) • f x)) =
        fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φP x := by
      funext x
      exact map_smul Quaternion.splitPlusCLM (Real.exp (Real.pi * ‖x‖ ^ 2)) (f x)
    rwa [heq] at hcomp
  have hφM₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φM x) := by
    have hcomp := hf₁.comp_clm Quaternion.splitMinusCLM
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Quaternion.splitMinusCLM (Real.exp (Real.pi * ‖x‖ ^ 2) • f x)) =
        fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • φM x := by
      funext x
      exact map_smul Quaternion.splitMinusCLM (Real.exp (Real.pi * ‖x‖ ^ 2)) (f x)
    rwa [heq] at hcomp
  have hφP_cont : Continuous (𝓕 φP) :=
    (Quaternion.splitPlusCLM.integrable_comp hf_int).continuous_fourier
  have hφM_cont : Continuous (𝓕 φM) :=
    (Quaternion.splitMinusCLM.integrable_comp hf_int).continuous_fourier
  have hf₂_refl : Integrable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.posLog (‖Quaternion.twoSidedQFT f (Quaternion.reflectSnd y) *
          (Real.exp (Real.pi * ‖Quaternion.reflectSnd y‖ ^ 2) : ℍ)‖ / ρ)) volume :=
    (Quaternion.measurePreserving_reflectSnd.integrable_comp_emb
      Quaternion.reflectSnd.toHomeomorph.measurableEmbedding).mpr hf₂
  have hφP₂ : Integrable
      (fun y ↦ Real.posLog (‖𝓕 φP y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖𝓕 φP y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ)) volume :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine hf₂_refl.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    have hnonneg : -1 ≤ ‖𝓕 φP y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ := by
      linarith [div_nonneg (mul_nonneg (norm_nonneg (𝓕 φP y))
        (Real.exp_pos (Real.pi * ‖y‖ ^ 2)).le) hρ.le]
    refine Real.posLog_le_posLog hnonneg ?_
    have hft : 𝓕 φP y =
        Quaternion.splitPlusCLM (Quaternion.twoSidedQFT f (Quaternion.reflectSnd y)) := by
      rw [Quaternion.splitPlusCLM_twoSidedQFT hf_int (Quaternion.reflectSnd y),
        Quaternion.reflectSnd_involutive]
    rw [hft, norm_mul_coe_exp, Quaternion.norm_reflectSnd]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_splitPlusCLM_le _) (Real.exp_pos _).le) hρ.le
  have hφM₂ : Integrable
      (fun y ↦ Real.posLog (‖𝓕 φM y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖𝓕 φM y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ)) volume :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine hf₂.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    have hnonneg : -1 ≤ ‖𝓕 φM y‖ * Real.exp (Real.pi * ‖y‖ ^ 2) / ρ := by
      linarith [div_nonneg (mul_nonneg (norm_nonneg (𝓕 φM y))
        (Real.exp_pos (Real.pi * ‖y‖ ^ 2)).le) hρ.le]
    refine Real.posLog_le_posLog hnonneg ?_
    rw [← Quaternion.splitMinusCLM_twoSidedQFT hf_int y, norm_mul_coe_exp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (norm_splitMinusCLM_le _) (Real.exp_pos _).le) hρ.le
  obtain ⟨cP, hcP⟩ := complex_miyachi_pi hρ hφP₁ hφP₂
  obtain ⟨cM, hcM⟩ := complex_miyachi_pi hρ hφM₁ hφM₂
  let C : ℍ := (cP : ℍ) * Quaternion.basisPlus + (cM : ℍ) * Quaternion.basisMinus
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
  have hqft_eq : Quaternion.twoSidedQFT f = Quaternion.twoSidedQFT g₀ := by
    funext ω
    rw [twoSidedQFT_gaussian_pi_const C ω,
      Quaternion.eq_splitPlus_mul_basisPlus_add_splitMinus_mul_basisMinus
        (Quaternion.twoSidedQFT f ω),
      Quaternion.splitPlusCLM_twoSidedQFT hf_int ω,
      Quaternion.splitMinusCLM_twoSidedQFT hf_int ω]
    change (𝓕 φP (Quaternion.reflectSnd ω) : ℍ) * Quaternion.basisPlus +
      (𝓕 φM ω : ℍ) * Quaternion.basisMinus = C * (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℍ)
    rw [hcP (Quaternion.reflectSnd ω), hcM ω, Quaternion.norm_reflectSnd,
      coe_complex_mul_real_mul_basis, coe_complex_mul_real_mul_basis, ← add_mul]
  have hg₀_int : Integrable g₀ volume := integrable_quat_const_mul_gaussian Real.pi_pos C
  have hFf_int : Integrable (Quaternion.twoSidedQFT f) volume := by
    rw [hqft_eq]
    refine hg₀_int.congr (Eventually.of_forall fun ω ↦ ?_)
    exact (twoSidedQFT_gaussian_pi_const C ω).symm
  have hFg₀_int : Integrable (Quaternion.twoSidedQFT g₀) volume := by
    refine hg₀_int.congr (Eventually.of_forall fun ω ↦ ?_)
    exact (twoSidedQFT_gaussian_pi_const C ω).symm
  have hinv_f := Quaternion.twoSidedQFTInv_twoSidedQFT_ae hf_int hFf_int
  have hinv_g := Quaternion.twoSidedQFTInv_twoSidedQFT_ae hg₀_int hFg₀_int
  rw [hqft_eq] at hinv_f
  exact ⟨C, hinv_f.symm.trans hinv_g⟩

/-! ### 3. General critical Miyachi theorem (`α * β = π²`) -/

/-- Critical Miyachi theorem for the two-sided QFT when `α > 0`, `β > 0`, and `α * β = π²`:
if `exp (α ‖x‖²) • f ∈ L¹(ℝ², ℍ) + L^∞(ℝ², ℍ)` and
`y ↦ log⁺ (‖𝓕_Q{f}(y) exp (β ‖y‖²)‖ / ρ)` is integrable on `ℝ²` for some `ρ > 0`, then
`f(x) = C exp (-α ‖x‖²)` almost everywhere for some constant quaternion `C : ℍ`. -/
theorem miyachi_qft_critical {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hαβ : α * β = Real.pi ^ 2) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x))
    (hf₂ : MeasureTheory.Integrable
      (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
      MeasureTheory.volume) :
    ∃ C : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ) := by
  let s : ℝ := Real.sqrt (Real.pi / α)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = Real.pi / α := Real.sq_sqrt (div_nonneg Real.pi_pos.le hα.le)
  have hinv_s_sq : (1 / s) ^ 2 = α / Real.pi := by
    rw [one_div, inv_pow, hs_sq, inv_div]
  let g : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ f (s • x)
  have hg₁ : MemL1AddLInfty (fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • g x) := by
    have hcomp := hf₁.comp_smul hs_ne
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (α * ‖s • x‖ ^ 2) • f (s • x)) =
        fun x ↦ Real.exp (Real.pi * ‖x‖ ^ 2) • g x := by
      funext x
      dsimp only [g]
      congr 2
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow, hs_sq]
      field_simp [hα.ne']
    rwa [heq] at hcomp
  let ρ' : ℝ := (α / Real.pi) * ρ
  have hρ'_alt : ρ' = (Real.pi / β) * ρ := by
    dsimp only [ρ']
    congr 1
    rw [div_eq_div_iff Real.pi_ne_zero hβ.ne', hαβ, sq]
  have hρ' : 0 < ρ' := by
    rw [hρ'_alt]
    exact mul_pos (div_pos Real.pi_pos hβ) hρ
  have hg₂ : Integrable
      (fun t ↦ Real.posLog (‖Quaternion.twoSidedQFT g t *
        (Real.exp (Real.pi * ‖t‖ ^ 2) : ℍ)‖ / ρ')) volume := by
    have hcomp := hf₂.comp_smul (one_div_ne_zero hs_ne)
    have heq : (fun t : EuclideanSpace ℝ (Fin 2) ↦
        Real.posLog (‖Quaternion.twoSidedQFT f ((1 / s) • t) *
          (Real.exp (β * ‖(1 / s) • t‖ ^ 2) : ℍ)‖ / ρ)) =
        fun t ↦ Real.posLog (‖Quaternion.twoSidedQFT g t *
          (Real.exp (Real.pi * ‖t‖ ^ 2) : ℍ)‖ / ρ') := by
      funext t
      congr 1
      dsimp only [g, ρ']
      rw [twoSidedQFT_scaling hs_pos f t, hinv_s_sq, smul_mul_assoc, norm_smul, norm_smul,
        Real.norm_of_nonneg (div_nonneg hα.le Real.pi_pos.le),
        Real.norm_of_nonneg (one_div_nonneg.mpr hs_pos.le), mul_pow, hinv_s_sq,
        mul_div_mul_left _ _ (div_ne_zero hα.ne' Real.pi_ne_zero)]
      congr 5
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      calc
        β * (α / Real.pi * ‖t‖ ^ 2) = (α * β) / Real.pi * ‖t‖ ^ 2 := by ring
        _ = Real.pi ^ 2 / Real.pi * ‖t‖ ^ 2 := by rw [hαβ]
        _ = Real.pi * ‖t‖ ^ 2 := by field_simp [hpi_ne]
    rwa [heq] at hcomp
  obtain ⟨C, hC⟩ := miyachi_qft_pi hρ' hg₁ hg₂
  refine ⟨C, ?_⟩
  have hqmp : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / s) • x)
      volume volume :=
    Measure.quasiMeasurePreserving_smul volume (one_div_ne_zero hs_ne)
  filter_upwards [hqmp.ae hC] with x hx
  dsimp only [g] at hx
  rw [smul_smul, mul_one_div_cancel hs_ne, one_smul] at hx
  rw [hx]
  congr 3
  rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hs_pos.le), mul_pow, hinv_s_sq]
  field_simp [Real.pi_ne_zero]

/-- Pointwise critical Miyachi theorem: if `f` is continuous and satisfies the critical hypotheses
with `α * β = π²`, then `f x = C * exp (-α ‖x‖²)` for every `x ∈ ℝ²`. -/
theorem miyachi_qft_critical_of_continuous {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hαβ : α * β = Real.pi ^ 2) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hcont : Continuous f)
    (hf₁ : MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x))
    (hf₂ : MeasureTheory.Integrable
      (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
      MeasureTheory.volume) :
    ∃ C : ℍ, ∀ x : EuclideanSpace ℝ (Fin 2), f x = C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ) := by
  obtain ⟨C, hC⟩ := miyachi_qft_critical hα hβ hρ hαβ hf₁ hf₂
  have hcont_exp : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (Real.exp (-α * ‖x‖ ^ 2) : ℍ) :=
    continuous_coe_quat.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  have hcont_rhs : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ) :=
    continuous_const.mul hcont_exp
  exact ⟨C, congrFun ((hcont.ae_eq_iff_eq volume hcont_rhs).mp hC)⟩

/-! ### 4. Supercritical Miyachi theorem (`α * β > π²`) -/

/-- Supercritical Miyachi theorem for the two-sided QFT when `α > 0`, `β > 0`, and `α * β > π²`:
any signal `f` satisfying both Gaussian decay and logarithmic Fourier integrability vanishes
almost everywhere (`f =ᵐ[volume] 0`). -/
theorem miyachi_qft_supercritical {α β ρ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hρ : 0 < ρ)
    (hαβ : Real.pi ^ 2 < α * β) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x))
    (hf₂ : MeasureTheory.Integrable
      (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
      MeasureTheory.volume) :
    f =ᵐ[MeasureTheory.volume] 0 := by
  have hf_int : Integrable f volume := integrable_of_exp_sq_smul_memL1AddLInfty hα hf₁
  have hqft_cont : Continuous (Quaternion.twoSidedQFT f) :=
    Quaternion.continuous_twoSidedQFT hf_int
  have hexp_cont : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦
      (Real.exp ((Real.pi ^ 2 / α) * ‖y‖ ^ 2) : ℍ) :=
    continuous_coe_quat.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  let β₀ : ℝ := Real.pi ^ 2 / α
  have hβ₀_pos : 0 < β₀ := div_pos (sq_pos_of_pos Real.pi_pos) hα
  have hβ₀_lt : β₀ < β := (div_lt_iff₀ hα).mpr (by linarith [mul_pos hα hβ])
  have hαβ₀ : α * β₀ = Real.pi ^ 2 := mul_div_cancel₀ _ hα.ne'
  have hf₂' : Integrable
      (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (β₀ * ‖y‖ ^ 2) : ℍ)‖ / ρ)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖Quaternion.twoSidedQFT f y *
            (Real.exp (β₀ * ‖y‖ ^ 2) : ℍ)‖ / ρ)) volume :=
      (Real.continuous_posLog.comp
        (((hqft_cont.mul hexp_cont).norm).div_const ρ)).aestronglyMeasurable
    refine hf₂.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    have hnonneg : -1 ≤ ‖Quaternion.twoSidedQFT f y *
        (Real.exp (β₀ * ‖y‖ ^ 2) : ℍ)‖ / ρ := by
      linarith [div_nonneg (norm_nonneg (Quaternion.twoSidedQFT f y *
        (Real.exp (β₀ * ‖y‖ ^ 2) : ℍ))) hρ.le]
    refine Real.posLog_le_posLog hnonneg ?_
    rw [norm_mul_coe_exp, norm_mul_coe_exp]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hρ.le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβ₀_lt.le (sq_nonneg _))
  obtain ⟨C, hC⟩ := miyachi_qft_critical hα hβ₀_pos hρ hαβ₀ hf₁ hf₂'
  have hC_zero : C = 0 := by
    by_contra hC_ne
    have hC_norm : 0 < ‖C‖ := norm_pos_iff.mpr hC_ne
    let δ : ℝ := β - β₀
    have hδ_pos : 0 < δ := sub_pos.mpr hβ₀_lt
    let A : ℝ := ‖C‖ * (Real.pi / α) / ρ
    have hA_pos : 0 < A := div_pos (mul_pos hC_norm (div_pos Real.pi_pos hα)) hρ
    let M : ℝ := max 0 ((1 - Real.log A) / δ)
    let R : ℝ := Real.sqrt M
    have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg M
    have hR_sq : R ^ 2 = M := Real.sq_sqrt (le_max_left 0 _)
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.isClosed_compl.measurableSet
    have hS_ge : ∀ y ∈ S, (1 : ℝ) ≤
        Real.posLog (‖Quaternion.twoSidedQFT f y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ) := by
      intro y hy
      have hy_norm : R ≤ ‖y‖ := by
        simpa [S, Metric.mem_ball, dist_zero_right] using hy
      have hqft_y : Quaternion.twoSidedQFT f y =
          C * (((Real.pi / α) * Real.exp (-β₀ * ‖y‖ ^ 2) : ℝ) : ℍ) := by
        rw [Quaternion.twoSidedQFT_congr_ae hC y, twoSidedQFT_isotropicGaussian hα C y]
      have hratio :
          ‖Quaternion.twoSidedQFT f y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ =
            A * Real.exp (δ * ‖y‖ ^ 2) := by
        have hexp_β : 0 ≤ Real.exp (β * ‖y‖ ^ 2) :=
          (Real.one_le_exp (mul_nonneg hβ.le (sq_nonneg ‖y‖))).trans' zero_le_one
        rw [hqft_y, mul_assoc, ← Quaternion.coe_mul, norm_mul, Quaternion.norm_coe,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le hα.le)
            (Real.exp_pos _).le) hexp_β)]
        dsimp only [A, δ]
        calc
          ‖C‖ * ((Real.pi / α * Real.exp (-β₀ * ‖y‖ ^ 2)) * Real.exp (β * ‖y‖ ^ 2)) / ρ
            = (‖C‖ * (Real.pi / α) / ρ) *
                (Real.exp (-β₀ * ‖y‖ ^ 2) * Real.exp (β * ‖y‖ ^ 2)) := by ring
          _ = (‖C‖ * (Real.pi / α) / ρ) * Real.exp ((β - β₀) * ‖y‖ ^ 2) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have harg_ge : Real.exp 1 ≤ A * Real.exp (δ * ‖y‖ ^ 2) := by
        have hsq_le : M ≤ ‖y‖ ^ 2 := by
          rw [← hR_sq]
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg hR_nonneg, abs_of_nonneg (norm_nonneg y)])
        have hδ_ge : 1 - Real.log A ≤ δ * ‖y‖ ^ 2 := by
          have h1 : (1 - Real.log A) / δ ≤ M := le_max_right 0 _
          exact (div_le_iff₀' hδ_pos).mp (h1.trans hsq_le)
        calc
          Real.exp 1 ≤ Real.exp (Real.log A + δ * ‖y‖ ^ 2) :=
            Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (Real.log A) * Real.exp (δ * ‖y‖ ^ 2) := Real.exp_add _ _
          _ = A * Real.exp (δ * ‖y‖ ^ 2) := by rw [Real.exp_log hA_pos]
      rw [hratio]
      have harg_nonneg : 0 ≤ A * Real.exp (δ * ‖y‖ ^ 2) :=
        mul_nonneg hA_pos.le (Real.exp_pos _).le
      have harg_ge_one : 1 ≤ |A * Real.exp (δ * ‖y‖ ^ 2)| := by
        rw [abs_of_nonneg harg_nonneg]
        exact (Real.one_le_exp zero_le_one).trans harg_ge
      rw [Real.posLog_eq_log harg_ge_one]
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (A * Real.exp (δ * ‖y‖ ^ 2)) :=
          Real.log_le_log (Real.exp_pos 1) harg_ge
    have hS_lt_top : volume S < ⊤ := by
      have h1 : ∀ᵐ y ∂(volume.restrict S), (1 : ℝ≥0∞) ≤
          ‖Real.posLog (‖Quaternion.twoSidedQFT f y *
            (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ)‖ₑ := by
        filter_upwards [ae_restrict_mem hS_meas] with y hy
        have hle := hS_ge y hy
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (zero_le_one.trans hle)]
        simpa using ENNReal.ofReal_le_ofReal hle
      calc
        volume S = ∫⁻ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ≥0∞) ∂(volume.restrict S) := by
          simp
        _ ≤ ∫⁻ y : EuclideanSpace ℝ (Fin 2),
              ‖Real.posLog (‖Quaternion.twoSidedQFT f y *
                (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ)‖ₑ ∂(volume.restrict S) :=
          lintegral_mono_ae h1
        _ < ⊤ := hf₂.integrableOn.2
    exact hS_lt_top.ne (volume_compl_ball_eq_top R)
  filter_upwards [hC] with x hx
  simp [hx, hC_zero]

/-! ### 5. Subcritical Miyachi theorem (`α * β < π²`) -/

/-- Subcritical Miyachi theorem for the two-sided QFT when `α > 0`, `β > 0`, and `α * β < π²`:
there exists an `ℝ`-linearly independent infinite family `φ : ℕ → ℝ² → ℍ` such that every `φ n`
satisfies both the `L¹ + L^∞` Gaussian decay condition and the logarithmic Fourier integrability
condition for all `ρ > 0`. -/
theorem miyachi_qft_subcritical {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < Real.pi ^ 2) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
      LinearIndependent ℝ φ ∧
      (Set.range φ).Infinite ∧
      ∀ n : ℕ,
        MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • φ n x) ∧
        ∀ ρ : ℝ, 0 < ρ →
          MeasureTheory.Integrable
            (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT (φ n) y *
              (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
            MeasureTheory.volume := by
  obtain ⟨φ, hli, hinf, hprops⟩ := exists_subcritical_qft_family hα hβ hαβ
  exact ⟨φ, hli, hinf, fun n ↦ ⟨(hprops n).2.2.1, (hprops n).2.2.2.1⟩⟩

/-! ### 6. Combined Miyachi's Theorem (Theorem 4.2) and critical non-vacuity witness -/

/-- **Theorem 4.2 (Miyachi's Theorem for the Two-Sided Quaternion Fourier Transform)**:
for any `α, β > 0`,
* **(i)** if `α * β > π²`, any signal `f : ℝ² → ℍ` satisfying the `L¹ + L^∞` Gaussian decay and
  logarithmic Fourier integrability conditions vanishes almost everywhere;
* **(ii)** if `α * β = π²`, any such signal equals `x ↦ C * exp (-α ‖x‖²)` almost everywhere for a
  constant quaternion `C : ℍ`;
* **(iii)** if `α * β < π²`, there exists a linearly independent infinite family of signals
  satisfying both conditions for every `ρ > 0`. -/
theorem miyachi_theorem_qft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {ρ : ℝ}, 0 < ρ →
      MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) →
      MeasureTheory.Integrable
        (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
        MeasureTheory.volume →
      Real.pi ^ 2 < α * β → f =ᵐ[MeasureTheory.volume] 0) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {ρ : ℝ}, 0 < ρ →
      MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) →
      MeasureTheory.Integrable
        (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
        MeasureTheory.volume →
      α * β = Real.pi ^ 2 →
      ∃ C : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) ∧
    (α * β < Real.pi ^ 2 →
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
        LinearIndependent ℝ φ ∧
        (Set.range φ).Infinite ∧
        ∀ n : ℕ,
          MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • φ n x) ∧
          ∀ ρ : ℝ, 0 < ρ →
            MeasureTheory.Integrable
              (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT (φ n) y *
                (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
              MeasureTheory.volume) :=
  ⟨fun hρ hf₁ hf₂ hαβ ↦ miyachi_qft_supercritical hα hβ hρ hαβ hf₁ hf₂,
   fun hρ hf₁ hf₂ hαβ ↦ miyachi_qft_critical hα hβ hρ hαβ hf₁ hf₂,
   fun hαβ ↦ miyachi_qft_subcritical hα hβ hαβ⟩

/-- Non-vacuity witness in the critical regime `α = 1`, `β = π²`: the non-real quaternion Gaussian
`f(x) = (1 + i) exp (-‖x‖²)` jointly satisfies both hypotheses of `miyachi_qft_critical` at
`ρ = 2π` with `f 0 ≠ 0`. -/
theorem miyachi_qft_critical_gaussian_witness :
    let C : ℍ := 1 + Quaternion.quatI
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ C * (Real.exp (-1 * ‖x‖ ^ 2) : ℍ)
    f 0 ≠ 0 ∧
      MemL1AddLInfty (fun x ↦ Real.exp (1 * ‖x‖ ^ 2) • f x) ∧
      MeasureTheory.Integrable
        (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) : ℍ)‖ / (2 * Real.pi)))
        MeasureTheory.volume := by
  intro C f
  have hC_ne : C ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [C] at hre
  have hf0 : f 0 ≠ 0 := by
    simpa [f] using hC_ne
  have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 * ‖x‖ ^ 2) • f x) =
      fun _ ↦ C := by
    funext x
    dsimp only [f]
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm, mul_assoc,
      ← Quaternion.coe_mul, ← Real.exp_add,
      show 1 * ‖x‖ ^ 2 + -1 * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one]
  have hf₁ : MemL1AddLInfty (fun x ↦ Real.exp (1 * ‖x‖ ^ 2) • f x) := by
    rw [hconst]
    exact MemL1AddLInfty.of_memLp_top
      (memLp_top_of_bound aestronglyMeasurable_const ‖C‖ (Eventually.of_forall fun _ ↦ le_rfl))
  have hC_norm_le : ‖C‖ ≤ 2 := by
    have hsq : ‖C‖ ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [C]
      norm_num
    nlinarith [norm_nonneg C]
  have hlog_zero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) : ℍ)‖ / (2 * Real.pi))) = fun _ ↦ 0 := by
    funext y
    dsimp only [f]
    rw [twoSidedQFT_isotropicGaussian zero_lt_one C y, div_one, div_one, mul_assoc,
      ← Quaternion.coe_mul, mul_assoc Real.pi, ← Real.exp_add,
      show -Real.pi ^ 2 * ‖y‖ ^ 2 + Real.pi ^ 2 * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one,
      norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg Real.pi_pos.le]
    have hle : ‖C‖ * Real.pi / (2 * Real.pi) ≤ 1 := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      calc
        ‖C‖ * Real.pi / (2 * Real.pi) = ‖C‖ / 2 := by field_simp [hpi]
        _ ≤ 2 / 2 := div_le_div_of_nonneg_right hC_norm_le (by norm_num)
        _ = 1 := by norm_num
    have hnonneg : -1 ≤ ‖C‖ * Real.pi / (2 * Real.pi) := by
      linarith [div_nonneg (mul_nonneg (norm_nonneg C) Real.pi_pos.le)
        (mul_nonneg zero_le_two Real.pi_pos.le)]
    exact le_antisymm ((Real.posLog_le_posLog hnonneg hle).trans_eq Real.posLog_one)
      Real.posLog_nonneg
  exact ⟨hf0, hf₁, hlog_zero ▸ integrable_zero _ _ _⟩

end Papers.arxiv_1711_07519
