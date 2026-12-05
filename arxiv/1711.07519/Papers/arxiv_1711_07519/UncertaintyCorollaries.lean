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

public import Papers.arxiv_1711_07519.MiyachiTheorem

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Critical Gaussian Example, Hardy's and Cowling–Price's Uncertainty Principles for the QFT

This module formalizes the applications of Miyachi's theorem in Section 4 (lines 444–498) of
Y. El Haoui and S. Fahlaoui, *Miyachi's Theorem for the Quaternion Fourier Transform*
(`arXiv:1711.07519v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07519.example_critical_gaussian`: Example 4.3 verifying the Miyachi decay
  and logarithmic Fourier integrability hypotheses for an arbitrary quaternion Gaussian
  `x ↦ q * exp (-α ‖x‖²)` in the critical regime `α * β = π²`.
* `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_critical_counterexample`,
  `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_supercritical_counterexample`:
  counterexamples showing that the squared-norm bounds `‖f x‖² < C exp (-α ‖x‖²)` and
  `‖𝓕_Q{f}(y)‖² < C' exp (-β ‖y‖²)` printed in Corollary 4.4 of the source fail at `α * β = π²`
  and `α * β > π²` (their true critical threshold is `α * β = 4π²`).
* `Papers.arxiv_1711_07519.hardy_uncertainty_qft`,
  `Papers.arxiv_1711_07519.hardy_uncertainty_qft_strict`: sharp adjusted Corollary 4.4 (Hardy's
  uncertainty principle for the two-sided QFT) under first-power Gaussian decay bounds across all
  three regimes `α * β > π²`, `α * β = π²`, and `α * β < π²`.
* `Papers.arxiv_1711_07519.hardy_uncertainty_qft_squared`: sharp adjusted Corollary 4.4 under
  squared-norm Gaussian decay bounds across the three regimes `α * β > 4π²`, `α * β = 4π²`, and
  `α * β < 4π²`.
* `Papers.arxiv_1711_07519.cowling_price_uncertainty_qft`,
  `Papers.arxiv_1711_07519.cowling_price_qft_critical_eq_zero`: Corollary 4.5 (Cowling–Price
  uncertainty principle for the two-sided QFT) for `1 ≤ p, q ≤ ∞` with `min(p, q) < ∞`, including
  the sharp critical vanishing `f = 0` almost everywhere when `α * β = π²`.
* `Papers.arxiv_1711_07519.hardy_qft_critical_witness`,
  `Papers.arxiv_1711_07519.cowling_price_qft_critical_witness`: non-vacuity witnesses for Hardy's
  and Cowling–Price's uncertainty principles in the critical regime `α = 1`, `β = π²`.

## Source correspondence

* `main.tex` (`arXiv:1711.07519v2`):
  * Section 4, Example 4.3 (lines 445–455):
    `Papers.arxiv_1711_07519.example_critical_gaussian`.
  * Section 4, Corollary 4.4 (lines 457–478):
    `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_critical_counterexample`,
    `Papers.arxiv_1711_07519.erratum_hardy_squared_bound_supercritical_counterexample`,
    `Papers.arxiv_1711_07519.hardy_uncertainty_qft`,
    `Papers.arxiv_1711_07519.hardy_uncertainty_qft_strict`,
    `Papers.arxiv_1711_07519.hardy_uncertainty_qft_squared`.
  * Section 4, Corollary 4.5 (lines 479–498):
    `Papers.arxiv_1711_07519.cowling_price_uncertainty_qft`,
    `Papers.arxiv_1711_07519.cowling_price_qft_critical_eq_zero`.

## Formalization notes

* In `main.tex` (`arXiv:1711.07519v2`, lines 461–462), Corollary 4.4 states squared-norm decay
  hypotheses `|f(x)|^2 < C e^{-\alpha |x|^2}` and `|\mathcal{F}\{f\}(y)|^2 < C' e^{-\beta |y|^2}`,
  whereas its proof (lines 471–473) uses first-power bounds `|f(x)|_Q \le C e^{-\alpha |x|^2}` and
  `|\mathcal{F}\{f\}(y)|_Q \le C' e^{-\beta |y|^2}`. Under squared-norm bounds, the critical
  product is `\alpha \beta = 4\pi^2` (with critical Gaussian `C_0 e^{-(\alpha/2)|x|^2}`), so the
  as-printed statement fails at `\alpha = \beta = \pi` and at `\alpha = \beta = 4`. Both
  counterexamples and both sharp adjusted formulations are formalized below.
-/

public section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace ENNReal

namespace Papers.arxiv_1711_07519

/-! ### 1. Private helpers for Gaussian weights, norms, and infinite measure -/

private lemma coe_real_comm_uc (r : ℝ) (b : ℍ) : (r : ℍ) * b = b * (r : ℍ) := by
  ext <;> simp [mul_comm]

private lemma norm_mul_coe_exp_uc (q : ℍ) (t : ℝ) :
    ‖q * (Real.exp t : ℍ)‖ = ‖q‖ * Real.exp t := by
  rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos t).le]

private lemma norm_exp_smul_uc (t : ℝ) (q : ℍ) :
    ‖Real.exp t • q‖ = Real.exp t * ‖q‖ := by
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos t).le]

private lemma continuous_coe_quat_uc : Continuous (fun r : ℝ ↦ (r : ℍ)) :=
  (LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
    simp [Algebra.linearMap_apply]).continuous

private lemma continuous_quat_const_mul_gaussian {α : ℝ} (C : ℍ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) :=
  continuous_const.mul
    (continuous_coe_quat_uc.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))

private lemma integrable_quat_const_mul_gaussian_uc {α : ℝ} (hα : 0 < α) (C : ℍ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) volume := by
  refine integrable_of_exp_sq_smul_memL1AddLInfty hα ?_
  have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (α * ‖x‖ ^ 2) • (C * (Real.exp (-α * ‖x‖ ^ 2) : ℍ))) = fun _ ↦ C := by
    funext x
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
      ← Quaternion.coe_mul, ← Real.exp_add,
      show α * ‖x‖ ^ 2 + -α * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one]
  rw [hconst]
  exact MemL1AddLInfty.of_memLp_top
    (memLp_top_of_bound aestronglyMeasurable_const ‖C‖ (Eventually.of_forall fun _ ↦ le_rfl))

private lemma posLog_eq_zero_of_nonneg_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.posLog u = 0 := by
  have hnonneg : -1 ≤ u := by linarith
  exact le_antisymm ((Real.posLog_le_posLog hnonneg hu1).trans_eq Real.posLog_one)
    Real.posLog_nonneg

private lemma posLog_le_rpow_of_nonneg {u r : ℝ} (hu : 0 ≤ u) (hr : 1 ≤ r) :
    Real.posLog u ≤ u ^ r := by
  by_cases hu1 : u ≤ 1
  · rw [posLog_eq_zero_of_nonneg_le_one hu hu1]
    exact Real.rpow_nonneg hu r
  · push Not at hu1
    have hlog_le : Real.posLog u ≤ u := by
      have habs : 1 ≤ |u| := by
        rw [abs_of_nonneg hu]
        exact hu1.le
      rw [Real.posLog_eq_log habs]
      exact Real.log_le_self hu
    calc
      Real.posLog u ≤ u := hlog_le
      _ = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ r := Real.rpow_le_rpow_of_exponent_le hu1.le hr

private lemma volume_compl_ball_eq_top_uc (R : ℝ) :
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

private lemma not_memLp_const_of_ne_zero {c : ℍ} (hc : c ≠ 0) {r : ℝ≥0∞}
    (hr1 : 1 ≤ r) (hr_top : r ≠ ⊤) :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) r volume := by
  intro hmem
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  let t : ℝ := r.toReal
  have ht_pos : 0 < t := by
    have h1 : (1 : ℝ) ≤ t := by simpa [t] using ENNReal.toReal_mono hr_top hr1
    linarith
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ ‖c‖ ^ t) volume :=
    hmem.integrable_norm_rpow hr0 hr_top
  have hc_pow_pos : 0 < ‖c‖ ^ t := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) t
  have hint_one : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) volume := by
    have hmul := hint_const.const_mul ((‖c‖ ^ t)⁻¹)
    have heq : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (‖c‖ ^ t)⁻¹ * ‖c‖ ^ t) = fun _ ↦ (1 : ℝ) := by
      funext _
      exact inv_mul_cancel₀ hc_pow_pos.ne'
    rwa [heq] at hmul
  have huniv_lt : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ < ⊤ := by
    calc
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ
        = ∫⁻ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ≥0∞) ∂volume := by simp
      _ = ∫⁻ x : EuclideanSpace ℝ (Fin 2), ‖(1 : ℝ)‖ₑ ∂volume := by simp
      _ < ⊤ := hint_one.2
  have hcompl_le :
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 0)ᶜ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ :=
    measure_mono (Set.subset_univ _)
  exact (hcompl_le.trans_lt huniv_lt).ne (volume_compl_ball_eq_top_uc 0)

/-! ### 2. Example 4.3: Critical quaternion Gaussian -/

/-- **Example 4.3 (Theorem 4.2 illustration)**: for positive `α, β` with `α * β = π²`
and any constant quaternion `q : ℍ`, the quaternion Gaussian `f(x) = q * exp (-α ‖x‖²)` satisfies
`exp (α ‖x‖²) • f = q ∈ L¹ + L^∞`, has two-sided QFT `𝓕_Q{f}(y) = q * (π / α) exp (-β ‖y‖²)`,
and satisfies the logarithmic Fourier integrability condition for every `ρ > ‖q‖ * (π / α)`. -/
theorem example_critical_gaussian {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) (q : ℍ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ q * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)
    (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) = (fun _ ↦ q) ∧
      MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        Quaternion.twoSidedQFT f y =
          q * (((Real.pi / α) * Real.exp (-β * ‖y‖ ^ 2) : ℝ) : ℍ)) ∧
      (∀ ρ : ℝ, ‖q‖ * (Real.pi / α) < ρ →
        MeasureTheory.Integrable
          (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
            (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
          MeasureTheory.volume) := by
  intro f
  have hbeta_eq : Real.pi ^ 2 / α = β :=
    (div_eq_iff hα.ne').mpr (hαβ.symm.trans (mul_comm α β))
  have h_inv_ne : β ≠ 0 := hβ.ne'
  have _ := h_inv_ne
  have hconst : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (α * ‖x‖ ^ 2) • f x) = fun _ ↦ q := by
    funext x
    dsimp only [f]
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
      ← Quaternion.coe_mul, ← Real.exp_add,
      show α * ‖x‖ ^ 2 + -α * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one]
  have hmem : MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) := by
    rw [hconst]
    exact MemL1AddLInfty.of_memLp_top
      (memLp_top_of_bound aestronglyMeasurable_const ‖q‖ (Eventually.of_forall fun _ ↦ le_rfl))
  have hqft : ∀ y : EuclideanSpace ℝ (Fin 2),
      Quaternion.twoSidedQFT f y =
        q * (((Real.pi / α) * Real.exp (-β * ‖y‖ ^ 2) : ℝ) : ℍ) := by
    intro y
    dsimp only [f]
    rw [twoSidedQFT_isotropicGaussian hα q y, hbeta_eq]
  refine ⟨hconst, hmem, hqft, fun ρ hρ_gt ↦ ?_⟩
  have hρ_pos : 0 < ρ :=
    lt_of_le_of_lt (mul_nonneg (norm_nonneg q) (div_nonneg Real.pi_pos.le hα.le)) hρ_gt
  have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.posLog (‖Quaternion.twoSidedQFT f y *
        (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ)) = fun _ ↦ 0 := by
    funext y
    rw [hqft y, mul_assoc, ← Quaternion.coe_mul, norm_mul, Quaternion.norm_coe]
    have hprod_nonneg : 0 ≤ (Real.pi / α) * Real.exp (-β * ‖y‖ ^ 2) * Real.exp (β * ‖y‖ ^ 2) :=
      mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le hα.le) (Real.exp_pos _).le)
        (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hprod_nonneg]
    have hexp_cancel :
        (Real.pi / α) * Real.exp (-β * ‖y‖ ^ 2) * Real.exp (β * ‖y‖ ^ 2) = Real.pi / α := by
      rw [mul_assoc, ← Real.exp_add, show -β * ‖y‖ ^ 2 + β * ‖y‖ ^ 2 = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hexp_cancel]
    have hnonneg : 0 ≤ ‖q‖ * (Real.pi / α) / ρ :=
      div_nonneg (mul_nonneg (norm_nonneg q) (div_nonneg Real.pi_pos.le hα.le)) hρ_pos.le
    have hle : ‖q‖ * (Real.pi / α) / ρ ≤ 1 := (div_le_one hρ_pos).mpr hρ_gt.le
    exact posLog_eq_zero_of_nonneg_le_one hnonneg hle
  rw [hzero]
  exact integrable_zero _ _ _

/-! ### 3. Corollary 4.4: Erratum counterexamples and sharp repaired Hardy's theorem -/

/-- **Erratum counterexample for Corollary 4.4 (critical case `α = β = π`)**: in `main.tex`
lines 461–462, Corollary 4.4 writes squared-norm bounds `‖f x‖² < C exp (-α ‖x‖²)` and
`‖𝓕_Q{f}(y)‖² < C' exp (-β ‖y‖²)`. At `α = β = π` (`α * β = π²`), the half-rate Gaussian
`f(x) = exp (-(π / 2) ‖x‖²)` satisfies both strict squared-norm bounds with `C = 2`, `C' = 5`,
yet is not almost everywhere equal to any multiple `C₀ * exp (-π ‖x‖²)`. -/
theorem erratum_hardy_squared_bound_critical_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun x ↦ (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) : ℍ)
    MeasureTheory.Integrable f MeasureTheory.volume ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 < 2 * Real.exp (-Real.pi * ‖x‖ ^ 2)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ^ 2 < 5 * Real.exp (-Real.pi * ‖y‖ ^ 2)) ∧
      ¬ ∃ C : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  intro f
  have hpi : 0 < Real.pi := Real.pi_pos
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℍ) * (Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) : ℍ) := by
    funext x
    simp [f]
  have hf_int : Integrable f volume := by
    rw [hf_eq]
    exact integrable_quat_const_mul_gaussian_uc (half_pos hpi) 1
  have hfx_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 < 2 * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    intro x
    dsimp only [f]
    rw [Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add,
      show -(Real.pi / 2) * ‖x‖ ^ 2 + -(Real.pi / 2) * ‖x‖ ^ 2 = -Real.pi * ‖x‖ ^ 2 by ring]
    linarith [Real.exp_pos (-Real.pi * ‖x‖ ^ 2)]
  have hfy_sq : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖Quaternion.twoSidedQFT f y‖ ^ 2 < 5 * Real.exp (-Real.pi * ‖y‖ ^ 2) := by
    intro y
    rw [hf_eq, twoSidedQFT_isotropicGaussian (half_pos hpi) 1 y, one_mul, Quaternion.norm_coe]
    have hcoeff : Real.pi / (Real.pi / 2) = 2 := by field_simp [hpi.ne']
    have hexp_coeff : Real.pi ^ 2 / (Real.pi / 2) = 2 * Real.pi := by field_simp [hpi.ne']
    rw [hcoeff, hexp_coeff,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le), mul_pow, sq (Real.exp _),
      ← Real.exp_add]
    have hexp_le : Real.exp (-(2 * Real.pi) * ‖y‖ ^ 2 + -(2 * Real.pi) * ‖y‖ ^ 2) ≤
        Real.exp (-Real.pi * ‖y‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖y‖]
    have hexp_pos : 0 < Real.exp (-Real.pi * ‖y‖ ^ 2) := Real.exp_pos _
    nlinarith
  refine ⟨hf_int, hfx_sq, hfy_sq, ?_⟩
  rintro ⟨C, hC⟩
  have hcont_f : Continuous f := by
    simpa [hf_eq] using continuous_quat_const_mul_gaussian (α := Real.pi / 2) 1
  have hcont_rhs : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)) :=
    continuous_quat_const_mul_gaussian C
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), f x = C * (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) :=
    congrFun ((hcont_f.ae_eq_iff_eq volume hcont_rhs).mp hC)
  have hC_eq : C = 1 := by
    have h0 := hpt 0
    simp [f] at h0
    exact h0.symm
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₁_norm : ‖x₁‖ ^ 2 = 1 := by
    simp [x₁]
  have h1 := hpt x₁
  dsimp only [f] at h1
  rw [hC_eq, one_mul, hx₁_norm, mul_one, mul_one] at h1
  have hre : Real.exp (-(Real.pi / 2)) = Real.exp (-Real.pi) := congrArg QuaternionAlgebra.re h1
  have hinj := Real.exp_injective hre
  linarith

/-- **Erratum counterexample for Corollary 4.4 (supercritical case `α = β = 4`)**: at `α = β = 4`
(`π² < 4 * 4`), the Gaussian `f(x) = exp (-2 ‖x‖²)` satisfies `‖f x‖² < 2 exp (-4 ‖x‖²)` and
`‖𝓕_Q{f}(y)‖² < 3 exp (-4 ‖y‖²)`, yet `f` is nonzero everywhere. -/
theorem erratum_hardy_squared_bound_supercritical_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ (Real.exp (-2 * ‖x‖ ^ 2) : ℍ)
    MeasureTheory.Integrable f MeasureTheory.volume ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 < 2 * Real.exp (-4 * ‖x‖ ^ 2)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ^ 2 < 3 * Real.exp (-4 * ‖y‖ ^ 2)) ∧
      ¬ (f =ᵐ[MeasureTheory.volume] 0) := by
  intro f
  have hf_eq : f = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℍ) * (Real.exp (-2 * ‖x‖ ^ 2) : ℍ) := by
    funext x
    simp [f]
  have hf_int : Integrable f volume := by
    rw [hf_eq]
    exact integrable_quat_const_mul_gaussian_uc zero_lt_two 1
  have hfx_sq : ∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 < 2 * Real.exp (-4 * ‖x‖ ^ 2) := by
    intro x
    dsimp only [f]
    rw [Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le, sq, ← Real.exp_add,
      show -2 * ‖x‖ ^ 2 + -2 * ‖x‖ ^ 2 = -4 * ‖x‖ ^ 2 by ring]
    linarith [Real.exp_pos (-4 * ‖x‖ ^ 2)]
  have hfy_sq : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖Quaternion.twoSidedQFT f y‖ ^ 2 < 3 * Real.exp (-4 * ‖y‖ ^ 2) := by
    intro y
    rw [hf_eq, twoSidedQFT_isotropicGaussian zero_lt_two 1 y, one_mul, Quaternion.norm_coe,
      Real.norm_of_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two)
        (Real.exp_pos _).le),
      mul_pow, sq (Real.exp _), ← Real.exp_add]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_d2 : Real.pi < 3.15 := Real.pi_lt_d2
    have hcoeff_lt : (Real.pi / 2) ^ 2 < 3 := by nlinarith [Real.pi_pos]
    have hpi9 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hexp_le :
        Real.exp (-(Real.pi ^ 2 / 2) * ‖y‖ ^ 2 + -(Real.pi ^ 2 / 2) * ‖y‖ ^ 2) ≤
          Real.exp (-4 * ‖y‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg ‖y‖, hpi9]
    have hexp_pos : 0 < Real.exp (-4 * ‖y‖ ^ 2) := Real.exp_pos _
    nlinarith [sq_nonneg (Real.pi / 2)]
  refine ⟨hf_int, hfx_sq, hfy_sq, ?_⟩
  intro hae
  have hcont_f : Continuous f := by
    simpa [hf_eq] using continuous_quat_const_mul_gaussian (α := 2) 1
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2), f x = 0 :=
    congrFun ((hcont_f.ae_eq_iff_eq volume continuous_zero).mp hae)
  have h0 := hpt 0
  simp [f] at h0

/-- **Corollary 4.4 (Hardy's uncertainty principle for the two-sided QFT, sharp first-power
form)**: for `α, β > 0` and a measurable signal `f : ℝ² → ℍ` satisfying `‖f x‖ ≤ C exp (-α ‖x‖²)`
and `‖𝓕_Q{f}(y)‖ ≤ C' exp (-β ‖y‖²)` with `C, C' > 0`:
* **(i)** if `α * β > π²`, then `f = 0` almost everywhere;
* **(ii)** if `α * β = π²`, then `f(x) = C₀ * exp (-α ‖x‖²)` almost everywhere for some `C₀ : ℍ`;
* **(iii)** if `α * β < π²`, there exists a linearly independent infinite family satisfying both
  strict decay bounds. -/
theorem hardy_uncertainty_qft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ≤ C' * Real.exp (-β * ‖y‖ ^ 2)) →
      Real.pi ^ 2 < α * β → f =ᵐ[MeasureTheory.volume] 0) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ≤ C' * Real.exp (-β * ‖y‖ ^ 2)) →
      α * β = Real.pi ^ 2 →
      ∃ C₀ : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C₀ * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) ∧
    (α * β < Real.pi ^ 2 →
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
        LinearIndependent ℝ φ ∧
        (Set.range φ).Infinite ∧
        ∀ n : ℕ,
          MeasureTheory.Integrable (φ n) MeasureTheory.volume ∧
          (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖φ n x‖ < C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∃ C' > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
            ‖Quaternion.twoSidedQFT (φ n) y‖ < C' * Real.exp (-β * ‖y‖ ^ 2))) := by
  have hmem_of_bdd : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C : ℝ},
      AEStronglyMeasurable f volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2)) →
      MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) := by
    intro f C hmeas hf₁
    have hcont_exp : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (α * ‖x‖ ^ 2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
    refine MemL1AddLInfty.of_memLp_top
      (memLp_top_of_bound (hcont_exp.aestronglyMeasurable.smul hmeas) C
        (Eventually.of_forall fun x ↦ ?_))
    rw [norm_exp_smul_uc]
    calc
      Real.exp (α * ‖x‖ ^ 2) * ‖f x‖
        ≤ Real.exp (α * ‖x‖ ^ 2) * (C * Real.exp (-α * ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hf₁ x) (Real.exp_pos _).le
      _ = C * (Real.exp (α * ‖x‖ ^ 2) * Real.exp (-α * ‖x‖ ^ 2)) := by ring
      _ = C := by
          rw [← Real.exp_add, show α * ‖x‖ ^ 2 + -α * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero,
            mul_one]
  have hlog_of_bdd : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C' : ℝ},
      0 < C' →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ≤ C' * Real.exp (-β * ‖y‖ ^ 2)) →
      Integrable
        (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / (C' + 1))) volume := by
    intro f C' hC' hf₂
    have hρ : 0 < C' + 1 := by linarith
    have hzero : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / (C' + 1))) = fun _ ↦ 0 := by
      funext y
      rw [norm_mul_coe_exp_uc]
      have hnonneg : 0 ≤ ‖Quaternion.twoSidedQFT f y‖ * Real.exp (β * ‖y‖ ^ 2) / (C' + 1) :=
        div_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hρ.le
      have hle : ‖Quaternion.twoSidedQFT f y‖ * Real.exp (β * ‖y‖ ^ 2) / (C' + 1) ≤ 1 := by
        rw [div_le_one hρ]
        calc
          ‖Quaternion.twoSidedQFT f y‖ * Real.exp (β * ‖y‖ ^ 2)
            ≤ (C' * Real.exp (-β * ‖y‖ ^ 2)) * Real.exp (β * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hf₂ y) (Real.exp_pos _).le
          _ = C' * (Real.exp (-β * ‖y‖ ^ 2) * Real.exp (β * ‖y‖ ^ 2)) := by ring
          _ = C' := by
              rw [← Real.exp_add, show -β * ‖y‖ ^ 2 + β * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero,
                mul_one]
          _ ≤ C' + 1 := by linarith
      exact posLog_eq_zero_of_nonneg_le_one hnonneg hle
    rw [hzero]
    exact integrable_zero _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro f C C' _ hC' hmeas hf₁ hf₂ hαβ
    exact miyachi_qft_supercritical hα hβ (by linarith : 0 < C' + 1) hαβ
      (hmem_of_bdd hmeas hf₁) (hlog_of_bdd hC' hf₂)
  · intro f C C' _ hC' hmeas hf₁ hf₂ hαβ
    exact miyachi_qft_critical hα hβ (by linarith : 0 < C' + 1) hαβ
      (hmem_of_bdd hmeas hf₁) (hlog_of_bdd hC' hf₂)
  · intro hαβ
    obtain ⟨φ, hli, hinf, hprops⟩ := exists_subcritical_qft_family hα hβ hαβ
    exact ⟨φ, hli, hinf, fun n ↦ ⟨(hprops n).1, (hprops n).2.2.2.2.1, (hprops n).2.2.2.2.2.1⟩⟩

/-- **Corollary 4.4 (strict first-power form)**: direct specialization of `hardy_uncertainty_qft`
when the decay bounds `‖f x‖ < C exp (-α ‖x‖²)` and `‖𝓕_Q{f}(y)‖ < C' exp (-β ‖y‖²)` hold
strictly. -/
theorem hardy_uncertainty_qft_strict {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ < C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ < C' * Real.exp (-β * ‖y‖ ^ 2)) →
      Real.pi ^ 2 < α * β → f =ᵐ[MeasureTheory.volume] 0) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ < C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ < C' * Real.exp (-β * ‖y‖ ^ 2)) →
      α * β = Real.pi ^ 2 →
      ∃ C₀ : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C₀ * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) ∧
    (α * β < Real.pi ^ 2 →
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
        LinearIndependent ℝ φ ∧
        (Set.range φ).Infinite ∧
        ∀ n : ℕ,
          MeasureTheory.Integrable (φ n) MeasureTheory.volume ∧
          (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖φ n x‖ < C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∃ C' > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
            ‖Quaternion.twoSidedQFT (φ n) y‖ < C' * Real.exp (-β * ‖y‖ ^ 2))) := by
  obtain ⟨hsup, hcrit, hsub⟩ := hardy_uncertainty_qft hα hβ
  exact ⟨fun hC hC' hmeas hf₁ hf₂ hαβ ↦
      hsup hC hC' hmeas (fun x ↦ (hf₁ x).le) (fun y ↦ (hf₂ y).le) hαβ,
    fun hC hC' hmeas hf₁ hf₂ hαβ ↦
      hcrit hC hC' hmeas (fun x ↦ (hf₁ x).le) (fun y ↦ (hf₂ y).le) hαβ,
    hsub⟩

/-- **Corollary 4.4 (sharp repaired squared-norm form)**: for `α, β > 0` and a measurable signal
`f : ℝ² → ℍ` satisfying `‖f x‖² ≤ C exp (-α ‖x‖²)` and `‖𝓕_Q{f}(y)‖² ≤ C' exp (-β ‖y‖²)` with
`C, C' > 0`:
* **(i)** if `α * β > 4π²`, then `f = 0` almost everywhere;
* **(ii)** if `α * β = 4π²`, then `f(x) = C₀ * exp (-(α / 2) ‖x‖²)` almost everywhere for some
  `C₀ : ℍ`;
* **(iii)** if `α * β < 4π²`, there exists a linearly independent infinite family satisfying both
  strict squared-norm bounds. -/
theorem hardy_uncertainty_qft_squared {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ≤ C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ^ 2 ≤ C' * Real.exp (-β * ‖y‖ ^ 2)) →
      4 * Real.pi ^ 2 < α * β → f =ᵐ[MeasureTheory.volume] 0) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ} {C C' : ℝ},
      0 < C → 0 < C' →
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 ≤ C * Real.exp (-α * ‖x‖ ^ 2)) →
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ^ 2 ≤ C' * Real.exp (-β * ‖y‖ ^ 2)) →
      α * β = 4 * Real.pi ^ 2 →
      ∃ C₀ : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C₀ * (Real.exp (-(α / 2) * ‖x‖ ^ 2) : ℍ)) ∧
    (α * β < 4 * Real.pi ^ 2 →
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
        LinearIndependent ℝ φ ∧
        (Set.range φ).Infinite ∧
        ∀ n : ℕ,
          MeasureTheory.Integrable (φ n) MeasureTheory.volume ∧
          (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2), ‖φ n x‖ ^ 2 < C * Real.exp (-α * ‖x‖ ^ 2)) ∧
          (∃ C' > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
            ‖Quaternion.twoSidedQFT (φ n) y‖ ^ 2 < C' * Real.exp (-β * ‖y‖ ^ 2))) := by
  obtain ⟨hsup, hcrit, hsub⟩ := hardy_uncertainty_qft (half_pos hα) (half_pos hβ)
  have hfirst_of_sq : ∀ {g : EuclideanSpace ℝ (Fin 2) → ℍ} {B γ : ℝ},
      0 < B →
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 ≤ B * Real.exp (-γ * ‖x‖ ^ 2)) →
      ∀ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ≤ Real.sqrt B * Real.exp (-(γ / 2) * ‖x‖ ^ 2) := by
    intro g B γ hB hg x
    have hsq : ‖g x‖ ^ 2 ≤ (Real.sqrt B * Real.exp (-(γ / 2) * ‖x‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB.le, sq (Real.exp _), ← Real.exp_add,
        show -(γ / 2) * ‖x‖ ^ 2 + -(γ / 2) * ‖x‖ ^ 2 = -γ * ‖x‖ ^ 2 by ring]
      exact hg x
    have hrhs_nonneg : 0 ≤ Real.sqrt B * Real.exp (-(γ / 2) * ‖x‖ ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg B) (Real.exp_pos _).le
    nlinarith [norm_nonneg (g x)]
  refine ⟨?_, ?_, ?_⟩
  · intro f C C' hC hC' hmeas hf₁ hf₂ hαβ
    exact hsup (Real.sqrt_pos.mpr hC) (Real.sqrt_pos.mpr hC') hmeas
      (hfirst_of_sq hC hf₁) (hfirst_of_sq hC' hf₂) (by linarith)
  · intro f C C' hC hC' hmeas hf₁ hf₂ hαβ
    exact hcrit (Real.sqrt_pos.mpr hC) (Real.sqrt_pos.mpr hC') hmeas
      (hfirst_of_sq hC hf₁) (hfirst_of_sq hC' hf₂) (by linarith)
  · intro hαβ
    obtain ⟨φ, hli, hinf, hprops⟩ := hsub (by linarith)
    refine ⟨φ, hli, hinf, fun n ↦ ?_⟩
    rcases hprops n with ⟨hint, ⟨C₁, hC₁, hφx⟩, ⟨C₂, hC₂, hφy⟩⟩
    refine ⟨hint, ⟨C₁ ^ 2, sq_pos_of_pos hC₁, fun x ↦ ?_⟩,
      ⟨C₂ ^ 2, sq_pos_of_pos hC₂, fun y ↦ ?_⟩⟩
    · have h1 := hφx x
      have hsq : ‖φ n x‖ ^ 2 < (C₁ * Real.exp (-(α / 2) * ‖x‖ ^ 2)) ^ 2 := by
        nlinarith [norm_nonneg (φ n x)]
      rwa [mul_pow, sq (Real.exp _), ← Real.exp_add,
        show -(α / 2) * ‖x‖ ^ 2 + -(α / 2) * ‖x‖ ^ 2 = -α * ‖x‖ ^ 2 by ring] at hsq
    · have h2 := hφy y
      have hsq : ‖Quaternion.twoSidedQFT (φ n) y‖ ^ 2 <
          (C₂ * Real.exp (-(β / 2) * ‖y‖ ^ 2)) ^ 2 := by
        nlinarith [norm_nonneg (Quaternion.twoSidedQFT (φ n) y)]
      rwa [mul_pow, sq (Real.exp _), ← Real.exp_add,
        show -(β / 2) * ‖y‖ ^ 2 + -(β / 2) * ‖y‖ ^ 2 = -β * ‖y‖ ^ 2 by ring] at hsq

/-! ### 4. Corollary 4.5: Cowling–Price uncertainty principle for the QFT -/

private lemma integrable_posLog_twoSidedQFT_of_memLp {β : ℝ} (hβ : 0 < β) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin 2) → ℍ} (hf_int : Integrable f volume)
    (hf₂ : MemLp (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y) q volume) :
    ∃ ρ : ℝ, 0 < ρ ∧
      Integrable
        (fun y ↦ Real.posLog (‖Quaternion.twoSidedQFT f y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ)) volume := by
  have _ := hβ
  let g : EuclideanSpace ℝ (Fin 2) → ℍ :=
    fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y
  have hnorm_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖Quaternion.twoSidedQFT f y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ = ‖g y‖ := by
    intro y
    dsimp only [g]
    rw [norm_mul_coe_exp_uc, norm_exp_smul_uc, mul_comm]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · let C' : ℝ := (eLpNorm g ⊤ volume).toReal
    have hg_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), ‖g y‖ ≤ C' := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup g volume] with y hy
      rw [← eLpNorm_exponent_top hf₂.aestronglyMeasurable] at hy
      simpa [C', eNorm_eq_nnNorm] using ENNReal.toReal_mono hf₂.eLpNorm_lt_top.ne hy
    have hC'_nonneg : 0 ≤ C' := ENNReal.toReal_nonneg
    refine ⟨C' + 1, by linarith, (integrable_zero _ _ _).congr ?_⟩
    filter_upwards [hg_ae] with y hy
    rw [hnorm_eq y]
    have hnonneg : 0 ≤ ‖g y‖ / (C' + 1) := div_nonneg (norm_nonneg _) (by linarith)
    have hle : ‖g y‖ / (C' + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact (posLog_eq_zero_of_nonneg_le_one hnonneg hle).symm
  · refine ⟨1, zero_lt_one, ?_⟩
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_real : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top hq
    have hg_rpow : Integrable (fun y ↦ ‖g y‖ ^ q.toReal) volume :=
      hf₂.integrable_norm_rpow hq0 hq_top
    have hcont_exp : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (β * ‖y‖ ^ 2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
    have hcont_g : Continuous g := hcont_exp.smul (Quaternion.continuous_twoSidedQFT hf_int)
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖Quaternion.twoSidedQFT f y *
            (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / 1)) volume := by
      have hcont_posLog : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.posLog ‖g y‖ :=
        Real.continuous_posLog.comp hcont_g.norm
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.posLog (‖Quaternion.twoSidedQFT f y *
            (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / 1)) =
          fun y ↦ Real.posLog ‖g y‖ := by
        funext y
        rw [hnorm_eq y, div_one]
      rw [heq]
      exact hcont_posLog.aestronglyMeasurable
    refine hg_rpow.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [hnorm_eq y, div_one, Real.norm_of_nonneg Real.posLog_nonneg]
    exact posLog_le_rpow_of_nonneg (norm_nonneg _) hq_real

/-- **Corollary 4.5 (Cowling–Price uncertainty principle for the two-sided QFT)**: for `α, β > 0`
and exponents `1 ≤ p, q ≤ ∞` with `p ≠ ∞` or `q ≠ ∞`, if `x ↦ exp (α ‖x‖²) • f x` lies in
`L^p(ℝ², ℍ)` and `y ↦ exp (β ‖y‖²) • 𝓕_Q{f}(y)` lies in `L^q(ℝ², ℍ)`:
* **(i)** if `α * β > π²`, then `f = 0` almost everywhere;
* **(ii)** if `α * β = π²`, then `f(x) = C₀ * exp (-α ‖x‖²)` almost everywhere for some `C₀ : ℍ`;
* **(iii)** if `α * β < π²`, there exists a linearly independent infinite family satisfying both
  `L^{p'}` and `L^{q'}` weighted integrability conditions for all `1 ≤ p', q' ≤ ∞`. -/
theorem cowling_price_uncertainty_qft {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ ⊤ ∨ q ≠ ⊤) :
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ},
      MeasureTheory.MemLp (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) p MeasureTheory.volume →
      MeasureTheory.MemLp
        (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y) q MeasureTheory.volume →
      Real.pi ^ 2 < α * β → f =ᵐ[MeasureTheory.volume] 0) ∧
    (∀ {f : EuclideanSpace ℝ (Fin 2) → ℍ},
      MeasureTheory.MemLp (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) p MeasureTheory.volume →
      MeasureTheory.MemLp
        (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y) q MeasureTheory.volume →
      α * β = Real.pi ^ 2 →
      ∃ C₀ : ℍ, f =ᵐ[MeasureTheory.volume] fun x ↦ C₀ * (Real.exp (-α * ‖x‖ ^ 2) : ℍ)) ∧
    (α * β < Real.pi ^ 2 →
      ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
        LinearIndependent ℝ φ ∧
        (Set.range φ).Infinite ∧
        ∀ n : ℕ,
          MeasureTheory.Integrable (φ n) MeasureTheory.volume ∧
          MeasureTheory.MemLp (φ n) 2 MeasureTheory.volume ∧
          (∀ p' : ℝ≥0∞, 1 ≤ p' →
            MeasureTheory.MemLp (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • φ n x) p'
              MeasureTheory.volume) ∧
          (∀ q' : ℝ≥0∞, 1 ≤ q' →
            MeasureTheory.MemLp
              (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT (φ n) y) q'
              MeasureTheory.volume)) := by
  have _ := hpq
  refine ⟨?_, ?_, ?_⟩
  · intro f hf₁ hf₂ hαβ
    have hm₁ := MemL1AddLInfty.of_memLp hp hf₁
    have hf_int := integrable_of_exp_sq_smul_memL1AddLInfty hα hm₁
    obtain ⟨ρ, hρ, hm₂⟩ := integrable_posLog_twoSidedQFT_of_memLp hβ hq hf_int hf₂
    exact miyachi_qft_supercritical hα hβ hρ hαβ hm₁ hm₂
  · intro f hf₁ hf₂ hαβ
    have hm₁ := MemL1AddLInfty.of_memLp hp hf₁
    have hf_int := integrable_of_exp_sq_smul_memL1AddLInfty hα hm₁
    obtain ⟨ρ, hρ, hm₂⟩ := integrable_posLog_twoSidedQFT_of_memLp hβ hq hf_int hf₂
    exact miyachi_qft_critical hα hβ hρ hαβ hm₁ hm₂
  · intro hαβ
    obtain ⟨φ, hli, hinf, hprops⟩ := exists_subcritical_qft_family hα hβ hαβ
    exact ⟨φ, hli, hinf, fun n ↦
      ⟨(hprops n).1, (hprops n).2.1, (hprops n).2.2.2.2.2.2.1, (hprops n).2.2.2.2.2.2.2⟩⟩

/-- **Sharp critical vanishing for Corollary 4.5**: in the critical regime `α * β = π²` with
`1 ≤ p, q ≤ ∞` and `p ≠ ∞` or `q ≠ ∞`, any signal `f : ℝ² → ℍ` satisfying the Cowling–Price
weighted `L^p` and `L^q` conditions vanishes almost everywhere (`f = 0` a.e.), because a nonzero
constant quaternion function cannot belong to `L^r(ℝ², ℍ)` for finite `r ≥ 1`. -/
theorem cowling_price_qft_critical_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p ≠ ⊤ ∨ q ≠ ⊤) {f : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf₁ : MeasureTheory.MemLp (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • f x) p MeasureTheory.volume)
    (hf₂ : MeasureTheory.MemLp
      (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y) q MeasureTheory.volume) :
    f =ᵐ[MeasureTheory.volume] 0 := by
  obtain ⟨C₀, hC₀⟩ := (cowling_price_uncertainty_qft hα hβ hp hq hpq).2.1 hf₁ hf₂ hαβ
  have hC₀_zero : C₀ = 0 := by
    by_contra hC₀_ne
    rcases hpq with hp_top | hq_top
    · have hae_const : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (α * ‖x‖ ^ 2) • f x) =ᵐ[volume]
          fun _ ↦ C₀ := by
        filter_upwards [hC₀] with x hx
        rw [hx, ← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
          ← Quaternion.coe_mul, ← Real.exp_add,
          show α * ‖x‖ ^ 2 + -α * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one]
      exact not_memLp_const_of_ne_zero hC₀_ne hp hp_top (hf₁.ae_eq hae_const)
    · have hbeta_eq : Real.pi ^ 2 / α = β :=
        (div_eq_iff hα.ne').mpr (hαβ.symm.trans (mul_comm α β))
      let C₁ : ℍ := C₀ * (((Real.pi / α) : ℝ) : ℍ)
      have hC₁_ne : C₁ ≠ 0 := by
        refine mul_ne_zero hC₀_ne ?_
        intro hzero
        have hre : Real.pi / α = 0 := congrArg QuaternionAlgebra.re hzero
        exact (div_pos Real.pi_pos hα).ne' hre
      have hconst_qft : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f y) = fun _ ↦ C₁ := by
        funext y
        rw [Quaternion.twoSidedQFT_congr_ae hC₀ y, twoSidedQFT_isotropicGaussian hα C₀ y, hbeta_eq,
          ← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
          ← Quaternion.coe_mul]
        dsimp only [C₁]
        congr 1
        refine congrArg Quaternion.coe ?_
        calc
          Real.exp (β * ‖y‖ ^ 2) * ((Real.pi / α) * Real.exp (-β * ‖y‖ ^ 2))
            = (Real.pi / α) * (Real.exp (β * ‖y‖ ^ 2) * Real.exp (-β * ‖y‖ ^ 2)) := by ring
          _ = Real.pi / α := by
              rw [← Real.exp_add, show β * ‖y‖ ^ 2 + -β * ‖y‖ ^ 2 = 0 by ring, Real.exp_zero,
                mul_one]
      rw [hconst_qft] at hf₂
      exact not_memLp_const_of_ne_zero hC₁_ne hq hq_top hf₂
  filter_upwards [hC₀] with x hx
  simp [hx, hC₀_zero]

/-! ### 5. Non-vacuity witnesses in the critical regime -/

/-- Non-vacuity witness for Hardy's uncertainty principle (`hardy_uncertainty_qft`) in the
critical regime `α = 1`, `β = π²`: the non-real quaternion Gaussian
`f(x) = (1 + j) exp (-‖x‖²)` satisfies both decay bounds with `f 0 ≠ 0`. -/
theorem hardy_qft_critical_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun x ↦ (1 + Quaternion.quatJ) * (Real.exp (-1 * ‖x‖ ^ 2) : ℍ)
    f 0 ≠ 0 ∧
      MeasureTheory.AEStronglyMeasurable f MeasureTheory.volume ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ≤ 2 * Real.exp (-1 * ‖x‖ ^ 2)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2),
        ‖Quaternion.twoSidedQFT f y‖ ≤ (2 * Real.pi) * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2)) := by
  intro f
  let C₀ : ℍ := 1 + Quaternion.quatJ
  have hC₀_ne : C₀ ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [C₀] at hre
  have hf0 : f 0 ≠ 0 := by
    simpa [f, C₀] using hC₀_ne
  have hC₀_norm_le : ‖C₀‖ ≤ 2 := by
    have hsq : ‖C₀‖ ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [C₀]
      norm_num
    nlinarith [norm_nonneg C₀]
  have hcont : Continuous f := continuous_quat_const_mul_gaussian (α := 1) C₀
  refine ⟨hf0, hcont.aestronglyMeasurable, fun x ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [f]
    rw [norm_mul_coe_exp_uc]
    exact mul_le_mul_of_nonneg_right hC₀_norm_le (Real.exp_pos _).le
  · dsimp only [f]
    rw [twoSidedQFT_isotropicGaussian zero_lt_one C₀ y, div_one, div_one, norm_mul,
      Quaternion.norm_coe,
      Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (Real.exp_pos _).le), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀_norm_le Real.pi_pos.le) (Real.exp_pos _).le

/-- Non-vacuity witness for Cowling–Price's uncertainty principle (`cowling_price_uncertainty_qft`
and `cowling_price_qft_critical_eq_zero`) at `α = 1`, `β = π²`: `f₀ = 0` satisfies both weighted
`L²` conditions at `p = q = 2`, and the non-real quaternion Gaussian
`f₁(x) = (1 + j) exp (-‖x‖²)` satisfies both weighted `L^∞` conditions at `p = q = ∞`. -/
theorem cowling_price_qft_critical_witness :
    let f₀ : EuclideanSpace ℝ (Fin 2) → ℍ := 0
    let f₁ : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun x ↦ (1 + Quaternion.quatJ) * (Real.exp (-1 * ‖x‖ ^ 2) : ℍ)
    MeasureTheory.MemLp (fun x ↦ Real.exp (1 * ‖x‖ ^ 2) • f₀ x) 2 MeasureTheory.volume ∧
      MeasureTheory.MemLp
        (fun y ↦ Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f₀ y) 2
        MeasureTheory.volume ∧
      f₁ 0 ≠ 0 ∧
      MeasureTheory.MemLp (fun x ↦ Real.exp (1 * ‖x‖ ^ 2) • f₁ x) ⊤ MeasureTheory.volume ∧
      MeasureTheory.MemLp
        (fun y ↦ Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f₁ y) ⊤
        MeasureTheory.volume := by
  intro f₀ f₁
  have h0_x : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 * ‖x‖ ^ 2) • f₀ x) = 0 := by
    funext x
    simp [f₀]
  have h0_y : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f₀ y) = 0 := by
    funext y
    simp [f₀, Quaternion.twoSidedQFT_def]
  let C₀ : ℍ := 1 + Quaternion.quatJ
  have hC₀_ne : C₀ ≠ 0 := by
    intro h
    have hre := congrArg QuaternionAlgebra.re h
    simp [C₀] at hre
  have hf₁0 : f₁ 0 ≠ 0 := by
    simpa [f₁, C₀] using hC₀_ne
  have h1_x : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (1 * ‖x‖ ^ 2) • f₁ x) =
      fun _ ↦ C₀ := by
    funext x
    dsimp only [f₁, C₀]
    rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
      ← Quaternion.coe_mul, ← Real.exp_add,
      show 1 * ‖x‖ ^ 2 + -1 * ‖x‖ ^ 2 = 0 by ring, Real.exp_zero, Quaternion.coe_one, mul_one]
  have h1_y : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) • Quaternion.twoSidedQFT f₁ y) =
      fun _ ↦ C₀ * (Real.pi : ℍ) := by
    funext y
    dsimp only [f₁, C₀]
    rw [twoSidedQFT_isotropicGaussian zero_lt_one C₀ y, div_one, div_one,
      ← Quaternion.coe_mul_eq_smul, ← mul_assoc, coe_real_comm_uc, mul_assoc,
      ← Quaternion.coe_mul]
    congr 1
    refine congrArg Quaternion.coe ?_
    calc
      Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) * (Real.pi * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2))
        = Real.pi * (Real.exp (Real.pi ^ 2 * ‖y‖ ^ 2) * Real.exp (-Real.pi ^ 2 * ‖y‖ ^ 2)) := by
          ring
      _ = Real.pi := by
          rw [← Real.exp_add, show Real.pi ^ 2 * ‖y‖ ^ 2 + -Real.pi ^ 2 * ‖y‖ ^ 2 = 0 by ring,
            Real.exp_zero, mul_one]
  refine ⟨?_, ?_, hf₁0, ?_, ?_⟩
  · rw [h0_x]
    exact MemLp.zero
  · rw [h0_y]
    exact MemLp.zero
  · rw [h1_x]
    exact memLp_top_of_bound aestronglyMeasurable_const ‖C₀‖ (Eventually.of_forall fun _ ↦ le_rfl)
  · rw [h1_y]
    exact memLp_top_of_bound aestronglyMeasurable_const ‖C₀ * (Real.pi : ℍ)‖
      (Eventually.of_forall fun _ ↦ le_rfl)

end Papers.arxiv_1711_07519
