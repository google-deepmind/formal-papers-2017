module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atchutananda Surampudi, Sankalp Shirish
   Chapalgaonkar, Paventhan Arumugam, "Can Balloons Produce Li-Fi? A Disaster Management
   Perspective", arXiv:1712.04687 (v1), https://arxiv.org/abs/1712.04687. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1712_04687.Defs
public import Papers.arxiv_1712_04687.MeanInterference
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Counterexample Witnesses for Statement Discrepancies in `arXiv:1712.04687v1`

This module constructs compiling counterexamples on canonical Poisson point process realizations
(`Λ.poissonLaw` on `ℝ` and `EuclideanSpace ℝ (Fin 2)`) satisfying all standing assumptions of
Surampudi, Chapalgaonkar, and Arumugam (`arXiv:1712.04687v1`) for the three statement/proof
discrepancies documented in `README.md` (`## Formalization Notes`).

## Main declarations

- `Papers.arxiv_1712_04687.lemma1_two_sided_ne_lemma1Formula_witness`: witnesses that on the
  full line `ℝ`, the 1D Poisson mean co-channel interference is strictly unequal to the one-sided
  formula `lemma1Formula` (differing by a factor of `2`).
- `Papers.arxiv_1712_04687.lemma2_intermediate_polar_integral_ne_witness`: witnesses that the
  intermediate polar integral $2\pi \int_z^{h\tan\theta_f} (r^2 + h^2)^{-1}\,\mathrm{d}r$ in the
  proof of Lemma 2 evaluates to $\pi^2 / 2$ at $\lambda = 1, h = 1, z = 0, \theta_f = \pi / 4,
  \theta_h = \pi / 3$, whereas the true 2D mean co-channel interference is $7\pi / 24$.
- `Papers.arxiv_1712_04687.appendixA_eq3_inhomogeneous_counterexample`,
  `Papers.arxiv_1712_04687.appendixA_eq4_derivative_counterexample`: witness that in Appendix A,
  factoring a spatially varying $\lambda(x)$ outside the Laplace exponent integral fails, and
  omitting $e^{-s f(x)}$ inside the $s$-differentiated spatial integral fails for $s > 0$ even
  when $\lambda(x) \equiv 1$ is constant.

## Source correspondence

- `paperballoon.tex` (`arXiv:1712.04687v1`):
  - Section III-B, Lemma 1: `lemma1_two_sided_ne_lemma1Formula_witness`.
  - Section III-B, Proof of Lemma 2: `lemma2_intermediate_polar_integral_ne_witness`.
  - Appendix A, Eqs. (3)–(4):
    `appendixA_eq3_inhomogeneous_counterexample`, `appendixA_eq4_derivative_counterexample`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full details on each discrepancy and its repaired
theorems in `Papers/arxiv_1712_04687/CampbellLaplace.lean` and
`Papers/arxiv_1712_04687/MeanInterference.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Real ENNReal NNReal

namespace Papers.arxiv_1712_04687

/-! ### Private Helpers for Counterexample Evaluations -/

private lemma pathLossExponent_pi_div_three_eq_four :
    pathLossExponent (π / 3) = 4 := by
  rw [pathLossExponent_def, lambertianOrder_def, Real.cos_pi_div_three]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hinv]
  field_simp [hlog2]
  norm_num

private lemma interfererKernel1D_zero_eq_annularKernel1D (h θf β : ℝ) :
    interfererKernel1D h θf β 0 = annularKernel1D h θf β 0 := by
  ext x
  rw [interfererKernel1D_def, annularKernel1D_def, add_zero]
  by_cases hle : |x| ≤ h * Real.tan θf
  · have hpair : 0 ≤ |x| ∧ |x| ≤ h * Real.tan θf := ⟨abs_nonneg x, hle⟩
    rw [fovIndicator_of_le hle, mul_one]
    split_ifs
    rfl
  · have hgt : h * Real.tan θf < |x| := not_le.mp hle
    rw [fovIndicator_of_gt hgt, mul_zero]
    split_ifs with hp
    · exact False.elim (hle hp.2)
    · rfl

private lemma integrable_annularKernel1D_unit :
    Integrable (annularKernel1D 1 (π / 4) 4 0) volume := by
  have hset : MeasurableSet {x : ℝ | (0 : ℝ) ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4)} :=
    (isClosed_le continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hsupp : Function.support (annularKernel1D 1 (π / 4) 4 0) ⊆
      {x : ℝ | (0 : ℝ) ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4)} := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    rw [annularKernel1D_def]
    split_ifs with hp
    · exact False.elim (hnot hp)
    · rfl
  have hcomp : IsCompact {x : ℝ | (0 : ℝ) ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4)} := by
    refine (isCompact_Icc (a := -1) (b := 1)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_abs).inter
        (isClosed_le continuous_abs continuous_const)) fun x hx ↦ ?_
    have hle : |x| ≤ 1 := by simpa [Real.tan_pi_div_four] using hx.2
    exact abs_le.mp hle
  have hcont : Continuous fun x : ℝ ↦ (x ^ 2 + (1 : ℝ) ^ 2) ^ (-(4 : ℝ)) :=
    ((continuous_pow 2).add continuous_const).rpow_const fun x ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zero_lt_one)).ne'
  have hint_on : IntegrableOn (annularKernel1D 1 (π / 4) 4 0)
      {x : ℝ | (0 : ℝ) ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4)} volume := by
    refine (hcont.continuousOn.integrableOn_compact hcomp).congr_fun (fun x hx ↦ ?_) hset
    rw [annularKernel1D_def]
    split_ifs with hp
    · rfl
    · exact False.elim (hp hx)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hint_on

private lemma integral_one_sub_exp_annularKernel1D_pos :
    0 < ∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * annularKernel1D 1 (π / 4) 4 0 x)) * 1 := by
  let g : ℝ → ℝ := fun x ↦ (1 - Real.exp (-(1 : ℝ) * annularKernel1D 1 (π / 4) 4 0 x)) * 1
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    rw [mul_one, sub_nonneg, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (annularKernel1D_nonneg 1 (π / 4) 4 0 x)
  have hg_meas : Measurable g := by
    have hf := measurable_annularKernel1D 1 (π / 4) 4 0
    fun_prop
  have hg_int : Integrable g volume := by
    refine integrable_annularKernel1D_unit.mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nonneg x)]
    dsimp only [g]
    rw [mul_one, neg_one_mul]
    linarith [Real.add_one_le_exp (-annularKernel1D 1 (π / 4) 4 0 x)]
  let c : ℝ := 1 - Real.exp (-(1 / 16 : ℝ))
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  have hle_on : ∀ x ∈ Set.Icc (0 : ℝ) 1, c ≤ g x := by
    intro x hx
    have habs : 0 ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4) := by
      rw [Real.tan_pi_div_four, mul_one, abs_of_nonneg hx.1]
      exact ⟨hx.1, hx.2⟩
    have hf_val : annularKernel1D 1 (π / 4) 4 0 x = (x ^ 2 + (1 : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
      rw [annularKernel1D_def]
      split_ifs
      rfl
    have hpow_ge : (1 / 16 : ℝ) ≤ (x ^ 2 + (1 : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
      have hle2 : x ^ 2 + (1 : ℝ) ^ 2 ≤ 2 := by nlinarith [hx.1, hx.2]
      have hr := Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zero_lt_one))
        hle2 (by norm_num : -(4 : ℝ) ≤ 0)
      have h24 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
        rw [show (-(4 : ℝ) : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      rwa [h24] at hr
    dsimp only [g, c]
    rw [mul_one, hf_val]
    have hexp_le : Real.exp (-(1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-(4 : ℝ))) ≤
        Real.exp (-(1 / 16 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hconst_int : ∫ _ in Set.Icc (0 : ℝ) 1, c = c := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have h1 : c ≤ ∫ x in Set.Icc (0 : ℝ) 1, g x := by
    rw [← hconst_int]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hg_int.integrableOn
      measurableSet_Icc hle_on
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, g x ≤ ∫ x : ℝ, g x :=
    setIntegral_le_integral hg_int (ae_of_all _ hg_nonneg)
  linarith

/-! ### Formalization Note 1: One-Sided vs. Two-Sided 1D Domain in Lemma 1 -/

/-- **Counterexample Witness for Lemma 1**: on the full line `ℝ`, for a
homogeneous 1D Poisson balloon network of unit intensity $\lambda = 1$, height $h = 1$,
half-power semi-angle $\theta_h = \pi / 3$ ($\beta = 4$), FOV $\theta_f = \pi / 6 < \pi / 4$,
and victim at $z = 0$, the true expected co-channel interference equals twice `lemma1Formula`
and is strictly unequal to `lemma1Formula 1 1 (π / 6) (pathLossExponent (π / 3)) 0`. -/
theorem lemma1_two_sided_ne_lemma1Formula_witness :
    ∃ (P : Measure (Measure ℝ)) (ψ : Measure ℝ → Measure ℝ),
      IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal 1)) ∧
        ∫ ω, cochannelInterference
          (interfererKernel1D 1 (π / 6) (pathLossExponent (π / 3)) 0) (ψ ω) ∂P ≠
          lemma1Formula 1 1 (π / 6) (pathLossExponent (π / 3)) 0 := by
  let Λ : Measure ℝ := volume.withDensity (fun _ ↦ ENNReal.ofReal 1)
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hθf₀ : (0 : ℝ) ≤ π / 6 := by positivity
  have hθf : π / 6 < π / 4 := by linarith [Real.pi_pos]
  have htan : (0 : ℝ) ≤ 1 * Real.tan (π / 6) := by
    rw [one_mul, Real.tan_pi_div_six]
    positivity
  have hrep := lemma1_two_sided_repaired (β := β) zero_lt_one hθf₀ hθf le_rfl htan zero_le_one hψ
  have heq_kern :
      ∫ ω, cochannelInterference (interfererKernel1D 1 (π / 6) β 0) (id ω) ∂Λ.poissonLaw =
        2 * lemma1Formula 1 1 (π / 6) β 0 := by
    rw [← hrep.2]
    congr 1 with ω
    rw [interfererKernel1D_zero_eq_annularKernel1D]
  have hpos : 0 < lemma1Formula 1 1 (π / 6) β 0 := by
    rw [← lemma1_one_sided (β := β) zero_lt_one hθf₀ hθf le_rfl htan]
    have htan_gt : (1 / 2 : ℝ) ≤ 1 * Real.tan (π / 6) := by
      rw [one_mul, Real.tan_pi_div_six, le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsqrt_le : Real.sqrt 3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have hβ_pos : 0 < β := by
      dsimp only [β]
      rw [pathLossExponent_pi_div_three_eq_four]
      norm_num
    let c : ℝ := 1 * ((1 / 2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ (-β)
    have hc_pos : 0 < c := by positivity
    have hcont : Continuous fun x : ℝ ↦ (1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-β) :=
      continuous_const.mul (((continuous_pow 2).add continuous_const).rpow_const fun x ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zero_lt_one)).ne')
    have hle_on : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), c ≤ (1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-β) := by
      intro x hx
      have hr := Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zero_lt_one))
        (by nlinarith [hx.1, hx.2] : x ^ 2 + (1 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 + (1 : ℝ) ^ 2)
        (neg_nonpos.mpr hβ_pos.le)
      dsimp only [c]
      gcongr
    have hconst_int : ∫ _ in Set.Icc (0 : ℝ) (1 / 2), c = c / 2 := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have h1 : c / 2 ≤ ∫ x in Set.Icc (0 : ℝ) (1 / 2), (1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-β) := by
      rw [← hconst_int]
      exact setIntegral_mono_on (integrableOn_const (by simp)) hcont.integrableOn_Icc
        measurableSet_Icc hle_on
    have h2 : ∫ x in Set.Icc (0 : ℝ) (1 / 2), (1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-β) ≤
        ∫ x in Set.Icc 0 (1 * Real.tan (π / 6)), (1 : ℝ) * (x ^ 2 + (1 : ℝ) ^ 2) ^ (-β) :=
      setIntegral_mono_set hcont.integrableOn_Icc (ae_of_all _ fun _ ↦ by positivity)
        (Eventually.of_forall (Set.Icc_subset_Icc_right htan_gt))
    linarith
  exact ⟨Λ.poissonLaw, id, hprob, hψ, by linarith⟩

/-! ### Formalization Note 2: Intermediate Polar Integral in the Proof of Lemma 2 -/

/-- **Counterexample Witness for the Proof of Lemma 2**: at $\lambda = 1$,
$h = 1$, $z = 0$, $\theta_f = \pi / 4$, and $\theta_h = \pi / 3$ ($\beta = 4$), the intermediate
polar integral $2\pi \int_z^{h\tan\theta_f} (r^2 + h^2)^{-1}\,\mathrm{d}r$ written in the proof
of Lemma 2 evaluates to $\pi^2 / 2$, whereas the true 2D mean co-channel interference evaluates
to $7\pi / 24 \ne \pi^2 / 2$. -/
theorem lemma2_intermediate_polar_integral_ne_witness :
    ∃ (P : Measure (Measure (EuclideanSpace ℝ (Fin 2))))
      (ψ : Measure (EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2))),
      IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal 1)) ∧
        2 * π * ∫ r in (0 : ℝ)..(1 * Real.tan (π / 4)), (1 : ℝ) / (r ^ 2 + 1 ^ 2) = π ^ 2 / 2 ∧
        ∫ ω, cochannelInterference
          (annularKernel2D 1 (π / 4) (pathLossExponent (π / 3)) 0) (ψ ω) ∂P = 7 * π / 24 ∧
        2 * π * ∫ r in (0 : ℝ)..(1 * Real.tan (π / 4)), (1 : ℝ) / (r ^ 2 + 1 ^ 2) ≠
          ∫ ω, cochannelInterference
            (annularKernel2D 1 (π / 4) (pathLossExponent (π / 3)) 0) (ψ ω) ∂P := by
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.withDensity (fun _ ↦ ENNReal.ofReal 1)
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hβ_eq : β = 4 := pathLossExponent_pi_div_three_eq_four
  have hβ : 1 < β := by rw [hβ_eq]; norm_num
  have hθf₀ : (0 : ℝ) ≤ π / 4 := by positivity
  have hθf : π / 4 < π / 2 := by linarith [Real.pi_pos]
  have htan : (0 : ℝ) ≤ 1 * Real.tan (π / 4) := by rw [Real.tan_pi_div_four]; norm_num
  have hpolar :
      2 * π * ∫ r in (0 : ℝ)..(1 * Real.tan (π / 4)), (1 : ℝ) / (r ^ 2 + 1 ^ 2) = π ^ 2 / 2 := by
    rw [Real.tan_pi_div_four, mul_one]
    have hcont : Continuous fun r : ℝ ↦ (1 : ℝ) / (r ^ 2 + (1 : ℝ) ^ 2) :=
      continuous_const.div ((continuous_pow 2).add continuous_const) fun r ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos zero_lt_one)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.arctan) (f' := fun r : ℝ ↦ (1 : ℝ) / (r ^ 2 + (1 : ℝ) ^ 2)) (a := 0) (b := 1)
      (fun r _ ↦ by simpa [add_comm] using Real.hasDerivAt_arctan r)
      (hcont.intervalIntegrable 0 1)
    rw [hftc, Real.arctan_one, Real.arctan_zero]
    ring
  have hmain := lemma2_mean_interference zero_lt_one hθf₀ hθf le_rfl htan zero_le_one hβ hψ
  have htrue :
      ∫ ω, cochannelInterference (annularKernel2D 1 (π / 4) β 0) (id ω) ∂Λ.poissonLaw =
        7 * π / 24 := by
    rw [hmain.2, lemma2Formula_def, hβ_eq]
    have hcos_pos : 0 < Real.cos (π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθf⟩
    have hcos_sq : Real.cos (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hcos6 : Real.cos (π / 4) ^ (2 * (4 : ℝ) - 2) = 1 / 8 := by
      have hexp : 2 * (4 : ℝ) - 2 = (6 : ℕ) := by norm_num
      have hpow6 : Real.cos (π / 4) ^ (6 : ℕ) = (Real.cos (π / 4) ^ 2) ^ 3 := by ring
      rw [hexp, Real.rpow_natCast, hpow6, hcos_sq]
      norm_num
    rw [hcos6]
    norm_num
    ring
  have hne : π ^ 2 / 2 ≠ 7 * π / 24 := by
    have hpi3 : 3 < π := Real.pi_gt_three
    have hpi_pos : 0 < π := Real.pi_pos
    nlinarith
  exact ⟨Λ.poissonLaw, id, hprob, hψ, hpolar, htrue, by rw [hpolar, htrue]; exact hne⟩

/-! ### Formalization Note 3: Appendix A Laplace Factoring and Differentiated Integrand -/

/-- **Counterexample Witness for Appendix A Eq. (3)**: for a spatially
varying intensity $\lambda(x) = \mathbf{1}_{[-1, 1]}(x)$ on `ℝ`, the true Laplace functional
$\mathbb{E}[e^{-s\mathcal{I}}]$ at $s = 1$ is strictly less than `1`, whereas evaluating the
factored expression $\exp(-\lambda(x_0) \int_{\mathbb{R}} (1 - e^{-s f(x)})\,\mathrm{d}x)$ at
$x_0 = 2$ (where $\lambda(2) = 0$) yields `1`. -/
theorem appendixA_eq3_inhomogeneous_counterexample :
    ∃ (P : Measure (Measure ℝ)) (ψ : Measure ℝ → Measure ℝ) (lam : ℝ → ℝ),
      Measurable lam ∧ (∀ x, 0 ≤ lam x) ∧
        IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun x ↦ ENNReal.ofReal (lam x))) ∧
        ∫ ω, Real.exp (-(1 : ℝ) *
          cochannelInterference (annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0)
            (ψ ω)) ∂P ≠
          Real.exp (-lam 2 * ∫ x : ℝ,
            (1 - Real.exp (-(1 : ℝ) *
              annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0 x))) := by
  let lam : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then 1 else 0
  have hlam_meas : Measurable lam := by
    have heq : lam = ({x : ℝ | |x| ≤ 1}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      simp only [lam, indicator_apply, mem_ofPred_eq]
    rw [heq]
    exact measurable_const.indicator (isClosed_le continuous_abs continuous_const).measurableSet
  have hlam_nonneg : ∀ x, 0 ≤ lam x := fun x ↦ by
    dsimp only [lam]
    split_ifs <;> norm_num
  let Λ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (lam x))
  let : SigmaFinite Λ :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hβ_eq : β = 4 := pathLossExponent_pi_div_three_eq_four
  let f : ℝ → ℝ := annularKernel1D 1 (π / 4) β 0
  have hf_meas : Measurable f := measurable_annularKernel1D 1 (π / 4) β 0
  have hf_nonneg : ∀ x, 0 ≤ f x := annularKernel1D_nonneg 1 (π / 4) β 0
  have hint : Integrable (fun x ↦ f x * lam x) volume := by
    refine integrable_annularKernel1D_unit.mono'
      (hf_meas.mul hlam_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nonneg x) (hlam_nonneg x))]
    dsimp only [f, lam]
    rw [hβ_eq]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]
      exact annularKernel1D_nonneg 1 (π / 4) 4 0 x
  have hlap := laplaceFunctional_cochannelInterference_real zero_le_one
    hf_meas hf_nonneg hlam_meas hlam_nonneg hint hψ
  have hint_eq : ∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x)) * lam x =
      ∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * annularKernel1D 1 (π / 4) 4 0 x)) * 1 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f, lam]
    rw [hβ_eq]
    by_cases hx : |x| ≤ 1
    · have hif : (if |x| ≤ 1 then (1 : ℝ) else 0) = 1 := by
        split_ifs
        rfl
      rw [hif]
    · have hif : (if |x| ≤ 1 then (1 : ℝ) else 0) = 0 := by
        split_ifs
        rfl
      have hgt : 1 * Real.tan (π / 4) < |x| := by
        rw [Real.tan_pi_div_four, mul_one]
        exact not_le.mp hx
      have hf0 : annularKernel1D 1 (π / 4) 4 0 x = 0 := by
        rw [annularKernel1D_def]
        split_ifs with hp
        · exact False.elim (not_le.mpr hgt hp.2)
        · rfl
      rw [hif, hf0]
      simp
  have hlam2 : lam 2 = 0 := by
    dsimp only [lam]
    split_ifs with hle
    · norm_num at hle
    · rfl
  have hlt1 : ∫ ω, Real.exp (-(1 : ℝ) * cochannelInterference f (id ω)) ∂Λ.poissonLaw < 1 := by
    rw [hlap, hint_eq, Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr integral_one_sub_exp_annularKernel1D_pos
  have hrhs1 : Real.exp (-lam 2 * ∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x))) = 1 := by
    rw [hlam2, neg_zero, zero_mul, Real.exp_zero]
  exact ⟨Λ.poissonLaw, id, lam, hlam_meas, hlam_nonneg, hprob, hψ, by linarith⟩

/-- **Counterexample Witness for Appendix A Eq. (4)**: even for constant
unit intensity $\lambda(x) \equiv 1$ on `ℝ`, at $s = 1 > 0$, $h = 1$, $\theta_h = \pi / 3$
($\beta = 4$), $\theta_f = \pi / 4$, and $z = 0$, the true expectation
$\mathbb{E}[\mathcal{I} e^{-\mathcal{I}}]$ is strictly smaller than the un-attenuated product
$\exp(-\int_{\mathbb{R}} (1 - e^{-f(x)})\,\mathrm{d}x) \int_{\mathbb{R}} f(x)\,\mathrm{d}x$
written in Eq. (4) (which omits $e^{-s f(x)}$ inside the spatial integral). -/
theorem appendixA_eq4_derivative_counterexample :
    ∃ (P : Measure (Measure ℝ)) (ψ : Measure ℝ → Measure ℝ),
      IsProbabilityMeasure P ∧
        IsPoissonRandomMeasure P ψ (volume.withDensity (fun _ ↦ ENNReal.ofReal 1)) ∧
        ∫ ω, cochannelInterference
          (annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0) (ψ ω) *
          Real.exp (-(1 : ℝ) *
            cochannelInterference
              (annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0) (ψ ω)) ∂P ≠
          Real.exp (-∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) *
            annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0 x)) * 1) *
            ∫ x : ℝ, annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0 x * 1 := by
  let Λ : Measure ℝ := volume.withDensity (fun _ ↦ ENNReal.ofReal 1)
  have hψ : IsPoissonRandomMeasure Λ.poissonLaw id Λ := Measure.isPoissonRandomMeasure_poissonLaw Λ
  have hprob : IsProbabilityMeasure Λ.poissonLaw := hψ.isProbabilityMeasure
  let β : ℝ := pathLossExponent (π / 3)
  have hβ_eq : β = 4 := pathLossExponent_pi_div_three_eq_four
  let f : ℝ → ℝ := annularKernel1D 1 (π / 4) 4 0
  have hf_meas : Measurable f := measurable_annularKernel1D 1 (π / 4) 4 0
  have hf_nonneg : ∀ x, 0 ≤ f x := annularKernel1D_nonneg 1 (π / 4) 4 0
  have hint : Integrable (fun x : ℝ ↦ f x * (1 : ℝ)) volume := by
    simpa only [mul_one] using integrable_annularKernel1D_unit
  have hderiv := hasDerivAt_laplaceFunctional_cochannelInterference (s := 1) zero_lt_one
    hf_meas hf_nonneg measurable_const (fun _ ↦ zero_le_one) hint hψ
  let g_att : ℝ → ℝ := fun x ↦ f x * Real.exp (-(1 : ℝ) * f x) * 1
  let g_unatt : ℝ → ℝ := fun x ↦ f x * 1
  have hg_att_nonneg : ∀ x, 0 ≤ g_att x := fun x ↦
    mul_nonneg (mul_nonneg (hf_nonneg x) (Real.exp_nonneg _)) zero_le_one
  have hg_att_int : Integrable g_att volume := by
    refine hint.mono' (by dsimp only [g_att]; fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_att_nonneg x)]
    dsimp only [g_att]
    have hexp_le : Real.exp (-(1 : ℝ) * f x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hf_nonneg x))
    nlinarith [hf_nonneg x]
  have h_le_all : ∀ x : ℝ, g_att x ≤ g_unatt x := fun x ↦ by
    dsimp only [g_att, g_unatt]
    have hexp_le : Real.exp (-(1 : ℝ) * f x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hf_nonneg x))
    nlinarith [hf_nonneg x]
  have h_diff_nonneg : ∀ x : ℝ, 0 ≤ g_unatt x - g_att x := fun x ↦ sub_nonneg.mpr (h_le_all x)
  let δ : ℝ := (1 / 16 : ℝ) * (1 - Real.exp (-(1 / 16 : ℝ)))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < 1 - Real.exp (-(1 / 16 : ℝ)) := by
      rw [sub_pos, Real.exp_lt_one_iff]
      norm_num
    positivity
  have h_on_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, δ ≤ g_unatt x - g_att x := by
    intro x hx
    have habs : 0 ≤ |x| ∧ |x| ≤ 1 * Real.tan (π / 4) := by
      rw [Real.tan_pi_div_four, mul_one, abs_of_nonneg hx.1]
      exact ⟨hx.1, hx.2⟩
    have hf_val : f x = (x ^ 2 + (1 : ℝ) ^ 2) ^ (-(4 : ℝ)) := by
      dsimp only [f]
      rw [annularKernel1D_def]
      split_ifs
      rfl
    have hf_ge : (1 / 16 : ℝ) ≤ f x := by
      rw [hf_val]
      have hle2 : x ^ 2 + (1 : ℝ) ^ 2 ≤ 2 := by nlinarith [hx.1, hx.2]
      have hr := Real.rpow_le_rpow_of_nonpos
        (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos zero_lt_one))
        hle2 (by norm_num : -(4 : ℝ) ≤ 0)
      have h24 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
        rw [show (-(4 : ℝ) : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      rwa [h24] at hr
    have hexp_le : Real.exp (-(1 : ℝ) * f x) ≤ Real.exp (-(1 / 16 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hdiff_eq : g_unatt x - g_att x = f x * (1 - Real.exp (-(1 : ℝ) * f x)) := by
      dsimp only [g_unatt, g_att]
      ring
    rw [hdiff_eq]
    have hsub_ge : 1 - Real.exp (-(1 / 16 : ℝ)) ≤ 1 - Real.exp (-(1 : ℝ) * f x) := by linarith
    have hsub_pos : 0 ≤ 1 - Real.exp (-(1 / 16 : ℝ)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      norm_num
    dsimp only [δ]
    nlinarith
  have hconst_int : ∫ _ in Set.Icc (0 : ℝ) 1, δ = δ := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  have h1 : δ ≤ ∫ x in Set.Icc (0 : ℝ) 1, (g_unatt x - g_att x) := by
    rw [← hconst_int]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hint.sub hg_att_int).integrableOn
      measurableSet_Icc h_on_Icc
  have h2 : ∫ x in Set.Icc (0 : ℝ) 1, (g_unatt x - g_att x) ≤ ∫ x : ℝ, (g_unatt x - g_att x) :=
    setIntegral_le_integral (hint.sub hg_att_int) (ae_of_all _ h_diff_nonneg)
  have h_int_lt : ∫ x : ℝ, g_att x < ∫ x : ℝ, g_unatt x := by
    have hsub : 0 < ∫ x : ℝ, (g_unatt x - g_att x) := lt_of_lt_of_le hδ_pos (h1.trans h2)
    rw [integral_sub hint hg_att_int] at hsub
    linarith
  have hexp_pos : 0 < Real.exp (-∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x)) * 1) :=
    Real.exp_pos _
  have hlt :
      Real.exp (-∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x)) * 1) * ∫ x : ℝ, g_att x <
        Real.exp (-∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x)) * 1) * ∫ x : ℝ, g_unatt x :=
    mul_lt_mul_of_pos_left h_int_lt hexp_pos
  have heq_f : annularKernel1D 1 (π / 4) (pathLossExponent (π / 3)) 0 = f := by
    dsimp only [f]
    rw [← pathLossExponent_pi_div_three_eq_four]
  refine ⟨Λ.poissonLaw, id, hprob, hψ, ?_⟩
  rw [heq_f]
  change ∫ ω, cochannelInterference f (id ω) *
      Real.exp (-(1 : ℝ) * cochannelInterference f (id ω)) ∂Λ.poissonLaw ≠
    Real.exp (-∫ x : ℝ, (1 - Real.exp (-(1 : ℝ) * f x)) * 1) * ∫ x : ℝ, g_unatt x
  rw [hderiv]
  exact ne_of_lt hlt

end Papers.arxiv_1712_04687
