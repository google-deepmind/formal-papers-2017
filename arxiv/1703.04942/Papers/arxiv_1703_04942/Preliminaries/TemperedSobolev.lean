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

public import Papers.arxiv_1703_04942.Preliminaries.ClassicalAndTempered
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Whole-Line Tempered Fractional Operators on $L^2(\mathbb{R})$ and Tempered Sobolev Spaces

Formalizes the $L^2(\mathbb{R})$ Fourier-multiplier theory of whole-line tempered fractional
integrals and derivatives from Section 2.2 (`L342–L475`) of Chen–Shen–Wang (`arXiv:1703.04942`).

## Main declarations

* Bounded $L^2(\mathbb{R}, \mathbb{C})$ tempered fractional integral operators
  `temperedIntegralLeftInfLp` and `temperedIntegralRightInfLp`, angular-Fourier actions,
  $\lambda^{-\mu}$ operator norm bounds, pointwise Young bound `memLp_temperedIntegralLeftInf_two`,
  and a.e. coincidence (`coeFn_temperedIntegralLeftInfLp`, `coeFn_temperedIntegralRightInfLp`).
* Tempered Sobolev space $W_\lambda^{\mu, 2}(\mathbb{R})$ (`MemTemperedSobolev`), weighted-$L^2$
  integral characterization, bridge `memTemperedSobolev_iff_memSobolev` to
  `TemperedDistribution.MemSobolev`, submodules `temperedSobolevSubmodule` and
  `realTemperedSobolevSubmodule`, and derivative operators `temperedDerivLeftInfLp` /
  `temperedDerivRightInfLp`.
* Fundamental $L^2$ inversions (Eq. `(2.23)`), explicit integer-order reductions
  (Proposition 2.1, Eqs. `(2.24)–(2.25)`), semigroup laws and $L^2$-adjointness (Lemma 2.1,
  Eqs. `(2.27)–(2.30)`), and reflection dualities (Remark 2.1, Eqs. `(2.31)–(2.32)`).

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Definition 2.3 (Eqs. `(2.20)–(2.21)`, `L343–L355`): `temperedDerivLeftInfLp`,
  `temperedDerivRightInfLp`.
* Space $W_\lambda^{\mu, 2}(\mathbb{R})$ (Eq. `(2.22)`) & inversions (Eq. `(2.23)`, `L360–L368`):
  `MemTemperedSobolev`, `memTemperedSobolev_iff_integrable`,
  `temperedDerivLeftInfLp_temperedIntegralLeftInfLp` and its right/reverse counterparts.
* Proposition 2.1 (Eqs. `(2.24)–(2.25)`, `L385–L444`):
  `temperedDerivLeftInfLp_eq_nat_comp_integral`, `temperedDerivRightInfLp_eq_nat_comp_integral`
  (with Schwartz pointwise identities in `Preliminaries/SchwartzTempered.lean`).
* Lemma 2.1 (Eqs. `(2.27)–(2.30)`, `L448–L461`): `temperedIntegralLeftInfLp_comp`,
  `temperedIntegralRightInfLp_comp`, `temperedDerivLeftInfLp_comp`,
  `temperedDerivRightInfLp_comp`, `integral_temperedDerivLeftInfLp_mul_conj`,
  `integral_re_temperedDerivLeftInfLp_mul_real`.
* Remark 2.1 (`L462–L475`): `temperedIntegralRightInfLp_eq_dilate_neg`,
  `temperedDerivRightInfLp_eq_dilate_neg`.

## Formalization notes

* In Proposition 2.1, Eq. (2.25) (`L396`), the second line prints
  $(D - \lambda)^k \{{}_x\mathrm{I}_\infty^{k - \mu} u\}$ with a missing tempering parameter
  $\lambda$ on the integral and missing $(-1)^k$ factor in front of $(D - \lambda)^k$ (compared to
  Eq. (2.4) and symbol $(\lambda - i\omega)^k = (-1)^k (i\omega - \lambda)^k$). We formalize the
  repaired statement using `temperedIntegralRightInfLp` and the symbol $(\lambda - i\omega)^k$.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Set
open scoped Convolution ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

section L2TemperedOperators

private lemma continuous_tempered_cpow {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    Continuous (fun ξ : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ s) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  refine ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by simpa using hlam))

private lemma continuous_tempered_cpow_neg {lam : ℝ} (hlam : 0 < lam) (s : ℂ) :
    Continuous (fun ξ : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ s) := by
  have heq : (fun ξ : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ s) =
      fun ξ : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((-ξ : ℝ) : ℂ)) ^ s := by
    ext ξ; congr 1; push_cast; ring
  rw [heq]; exact (continuous_tempered_cpow hlam s).comp continuous_neg

lemma memLp_top_temperedMultiplierLeft {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    MemLp (fun ξ : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(μ : ℂ)))
      ⊤ volume :=
  memLp_top_of_bound (continuous_tempered_cpow hlam (-(μ : ℂ))).aestronglyMeasurable
    (lam ^ (-μ)) (.of_forall fun ξ ↦ norm_add_two_pi_I_mul_cpow_neg_le hμ hlam ξ)

lemma memLp_top_temperedMultiplierRight {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    MemLp (fun ξ : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(μ : ℂ)))
      ⊤ volume := by
  have heq : (fun ξ : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(μ : ℂ))) =
      fun ξ : ℝ ↦
        ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * ((-ξ : ℝ) : ℂ)) ^ (-(μ : ℂ)) := by
    ext ξ; congr 1; push_cast; ring
  rw [heq]
  exact (memLp_top_temperedMultiplierLeft hμ hlam).comp_measurePreserving
    (Measure.measurePreserving_neg volume)

private lemma memLp_comp_smul {f : ℝ → ℂ} {c : ℝ} (hc : c ≠ 0) (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ f (c * x)) 2 volume := by
  have hf_map : MemLp f 2 (Measure.map (fun x : ℝ ↦ c • x) volume) := by
    rw [Measure.map_addHaar_smul volume hc]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  simpa [Function.comp_def, smul_eq_mul] using
    hf_map.comp_of_map (Measurable.aemeasurable (measurable_const_mul c))

private lemma coeFn_angularFourierLp_fourierMultiplierCLM (m_ang : ℝ → ℂ)
    (hm : MemLp (fun ξ : ℝ ↦ m_ang (2 * Real.pi * ξ)) ⊤ volume)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(angularFourierLp (Lp.fourierMultiplierCLM ℂ (hm.toLp _) u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ m_ang ω * angularFourierLp u ω := by
  have hpi : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ (2 * Real.pi)⁻¹ • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi
  have h1 := coeFn_angularFourierLp_eq_fourier (Lp.fourierMultiplierCLM ℂ (hm.toLp _) u)
  have h2 := coeFn_angularFourierLp_eq_fourier u
  have h3 : (⇑(𝓕 (Lp.fourierMultiplierCLM ℂ (hm.toLp _) u) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ m_ang (2 * Real.pi * ξ) * (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm.toLp _) (𝓕 u), hm.coeFn_toLp] with ξ h1' h2'
    rw [h1']
    change (hm.toLp _ : ℝ → ℂ) ξ * (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ = _
    rw [h2']
  filter_upwards [h1, h2, hqmp.ae_eq_comp h3] with ω hω1 hω2 hω3
  dsimp only [Function.comp_apply] at hω3
  rw [smul_eq_mul, ← div_eq_inv_mul] at hω3
  rw [hω1, hω2, hω3, mul_div_cancel₀ ω hpi0]

/-- **Definition 2.2 (Tempered fractional integrals, Eq. (2.11),
`final_submitted.tex:276–287`)**: bounded $L^2(\mathbb{R}, \mathbb{C})$ left-sided whole-line
tempered fractional integral operator for $\mu \ge 0$ and $\lambda > 0$ (zero outside that
parameter range). -/
def temperedIntegralLeftInfLp (μ lam : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  if h : 0 ≤ μ ∧ 0 < lam then
    Lp.fourierMultiplierCLM ℂ ((memLp_top_temperedMultiplierLeft h.1 h.2).toLp _)
  else 0

/-- Definitional unfolding of `temperedIntegralLeftInfLp`. -/
lemma temperedIntegralLeftInfLp_def {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    temperedIntegralLeftInfLp μ lam =
      Lp.fourierMultiplierCLM ℂ ((memLp_top_temperedMultiplierLeft hμ hlam).toLp _) := by
  rw [temperedIntegralLeftInfLp]; split_ifs with h'
  · rfl
  · exact absurd ⟨hμ, hlam⟩ h'

/-- **Definition 2.2 (Tempered fractional integrals, Eq. (2.12),
`final_submitted.tex:276–287`)**: bounded $L^2(\mathbb{R}, \mathbb{C})$ right-sided whole-line
tempered fractional integral operator for $\mu \ge 0$ and $\lambda > 0$ (zero outside that
parameter range). -/
def temperedIntegralRightInfLp (μ lam : ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  if h : 0 ≤ μ ∧ 0 < lam then
    Lp.fourierMultiplierCLM ℂ ((memLp_top_temperedMultiplierRight h.1 h.2).toLp _)
  else 0

/-- Definitional unfolding of `temperedIntegralRightInfLp`. -/
lemma temperedIntegralRightInfLp_def {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) :
    temperedIntegralRightInfLp μ lam =
      Lp.fourierMultiplierCLM ℂ ((memLp_top_temperedMultiplierRight hμ hlam).toLp _) := by
  rw [temperedIntegralRightInfLp]; split_ifs with h'
  · rfl
  · exact absurd ⟨hμ, hlam⟩ h'

/-- Angular-Fourier action of `temperedIntegralLeftInfLp`:
$\mathscr{F}[{}_{-\infty}\mathrm{I}_x^{\mu, \lambda} u](\omega) =
(\lambda + i\omega)^{-\mu} \mathscr{F}[u](\omega)$ a.e. -/
theorem coeFn_angularFourierLp_temperedIntegralLeftInfLp {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(angularFourierLp (temperedIntegralLeftInfLp μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (-(μ : ℂ)) * angularFourierLp u ω := by
  rw [temperedIntegralLeftInfLp_def hμ hlam]
  have hm : MemLp (fun ξ : ℝ ↦
      ((lam : ℂ) + Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(μ : ℂ))) ⊤ volume := by
    convert memLp_top_temperedMultiplierLeft hμ hlam using 1
    ext ξ; congr 2; push_cast; ring
  have hhm : (hm.toLp _ : Lp ℂ ⊤ (volume : Measure ℝ)) =
      (memLp_top_temperedMultiplierLeft hμ hlam).toLp _ := by
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, (memLp_top_temperedMultiplierLeft hμ hlam).coeFn_toLp]
      with ξ h1 h2
    rw [h1, h2]; congr 2; push_cast; ring
  rw [← hhm]
  exact coeFn_angularFourierLp_fourierMultiplierCLM
    (fun ω ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (-(μ : ℂ))) hm u

/-- Angular-Fourier action of `temperedIntegralRightInfLp`:
$\mathscr{F}[{}_x\mathrm{I}_\infty^{\mu, \lambda} u](\omega) =
(\lambda - i\omega)^{-\mu} \mathscr{F}[u](\omega)$ a.e. -/
theorem coeFn_angularFourierLp_temperedIntegralRightInfLp {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(angularFourierLp (temperedIntegralRightInfLp μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (-(μ : ℂ)) * angularFourierLp u ω := by
  rw [temperedIntegralRightInfLp_def hμ hlam]
  have hm : MemLp (fun ξ : ℝ ↦
      ((lam : ℂ) - Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ)) ^ (-(μ : ℂ))) ⊤ volume := by
    convert memLp_top_temperedMultiplierRight hμ hlam using 1
    ext ξ; congr 2; push_cast; ring
  have hhm : (hm.toLp _ : Lp ℂ ⊤ (volume : Measure ℝ)) =
      (memLp_top_temperedMultiplierRight hμ hlam).toLp _ := by
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, (memLp_top_temperedMultiplierRight hμ hlam).coeFn_toLp]
      with ξ h1 h2
    rw [h1, h2]; congr 2; push_cast; ring
  rw [← hhm]
  exact coeFn_angularFourierLp_fourierMultiplierCLM
    (fun ω ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (-(μ : ℂ))) hm u

/-- $L^2(\mathbb{R})$ operator bound for `temperedIntegralLeftInfLp`:
$\|{}_{-\infty}\mathrm{I}_x^{\mu, \lambda} u\|_{L^2} \le \lambda^{-\mu} \|u\|_{L^2}$. -/
theorem norm_temperedIntegralLeftInfLp_le {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖temperedIntegralLeftInfLp μ lam u‖ ≤ lam ^ (-μ) * ‖u‖ := by
  rw [temperedIntegralLeftInfLp_def hμ hlam]
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  rw [Lp.norm_def, eLpNorm_exponent_top]
  · refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hlam.le _)
      (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(memLp_top_temperedMultiplierLeft hμ hlam).coeFn_toLp] with ξ hξ
    rw [hξ]
    exact norm_add_two_pi_I_mul_cpow_neg_le hμ hlam ξ
  · exact Lp.aestronglyMeasurable _

/-- $L^2(\mathbb{R})$ operator bound for `temperedIntegralRightInfLp`:
$\|{}_x\mathrm{I}_\infty^{\mu, \lambda} u\|_{L^2} \le \lambda^{-\mu} \|u\|_{L^2}$. -/
theorem norm_temperedIntegralRightInfLp_le {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖temperedIntegralRightInfLp μ lam u‖ ≤ lam ^ (-μ) * ‖u‖ := by
  rw [temperedIntegralRightInfLp_def hμ hlam]
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ u).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  rw [Lp.norm_def, eLpNorm_exponent_top]
  · refine ENNReal.toReal_le_of_le_ofReal (Real.rpow_nonneg hlam.le _)
      (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [(memLp_top_temperedMultiplierRight hμ hlam).coeFn_toLp] with ξ hξ
    rw [hξ]
    simpa [sub_eq_add_neg, mul_neg] using norm_add_two_pi_I_mul_cpow_neg_le hμ hlam (-ξ)
  · exact Lp.aestronglyMeasurable _

lemma temperedIntegralLeftInf_eq_conv_kernel (μ lam : ℝ) (v : ℝ → ℂ) :
    temperedIntegralLeftInf μ lam v =
      fun x ↦ ∫ t : ℝ, (temperedKernelReal μ lam t : ℂ) * v (x - t) := by
  ext x
  rw [temperedIntegralLeftInf_eq_integral_Ioi_zero, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp [temperedKernelReal_def, Set.mem_Ioi.mpr ht, Complex.real_smul]
  · simp [temperedKernelReal_def, show ¬ t ∈ Set.Ioi (0 : ℝ) from ht]

private lemma temperedKernelReal_mul_tonelli {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {v : ℝ → ℂ} (hv : MemLp v 2 volume) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (temperedKernelReal μ lam p.2 : ℂ) * v (p.1 - p.2))
        (volume.prod volume) ∧
      ∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖temperedKernelReal μ lam t‖ₑ * ‖v (x - t)‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (lam ^ (-μ)) ^ (2 : ℝ) * ∫⁻ y : ℝ, ‖v y‖ₑ ^ (2 : ℝ) := by
  let Kℝ : ℝ → ℝ := temperedKernelReal μ lam
  obtain ⟨hK_int, hK_eq⟩ := integrable_temperedKernelReal hμ hlam
  have hK_nn : ∀ t, 0 ≤ Kℝ t := temperedKernelReal_nonneg hμ lam
  have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (Kℝ p.2 : ℂ) * v (p.1 - p.2))
      (volume.prod volume) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hK_int.aestronglyMeasurable.comp_snd).mul
      ((hv.aestronglyMeasurable.comp_fst).comp_measurePreserving
        (measurePreserving_sub_prod volume volume))
  have hK_lint : ∫⁻ t : ℝ, ‖Kℝ t‖ₑ = ENNReal.ofReal (lam ^ (-μ)) := by
    have : (fun t : ℝ ↦ ‖Kℝ t‖ₑ) = fun t ↦ ENNReal.ofReal (Kℝ t) :=
      funext fun t ↦ Real.eNorm_eq_ofReal (hK_nn t)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hK_int (.of_forall hK_nn), hK_eq]
  have hsq_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ‖Kℝ p.2‖ₑ * ‖v (p.1 - p.2)‖ₑ ^ (2 : ℝ)) (volume.prod volume) :=
    ((hK_int.aestronglyMeasurable.comp_snd.eNorm).mul
      (((hv.aestronglyMeasurable.comp_fst).comp_measurePreserving
        (measurePreserving_sub_prod volume volume)).eNorm.pow_const (2 : ℝ))).aestronglyMeasurable
  have h_x : ∀ x : ℝ, (∫⁻ t : ℝ, ‖Kℝ t‖ₑ * ‖v (x - t)‖ₑ) ^ (2 : ℝ) ≤
      ENNReal.ofReal (lam ^ (-μ)) * ∫⁻ t : ℝ, ‖Kℝ t‖ₑ * ‖v (x - t)‖ₑ ^ (2 : ℝ) := fun x ↦ by
    have hle1 : ∫⁻ t : ℝ, ‖Kℝ t‖ₑ * ‖v (x - t)‖ₑ =
        ∫⁻ t : ℝ, ‖Kℝ t‖ₑ ^ (1 / 2 : ℝ) * (‖Kℝ t‖ₑ ^ (1 / 2 : ℝ) * ‖v (x - t)‖ₑ) :=
      lintegral_congr fun t ↦ by
        rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by positivity)
          (by positivity), add_halves, ENNReal.rpow_one]
    have hK_half : AEMeasurable (fun t : ℝ ↦ ‖Kℝ t‖ₑ ^ (1 / 2 : ℝ)) volume :=
      hK_int.aestronglyMeasurable.eNorm.pow_const _
    have hv_half : AEMeasurable (fun t : ℝ ↦ ‖Kℝ t‖ₑ ^ (1 / 2 : ℝ) * ‖v (x - t)‖ₑ) volume :=
      hK_half.mul (hv.aestronglyMeasurable.comp_measurePreserving
        (volume.measurePreserving_sub_left x)).eNorm
    have hpq : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hK_half hv_half
    have h1 : (∫⁻ t : ℝ, (‖Kℝ t‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = ∫⁻ t : ℝ, ‖Kℝ t‖ₑ :=
      lintegral_congr fun _ ↦ by
        rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    have h2 : (∫⁻ t : ℝ, (‖Kℝ t‖ₑ ^ (1 / 2 : ℝ) * ‖v (x - t)‖ₑ) ^ (2 : ℝ)) =
        ∫⁻ t : ℝ, ‖Kℝ t‖ₑ * ‖v (x - t)‖ₑ ^ (2 : ℝ) :=
      lintegral_congr fun _ ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    simp only [Pi.mul_apply] at hhol
    rw [← hle1, h1, h2] at hhol
    refine (ENNReal.rpow_le_rpow hhol (by positivity : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one, hK_lint]
  refine ⟨hprod_meas, (lintegral_mono h_x).trans ?_⟩
  rw [lintegral_const_mul'' _ hsq_meas.aemeasurable.lintegral_prod_right',
    lintegral_lintegral_swap hsq_meas.aemeasurable]
  have hinner : ∀ t : ℝ, (∫⁻ x : ℝ, ‖Kℝ t‖ₑ * ‖v (x - t)‖ₑ ^ (2 : ℝ)) =
      ‖Kℝ t‖ₑ * ∫⁻ y : ℝ, ‖v y‖ₑ ^ (2 : ℝ) := fun t ↦ by
    have hm : AEMeasurable (fun x : ℝ ↦ ‖v (x - t)‖ₑ ^ (2 : ℝ)) volume :=
      (hv.aestronglyMeasurable.comp_measurePreserving
        (measurePreserving_sub_right volume t)).eNorm.pow_const (2 : ℝ)
    rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun y : ℝ ↦ ‖v y‖ₑ ^ (2 : ℝ)) t]
  dsimp only
  simp_rw [hinner]
  rw [lintegral_mul_const'' _ hK_int.aestronglyMeasurable.eNorm, hK_lint,
    show (2 : ℝ) = 1 + 1 by norm_num,
    ENNReal.rpow_add_of_nonneg (1 : ℝ) 1 (by positivity) (by positivity), ENNReal.rpow_one,
    mul_assoc]

/-- Pointwise $L^2$ preservation and Young bound for `temperedIntegralLeftInf` on $L^2(\mathbb{R})$
for $\mu > 0$ and $\lambda > 0$. -/
theorem memLp_temperedIntegralLeftInf_two {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {v : ℝ → ℂ} (hv : MemLp v 2 volume) :
    MemLp (temperedIntegralLeftInf μ lam v) 2 volume ∧
      eLpNorm (temperedIntegralLeftInf μ lam v) 2 volume ≤
        ENNReal.ofReal (lam ^ (-μ)) * eLpNorm v 2 volume := by
  obtain ⟨hprod_meas, hton_int⟩ := temperedKernelReal_mul_tonelli hμ hlam hv
  have haes : AEStronglyMeasurable (temperedIntegralLeftInf μ lam v) volume := by
    rw [temperedIntegralLeftInf_eq_conv_kernel]; exact hprod_meas.integral_prod_right'
  have hton : ∫⁻ x : ℝ, ‖temperedIntegralLeftInf μ lam v x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (lam ^ (-μ)) ^ (2 : ℝ) * ∫⁻ y : ℝ, ‖v y‖ₑ ^ (2 : ℝ) := by
    rw [temperedIntegralLeftInf_eq_conv_kernel]
    refine (lintegral_mono fun x ↦ ?_).trans hton_int
    exact ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun t ↦ by
        rw [eNorm_mul, ← ofReal_norm (temperedKernelReal μ lam t : ℂ), Complex.norm_real,
          ofReal_norm])) (by positivity)
  have hel : eLpNorm (temperedIntegralLeftInf μ lam v) 2 volume ≤
      ENNReal.ofReal (lam ^ (-μ)) * eLpNorm v 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top haes,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        hv.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    refine (ENNReal.rpow_le_rpow hton (by positivity : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  exact ⟨hel.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.eLpNorm_lt_top), hel⟩

private lemma ae_integrable_temperedKernel_mul {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {v : ℝ → ℂ} (hv : MemLp v 2 volume) :
    ∀ᵐ x : ℝ, Integrable (fun t : ℝ ↦ (temperedKernelReal μ lam t : ℂ) * v (x - t)) volume := by
  obtain ⟨hprod_meas, hton_int⟩ := temperedKernelReal_mul_tonelli hμ hlam hv
  have h2 : ∫⁻ y : ℝ, ‖v y‖ₑ ^ (2 : ℝ) < ⊤ := by
    have he := hv.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hv.aestronglyMeasurable] at he
    simp only [ENNReal.toReal_ofNat] at he
    have hp := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) he.ne
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hp
  have hton_lt : ∫⁻ x : ℝ,
      (∫⁻ t : ℝ, ‖temperedKernelReal μ lam t‖ₑ * ‖v (x - t)‖ₑ) ^ (2 : ℝ) < ⊤ :=
    hton_int.trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      ENNReal.ofReal_lt_top.ne) h2)
  have hm_prod : AEMeasurable (fun p : ℝ × ℝ ↦
      ‖temperedKernelReal μ lam p.2‖ₑ * ‖v (p.1 - p.2)‖ₑ) (volume.prod volume) :=
    hprod_meas.eNorm.congr (.of_forall fun p ↦ by
      dsimp only
      rw [eNorm_mul, ← ofReal_norm (temperedKernelReal μ lam p.2 : ℂ), Complex.norm_real,
        ofReal_norm])
  have hm_sq : AEMeasurable (fun x : ℝ ↦
      (∫⁻ t : ℝ, ‖temperedKernelReal μ lam t‖ₑ * ‖v (x - t)‖ₑ) ^ (2 : ℝ)) volume :=
    hm_prod.lintegral_prod_right'.pow_const (2 : ℝ)
  filter_upwards [ae_lt_top' hm_sq hton_lt.ne, hprod_meas.prodMk_left] with x hfin hmx
  refine ⟨hmx, ?_⟩
  rw [HasFiniteIntegral, show (fun t : ℝ ↦ ‖(temperedKernelReal μ lam t : ℂ) * v (x - t)‖ₑ) =
      fun t ↦ ‖temperedKernelReal μ lam t‖ₑ * ‖v (x - t)‖ₑ from
    funext fun t ↦ by
      rw [eNorm_mul, ← ofReal_norm (temperedKernelReal μ lam t : ℂ), Complex.norm_real,
        ofReal_norm]]
  by_contra htop
  have heq : ∫⁻ t : ℝ, ‖temperedKernelReal μ lam t‖ₑ * ‖v (x - t)‖ₑ = ⊤ :=
    eq_top_iff.mpr (not_lt.mp htop)
  rw [heq, ENNReal.top_rpow_of_pos (by positivity)] at hfin
  exact hfin.false

/-- Almost-everywhere coincidence between `temperedIntegralLeftInfLp` and pointwise
`temperedIntegralLeftInf` for **every** $u \in L^2(\mathbb{R})$ when $\mu, \lambda > 0$. -/
theorem coeFn_temperedIntegralLeftInfLp {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(temperedIntegralLeftInfLp μ lam u) : ℝ → ℂ) =ᵐ[volume]
      temperedIntegralLeftInf μ lam (u : ℝ → ℂ) := by
  let T : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) := fun f ↦
    (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp f)).1.toLp
      (temperedIntegralLeftInf μ lam f)
  have hcont_T : Continuous T := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε / (lam ^ (-μ) + 1), by positivity, fun g hg ↦ ?_⟩
    have hsub_ae : temperedIntegralLeftInf μ lam (g : ℝ → ℂ) -
        temperedIntegralLeftInf μ lam (f : ℝ → ℂ) =ᵐ[volume]
        temperedIntegralLeftInf μ lam ((g - f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
      have hgf : ((g - f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
          fun y ↦ g y - f y := Lp.coeFn_sub g f
      have hsub_prod : (fun p : ℝ × ℝ ↦
            (g - f : Lp ℂ 2 (volume : Measure ℝ)) (p.1 - p.2)) =ᵐ[volume.prod volume]
          fun p : ℝ × ℝ ↦ g (p.1 - p.2) - f (p.1 - p.2) :=
        (Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod volume volume).quasiMeasurePreserving).ae_eq_comp hgf
      filter_upwards [ae_integrable_temperedKernel_mul hμ hlam (Lp.memLp g),
        ae_integrable_temperedKernel_mul hμ hlam (Lp.memLp f),
        Measure.ae_ae_of_ae_prod hsub_prod] with x hxg hxf hxe
      simp_rw [Pi.sub_apply, temperedIntegralLeftInf_eq_conv_kernel]
      rw [← integral_sub hxg hxf]
      exact integral_congr_ae (hxe.mono fun t ht ↦ by dsimp only; rw [ht, mul_sub])
    have hfg_sub : T g - T f = T (g - f) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (T g) (T f),
        (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp g)).1.coeFn_toLp,
        (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp f)).1.coeFn_toLp,
        (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp (g - f))).1.coeFn_toLp,
        hsub_ae] with x hx0 hxg hxf hxs hxe
      rw [hx0, Pi.sub_apply, hxg, hxf, hxs]; exact hxe
    rw [dist_eq_norm, hfg_sub, Lp.norm_def,
      eLpNorm_congr_ae
        (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp (g - f))).1.coeFn_toLp]
    have hel := (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp (g - f))).2
    have hle : (eLpNorm (temperedIntegralLeftInf μ lam (g - f)) 2 volume).toReal ≤
        lam ^ (-μ) * ‖g - f‖ := by
      calc (eLpNorm (temperedIntegralLeftInf μ lam (g - f)) 2 volume).toReal
          ≤ (ENNReal.ofReal (lam ^ (-μ)) *
              eLpNorm (g - f : Lp ℂ 2 (volume : Measure ℝ)) 2 volume).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              (Lp.memLp (g - f)).eLpNorm_lt_top.ne) hel
        _ = lam ^ (-μ) * ‖g - f‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hlam.le _), Lp.norm_def]
    have hnorm : ‖g - f‖ < ε / (lam ^ (-μ) + 1) := by simpa [dist_eq_norm] using hg
    have hpos : (0 : ℝ) < lam ^ (-μ) + 1 := by positivity
    calc (eLpNorm (temperedIntegralLeftInf μ lam (g - f)) 2 volume).toReal
        ≤ lam ^ (-μ) * ‖g - f‖ := hle
      _ ≤ (lam ^ (-μ) + 1) * ‖g - f‖ := by gcongr; linarith
      _ < (lam ^ (-μ) + 1) * (ε / (lam ^ (-μ) + 1)) := mul_lt_mul_of_pos_left hnorm hpos
      _ = ε := by field_simp
  have heq : temperedIntegralLeftInfLp μ lam u = T u := by
    refine DenseRange.induction_on (p := fun f ↦ temperedIntegralLeftInfLp μ lam f = T f)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) u
      (isClosed_eq (temperedIntegralLeftInfLp μ lam).continuous hcont_T) fun φ ↦ ?_
    simp only [SchwartzMap.toLpCLM_apply]
    have hL1 : Integrable (temperedIntegralLeftInf μ lam φ) volume := by
      rw [show temperedIntegralLeftInf μ lam (φ : ℝ → ℂ) = weylTemperedIntegral μ lam φ from
        funext (temperedIntegralLeftInf_eq_weylTemperedIntegral μ lam φ)]
      exact integrable_weylTemperedIntegral hμ hlam φ.integrable
    have hto : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
    have h1 : T (φ.toLp 2 volume) =
        (memLp_temperedIntegralLeftInf_two hμ hlam (φ.memLp 2 volume)).1.toLp
          (temperedIntegralLeftInf μ lam φ) := by
      apply Lp.ext
      have hsub_prod :
          (fun p : ℝ × ℝ ↦ (φ.toLp 2 volume : ℝ → ℂ) (p.1 - p.2)) =ᵐ[volume.prod volume]
            fun p : ℝ × ℝ ↦ φ (p.1 - p.2) :=
        (Measure.quasiMeasurePreserving_fst.comp
          (measurePreserving_sub_prod volume volume).quasiMeasurePreserving).ae_eq_comp
            (φ.coeFn_toLp 2 volume)
      filter_upwards [(memLp_temperedIntegralLeftInf_two hμ hlam
          (Lp.memLp (φ.toLp 2 volume))).1.coeFn_toLp,
        (memLp_temperedIntegralLeftInf_two hμ hlam (φ.memLp 2 volume)).1.coeFn_toLp,
        Measure.ae_ae_of_ae_prod hsub_prod] with x hx1 hx2 hxe
      rw [hx1, hx2, temperedIntegralLeftInf_eq_integral_Ioi_zero,
        temperedIntegralLeftInf_eq_integral_Ioi_zero]
      exact setIntegral_congr_ae measurableSet_Ioi (hxe.mono fun t ht _ ↦ by rw [ht])
    rw [h1]; apply angularFourierLp.injective; apply Lp.ext
    filter_upwards [coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ.le hlam (φ.toLp 2 volume),
      coeFn_angularFourierLp_toLp hL1
        (memLp_temperedIntegralLeftInf_two hμ hlam (φ.memLp 2 volume)).1,
      coeFn_angularFourierLp_toLp φ.integrable (φ.memLp 2 volume)] with ω hω1 hω2 hω3
    rw [hω1, hω2, hto, hω3, angularFourier_temperedIntegralLeftInf hμ hlam φ.integrable ω]
  have hcoe := (memLp_temperedIntegralLeftInf_two hμ hlam (Lp.memLp u)).1.coeFn_toLp
  change (⇑(T u) : ℝ → ℂ) =ᵐ[volume] temperedIntegralLeftInf μ lam (u : ℝ → ℂ) at hcoe
  rw [← heq] at hcoe
  exact hcoe

lemma coeFn_dilate_neg (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) f) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (f : ℝ → ℂ) (-x) := by
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1 : ℝ) (by norm_num) f] with x hx
  simp [hx, Module.finrank_self]

lemma angularFourierLp_dilate_neg (f : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierLp (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) f) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (angularFourierLp f) := by
  let R := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
  let L1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    angularFourierLp.toContinuousLinearMap.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  let L2 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    R.toContinuousLinearEquiv.toContinuousLinearMap.comp angularFourierLp.toContinuousLinearMap
  change L1 f = L2 f
  refine DenseRange.induction_on (p := fun g ↦ L1 g = L2 g)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq L1.continuous L2.continuous) fun φ ↦ ?_
  simp only [SchwartzMap.toLpCLM_apply]
  let φ_neg : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ
    (by fun_prop : Function.HasTemperateGrowth fun x : ℝ ↦ -x)
    (AntilipschitzWith.of_le_mul_dist (K := 1) fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, show -a - -b = -(a - b) by ring, abs_neg]; simp) φ
  have hR_eq : R (φ.toLp 2 volume) = φ_neg.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [coeFn_dilate_neg (φ.toLp 2 volume),
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 volume), φ_neg.coeFn_toLp 2 volume] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hx3]; rfl
  have hto1 : φ_neg.toLp 2 volume = (φ_neg.memLp 2 volume).toLp φ_neg :=
    Lp.ext ((φ_neg.coeFn_toLp 2 volume).trans (φ_neg.memLp 2 volume).coeFn_toLp.symm)
  have hto2 : φ.toLp 2 volume = (φ.memLp 2 volume).toLp φ :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  apply Lp.ext
  change (⇑(angularFourierLp (R (φ.toLp 2 volume))) : ℝ → ℂ) =ᵐ[volume]
    (⇑(R (angularFourierLp (φ.toLp 2 volume))) : ℝ → ℂ)
  rw [hR_eq]
  have h3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_angularFourierLp_toLp φ.integrable (φ.memLp 2 volume))
  filter_upwards [coeFn_angularFourierLp_toLp φ_neg.integrable (φ_neg.memLp 2 volume),
    coeFn_dilate_neg (angularFourierLp (φ.toLp 2 volume)), h3] with ω hω1 hω2 hω3
  dsimp only [Function.comp_apply] at hω3
  rw [hto1, hω1, hω2, hto2, hω3, angularFourier_def, angularFourier_def]
  have heq := integral_neg_eq_self
    (fun x : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * φ (-x)) volume
  have hφn : ∀ x : ℝ, (φ_neg : ℝ → ℂ) x = φ (-x) := fun _ ↦ rfl
  simp_rw [hφn]
  rw [← heq]
  refine integral_congr_ae (.of_forall fun x : ℝ ↦ ?_)
  simp only [Complex.ofReal_neg, neg_neg]
  congr 2; ring

/-- Reflection relation in $L^2(\mathbb{R})$ for tempered integrals:
${}_x\mathrm{I}_\infty^{\mu, \lambda} u =
D_{-1} ({}_{-\infty}\mathrm{I}_x^{\mu, \lambda} (D_{-1} u))$. -/
theorem temperedIntegralRightInfLp_eq_dilate_neg {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedIntegralRightInfLp μ lam u =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
        (temperedIntegralLeftInfLp μ lam
          (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) u)) := by
  let R := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
  apply angularFourierLp.injective
  change angularFourierLp (temperedIntegralRightInfLp μ lam u) =
    angularFourierLp (R (temperedIntegralLeftInfLp μ lam (R u)))
  rw [angularFourierLp_dilate_neg]
  apply Lp.ext
  have h3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ hlam (R u))
  have h4 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_dilate_neg (angularFourierLp u))
  rw [← angularFourierLp_dilate_neg u] at h4
  filter_upwards [coeFn_angularFourierLp_temperedIntegralRightInfLp hμ hlam u,
    coeFn_dilate_neg (angularFourierLp (temperedIntegralLeftInfLp μ lam (R u))), h3, h4]
    with ω h1 h2 h3' h4'
  dsimp only [Function.comp_apply] at h3' h4'
  rw [h1, h2, h3', h4', neg_neg]
  congr 2; push_cast; ring

/-- Almost-everywhere coincidence between `temperedIntegralRightInfLp` and pointwise
`temperedIntegralRightInf` for **every** $u \in L^2(\mathbb{R})$ when $\mu, \lambda > 0$. -/
theorem coeFn_temperedIntegralRightInfLp {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(temperedIntegralRightInfLp μ lam u) : ℝ → ℂ) =ᵐ[volume]
      temperedIntegralRightInf μ lam (u : ℝ → ℂ) := by
  let R := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
  rw [temperedIntegralRightInfLp_eq_dilate_neg hμ.le hlam u]
  have h1 := coeFn_dilate_neg (temperedIntegralLeftInfLp μ lam (R u))
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_temperedIntegralLeftInfLp hμ hlam (R u))
  have hRu : (⇑(R u) : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ (u : ℝ → ℂ) (-t) := coeFn_dilate_neg u
  have hsub_prod : (fun p : ℝ × ℝ ↦ (R u : ℝ → ℂ) (p.1 - p.2)) =ᵐ[volume.prod volume]
      fun p : ℝ × ℝ ↦ (u : ℝ → ℂ) (-(p.1 - p.2)) :=
    (Measure.quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod volume volume).quasiMeasurePreserving).ae_eq_comp hRu
  have h3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (Measure.ae_ae_of_ae_prod hsub_prod)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx2 hx3
  rw [hx1, hx2, ← temperedIntegralLeftInf_comp_neg μ lam (u : ℝ → ℂ) x,
    temperedIntegralLeftInf_eq_integral_Ioi_zero, temperedIntegralLeftInf_eq_integral_Ioi_zero]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [hx3] with t ht _
  rw [ht]

end L2TemperedOperators

section TemperedSobolevAndDerivatives

/-- Tempered $L^2(\mathbb{R})$ Sobolev predicate $u \in W_\lambda^{\mu, 2}(\mathbb{R})$:
$(\lambda + 2\pi i \xi)^\mu (\mathcal{F} u)(\xi) \in L^2(\mathbb{R})$. -/
def MemTemperedSobolev (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  MemLp (fun ξ : ℝ ↦
    ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
      (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume

/-- Definitional unfolding of `MemTemperedSobolev`. -/
lemma memTemperedSobolev_def (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam u ↔
      MemLp (fun ξ : ℝ ↦
        ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
          (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := Iff.rfl

/-- Angular-frequency characterization of `MemTemperedSobolev`. -/
theorem memTemperedSobolev_iff_angularFourierLp {μ lam : ℝ}
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam u ↔
      MemLp (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) * angularFourierLp u ω)
        2 volume := by
  have hpi : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp' : QuasiMeasurePreserving (fun ξ : ℝ ↦ (2 * Real.pi) • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi0
  rw [memTemperedSobolev_def]
  constructor
  · intro h
    have hcomp := memLp_comp_smul hpi h
    refine MemLp.ae_eq ?_ hcomp
    filter_upwards [coeFn_angularFourierLp_eq_fourier u] with ω hω
    rw [hω, div_eq_inv_mul]
    congr 2; push_cast; field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi0]
  · intro h
    have hcomp := memLp_comp_smul hpi0 h
    refine MemLp.ae_eq ?_ hcomp
    filter_upwards [hqmp'.ae_eq_comp (coeFn_angularFourierLp_eq_fourier u)] with ξ hξ
    dsimp only [Function.comp_apply] at hξ
    rw [smul_eq_mul] at hξ
    rw [hξ, mul_div_cancel_left₀ ξ hpi0]
    congr 2; push_cast; ring

/-- Weighted $L^2(\mathbb{R})$ integral characterization of $W_\lambda^{\mu, 2}(\mathbb{R})$
for $\lambda > 0$:
$\int_{\mathbb{R}} (\lambda^2 + \omega^2)^\mu |\mathscr{F}[u](\omega)|^2\,d\omega < \infty$. -/
theorem memTemperedSobolev_iff_integrable {μ lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam u ↔
      Integrable (fun ω : ℝ ↦ (lam ^ 2 + ω ^ 2) ^ μ * ‖angularFourierLp u ω‖ ^ 2) volume := by
  rw [memTemperedSobolev_iff_angularFourierLp, memLp_two_iff_integrable_sq_norm]
  · refine integrable_congr (.of_forall fun ω ↦ ?_)
    dsimp only
    have hnorm_sq : ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ 2 = lam ^ 2 + ω ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hcp : ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)‖ ^ 2 = (lam ^ 2 + ω ^ 2) ^ μ := by
      rw [Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← hnorm_sq,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [norm_mul, mul_pow, hcp]
  · have hcont : Continuous (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)) := by
      have heq : (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)) =
          fun ω : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I *
            ((ω / (2 * Real.pi) : ℝ) : ℂ)) ^ (μ : ℂ) := by
        ext ω; congr 1; push_cast
        field_simp [show (2 * Real.pi : ℂ) ≠ 0 by
          exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
      rw [heq]; exact (continuous_tempered_cpow hlam (μ : ℂ)).comp (continuous_id.div_const _)
    exact hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (angularFourierLp u))

/-- Bridge between $W_\lambda^{\mu, 2}(\mathbb{R})$ (`MemTemperedSobolev`) and Mathlib's Bessel
potential space `H^{μ, 2}(ℝ, ℂ)` for $\mu \ge 0$, $\lambda > 0$. -/
theorem memTemperedSobolev_iff_memSobolev {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp v) ↔
      TemperedDistribution.MemSobolev μ 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) := by
  rw [memTemperedSobolev_def, memSobolev_iff_memLp_tempered_weight_smul_fourier hμ hlam v]
  have hnorm : ∀ ξ : ℝ,
      ‖((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ =
      ‖((lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (μ / 2) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ := fun ξ ↦ by
    have hsq : ‖(lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ ^ 2 =
        lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2 := by
      have hr : ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re = lam := by simp
      have hi : ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).im =
          2 * Real.pi * ξ := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hr, hi, ← sq, ← sq, mul_pow, mul_pow,
        Real.norm_eq_abs, ← sq_abs ξ]
      ring
    have hcp : ‖((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ)‖ =
        (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (μ / 2) := by
      rw [Complex.norm_cpow_real, ← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), hcp]
  have haes1 : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    (continuous_tempered_cpow hlam (μ : ℂ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hc : Continuous (fun ξ : ℝ ↦ (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (μ / 2)) :=
    Continuous.rpow_const (by fun_prop) fun ξ ↦ Or.inl (by positivity)
  have haes2 : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (μ / 2) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  exact ⟨fun h ↦ h.congr_norm haes2 (.of_forall fun ξ ↦ hnorm ξ),
    fun h ↦ h.congr_norm haes1 (.of_forall fun ξ ↦ (hnorm ξ).symm)⟩

/-- Submodule of $L^2(\mathbb{R}, \mathbb{C})$ forming the tempered Sobolev space
$W_\lambda^{\mu, 2}(\mathbb{R})$. -/
def temperedSobolevSubmodule (μ lam : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {u | MemTemperedSobolev μ lam u}
  zero_mem' := by
    change MemTemperedSobolev μ lam 0
    rw [memTemperedSobolev_def, FourierTransform.fourier_zero]
    refine MemLp.ae_eq ?_ (MemLp.zero (α := ℝ) (ε := ℂ) (p := 2) (μ := volume))
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ξ hξ
    simp only [Pi.zero_apply, hξ, mul_zero]
  add_mem' := by
    intro u v hu hv
    change MemTemperedSobolev μ lam u at hu
    change MemTemperedSobolev μ lam v at hv
    change MemTemperedSobolev μ lam (u + v)
    rw [memTemperedSobolev_def] at hu hv ⊢
    rw [FourierTransform.fourier_add]
    refine MemLp.ae_eq ?_ (hu.add hv)
    filter_upwards [Lp.coeFn_add (𝓕 u) (𝓕 v)] with ξ hξ
    simp only [Pi.add_apply, hξ, mul_add]
  smul_mem' := by
    intro c u hu
    change MemTemperedSobolev μ lam u at hu
    change MemTemperedSobolev μ lam (c • u)
    rw [memTemperedSobolev_def] at hu ⊢
    rw [FourierTransform.fourier_smul]
    refine MemLp.ae_eq ?_ (hu.const_smul c)
    filter_upwards [Lp.coeFn_smul c (𝓕 u)] with ξ hξ
    simp only [Pi.smul_apply, hξ, smul_eq_mul]; ring

/-- Membership characterization for `temperedSobolevSubmodule`. -/
@[simp]
theorem mem_temperedSobolevSubmodule_iff (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    u ∈ temperedSobolevSubmodule μ lam ↔ MemTemperedSobolev μ lam u := by rfl

/-- Zero belongs to $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem zero_mem_temperedSobolev (μ lam : ℝ) : MemTemperedSobolev μ lam 0 :=
  (temperedSobolevSubmodule μ lam).zero_mem

/-- Addition closure of $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem MemTemperedSobolev.add {μ lam : ℝ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) (hv : MemTemperedSobolev μ lam v) :
    MemTemperedSobolev μ lam (u + v) :=
  (temperedSobolevSubmodule μ lam).add_mem hu hv

/-- Scalar multiplication closure of $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem MemTemperedSobolev.smul {μ lam : ℝ} (c : ℂ) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) : MemTemperedSobolev μ lam (c • u) :=
  (temperedSobolevSubmodule μ lam).smul_mem c hu

/-- Finite-sum closure of $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem memTemperedSobolev_sum {ι : Type*} {μ lam : ℝ} (s : Finset ι)
    (f : ι → Lp ℂ 2 (volume : Measure ℝ)) (hf : ∀ i ∈ s, MemTemperedSobolev μ lam (f i)) :
    MemTemperedSobolev μ lam (∑ i ∈ s, f i) :=
  (temperedSobolevSubmodule μ lam).sum_mem hf

/-- Submodule of real $L^2(\mathbb{R}, \mathbb{R})$ functions whose complexification lies in
$W_\lambda^{\mu, 2}(\mathbb{R})$. -/
def realTemperedSobolevSubmodule (μ lam : ℝ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {u | MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp u)}
  zero_mem' := by
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp 0)
    have h0 : Complex.ofRealCLM.compLp (0 : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (0 : Lp ℝ 2 (volume : Measure ℝ)),
        Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume),
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x h1 h2 h3
      simp only [h1, h2, h3, Pi.zero_apply, Complex.ofRealCLM_apply, Complex.ofReal_zero]
    rw [h0]
    exact zero_mem_temperedSobolev μ lam
  add_mem' := by
    intro u v hu hv
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp u) at hu
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp v) at hv
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp (u + v))
    have ha : Complex.ofRealCLM.compLp (u + v) =
        Complex.ofRealCLM.compLp u + Complex.ofRealCLM.compLp v := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (u + v),
        Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp v,
        Lp.coeFn_add u v, Lp.coeFn_add (Complex.ofRealCLM.compLp u)
          (Complex.ofRealCLM.compLp v)] with x h1 h2 h3 h4 h5
      simp only [h1, h2, h3, h4, h5, Pi.add_apply, Complex.ofRealCLM_apply, Complex.ofReal_add]
    rw [ha]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp u) at hu
    change MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp (c • u))
    have hs : Complex.ofRealCLM.compLp (c • u) =
        (c : ℂ) • Complex.ofRealCLM.compLp u := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (c • u),
        Complex.ofRealCLM.coeFn_compLp u, Lp.coeFn_smul c u,
        Lp.coeFn_smul (c : ℂ) (Complex.ofRealCLM.compLp u)] with x h1 h2 h3 h4
      simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
        Complex.ofReal_mul]
    rw [hs]
    exact hu.smul (c : ℂ)

/-- Membership characterization for `realTemperedSobolevSubmodule`. -/
@[simp]
theorem mem_realTemperedSobolevSubmodule_iff (μ lam : ℝ) (u : Lp ℝ 2 (volume : Measure ℝ)) :
    u ∈ realTemperedSobolevSubmodule μ lam ↔
      MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp u) := by rfl

private lemma norm_cpow_add_I_eq_sub {lam μ a : ℝ} :
    ‖((lam : ℂ) + Complex.I * (a : ℂ)) ^ (μ : ℂ)‖ =
      ‖((lam : ℂ) - Complex.I * (a : ℂ)) ^ (μ : ℂ)‖ := by
  have hconj : star ((lam : ℂ) + Complex.I * (a : ℂ)) = (lam : ℂ) - Complex.I * (a : ℂ) := by
    rw [RCLike.star_def]; apply Complex.ext <;> simp
  have hsq : ‖(lam : ℂ) + Complex.I * (a : ℂ)‖ = ‖(lam : ℂ) - Complex.I * (a : ℂ)‖ := by
    rw [← hconj, norm_star]
  rw [Complex.norm_cpow_real, Complex.norm_cpow_real, hsq]

private lemma memTemperedSobolev_iff_right {μ lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam u ↔
      MemLp (fun ξ : ℝ ↦
        ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
          (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := by
  have hnorm : ∀ ξ : ℝ,
      ‖((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ =
      ‖((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ‖ := fun ξ ↦ by
    rw [norm_mul, norm_mul]
    have h := norm_cpow_add_I_eq_sub (lam := lam) (μ := μ) (a := 2 * Real.pi * ξ)
    push_cast at h ⊢
    rw [show (lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        (lam : ℂ) + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)) by ring,
      show (lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) =
        (lam : ℂ) - Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)) by ring, h]
  have haes1 : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    (continuous_tempered_cpow hlam (μ : ℂ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have haes2 : AEStronglyMeasurable (fun ξ : ℝ ↦
      ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) volume :=
    (continuous_tempered_cpow_neg hlam (μ : ℂ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  exact ⟨fun h ↦ h.congr_norm haes2 (.of_forall fun ξ ↦ hnorm ξ),
    fun h ↦ h.congr_norm haes1 (.of_forall fun ξ ↦ (hnorm ξ).symm)⟩

private lemma memTemperedSobolev_iff_angularFourierLp_right {μ lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam u ↔
      MemLp (fun ω : ℝ ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) * angularFourierLp u ω)
        2 volume := by
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [memTemperedSobolev_iff_angularFourierLp]
  have hcont : Continuous (fun ω : ℝ ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ)) := by
    have heq : (fun ω : ℝ ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ)) =
        fun ω : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I *
          ((ω / (2 * Real.pi) : ℝ) : ℂ)) ^ (μ : ℂ) := by
      ext ω; congr 1; push_cast
      field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi0]
    rw [heq]; exact (continuous_tempered_cpow_neg hlam (μ : ℂ)).comp (continuous_id.div_const _)
  have hcont' : Continuous (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)) := by
    have heq : (fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ)) =
        fun ω : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I *
          ((ω / (2 * Real.pi) : ℝ) : ℂ)) ^ (μ : ℂ) := by
      ext ω; congr 1; push_cast
      field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi0]
    rw [heq]; exact (continuous_tempered_cpow hlam (μ : ℂ)).comp (continuous_id.div_const _)
  exact ⟨fun h ↦ h.congr_norm (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (.of_forall fun ω ↦ by rw [norm_mul, norm_mul, norm_cpow_add_I_eq_sub]),
    fun h ↦ h.congr_norm (hcont'.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      (.of_forall fun ω ↦ by rw [norm_mul, norm_mul, norm_cpow_add_I_eq_sub])⟩

/-- **Definition 2.3 (Tempered fractional derivatives, Eqs. (2.20)–(2.21),
`final_submitted.tex:343–355`)**: left-sided $L^2(\mathbb{R}, \mathbb{C})$ tempered fractional
derivative operator ${}_{-\infty}\mathrm{D}_x^{\mu, \lambda}$ on $W_\lambda^{\mu, 2}(\mathbb{R})$
(0 outside). -/
def temperedDerivLeftInfLp (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemTemperedSobolev μ lam u then 𝓕⁻ (h.toLp _) else 0

/-- **Definition 2.3 (Tempered fractional derivatives, Eqs. (2.20)–(2.21),
`final_submitted.tex:343–355`)**: right-sided $L^2(\mathbb{R}, \mathbb{C})$ tempered fractional
derivative operator ${}_x\mathrm{D}_\infty^{\mu, \lambda}$ on $W_\lambda^{\mu, 2}(\mathbb{R})$
(0 outside). -/
def temperedDerivRightInfLp (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) := by
  classical
  exact if h : MemLp (fun ξ : ℝ ↦
      ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume then 𝓕⁻ (h.toLp _) else 0

/-- Angular-Fourier action of `temperedDerivLeftInfLp` on $W_\lambda^{\mu, 2}(\mathbb{R})$:
$\mathscr{F}[{}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u](\omega) =
(\lambda + i\omega)^\mu \mathscr{F}[u](\omega)$ a.e. -/
theorem coeFn_angularFourierLp_temperedDerivLeftInfLp {μ lam : ℝ}
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    (⇑(angularFourierLp (temperedDerivLeftInfLp μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) * angularFourierLp u ω := by
  have hpi : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ (2 * Real.pi)⁻¹ • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi
  have hdl : temperedDerivLeftInfLp μ lam u = 𝓕⁻ (hu.toLp _) := by
    rw [temperedDerivLeftInfLp]; split_ifs; rfl
  rw [hdl]
  have hF : (⇑(𝓕 (𝓕⁻ (hu.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [fourier_fourierInv_eq]; exact hu.coeFn_toLp
  filter_upwards [coeFn_angularFourierLp_eq_fourier
      (𝓕⁻ (hu.toLp _) : Lp ℂ 2 (volume : Measure ℝ)),
    coeFn_angularFourierLp_eq_fourier u, hqmp.ae_eq_comp hF] with ω h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [smul_eq_mul, ← div_eq_inv_mul] at h3
  rw [h1, h2, h3]; congr 2; push_cast
  field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi0]

/-- Angular-Fourier action of `temperedDerivRightInfLp` on $W_\lambda^{\mu, 2}(\mathbb{R})$:
$\mathscr{F}[{}_x\mathrm{D}_\infty^{\mu, \lambda} u](\omega) =
(\lambda - i\omega)^\mu \mathscr{F}[u](\omega)$ a.e. -/
theorem coeFn_angularFourierLp_temperedDerivRightInfLp {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    (⇑(angularFourierLp (temperedDerivRightInfLp μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) * angularFourierLp u ω := by
  have hur : MemLp (fun ξ : ℝ ↦
      ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume :=
    (memTemperedSobolev_iff_right hlam u).mp hu
  have hpi : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hqmp : QuasiMeasurePreserving (fun ω : ℝ ↦ (2 * Real.pi)⁻¹ • ω) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hpi
  have hdr : temperedDerivRightInfLp μ lam u = 𝓕⁻ (hur.toLp _) := by
    rw [temperedDerivRightInfLp]
    split_ifs with h'
    · rfl
    · exact absurd hur (by simpa using h')
  rw [hdr]
  have hF : (⇑(𝓕 (𝓕⁻ (hur.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun ξ : ℝ ↦ ((lam : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (μ : ℂ) *
        (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [fourier_fourierInv_eq]; exact hur.coeFn_toLp
  filter_upwards [coeFn_angularFourierLp_eq_fourier
      (𝓕⁻ (hur.toLp _) : Lp ℂ 2 (volume : Measure ℝ)),
    coeFn_angularFourierLp_eq_fourier u, hqmp.ae_eq_comp hF] with ω h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [smul_eq_mul, ← div_eq_inv_mul] at h3
  rw [h1, h2, h3]; congr 2; push_cast
  field_simp [show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast hpi0]

/-- Reflection relation for $L^2$ tempered fractional derivatives:
${}_x\mathrm{D}_\infty^{\mu, \lambda} u =
D_{-1} ({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} (D_{-1} u))$. -/
theorem temperedDerivRightInfLp_eq_dilate_neg {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    MemTemperedSobolev μ lam (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) u) ∧
      temperedDerivRightInfLp μ lam u =
        Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
          (temperedDerivLeftInfLp μ lam
            (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) u)) := by
  let R := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
  have hRu_mem : MemTemperedSobolev μ lam (R u) := by
    rw [memTemperedSobolev_iff_angularFourierLp]
    have hcomp :=
      ((memTemperedSobolev_iff_angularFourierLp_right hlam u).mp hu).comp_measurePreserving
        (Measure.measurePreserving_neg volume)
    refine MemLp.ae_eq ?_ hcomp
    have haf : (⇑(angularFourierLp (R u)) : ℝ → ℂ) =ᵐ[volume]
        fun ω : ℝ ↦ (angularFourierLp u : ℝ → ℂ) (-ω) := by
      rw [angularFourierLp_dilate_neg]; exact coeFn_dilate_neg (angularFourierLp u)
    filter_upwards [haf] with ω hω
    dsimp only [Function.comp_apply]
    rw [hω]; congr 2; push_cast; ring
  refine ⟨hRu_mem, ?_⟩
  apply angularFourierLp.injective
  change angularFourierLp (temperedDerivRightInfLp μ lam u) =
    angularFourierLp (R (temperedDerivLeftInfLp μ lam (R u)))
  rw [angularFourierLp_dilate_neg]
  apply Lp.ext
  have h3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_angularFourierLp_temperedDerivLeftInfLp hRu_mem)
  have h4 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_dilate_neg (angularFourierLp u))
  rw [← angularFourierLp_dilate_neg u] at h4
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
    coeFn_dilate_neg (angularFourierLp (temperedDerivLeftInfLp μ lam (R u))), h3, h4]
    with ω h1 h2 h3' h4'
  dsimp only [Function.comp_apply] at h3' h4'
  rw [h1, h2, h3', h4', neg_neg]
  congr 2; push_cast; ring

/-- Mapping property: for $\mu \ge 0, \lambda > 0$, `temperedIntegralLeftInfLp μ lam u` belongs
to $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem memTemperedSobolev_temperedIntegralLeftInfLp {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam (temperedIntegralLeftInfLp μ lam u) := by
  rw [memTemperedSobolev_iff_angularFourierLp]
  refine MemLp.ae_eq ?_ (Lp.memLp (angularFourierLp u))
  filter_upwards [coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ hlam u] with ω hω
  rw [hω, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Mapping property: for $\mu \ge 0, \lambda > 0$, `temperedIntegralRightInfLp μ lam u` belongs
to $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem memTemperedSobolev_temperedIntegralRightInfLp {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam (temperedIntegralRightInfLp μ lam u) := by
  rw [memTemperedSobolev_iff_angularFourierLp_right hlam]
  refine MemLp.ae_eq ?_ (Lp.memLp (angularFourierLp u))
  filter_upwards [coeFn_angularFourierLp_temperedIntegralRightInfLp hμ hlam u] with ω hω
  rw [hω, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Fundamental $L^2$ inversion identity, left-sided:
for $\mu \ge 0, \lambda > 0$ and $u \in L^2(\mathbb{R})$,
${}_{-\infty}\mathrm{D}_x^{\mu, \lambda} {}_{-\infty}\mathrm{I}_x^{\mu, \lambda} u = u$. -/
theorem temperedDerivLeftInfLp_temperedIntegralLeftInfLp {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDerivLeftInfLp μ lam (temperedIntegralLeftInfLp μ lam u) = u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
      (memTemperedSobolev_temperedIntegralLeftInfLp hμ hlam u),
    coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ hlam u] with ω h1 h2
  rw [h1, h2, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Fundamental $L^2$ inversion identity, right-sided:
for $\mu \ge 0, \lambda > 0$ and $u \in L^2(\mathbb{R})$,
${}_x\mathrm{D}_\infty^{\mu, \lambda} {}_x\mathrm{I}_\infty^{\mu, \lambda} u = u$. -/
theorem temperedDerivRightInfLp_temperedIntegralRightInfLp {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDerivRightInfLp μ lam (temperedIntegralRightInfLp μ lam u) = u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam
      (memTemperedSobolev_temperedIntegralRightInfLp hμ hlam u),
    coeFn_angularFourierLp_temperedIntegralRightInfLp hμ hlam u] with ω h1 h2
  rw [h1, h2, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Reverse $L^2$ inversion identity on $W_\lambda^{\mu, 2}(\mathbb{R})$, left-sided:
for $\mu \ge 0, \lambda > 0$ and $u \in W_\lambda^{\mu, 2}(\mathbb{R})$,
${}_{-\infty}\mathrm{I}_x^{\mu, \lambda} {}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u = u$. -/
theorem temperedIntegralLeftInfLp_temperedDerivLeftInfLp {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedIntegralLeftInfLp μ lam (temperedDerivLeftInfLp μ lam u) = u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ hlam
      (temperedDerivLeftInfLp μ lam u),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu] with ω h1 h2
  rw [h1, h2, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, neg_add_cancel, Complex.cpow_zero, one_mul]

/-- Reverse $L^2$ inversion identity on $W_\lambda^{\mu, 2}(\mathbb{R})$, right-sided:
for $\mu \ge 0, \lambda > 0$ and $u \in W_\lambda^{\mu, 2}(\mathbb{R})$,
${}_x\mathrm{I}_\infty^{\mu, \lambda} {}_x\mathrm{D}_\infty^{\mu, \lambda} u = u$. -/
theorem temperedIntegralRightInfLp_temperedDerivRightInfLp {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hlam : 0 < lam) {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedIntegralRightInfLp μ lam (temperedDerivRightInfLp μ lam u) = u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedIntegralRightInfLp hμ hlam
      (temperedDerivRightInfLp μ lam u),
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu] with ω h1 h2
  rw [h1, h2, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, neg_add_cancel, Complex.cpow_zero, one_mul]

/-- **Proposition 2.1 (Eq. (2.25), `final_submitted.tex:385–399`)**: integer-order reduction in
$L^2(\mathbb{R})$ for left-sided tempered derivatives. For $k \in \mathbb{N}$, $\mu \le k$,
$\lambda > 0$, and $u \in W_\lambda^{\mu, 2}(\mathbb{R})$,
${}_{-\infty}\mathrm{I}_x^{k - \mu, \lambda} u \in W_\lambda^{k, 2}(\mathbb{R})$ and
${}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u =
{}_{-\infty}\mathrm{D}_x^{k, \lambda} ({}_{-\infty}\mathrm{I}_x^{k-\mu, \lambda} u)$. -/
theorem temperedDerivLeftInfLp_eq_nat_comp_integral {k : ℕ} {μ lam : ℝ}
    (hμk : μ ≤ (k : ℝ)) (hlam : 0 < lam) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) :
    MemTemperedSobolev (k : ℝ) lam (temperedIntegralLeftInfLp ((k : ℝ) - μ) lam u) ∧
      temperedDerivLeftInfLp μ lam u =
        temperedDerivLeftInfLp (k : ℝ) lam (temperedIntegralLeftInfLp ((k : ℝ) - μ) lam u) := by
  have hkμ : 0 ≤ (k : ℝ) - μ := sub_nonneg.mpr hμk
  have hmem : MemTemperedSobolev (k : ℝ) lam (temperedIntegralLeftInfLp ((k : ℝ) - μ) lam u) := by
    rw [memTemperedSobolev_iff_angularFourierLp]
    refine MemLp.ae_eq ?_ ((memTemperedSobolev_iff_angularFourierLp u).mp hu)
    filter_upwards [coeFn_angularFourierLp_temperedIntegralLeftInfLp hkμ hlam u] with ω hω
    rw [hω, ← mul_assoc]
    have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [← Complex.cpow_add _ _ hz,
      show ((k : ℝ) : ℂ) + -(((k : ℝ) - μ : ℝ) : ℂ) = (μ : ℂ) by push_cast; ring]
  refine ⟨hmem, ?_⟩
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hmem,
    coeFn_angularFourierLp_temperedIntegralLeftInfLp hkμ hlam u] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz,
    show ((k : ℝ) : ℂ) + -(((k : ℝ) - μ : ℝ) : ℂ) = (μ : ℂ) by push_cast; ring]

/-- **Proposition 2.1 (Eq. (2.25) repaired, `final_submitted.tex:385–399`)**: integer-order
reduction in $L^2(\mathbb{R})$ for right-sided tempered derivatives (repaired with tempered
integral and $(-1)^k (D - \lambda)^k$ symbol $(\lambda - i\omega)^k$). -/
theorem temperedDerivRightInfLp_eq_nat_comp_integral {k : ℕ} {μ lam : ℝ}
    (hμk : μ ≤ (k : ℝ)) (hlam : 0 < lam) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) :
    MemTemperedSobolev (k : ℝ) lam (temperedIntegralRightInfLp ((k : ℝ) - μ) lam u) ∧
      temperedDerivRightInfLp μ lam u =
        temperedDerivRightInfLp (k : ℝ) lam (temperedIntegralRightInfLp ((k : ℝ) - μ) lam u) := by
  have hkμ : 0 ≤ (k : ℝ) - μ := sub_nonneg.mpr hμk
  have hmem : MemTemperedSobolev (k : ℝ) lam (temperedIntegralRightInfLp ((k : ℝ) - μ) lam u) := by
    rw [memTemperedSobolev_iff_angularFourierLp_right hlam]
    refine MemLp.ae_eq ?_ ((memTemperedSobolev_iff_angularFourierLp_right hlam u).mp hu)
    filter_upwards [coeFn_angularFourierLp_temperedIntegralRightInfLp hkμ hlam u] with ω hω
    rw [hω, ← mul_assoc]
    have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [← Complex.cpow_add _ _ hz,
      show ((k : ℝ) : ℂ) + -(((k : ℝ) - μ : ℝ) : ℂ) = (μ : ℂ) by push_cast; ring]
  refine ⟨hmem, ?_⟩
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hmem,
    coeFn_angularFourierLp_temperedIntegralRightInfLp hkμ hlam u] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz,
    show ((k : ℝ) : ℂ) + -(((k : ℝ) - μ : ℝ) : ℂ) = (μ : ℂ) by push_cast; ring]

/-- **Lemma 2.1 (Eq. (2.28), `final_submitted.tex:448–461`)**: semigroup law for left-sided
$L^2(\mathbb{R})$ tempered fractional integrals. -/
theorem temperedIntegralLeftInfLp_comp {μ ν lam : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedIntegralLeftInfLp μ lam (temperedIntegralLeftInfLp ν lam u) =
      temperedIntegralLeftInfLp (μ + ν) lam u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedIntegralLeftInfLp hμ hlam
      (temperedIntegralLeftInfLp ν lam u),
    coeFn_angularFourierLp_temperedIntegralLeftInfLp hν hlam u,
    coeFn_angularFourierLp_temperedIntegralLeftInfLp (add_nonneg hμ hν) hlam u] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add, neg_add]

/-- **Lemma 2.1 (Eq. (2.28), `final_submitted.tex:448–461`)**: semigroup law for right-sided
$L^2(\mathbb{R})$ tempered fractional integrals. -/
theorem temperedIntegralRightInfLp_comp {μ ν lam : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedIntegralRightInfLp μ lam (temperedIntegralRightInfLp ν lam u) =
      temperedIntegralRightInfLp (μ + ν) lam u := by
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedIntegralRightInfLp hμ hlam
      (temperedIntegralRightInfLp ν lam u),
    coeFn_angularFourierLp_temperedIntegralRightInfLp hν hlam u,
    coeFn_angularFourierLp_temperedIntegralRightInfLp (add_nonneg hμ hν) hlam u] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add, neg_add]

/-- **Lemma 2.1 (Eq. (2.29), `final_submitted.tex:448–461`)**: semigroup law for left-sided
$L^2(\mathbb{R})$ tempered fractional derivatives. -/
theorem temperedDerivLeftInfLp_comp {μ ν lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hμν : MemTemperedSobolev (μ + ν) lam u) (hν : MemTemperedSobolev ν lam u) :
    temperedDerivLeftInfLp μ lam (temperedDerivLeftInfLp ν lam u) =
      temperedDerivLeftInfLp (μ + ν) lam u := by
  have hmem : MemTemperedSobolev μ lam (temperedDerivLeftInfLp ν lam u) := by
    rw [memTemperedSobolev_iff_angularFourierLp] at hμν ⊢
    refine MemLp.ae_eq ?_ hμν
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hν] with ω hω
    rw [hω, ← mul_assoc]
    have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add]
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hmem,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hν,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hμν] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add]

/-- **Lemma 2.1 (Eq. (2.29), `final_submitted.tex:448–461`)**: semigroup law for right-sided
$L^2(\mathbb{R})$ tempered fractional derivatives. -/
theorem temperedDerivRightInfLp_comp {μ ν lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hμν : MemTemperedSobolev (μ + ν) lam u) (hν : MemTemperedSobolev ν lam u) :
    temperedDerivRightInfLp μ lam (temperedDerivRightInfLp ν lam u) =
      temperedDerivRightInfLp (μ + ν) lam u := by
  have hmem : MemTemperedSobolev μ lam (temperedDerivRightInfLp ν lam u) := by
    rw [memTemperedSobolev_iff_angularFourierLp_right hlam] at hμν ⊢
    refine MemLp.ae_eq ?_ hμν
    filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hν] with ω hω
    rw [hω, ← mul_assoc]
    have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add]
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hmem,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hν,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hμν] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz, Complex.ofReal_add]

/-- **Lemma 2.1 (Eq. (2.30), `final_submitted.tex:448–461`)**: fractional integration by parts in
$L^2(\mathbb{R}, \mathbb{C})$. For $\lambda > 0$ and $u, v \in W_\lambda^{\mu, 2}(\mathbb{R})$,
$\int_{\mathbb{R}} ({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u)(x) \overline{v(x)}\,dx =
\int_{\mathbb{R}} u(x) \overline{({}_x\mathrm{D}_\infty^{\mu, \lambda} v)(x)}\,dx$. -/
theorem integral_temperedDerivLeftInfLp_mul_conj {μ lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u)
    (hv : MemTemperedSobolev μ lam v) :
    ∫ x : ℝ, temperedDerivLeftInfLp μ lam u x * star (v x) =
      ∫ x : ℝ, u x * star (temperedDerivRightInfLp μ lam v x) := by
  rw [integral_mul_conj_eq_angularFourierLp (temperedDerivLeftInfLp μ lam u) v,
    integral_mul_conj_eq_angularFourierLp u (temperedDerivRightInfLp μ lam v)]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hv] with ω h1 h2
  rw [h1, h2, RCLike.star_def, map_mul]
  have harg : ((lam : ℂ) + Complex.I * (ω : ℂ)).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (Or.inl (by simpa using hlam))
  have hconj : starRingEnd ℂ (((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ)) =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) := by
    have hbase : starRingEnd ℂ ((lam : ℂ) + Complex.I * (ω : ℂ)) =
        (lam : ℂ) - Complex.I * (ω : ℂ) := by apply Complex.ext <;> simp
    have hcp := Complex.cpow_conj ((lam : ℂ) + Complex.I * (ω : ℂ)) (μ : ℂ) harg
    rw [Complex.conj_ofReal, hbase] at hcp; exact hcp.symm
  rw [← RCLike.star_def, RCLike.star_def, hconj]; ring

/-- **Lemma 2.1 (Eq. (2.30), `final_submitted.tex:448–461`)**: dual fractional integration by parts
in $L^2(\mathbb{R}, \mathbb{C})$,
$\int_{\mathbb{R}} ({}_x\mathrm{D}_\infty^{\mu, \lambda} u)(x) \overline{v(x)}\,dx =
\int_{\mathbb{R}} u(x) \overline{({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} v)(x)}\,dx$. -/
theorem integral_temperedDerivRightInfLp_mul_conj {μ lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u)
    (hv : MemTemperedSobolev μ lam v) :
    ∫ x : ℝ, temperedDerivRightInfLp μ lam u x * star (v x) =
      ∫ x : ℝ, u x * star (temperedDerivLeftInfLp μ lam v x) := by
  have h := congrArg star (integral_temperedDerivLeftInfLp_mul_conj hlam hv hu)
  simp_rw [RCLike.star_def, ← integral_conj] at h
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply, mul_comm]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply, mul_comm]

/-- Fractional integration by parts on real $W_\lambda^{\mu, 2}(\mathbb{R})$:
for $\lambda > 0$ and $u, v \in W_\lambda^{\mu, 2}(\mathbb{R}) \cap L^2(\mathbb{R}, \mathbb{R})$,
$\int_{\mathbb{R}} \mathrm{Re}({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u)(x) v(x)\,dx =
\int_{\mathbb{R}} u(x) \mathrm{Re}({}_x\mathrm{D}_\infty^{\mu, \lambda} v)(x)\,dx$. -/
theorem integral_re_temperedDerivLeftInfLp_mul_real {μ lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp u))
    (hv : MemTemperedSobolev μ lam (Complex.ofRealCLM.compLp v)) :
    ∫ x : ℝ, (temperedDerivLeftInfLp μ lam (Complex.ofRealCLM.compLp u) x).re * v x =
      ∫ x : ℝ, u x * (temperedDerivRightInfLp μ lam (Complex.ofRealCLM.compLp v) x).re := by
  have hint := integral_temperedDerivLeftInfLp_mul_conj hlam hu hv
  have hre := congrArg Complex.re hint
  have hstar : ∀ w : Lp ℂ 2 (volume : Measure ℝ),
      MemLp (fun x : ℝ ↦ star ((w : ℝ → ℂ) x)) 2 volume := fun w ↦
    (Lp.memLp w).congr_norm
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
      (.of_forall fun x ↦ by simp [RCLike.star_def])
  have h1 : (∫ x : ℝ, temperedDerivLeftInfLp μ lam (Complex.ofRealCLM.compLp u) x *
      star ((Complex.ofRealCLM.compLp v) x)).re =
      ∫ x : ℝ, (temperedDerivLeftInfLp μ lam (Complex.ofRealCLM.compLp u) x).re * v x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp v] with x hx
      simp [hx, Complex.reCLM_apply]
    · exact (Lp.memLp (temperedDerivLeftInfLp μ lam (Complex.ofRealCLM.compLp u))).integrable_mul
        (hstar (Complex.ofRealCLM.compLp v))
  have h2 : (∫ x : ℝ, (Complex.ofRealCLM.compLp u) x *
      star (temperedDerivRightInfLp μ lam (Complex.ofRealCLM.compLp v) x)).re =
      ∫ x : ℝ, u x * (temperedDerivRightInfLp μ lam (Complex.ofRealCLM.compLp v) x).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
    · refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp u] with x hx
      simp [hx, Complex.reCLM_apply]
    · exact (Lp.memLp (Complex.ofRealCLM.compLp u)).integrable_mul
        (hstar (temperedDerivRightInfLp μ lam (Complex.ofRealCLM.compLp v)))
  rw [← h1, ← h2, hre]

end TemperedSobolevAndDerivatives

end Papers.arxiv_1703_04942
