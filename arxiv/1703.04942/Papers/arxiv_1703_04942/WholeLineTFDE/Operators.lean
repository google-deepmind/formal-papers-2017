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

public import Papers.arxiv_1703_04942.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Whole-Line Tempered Fractional Diffusion Operators, Symbols, and Coercivity

Formalizes the Sabzikar–Meerschaert–Chen tempered fractional diffusion symbols and operators from
Section 1 (`L128–L141`), the whole-line and interval weighted Sobolev spaces and weak bilinear
form from Sections 5.1–5.2 (`L3448–L3584`), and the reflection symmetry at $p = q = 1/2$
(`L3861–L3864`) of Chen–Shen–Wang (`arXiv:1703.04942v1`).

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 1 (`L128–L141`, `\label{temperFDEoriginal}`): `temperedDiffSymbolLeft`,
  `temperedDiffSymbolRight`, `temperedCharacteristicSymbol`,
  `norm_exp_neg_temperedDiffSymbol_le_one`, `norm_temperedCharacteristicSymbol_le_one`,
  `coeFn_angularFourierLp_temperedDiffusionOpLeft`,
  `coeFn_angularFourierLp_temperedDiffusionOpRight`.
* Section 5.1 (`L3448–L3467`, `\label{tempfracdiffuequa}`, `\label{temprelamu1}`,
  `\label{temprelamu2}`): `derivLp`, `temperedDiffusionOpLeft`, `temperedDiffusionOpRight`.
* Section 5.2 (`L3517–L3525`, `L3576–L3584`, `L3861–L3864`, `\label{apq}`):
  `MemWeightedIntervalSobolev`, `weightedIntervalSobolevSeminorm`, `weightedIntervalSobolevNorm`,
  `MemTemperedH`, `temperedHSeminorm`, `temperedHNorm`, `wholeLineBilinearForm`,
  `wholeLineBilinearForm_eq_strong_lt_one`, `wholeLineBilinearForm_eq_strong_one_lt`,
  `wholeLineBilinearForm_accretive_lt_one`, `wholeLineBilinearForm_accretive_one_lt`,
  `wholeLineBilinearForm_accretive`, `wholeLineBilinearForm_dilateNeg`,
  `wholeLineBilinearForm_symmetric_half`, `exists_strictly_pos_wholeLineBilinearForm`.

## Formalization notes

* The unnumbered characteristic-function display in Section 1 (`L129`) writes a uniform minus sign
  for $0 < \mu < 2$, whereas for $1 < \mu < 2$ ($k = 2$) one has
  $\mathrm{Re}\, A_\pm^{\mu, \lambda}(\omega) \le 0$ and Eq. `(1.2)` carries $(-1)^k = +1$.
  `temperedCharacteristicSymbol` restores the $(-1)^k$ factor so contractivity holds on both
  $(0, 1]$ and $[1, 2)$.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Set
open scoped ENNReal InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

/-! ### 1. Sabzikar–Meerschaert–Chen Tempered Fractional Diffusion Symbols -/

private lemma star_add_I_cpow {lam s : ℝ} (hlam : 0 < lam) (ω : ℝ) :
    star (((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (s : ℂ)) =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (s : ℂ) := by
  have harg : ((lam : ℂ) - Complex.I * (ω : ℂ)).arg ≠ Real.pi :=
    Complex.slitPlane_arg_ne_pi (Or.inl (by simpa using hlam))
  rw [RCLike.star_def]
  have hbase : starRingEnd ℂ ((lam : ℂ) - Complex.I * (ω : ℂ)) =
      (lam : ℂ) + Complex.I * (ω : ℂ) := by apply Complex.ext <;> simp
  have hcp := Complex.cpow_conj ((lam : ℂ) - Complex.I * (ω : ℂ)) (s : ℂ) harg
  rw [Complex.conj_ofReal, hbase] at hcp; exact hcp.symm

private lemma star_sub_I_cpow {lam s : ℝ} (hlam : 0 < lam) (ω : ℝ) :
    star (((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (s : ℂ)) =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (s : ℂ) := by
  simpa using congrArg star (star_add_I_cpow (s := s) hlam ω).symm

/-- Left-sided Sabzikar–Meerschaert–Chen tempered fractional diffusion symbol
$A_+^{\mu, \lambda}(\omega)$, equal to $(\lambda + i\omega)^\mu - \lambda^\mu$ for $\mu \le 1$
and $(\lambda + i\omega)^\mu - \lambda^\mu - i\omega \mu \lambda^{\mu - 1}$ for $\mu > 1$. -/
def temperedDiffSymbolLeft (μ lam ω : ℝ) : ℂ :=
  if μ ≤ 1 then ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)
  else ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) -
    Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `temperedDiffSymbolLeft`. -/
theorem temperedDiffSymbolLeft_def :
    temperedDiffSymbolLeft = fun (μ lam ω : ℝ) ↦
      if μ ≤ 1 then ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)
      else ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) -
        Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) := by rfl

/-- Right-sided Sabzikar–Meerschaert–Chen tempered fractional diffusion symbol
$A_-^{\mu, \lambda}(\omega)$, equal to $(\lambda - i\omega)^\mu - \lambda^\mu$ for $\mu \le 1$
and $(\lambda - i\omega)^\mu - \lambda^\mu + i\omega \mu \lambda^{\mu - 1}$ for $\mu > 1$. -/
def temperedDiffSymbolRight (μ lam ω : ℝ) : ℂ :=
  if μ ≤ 1 then ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)
  else ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) +
    Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ)

/-- Unapplied definitional unfolding of `temperedDiffSymbolRight`. -/
theorem temperedDiffSymbolRight_def :
    temperedDiffSymbolRight = fun (μ lam ω : ℝ) ↦
      if μ ≤ 1 then ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)
      else ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) +
        Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) := by rfl

/-- Sub-ballistic ($\mu \le 1$) branch of `temperedDiffSymbolLeft`. -/
@[simp, grind =] theorem temperedDiffSymbolLeft_of_le_one {μ : ℝ} (hμ : μ ≤ 1) (lam ω : ℝ) :
    temperedDiffSymbolLeft μ lam ω =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) := by
  rw [temperedDiffSymbolLeft]; split_ifs; rfl

/-- Super-diffusive ($\mu > 1$) branch of `temperedDiffSymbolLeft`. -/
@[simp, grind =] theorem temperedDiffSymbolLeft_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam ω : ℝ) :
    temperedDiffSymbolLeft μ lam ω =
      ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) -
        Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) := by
  rw [temperedDiffSymbolLeft]; split_ifs with h; exacts [absurd hμ (not_lt.mpr h), rfl]

/-- Sub-ballistic ($\mu \le 1$) branch of `temperedDiffSymbolRight`. -/
@[simp, grind =] theorem temperedDiffSymbolRight_of_le_one {μ : ℝ} (hμ : μ ≤ 1) (lam ω : ℝ) :
    temperedDiffSymbolRight μ lam ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) := by
  rw [temperedDiffSymbolRight]; split_ifs; rfl

/-- Super-diffusive ($\mu > 1$) branch of `temperedDiffSymbolRight`. -/
@[simp, grind =] theorem temperedDiffSymbolRight_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam ω : ℝ) :
    temperedDiffSymbolRight μ lam ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) +
        Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) := by
  rw [temperedDiffSymbolRight]; split_ifs with h; exacts [absurd hμ (not_lt.mpr h), rfl]

/-- Frequency-reflection duality $A_-^{\mu, \lambda}(\omega) = A_+^{\mu, \lambda}(-\omega)$. -/
theorem temperedDiffSymbolRight_eq_left_neg (μ lam ω : ℝ) :
    temperedDiffSymbolRight μ lam ω = temperedDiffSymbolLeft μ lam (-ω) := by
  by_cases hμ : μ ≤ 1
  · simp only [temperedDiffSymbolRight_of_le_one hμ, temperedDiffSymbolLeft_of_le_one hμ,
      Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
  · simp only [temperedDiffSymbolRight_of_one_lt (not_le.mp hμ),
      temperedDiffSymbolLeft_of_one_lt (not_le.mp hμ), Complex.ofReal_neg, mul_neg,
      sub_eq_add_neg]; ring

/-- Conjugate symmetry $A_-^{\mu, \lambda}(\omega) = \overline{A_+^{\mu, \lambda}(\omega)}$
($\lambda > 0$). -/
theorem temperedDiffSymbolRight_eq_star {μ lam : ℝ} (hlam : 0 < lam) (ω : ℝ) :
    temperedDiffSymbolRight μ lam ω = star (temperedDiffSymbolLeft μ lam ω) := by
  by_cases hμ : μ ≤ 1
  · rw [temperedDiffSymbolRight_of_le_one hμ, temperedDiffSymbolLeft_of_le_one hμ, star_sub,
      star_add_I_cpow hlam, RCLike.star_def, Complex.conj_ofReal]
  · rw [temperedDiffSymbolRight_of_one_lt (not_le.mp hμ),
      temperedDiffSymbolLeft_of_one_lt (not_le.mp hμ), star_sub, star_sub, star_add_I_cpow hlam]
    simp only [RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Vanishing of $A_+^{\mu, \lambda}(0)$ for $\lambda \ge 0$. -/
@[simp] theorem temperedDiffSymbolLeft_zero_freq {μ lam : ℝ} (hlam : 0 ≤ lam) :
    temperedDiffSymbolLeft μ lam 0 = 0 := by
  by_cases hμ : μ ≤ 1 <;>
    simp [hμ, not_le.mp, Complex.ofReal_cpow hlam]

/-- Vanishing of $A_-^{\mu, \lambda}(0)$ for $\lambda \ge 0$. -/
@[simp] theorem temperedDiffSymbolRight_zero_freq {μ lam : ℝ} (hlam : 0 ≤ lam) :
    temperedDiffSymbolRight μ lam 0 = 0 := by
  rw [temperedDiffSymbolRight_eq_left_neg, neg_zero, temperedDiffSymbolLeft_zero_freq hlam]

/-- Equality $\mathrm{Re}\,A_-^{\mu, \lambda}(\omega) = \mathrm{Re}\,A_+^{\mu, \lambda}(\omega)$
for $\lambda > 0$. -/
theorem re_temperedDiffSymbolRight {μ lam : ℝ} (hlam : 0 < lam) (ω : ℝ) :
    (temperedDiffSymbolRight μ lam ω).re = (temperedDiffSymbolLeft μ lam ω).re := by
  rw [temperedDiffSymbolRight_eq_star hlam, RCLike.star_def, Complex.conj_re]

private lemma hasDerivAt_log_cos_sub_mul_log_cos {μ t : ℝ}
    (ht : Real.cos t ≠ 0) (hμt : Real.cos (μ * t) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.cos (μ * s)) - μ * Real.log (Real.cos s))
      (μ * (Real.tan t - Real.tan (μ * t))) t := by
  have hd_inner : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
    simpa using (hasDerivAt_id t).const_mul μ
  refine ((hd_inner.cos.log hμt).sub
    (((Real.hasDerivAt_cos t).log ht).const_mul μ)).congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]; field_simp [ht, hμt]; ring

private lemma continuousOn_log_cos_sub {μ φ : ℝ}
    (hpos : ∀ s ∈ Icc 0 φ, 0 < Real.cos s ∧ 0 < Real.cos (μ * s)) :
    ContinuousOn (fun s ↦ Real.log (Real.cos (μ * s)) - μ * Real.log (Real.cos s)) (Icc 0 φ) :=
  (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).log
    fun s hs ↦ (hpos s hs).2.ne').sub
    (continuousOn_const.mul (Real.continuous_cos.continuousOn.log fun s hs ↦ (hpos s hs).1.ne'))

private lemma cos_rpow_lt_cos_mul {μ φ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hφ0 : 0 < φ) (hφ_pi : φ < Real.pi / 2) :
    (Real.cos φ) ^ μ < Real.cos (μ * φ) := by
  let g : ℝ → ℝ := fun s ↦ Real.log (Real.cos (μ * s)) - μ * Real.log (Real.cos s)
  have hcos_pos : ∀ s ∈ Icc 0 φ, 0 < Real.cos s ∧ 0 < Real.cos (μ * s) := fun s hs ↦
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], lt_of_le_of_lt hs.2 hφ_pi⟩,
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg hμ0.le hs.1],
        lt_of_le_of_lt (by nlinarith [hs.1] : μ * s ≤ s) (lt_of_le_of_lt hs.2 hφ_pi)⟩⟩
  have hmono : StrictMonoOn g (Icc 0 φ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 φ) (continuousOn_log_cos_sub hcos_pos) ?_
    rw [interior_Icc]; intro s hs
    obtain ⟨hc1, hc2⟩ := hcos_pos s (Ioo_subset_Icc_self hs)
    rw [(hasDerivAt_log_cos_sub_mul_log_cos hc1.ne' hc2.ne').deriv]
    have hμs_lt : μ * s < s := by nlinarith [hs.1]
    exact mul_pos hμ0 (sub_pos.mpr (Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos, mul_pos hμ0 hs.1], hμs_lt.trans (hs.2.trans hφ_pi)⟩
      ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans hφ_pi⟩ hμs_lt))
  have hgφ : 0 < g φ := (show g 0 = 0 by simp [g]) ▸
    hmono (left_mem_Icc.mpr hφ0.le) (right_mem_Icc.mpr hφ0.le) hφ0
  obtain ⟨hc1, hc2⟩ := hcos_pos φ (right_mem_Icc.mpr hφ0.le)
  dsimp only [g] at hgφ; rw [← Real.log_rpow hc1, sub_pos] at hgφ
  exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hc1 μ) hc2).mp hgφ

private lemma cos_mul_lt_cos_rpow {μ φ : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < 2)
    (hφ0 : 0 < φ) (hφ_pi : φ < Real.pi / 2) :
    Real.cos (μ * φ) < (Real.cos φ) ^ μ := by
  have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ_pi⟩
  by_cases hμφ : μ * φ < Real.pi / 2
  · let g : ℝ → ℝ := fun s ↦ Real.log (Real.cos (μ * s)) - μ * Real.log (Real.cos s)
    have hcos_pos : ∀ s ∈ Icc 0 φ, 0 < Real.cos s ∧ 0 < Real.cos (μ * s) := fun s hs ↦
      ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], lt_of_le_of_lt hs.2 hφ_pi⟩,
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_nonneg (by linarith : 0 ≤ μ) hs.1],
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs.2 (by linarith)) hμφ⟩⟩
    have hanti : StrictAntiOn g (Icc 0 φ) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 φ) (continuousOn_log_cos_sub hcos_pos) ?_
      rw [interior_Icc]; intro s hs
      obtain ⟨hc1, hc2⟩ := hcos_pos s (Ioo_subset_Icc_self hs)
      rw [(hasDerivAt_log_cos_sub_mul_log_cos hc1.ne' hc2.ne').deriv]
      have hs_lt : s < μ * s := by nlinarith [hs.1]
      exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr (Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos, hs.1], hs.2.trans hφ_pi⟩
        ⟨by linarith [Real.pi_pos, hs.1, hs_lt],
          (mul_lt_mul_of_pos_left hs.2 (by linarith)).trans hμφ⟩ hs_lt))
    have hgφ : g φ < 0 := (show g 0 = 0 by simp [g]) ▸
      hanti (left_mem_Icc.mpr hφ0.le) (right_mem_Icc.mpr hφ0.le) hφ0
    obtain ⟨_, hc2⟩ := hcos_pos φ (right_mem_Icc.mpr hφ0.le)
    dsimp only [g] at hgφ; rw [← Real.log_rpow hcφ, sub_neg] at hgφ
    exact (Real.log_lt_log_iff hc2 (Real.rpow_pos_of_pos hcφ μ)).mp hgφ
  · exact (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hμφ)
      (by nlinarith [Real.pi_pos])).trans_lt (Real.rpow_pos_of_pos hcφ μ)

private lemma tempered_base_arg_props {lam ω : ℝ} (hlam : 0 < lam) (hω : ω ≠ 0) :
    0 < ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ∧
      0 < |((lam : ℂ) + Complex.I * (ω : ℂ)).arg| ∧
      |((lam : ℂ) + Complex.I * (ω : ℂ)).arg| < Real.pi / 2 := by
  set z : ℂ := (lam : ℂ) + Complex.I * (ω : ℂ)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this; linarith
  have harg_ne : z.arg ≠ 0 := fun h0 ↦ hω <| by
    have hsin := Complex.norm_mul_sin_arg z
    rw [h0, Real.sin_zero, mul_zero] at hsin; simpa [z] using hsin.symm
  exact ⟨norm_pos_iff.mpr hz_ne, abs_pos.mpr harg_ne,
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z]; linarith))⟩

/-- Polar-angle representation of $\mathrm{Re}\,A_+^{\mu, \lambda}(\omega)$ for $\mu \ge 0$ and
$\lambda > 0$. -/
theorem re_temperedDiffSymbolLeft_eq {μ lam : ℝ} (hμ : 0 ≤ μ) (hlam : 0 < lam) (ω : ℝ) :
    (temperedDiffSymbolLeft μ lam ω).re =
      ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ μ *
        (Real.cos (μ * |((lam : ℂ) + Complex.I * (ω : ℂ)).arg|) -
          (Real.cos |((lam : ℂ) + Complex.I * (ω : ℂ)).arg|) ^ μ) := by
  set z : ℂ := (lam : ℂ) + Complex.I * (ω : ℂ)
  have hz_re : z.re = lam := by simp [z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this; linarith
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have harg_lt : |z.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
  have hcos_pos : 0 < Real.cos |z.arg| :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg z.arg, Real.pi_pos], harg_lt⟩
  have hcpow_re : (z ^ (μ : ℂ)).re = ‖z‖ ^ μ * Real.cos (μ * |z.arg|) := by
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
    have hre_log : (Complex.log z * (μ : ℂ)).re = Real.log ‖z‖ * μ := by simp [Complex.log_re]
    have him_log : (Complex.log z * (μ : ℂ)).im = z.arg * μ := by simp [Complex.log_im]
    rw [hre_log, him_log, ← Real.rpow_def_of_pos hnorm_pos]
    congr 1; rw [← Real.cos_abs (z.arg * μ), abs_mul, abs_of_nonneg hμ, mul_comm]
  have hlam_pow : lam ^ μ = ‖z‖ ^ μ * (Real.cos |z.arg|) ^ μ := by
    conv_lhs => rw [← hz_re, ← Complex.norm_mul_cos_arg z, ← Real.cos_abs]
    exact Real.mul_rpow hnorm_pos.le hcos_pos.le
  by_cases h1 : μ ≤ 1
  · rw [temperedDiffSymbolLeft_of_le_one h1]
    change (z ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ)).re = _
    rw [Complex.sub_re, Complex.ofReal_re, hcpow_re, hlam_pow, mul_sub]
  · rw [temperedDiffSymbolLeft_of_one_lt (not_le.mp h1)]
    change (z ^ (μ : ℂ) - ((lam ^ μ : ℝ) : ℂ) -
      Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ)).re = _
    have him0 : (Complex.I * (ω : ℂ) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ)).re = 0 := by simp
    rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, him0, sub_zero,
      hcpow_re, hlam_pow, mul_sub]

/-- Strict Fourier symbol positivity $\mathrm{Re}\,A_+^{\mu, \lambda}(\omega) > 0$ for
$0 < \mu < 1$, $\lambda > 0$, and $\omega \ne 0$. -/
theorem re_temperedDiffSymbolLeft_pos {μ lam ω : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hω : ω ≠ 0) : 0 < (temperedDiffSymbolLeft μ lam ω).re := by
  obtain ⟨hn, ha0, ha1⟩ := tempered_base_arg_props hlam hω
  rw [re_temperedDiffSymbolLeft_eq hμ0.le hlam ω]
  exact mul_pos (Real.rpow_pos_of_pos hn μ) (sub_pos.mpr (cos_rpow_lt_cos_mul hμ0 hμ1 ha0 ha1))

/-- Strict right-sided symbol positivity for $0 < \mu < 1$, $\lambda > 0$, $\omega \ne 0$. -/
theorem re_temperedDiffSymbolRight_pos {μ lam ω : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hlam : 0 < lam) (hω : ω ≠ 0) : 0 < (temperedDiffSymbolRight μ lam ω).re := by
  rw [re_temperedDiffSymbolRight hlam]; exact re_temperedDiffSymbolLeft_pos hμ0 hμ1 hlam hω

/-- Nonnegativity $\mathrm{Re}\,A_+^{\mu, \lambda}(\omega) \ge 0$ for $0 \le \mu \le 1$,
$\lambda > 0$. -/
theorem re_temperedDiffSymbolLeft_nonneg {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hlam : 0 < lam) (ω : ℝ) : 0 ≤ (temperedDiffSymbolLeft μ lam ω).re := by
  rcases eq_or_lt_of_le hμ0 with rfl | hμ0'; · simp
  rcases eq_or_lt_of_le hμ1 with rfl | hμ1'; · simp
  by_cases hω : ω = 0
  · subst hω; simp [temperedDiffSymbolLeft_zero_freq hlam.le]
  · exact (re_temperedDiffSymbolLeft_pos hμ0' hμ1' hlam hω).le

/-- Nonnegativity $\mathrm{Re}\,A_-^{\mu, \lambda}(\omega) \ge 0$ for $0 \le \mu \le 1$,
$\lambda > 0$. -/
theorem re_temperedDiffSymbolRight_nonneg {μ lam : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hlam : 0 < lam) (ω : ℝ) : 0 ≤ (temperedDiffSymbolRight μ lam ω).re := by
  rw [re_temperedDiffSymbolRight hlam]; exact re_temperedDiffSymbolLeft_nonneg hμ0 hμ1 hlam ω

/-- Strict Fourier symbol negativity $\mathrm{Re}\,A_+^{\mu, \lambda}(\omega) < 0$ for
$1 < \mu < 2$, $\lambda > 0$, and $\omega \ne 0$. -/
theorem re_temperedDiffSymbolLeft_neg {μ lam ω : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < 2)
    (hlam : 0 < lam) (hω : ω ≠ 0) : (temperedDiffSymbolLeft μ lam ω).re < 0 := by
  obtain ⟨hn, ha0, ha1⟩ := tempered_base_arg_props hlam hω
  rw [re_temperedDiffSymbolLeft_eq (by linarith) hlam ω]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hn μ)
    (sub_neg.mpr (cos_mul_lt_cos_rpow hμ1 hμ2 ha0 ha1))

/-- Strict right-sided symbol negativity for $1 < \mu < 2$, $\lambda > 0$, $\omega \ne 0$. -/
theorem re_temperedDiffSymbolRight_neg {μ lam ω : ℝ} (hμ1 : 1 < μ) (hμ2 : μ < 2)
    (hlam : 0 < lam) (hω : ω ≠ 0) : (temperedDiffSymbolRight μ lam ω).re < 0 := by
  rw [re_temperedDiffSymbolRight hlam]; exact re_temperedDiffSymbolLeft_neg hμ1 hμ2 hlam hω

/-- Nonpositivity $\mathrm{Re}\,A_+^{\mu, \lambda}(\omega) \le 0$ for $1 \le \mu < 2$,
$\lambda > 0$. -/
theorem re_temperedDiffSymbolLeft_nonpos {μ lam : ℝ} (hμ1 : 1 ≤ μ) (hμ2 : μ < 2)
    (hlam : 0 < lam) (ω : ℝ) : (temperedDiffSymbolLeft μ lam ω).re ≤ 0 := by
  rcases eq_or_lt_of_le hμ1 with rfl | hμ1'; · simp
  by_cases hω : ω = 0
  · subst hω; simp [temperedDiffSymbolLeft_zero_freq hlam.le]
  · exact (re_temperedDiffSymbolLeft_neg hμ1' hμ2 hlam hω).le

/-- Nonpositivity $\mathrm{Re}\,A_-^{\mu, \lambda}(\omega) \le 0$ for $1 \le \mu < 2$,
$\lambda > 0$. -/
theorem re_temperedDiffSymbolRight_nonpos {μ lam : ℝ} (hμ1 : 1 ≤ μ) (hμ2 : μ < 2)
    (hlam : 0 < lam) (ω : ℝ) : (temperedDiffSymbolRight μ lam ω).re ≤ 0 := by
  rw [re_temperedDiffSymbolRight hlam]; exact re_temperedDiffSymbolLeft_nonpos hμ1 hμ2 hlam ω

private lemma convex_comb_pos {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < p * a + q * b := by
  by_cases hp0 : 0 < p
  · exact add_pos_of_pos_of_nonneg (mul_pos hp0 ha) (mul_nonneg hq hb.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp ha.le) (mul_pos (by linarith) hb)

/-- Characteristic-function / fundamental-solution Fourier symbol
$\exp\big((-1)^k [p A_+^{\mu, \lambda}(\omega) + q A_-^{\mu, \lambda}(\omega)] D t\big)$
for the whole-line tempered fractional diffusion equation of order $\mu \in (k - 1, k)$. -/
def temperedCharacteristicSymbol (k : ℕ) (μ lam p q D t ω : ℝ) : ℂ :=
  Complex.exp (((-1 : ℂ) ^ k) *
    ((p : ℂ) * temperedDiffSymbolLeft μ lam ω + (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
    (D : ℂ) * (t : ℂ))

/-- Unapplied definitional unfolding of `temperedCharacteristicSymbol`. -/
theorem temperedCharacteristicSymbol_def :
    temperedCharacteristicSymbol = fun (k : ℕ) (μ lam p q D t ω : ℝ) ↦
      Complex.exp (((-1 : ℂ) ^ k) *
        ((p : ℂ) * temperedDiffSymbolLeft μ lam ω + (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
        (D : ℂ) * (t : ℂ)) := by rfl

/-- Applied evaluation of `temperedCharacteristicSymbol`. -/
@[simp, grind =]
theorem temperedCharacteristicSymbol_apply (k : ℕ) (μ lam p q D t ω : ℝ) :
    temperedCharacteristicSymbol k μ lam p q D t ω =
      Complex.exp (((-1 : ℂ) ^ k) *
        ((p : ℂ) * temperedDiffSymbolLeft μ lam ω + (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
        (D : ℂ) * (t : ℂ)) := by rfl

/-- Contractivity of $\exp(-[p A_+^{\mu, \lambda}(\omega) + q A_-^{\mu, \lambda}(\omega)] D t)$
in the sub-ballistic regime $0 \le \mu \le 1$ ($k = 1$). -/
theorem norm_exp_neg_temperedDiffSymbol_le_one {μ lam p q D t : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) (ht : 0 ≤ t) (ω : ℝ) :
    ‖Complex.exp (-((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * (D : ℂ) * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * (D : ℂ) * (t : ℂ)).re =
      -(p * (temperedDiffSymbolLeft μ lam ω).re +
        q * (temperedDiffSymbolRight μ lam ω).re) * D * t := by simp [mul_assoc]
  rw [hre]
  have hsum := add_nonneg (mul_nonneg hp (re_temperedDiffSymbolLeft_nonneg hμ0 hμ1 hlam ω))
    (mul_nonneg hq (re_temperedDiffSymbolRight_nonneg hμ0 hμ1 hlam ω))
  nlinarith [mul_nonneg (mul_nonneg hsum hD) ht]

/-- Strict high-frequency damping of $\exp(-[p A_+^{\mu, \lambda}(\omega) +
q A_-^{\mu, \lambda}(\omega)] D t)$ for $0 < \mu < 1$, $p, q \ge 0$, $p + q = 1$,
$D > 0$, $t > 0$, and $\omega \ne 0$. -/
theorem norm_exp_neg_temperedDiffSymbol_lt_one {μ lam p q D t ω : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hD : 0 < D) (ht : 0 < t) (hω : ω ≠ 0) :
    ‖Complex.exp (-((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * (D : ℂ) * (t : ℂ))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (-((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * (D : ℂ) * (t : ℂ)).re =
      -(p * (temperedDiffSymbolLeft μ lam ω).re +
        q * (temperedDiffSymbolRight μ lam ω).re) * D * t := by simp [mul_assoc]
  rw [hre]
  have hsum := convex_comb_pos hp hq hpq (re_temperedDiffSymbolLeft_pos hμ0 hμ1 hlam hω)
    (re_temperedDiffSymbolRight_pos hμ0 hμ1 hlam hω)
  linarith [mul_pos (mul_pos hsum hD) ht]

/-- Unified contractivity $\|\mathscr{F}[p](\omega, t)\| \le 1$ of
`temperedCharacteristicSymbol` across both regimes ($k = 1$ with $0 \le \mu \le 1$, and
$k = 2$ with $1 \le \mu < 2$). -/
theorem norm_temperedCharacteristicSymbol_le_one {k : ℕ} {μ lam p q D t : ℝ}
    (hkμ : (k = 1 ∧ 0 ≤ μ ∧ μ ≤ 1) ∨ (k = 2 ∧ 1 ≤ μ ∧ μ < 2)) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hD : 0 ≤ D) (ht : 0 ≤ t) (ω : ℝ) :
    ‖temperedCharacteristicSymbol k μ lam p q D t ω‖ ≤ 1 := by
  rcases hkμ with ⟨rfl, hμ0, hμ1⟩ | ⟨rfl, hμ1, hμ2⟩
  · simpa [temperedCharacteristicSymbol_apply] using
      norm_exp_neg_temperedDiffSymbol_le_one hμ0 hμ1 hlam hp hq hD ht ω
  · rw [temperedCharacteristicSymbol_apply, Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (((-1 : ℂ) ^ 2) * ((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
          (q : ℂ) * temperedDiffSymbolRight μ lam ω) * (D : ℂ) * (t : ℂ)).re =
        (p * (temperedDiffSymbolLeft μ lam ω).re +
          q * (temperedDiffSymbolRight μ lam ω).re) * D * t := by simp [mul_assoc]
    rw [hre]
    have hsum := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp (re_temperedDiffSymbolLeft_nonpos hμ1 hμ2 hlam ω))
      (mul_nonpos_of_nonneg_of_nonpos hq (re_temperedDiffSymbolRight_nonpos hμ1 hμ2 hlam ω))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsum hD) ht

/-! ### 2. Whole-Line Tempered Diffusion Operators on $W_\lambda^{\mu, 2}(\mathbb{R})$ -/

/-- Unitary coordinate-reflection $(D_{-1} u)(x) = u(-x)$ on $L^2(\mathbb{R}, \mathbb{C})$. -/
def dilateNeg : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)

/-- Definitional unfolding of `dilateNeg`. -/
theorem dilateNeg_def :
    dilateNeg = Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) := by rfl

/-- Pointwise a.e. action of `dilateNeg`. -/
theorem coeFn_dilateNeg (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(dilateNeg u) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (u : ℝ → ℂ) (-x) := by
  rw [dilateNeg_def]; exact coeFn_dilate_neg u

/-- `dilateNeg` is an involution on $L^2(\mathbb{R}, \mathbb{C})$. -/
@[simp, grind =] theorem dilateNeg_dilateNeg (u : Lp ℂ 2 (volume : Measure ℝ)) :
    dilateNeg (dilateNeg u) = u := by
  apply Lp.ext
  have h2 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_dilateNeg u)
  filter_upwards [coeFn_dilateNeg (dilateNeg u), h2] with x hx1 hx2
  dsimp only [Function.comp_apply] at hx2; rw [hx1, hx2, neg_neg]

/-- `angularFourierLp` commutes with `dilateNeg`. -/
theorem angularFourierLp_dilateNeg (u : Lp ℂ 2 (volume : Measure ℝ)) :
    angularFourierLp (dilateNeg u) = dilateNeg (angularFourierLp u) := by
  rw [dilateNeg_def]; exact angularFourierLp_dilate_neg u

/-- `dilateNeg` preserves the $L^2(\mathbb{R}, \mathbb{C})$ inner-product integral. -/
theorem integral_dilateNeg_mul_conj (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, dilateNeg u x * star (dilateNeg v x) = ∫ x : ℝ, u x * star (v x) := by
  have hL : ∀ f g : Lp ℂ 2 (volume : Measure ℝ), ⟪g, f⟫_ℂ = ∫ x : ℝ, f x * star (g x) :=
    fun f g ↦ by
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm])
  rw [← hL, ← hL, dilateNeg.inner_map_map]

/-- Monotonicity of $W_\lambda^{\mu, 2}(\mathbb{R})$ in the differentiability order:
for $s \le r$ and $\lambda > 0$, $W_\lambda^{r, 2}(\mathbb{R}) \subseteq
W_\lambda^{s, 2}(\mathbb{R})$. -/
theorem MemTemperedSobolev.mono {s r lam : ℝ} (hsr : s ≤ r) (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev r lam u) :
    MemTemperedSobolev s lam u := by
  rw [memTemperedSobolev_iff_integrable hlam] at hu ⊢
  have hcont : Continuous (fun ω : ℝ ↦ (lam ^ 2 + ω ^ 2) ^ s) :=
    Continuous.rpow_const (by fun_prop) fun ω ↦ Or.inl (by positivity)
  refine (hu.const_mul ((lam ^ 2) ^ (s - r))).mono'
    (hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (angularFourierLp u)).norm.pow 2))
    (.of_forall fun ω ↦ ?_)
  have hpos_base : 0 < lam ^ 2 + ω ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hrpow : (lam ^ 2 + ω ^ 2) ^ s ≤ (lam ^ 2) ^ (s - r) * (lam ^ 2 + ω ^ 2) ^ r := by
    rw [show (lam ^ 2 + ω ^ 2) ^ s = (lam ^ 2 + ω ^ 2) ^ (s - r) * (lam ^ 2 + ω ^ 2) ^ r by
      rw [← Real.rpow_add hpos_base, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hlam)
        (le_add_of_nonneg_right (sq_nonneg ω)) (sub_nonpos.mpr hsr))
      (Real.rpow_nonneg hpos_base.le r)
  calc (lam ^ 2 + ω ^ 2) ^ s * ‖angularFourierLp u ω‖ ^ 2
      ≤ ((lam ^ 2) ^ (s - r) * (lam ^ 2 + ω ^ 2) ^ r) * ‖angularFourierLp u ω‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrpow (sq_nonneg _)
    _ = (lam ^ 2) ^ (s - r) * ((lam ^ 2 + ω ^ 2) ^ r * ‖angularFourierLp u ω‖ ^ 2) := by ring

/-- Order-zero tempered Sobolev membership holds for $u \in L^2(\mathbb{R})$ ($\lambda > 0$). -/
theorem memTemperedSobolev_zero {lam : ℝ} (hlam : 0 < lam) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev 0 lam u := by
  rw [memTemperedSobolev_iff_integrable hlam]
  simpa using (Lp.memLp (angularFourierLp u)).integrable_norm_pow (by norm_num)

/-- Reflection invariance of $W_\lambda^{\mu, 2}(\mathbb{R})$ under `dilateNeg`. -/
theorem memTemperedSobolev_dilateNeg_iff {μ lam : ℝ} (hlam : 0 < lam)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    MemTemperedSobolev μ lam (dilateNeg u) ↔ MemTemperedSobolev μ lam u := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (temperedDerivRightInfLp_eq_dilate_neg hlam h).1
    rwa [← dilateNeg_def, dilateNeg_dilateNeg] at h'
  · rw [dilateNeg_def]; exact (temperedDerivRightInfLp_eq_dilate_neg hlam h).1

/-- Reflection duality ${}_{-\infty}\mathrm{D}_x^{\mu, \lambda} (D_{-1} u) =
D_{-1} ({}_x\mathrm{D}_\infty^{\mu, \lambda} u)$. -/
theorem temperedDerivLeftInfLp_dilateNeg {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedDerivLeftInfLp μ lam (dilateNeg u) = dilateNeg (temperedDerivRightInfLp μ lam u) := by
  have h := (temperedDerivRightInfLp_eq_dilate_neg hlam hu).2
  rw [← dilateNeg_def] at h; rw [h, dilateNeg_dilateNeg]

/-- Reflection duality ${}_x\mathrm{D}_\infty^{\mu, \lambda} (D_{-1} u) =
D_{-1} ({}_{-\infty}\mathrm{D}_x^{\mu, \lambda} u)$. -/
theorem temperedDerivRightInfLp_dilateNeg {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedDerivRightInfLp μ lam (dilateNeg u) = dilateNeg (temperedDerivLeftInfLp μ lam u) := by
  have h := (temperedDerivRightInfLp_eq_dilate_neg hlam
    ((memTemperedSobolev_dilateNeg_iff hlam u).mpr hu)).2
  rw [← dilateNeg_def] at h; rw [h, dilateNeg_dilateNeg]

/-- First-order $L^2(\mathbb{R}, \mathbb{C})$ spatial derivative operator
$\partial_x u = {}_{-\infty}\mathrm{D}_x^{1, \lambda} u - \lambda u$ on
$W_\lambda^{1, 2}(\mathbb{R})$. -/
def derivLp (lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u

/-- Unapplied definitional unfolding of `derivLp`. -/
theorem derivLp_def :
    derivLp = fun (lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) ↦
      temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u := by rfl

/-- Applied evaluation of `derivLp`. -/
@[simp, grind =] theorem derivLp_apply (lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    derivLp lam u = temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u := by rfl

private lemma coeFn_angularFourierLp_sub_smul (a u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℂ) :
    (⇑(angularFourierLp (a - c • u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ angularFourierLp a ω - c * angularFourierLp u ω := by
  rw [map_sub, map_smul]
  filter_upwards [Lp.coeFn_sub (angularFourierLp a) (c • angularFourierLp u),
    Lp.coeFn_smul c (angularFourierLp u)] with ω h1 h2
  rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]

/-- Angular-Fourier multiplier formula $\mathscr{F}[\partial_x u](\omega) =
i\omega \mathscr{F}[u](\omega)$ a.e. on $W_\lambda^{1, 2}(\mathbb{R})$. -/
theorem coeFn_angularFourierLp_derivLp {lam : ℝ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev 1 lam u) :
    (⇑(angularFourierLp (derivLp lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ Complex.I * (ω : ℂ) * angularFourierLp u ω := by
  rw [derivLp_apply]
  filter_upwards [coeFn_angularFourierLp_sub_smul (temperedDerivLeftInfLp 1 lam u) u (lam : ℂ),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu] with ω h1 h2
  rw [h1, h2, Complex.ofReal_one, Complex.cpow_one]; ring

/-- Coincidence of `derivLp` with `SchwartzMap.derivCLM` on Schwartz functions `𝓢(ℝ, ℂ)`. -/
theorem derivLp_schwartz {lam : ℝ} (hlam : 0 < lam) (g : 𝓢(ℝ, ℂ)) :
    derivLp lam (g.toLp 2 volume) = (SchwartzMap.derivCLM ℂ ℂ g).toLp 2 volume := by
  rw [derivLp_apply]
  have hnat := temperedDerivLeftInfLp_nat_schwartz (k := 1) hlam g
  rw [Nat.cast_one, pow_one] at hnat
  have hadd : temperedDiffLeftCLM lam g = SchwartzMap.derivCLM ℂ ℂ g + (lam : ℂ) • g := by
    ext x; simp [temperedDiffLeftCLM_apply]
  rw [hnat, hadd]
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (SchwartzMap.derivCLM ℂ ℂ g + (lam : ℂ) • g) -
      (lam : ℂ) • SchwartzMap.toLpCLM ℂ ℂ 2 volume g =
    SchwartzMap.toLpCLM ℂ ℂ 2 volume (SchwartzMap.derivCLM ℂ ℂ g)
  rw [map_add, map_smul, add_sub_cancel_right]

/-- Right-sided representation $\partial_x u = \lambda u - {}_x\mathrm{D}_\infty^{1, \lambda} u$
on $W_\lambda^{1, 2}(\mathbb{R})$. -/
theorem derivLp_eq_sub_temperedDerivRightInfLp {lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u) :
    derivLp lam u = (lam : ℂ) • u - temperedDerivRightInfLp 1 lam u := by
  apply angularFourierLp.injective; apply Lp.ext; rw [map_sub, map_smul]
  filter_upwards [coeFn_angularFourierLp_derivLp hu,
    Lp.coeFn_sub ((lam : ℂ) • angularFourierLp u)
      (angularFourierLp (temperedDerivRightInfLp 1 lam u)),
    Lp.coeFn_smul (lam : ℂ) (angularFourierLp u),
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu] with ω h1 h2 h3 h4
  rw [h1, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, Complex.ofReal_one,
    Complex.cpow_one]; ring

/-- Oddness of `derivLp` under spatial reflection:
$\partial_x (D_{-1} u) = - D_{-1} (\partial_x u)$. -/
theorem derivLp_dilateNeg {lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u) :
    derivLp lam (dilateNeg u) = -dilateNeg (derivLp lam u) := by
  rw [derivLp_apply, temperedDerivLeftInfLp_dilateNeg hlam hu,
    derivLp_eq_sub_temperedDerivRightInfLp hlam hu, map_sub, map_smul, neg_sub]

/-- Skew-symmetry $(\partial_x u, v) = -(u, \partial_x v)$ on $W_\lambda^{1, 2}(\mathbb{R})$. -/
theorem integral_derivLp_mul_conj {lam : ℝ} {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev 1 lam u) (hv : MemTemperedSobolev 1 lam v) :
    ∫ x : ℝ, derivLp lam u x * star (v x) = -∫ x : ℝ, u x * star (derivLp lam v x) := by
  rw [integral_mul_conj_eq_angularFourierLp (derivLp lam u) v,
    integral_mul_conj_eq_angularFourierLp u (derivLp lam v), ← mul_neg, ← integral_neg]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [coeFn_angularFourierLp_derivLp hu, coeFn_angularFourierLp_derivLp hv]
    with ω h1 h2
  rw [h1, h2]; simp only [RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Whole-line left-sided compensated tempered diffusion operator
$\partial_{+, x}^{\mu, \lambda} u$ on $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
def temperedDiffusionOpLeft (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  if μ ≤ 1 then temperedDerivLeftInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u
  else temperedDerivLeftInfLp μ lam u - ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
    ((lam ^ μ : ℝ) : ℂ) • u

/-- Unapplied definitional unfolding of `temperedDiffusionOpLeft`. -/
theorem temperedDiffusionOpLeft_def :
    temperedDiffusionOpLeft = fun (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) ↦
      if μ ≤ 1 then temperedDerivLeftInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u
      else temperedDerivLeftInfLp μ lam u - ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
        ((lam ^ μ : ℝ) : ℂ) • u := by rfl

/-- Sub-ballistic ($\mu \le 1$) branch of `temperedDiffusionOpLeft`. -/
@[simp, grind =] theorem temperedDiffusionOpLeft_of_le_one {μ : ℝ} (hμ : μ ≤ 1) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpLeft μ lam u =
      temperedDerivLeftInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u := by
  rw [temperedDiffusionOpLeft]; split_ifs; rfl

/-- Super-diffusive ($\mu > 1$) branch of `temperedDiffusionOpLeft`. -/
@[simp, grind =] theorem temperedDiffusionOpLeft_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpLeft μ lam u =
      temperedDerivLeftInfLp μ lam u -
        ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • (temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u) -
        ((lam ^ μ : ℝ) : ℂ) • u := by
  rw [temperedDiffusionOpLeft]; split_ifs with h; exacts [absurd hμ (not_lt.mpr h), rfl]

/-- Super-diffusive ($\mu > 1$) formula for `temperedDiffusionOpLeft` in terms of `derivLp`. -/
theorem temperedDiffusionOpLeft_eq_sub_derivLp {μ : ℝ} (hμ : 1 < μ) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpLeft μ lam u =
      temperedDerivLeftInfLp μ lam u - ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
        ((lam ^ μ : ℝ) : ℂ) • u := by simp [temperedDiffusionOpLeft_of_one_lt hμ]

/-- Whole-line right-sided compensated tempered diffusion operator
$\partial_{-, x}^{\mu, \lambda} u$ on $W_\lambda^{\mu, 2}(\mathbb{R})$. -/
def temperedDiffusionOpRight (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  if μ ≤ 1 then temperedDerivRightInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u
  else temperedDerivRightInfLp μ lam u + ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
    ((lam ^ μ : ℝ) : ℂ) • u

/-- Unapplied definitional unfolding of `temperedDiffusionOpRight`. -/
theorem temperedDiffusionOpRight_def :
    temperedDiffusionOpRight = fun (μ lam : ℝ) (u : Lp ℂ 2 (volume : Measure ℝ)) ↦
      if μ ≤ 1 then temperedDerivRightInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u
      else temperedDerivRightInfLp μ lam u + ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
        ((lam ^ μ : ℝ) : ℂ) • u := by rfl

/-- Sub-ballistic ($\mu \le 1$) branch of `temperedDiffusionOpRight`. -/
@[simp, grind =] theorem temperedDiffusionOpRight_of_le_one {μ : ℝ} (hμ : μ ≤ 1) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpRight μ lam u =
      temperedDerivRightInfLp μ lam u - ((lam ^ μ : ℝ) : ℂ) • u := by
  rw [temperedDiffusionOpRight]; split_ifs; rfl

/-- Super-diffusive ($\mu > 1$) branch of `temperedDiffusionOpRight`. -/
@[simp, grind =] theorem temperedDiffusionOpRight_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpRight μ lam u =
      temperedDerivRightInfLp μ lam u +
        ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • (temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u) -
        ((lam ^ μ : ℝ) : ℂ) • u := by
  rw [temperedDiffusionOpRight]; split_ifs with h; exacts [absurd hμ (not_lt.mpr h), rfl]

/-- Super-diffusive ($\mu > 1$) formula for `temperedDiffusionOpRight` in terms of `derivLp`. -/
theorem temperedDiffusionOpRight_eq_add_derivLp {μ : ℝ} (hμ : 1 < μ) (lam : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedDiffusionOpRight μ lam u =
      temperedDerivRightInfLp μ lam u + ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u -
        ((lam ^ μ : ℝ) : ℂ) • u := by simp [temperedDiffusionOpRight_of_one_lt hμ]

/-- Angular-Fourier multiplier characterization
$\mathscr{F}[\partial_{+, x}^{\mu, \lambda} u](\omega) =
A_+^{\mu, \lambda}(\omega) \mathscr{F}[u](\omega)$ a.e. for $\lambda > 0$ and
$u \in W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem coeFn_angularFourierLp_temperedDiffusionOpLeft {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    (⇑(angularFourierLp (temperedDiffusionOpLeft μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ temperedDiffSymbolLeft μ lam ω * angularFourierLp u ω := by
  by_cases hμ : μ ≤ 1
  · rw [temperedDiffusionOpLeft_of_le_one hμ]
    filter_upwards [coeFn_angularFourierLp_sub_smul (temperedDerivLeftInfLp μ lam u) u
        ((lam ^ μ : ℝ) : ℂ), coeFn_angularFourierLp_temperedDerivLeftInfLp hu] with ω h1 h2
    rw [h1, h2, temperedDiffSymbolLeft_of_le_one hμ]; ring
  · have hμ' : 1 < μ := not_le.mp hμ
    rw [temperedDiffusionOpLeft_eq_sub_derivLp hμ']
    filter_upwards [coeFn_angularFourierLp_sub_smul
        (temperedDerivLeftInfLp μ lam u - ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u) u
        ((lam ^ μ : ℝ) : ℂ),
      coeFn_angularFourierLp_sub_smul (temperedDerivLeftInfLp μ lam u) (derivLp lam u)
        ((μ * lam ^ (μ - 1) : ℝ) : ℂ),
      coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
      coeFn_angularFourierLp_derivLp (hu.mono hμ'.le hlam)] with ω h1 h2 hd hderiv
    rw [h1, h2, hd, hderiv, temperedDiffSymbolLeft_of_one_lt hμ']; ring

/-- Angular-Fourier multiplier characterization
$\mathscr{F}[\partial_{-, x}^{\mu, \lambda} u](\omega) =
A_-^{\mu, \lambda}(\omega) \mathscr{F}[u](\omega)$ a.e. for $\lambda > 0$ and
$u \in W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem coeFn_angularFourierLp_temperedDiffusionOpRight {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    (⇑(angularFourierLp (temperedDiffusionOpRight μ lam u)) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ temperedDiffSymbolRight μ lam ω * angularFourierLp u ω := by
  by_cases hμ : μ ≤ 1
  · rw [temperedDiffusionOpRight_of_le_one hμ]
    filter_upwards [coeFn_angularFourierLp_sub_smul (temperedDerivRightInfLp μ lam u) u
        ((lam ^ μ : ℝ) : ℂ), coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu]
      with ω h1 h2
    rw [h1, h2, temperedDiffSymbolRight_of_le_one hμ]; ring
  · have hμ' : 1 < μ := not_le.mp hμ
    rw [temperedDiffusionOpRight_eq_add_derivLp hμ',
      show temperedDerivRightInfLp μ lam u + ((μ * lam ^ (μ - 1) : ℝ) : ℂ) • derivLp lam u =
        temperedDerivRightInfLp μ lam u - (-((μ * lam ^ (μ - 1) : ℝ) : ℂ)) • derivLp lam u by
        rw [neg_smul, sub_neg_eq_add]]
    filter_upwards [coeFn_angularFourierLp_sub_smul
        (temperedDerivRightInfLp μ lam u - (-((μ * lam ^ (μ - 1) : ℝ) : ℂ)) • derivLp lam u) u
        ((lam ^ μ : ℝ) : ℂ),
      coeFn_angularFourierLp_sub_smul (temperedDerivRightInfLp μ lam u) (derivLp lam u)
        (-((μ * lam ^ (μ - 1) : ℝ) : ℂ)),
      coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
      coeFn_angularFourierLp_derivLp (hu.mono hμ'.le hlam)] with ω h1 h2 hd hderiv
    rw [h1, h2, hd, hderiv, temperedDiffSymbolRight_of_one_lt hμ']; ring

/-- Reflection duality $\partial_{-, x}^{\mu, \lambda} u =
D_{-1} (\partial_{+, x}^{\mu, \lambda} (D_{-1} u))$. -/
theorem temperedDiffusionOpRight_eq_dilateNeg {μ lam : ℝ} (hlam : 0 < lam)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    temperedDiffusionOpRight μ lam u =
      dilateNeg (temperedDiffusionOpLeft μ lam (dilateNeg u)) := by
  have hRu : MemTemperedSobolev μ lam (dilateNeg u) :=
    (memTemperedSobolev_dilateNeg_iff hlam u).mpr hu
  apply angularFourierLp.injective; rw [angularFourierLp_dilateNeg]; apply Lp.ext
  have h3 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_angularFourierLp_temperedDiffusionOpLeft hlam hRu)
  have h4 := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
    (coeFn_dilateNeg (angularFourierLp u))
  rw [← angularFourierLp_dilateNeg u] at h4
  filter_upwards [coeFn_angularFourierLp_temperedDiffusionOpRight hlam hu,
    coeFn_dilateNeg (angularFourierLp (temperedDiffusionOpLeft μ lam (dilateNeg u))),
    h3, h4] with ω h1 h2 h3' h4'
  dsimp only [Function.comp_apply] at h3' h4'
  rw [h1, h2, h3', h4', neg_neg, temperedDiffSymbolRight_eq_left_neg]

/-! ### 3. Spaces $H_\omega^m(\Lambda)$ and $H^{r, \lambda}(\mathbb{R})$ -/

private lemma norm_sq_lp_two_eq_integral (w : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖w‖ ^ 2 = ∫ x : ℝ, ‖w x‖ ^ 2 := by
  have hinner : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← hinner, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply]
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  · have hnorm_int : Integrable (fun x : ℝ ↦ ‖w x‖ ^ 2) volume := by
      simpa using (Lp.memLp w).integrable_norm_pow (by norm_num)
    exact hnorm_int.mono' ((Lp.aestronglyMeasurable w).inner (Lp.aestronglyMeasurable w))
      (.of_forall fun x ↦ by rw [inner_self_eq_norm_sq_to_K]; simp)

/-- Whole-line tempered fractional Sobolev space membership $v \in H^{r, \lambda}(\mathbb{R})$. -/
def MemTemperedH (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  MemTemperedSobolev r lam v

/-- Unapplied definitional unfolding of `MemTemperedH`. -/
theorem memTemperedH_def :
    MemTemperedH = fun (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) ↦
      MemTemperedSobolev r lam v := by rfl

/-- Equivalence of `MemTemperedH` with `MemTemperedSobolev`. -/
@[simp, grind =] theorem memTemperedH_iff {r lam : ℝ} {v : Lp ℂ 2 (volume : Measure ℝ)} :
    MemTemperedH r lam v ↔ MemTemperedSobolev r lam v := by rfl

/-- Tempered seminorm $|v|_{r, \lambda} = \|{}_{-\infty}\mathrm{D}_x^{r, \lambda} v\|$. -/
def temperedHSeminorm (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  ‖temperedDerivLeftInfLp r lam v‖

/-- Unapplied definitional unfolding of `temperedHSeminorm`. -/
theorem temperedHSeminorm_def :
    temperedHSeminorm = fun (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) ↦
      ‖temperedDerivLeftInfLp r lam v‖ := by rfl

/-- Applied evaluation of `temperedHSeminorm`. -/
@[simp, grind =] theorem temperedHSeminorm_apply (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedHSeminorm r lam v = ‖temperedDerivLeftInfLp r lam v‖ := by rfl

/-- Whole-line tempered norm $\|v\|_{r, \lambda} = (\|v\|^2 + |v|_{r, \lambda}^2)^{1 / 2}$. -/
def temperedHNorm (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  Real.sqrt (‖v‖ ^ 2 + temperedHSeminorm r lam v ^ 2)

/-- Unapplied definitional unfolding of `temperedHNorm`. -/
theorem temperedHNorm_def :
    temperedHNorm = fun (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) ↦
      Real.sqrt (‖v‖ ^ 2 + temperedHSeminorm r lam v ^ 2) := by rfl

/-- Applied evaluation of `temperedHNorm`. -/
@[simp, grind =] theorem temperedHNorm_apply (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedHNorm r lam v = Real.sqrt (‖v‖ ^ 2 + ‖temperedDerivLeftInfLp r lam v‖ ^ 2) := by rfl

/-- Squared whole-line tempered norm $\|v\|_{r, \lambda}^2 = \|v\|^2 + |v|_{r, \lambda}^2$. -/
theorem temperedHNorm_sq (r lam : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    temperedHNorm r lam v ^ 2 = ‖v‖ ^ 2 + temperedHSeminorm r lam v ^ 2 := by
  rw [temperedHNorm_apply, temperedHSeminorm_apply, Real.sq_sqrt (by positivity)]

/-- Plancherel identity for $|v|_{r, \lambda}^2$ on $H^{r, \lambda}(\mathbb{R})$. -/
theorem temperedHSeminorm_sq_eq_angularFourierLp {r lam : ℝ}
    {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : MemTemperedSobolev r lam v) :
    temperedHSeminorm r lam v ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (lam ^ 2 + ω ^ 2) ^ r * ‖angularFourierLp v ω‖ ^ 2 := by
  rw [temperedHSeminorm_apply]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show ‖temperedDerivLeftInfLp r lam v‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖angularFourierLp (temperedDerivLeftInfLp r lam v)‖ ^ 2 by
    rw [norm_sq_angularFourierLp, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul],
    norm_sq_lp_two_eq_integral]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hv] with ω hω
  rw [hω, norm_mul, mul_pow]
  have hnorm_z : ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ 2 = lam ^ 2 + ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hcp : ‖((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (r : ℂ)‖ ^ 2 = (lam ^ 2 + ω ^ 2) ^ r := by
    rw [Complex.norm_cpow_real, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← hnorm_z,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; ring
  rw [hcp]

/-- Plancherel identity for $\|v\|_{r, \lambda}^2$ on $H^{r, \lambda}(\mathbb{R})$. -/
theorem temperedHNorm_sq_eq_angularFourierLp {r lam : ℝ} (hlam : 0 < lam)
    {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : MemTemperedSobolev r lam v) :
    temperedHNorm r lam v ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (1 + (lam ^ 2 + ω ^ 2) ^ r) * ‖angularFourierLp v ω‖ ^ 2 := by
  rw [temperedHNorm_sq, temperedHSeminorm_sq_eq_angularFourierLp hv]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show ‖v‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖angularFourierLp v ω‖ ^ 2 by
    rw [← norm_sq_lp_two_eq_integral (angularFourierLp v), norm_sq_angularFourierLp,
      ← mul_assoc, inv_mul_cancel₀ hpi, one_mul], ← mul_add]
  have hint1 : Integrable (fun ω : ℝ ↦ ‖angularFourierLp v ω‖ ^ 2) volume := by
    simpa using (Lp.memLp (angularFourierLp v)).integrable_norm_pow (by norm_num)
  rw [← integral_add hint1 ((memTemperedSobolev_iff_integrable hlam v).mp hv)]
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (integral_congr_ae (.of_forall fun ω ↦ by ring))

/-- Equality of left- and right-sided tempered seminorms on $H^{r, \lambda}(\mathbb{R})$. -/
theorem norm_temperedDerivRightInfLp_eq_seminorm {r lam : ℝ} (hlam : 0 < lam)
    {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : MemTemperedSobolev r lam v) :
    ‖temperedDerivRightInfLp r lam v‖ = temperedHSeminorm r lam v := by
  rw [temperedHSeminorm_apply, (temperedDerivRightInfLp_eq_dilate_neg hlam hv).2,
    LinearIsometryEquiv.norm_map, ← dilateNeg_def]
  have hRv := (memTemperedSobolev_dilateNeg_iff hlam v).mpr hv
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← temperedHSeminorm_apply, ← temperedHSeminorm_apply,
    temperedHSeminorm_sq_eq_angularFourierLp hRv, temperedHSeminorm_sq_eq_angularFourierLp hv,
    angularFourierLp_dilateNeg]
  refine congrArg ((2 * Real.pi)⁻¹ * ·) ?_
  let F : ℝ → ℝ := fun ω ↦ (lam ^ 2 + ω ^ 2) ^ r * ‖angularFourierLp v ω‖ ^ 2
  rw [show (∫ ω : ℝ, (lam ^ 2 + ω ^ 2) ^ r * ‖dilateNeg (angularFourierLp v) ω‖ ^ 2) =
      ∫ ω : ℝ, F (-ω) by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dilateNeg (angularFourierLp v)] with ω hω
    dsimp only [F]; rw [hω, neg_sq], integral_neg_eq_self F volume]

private lemma restrict_withDensity_const_one (Λ : Set ℝ) :
    (volume.restrict Λ).withDensity (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = volume.restrict Λ := by
  have h1 : (fun _ : ℝ ↦ ENNReal.ofReal (1 : ℝ)) = (1 : ℝ → ℝ≥0∞) := by ext; simp
  rw [h1, withDensity_one]

/-- Weighted Sobolev membership $v \in H_\omega^m(a, b)$ on $(a, b) \subset \mathbb{R}$. -/
def MemWeightedIntervalSobolev (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) : Prop :=
  ∀ k ≤ m, MemLp (iteratedDeriv k v) 2
    ((volume.restrict (Set.Ioo a b)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (w x)))

/-- Unapplied definitional unfolding of `MemWeightedIntervalSobolev`. -/
theorem memWeightedIntervalSobolev_def :
    MemWeightedIntervalSobolev = fun (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) ↦
      ∀ k ≤ m, MemLp (iteratedDeriv k v) 2
        ((volume.restrict (Set.Ioo a b)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (w x))) := by rfl

/-- Equivalence unfolding `MemWeightedIntervalSobolev`. -/
@[simp, grind =]
theorem memWeightedIntervalSobolev_iff {a b : ℝ} {w : ℝ → ℝ} {m : ℕ} {v : ℝ → ℂ} :
    MemWeightedIntervalSobolev a b w m v ↔
      ∀ k ≤ m, MemLp (iteratedDeriv k v) 2
        ((volume.restrict (Set.Ioo a b)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (w x))) := by rfl

/-- Interval weighted Sobolev seminorm $|v|_{m, \omega, (a, b)}$. -/
def weightedIntervalSobolevSeminorm (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) : ℝ :=
  (eLpNorm (iteratedDeriv m v) 2
    ((volume.restrict (Set.Ioo a b)).withDensity (fun x : ℝ ↦ ENNReal.ofReal (w x)))).toReal

/-- Unapplied definitional unfolding of `weightedIntervalSobolevSeminorm`. -/
theorem weightedIntervalSobolevSeminorm_def :
    weightedIntervalSobolevSeminorm = fun (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) ↦
      (eLpNorm (iteratedDeriv m v) 2
        ((volume.restrict (Set.Ioo a b)).withDensity
          (fun x : ℝ ↦ ENNReal.ofReal (w x)))).toReal := by rfl

/-- Applied evaluation of `weightedIntervalSobolevSeminorm`. -/
@[simp, grind =]
theorem weightedIntervalSobolevSeminorm_apply (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) :
    weightedIntervalSobolevSeminorm a b w m v =
      (eLpNorm (iteratedDeriv m v) 2
        ((volume.restrict (Set.Ioo a b)).withDensity
          (fun x : ℝ ↦ ENNReal.ofReal (w x)))).toReal := by rfl

/-- Interval weighted Sobolev norm $\|v\|_{m, \omega, (a, b)}$. -/
def weightedIntervalSobolevNorm (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) : ℝ :=
  Real.sqrt (∑ k ∈ Finset.range (m + 1), weightedIntervalSobolevSeminorm a b w k v ^ 2)

/-- Unapplied definitional unfolding of `weightedIntervalSobolevNorm`. -/
theorem weightedIntervalSobolevNorm_def :
    weightedIntervalSobolevNorm = fun (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) ↦
      Real.sqrt (∑ k ∈ Finset.range (m + 1), weightedIntervalSobolevSeminorm a b w k v ^ 2) := by
  rfl

/-- Applied evaluation of `weightedIntervalSobolevNorm`. -/
@[simp, grind =]
theorem weightedIntervalSobolevNorm_apply (a b : ℝ) (w : ℝ → ℝ) (m : ℕ) (v : ℝ → ℂ) :
    weightedIntervalSobolevNorm a b w m v =
      Real.sqrt (∑ k ∈ Finset.range (m + 1),
        (eLpNorm (iteratedDeriv k v) 2
          ((volume.restrict (Set.Ioo a b)).withDensity
            (fun x : ℝ ↦ ENNReal.ofReal (w x)))).toReal ^ 2) := by rfl

/-- Reduction of `MemWeightedIntervalSobolev` at unit weight $\omega \equiv 1$ to unweighted
$H^m(a, b)$. -/
theorem memWeightedIntervalSobolev_const_one_iff {a b : ℝ} {m : ℕ} {v : ℝ → ℂ} :
    MemWeightedIntervalSobolev a b (fun _ ↦ 1) m v ↔
      ∀ k ≤ m, MemLp (iteratedDeriv k v) 2 (volume.restrict (Set.Ioo a b)) := by
  rw [memWeightedIntervalSobolev_iff, restrict_withDensity_const_one]

/-- Reduction of `weightedIntervalSobolevSeminorm` at unit weight $\omega \equiv 1$. -/
theorem weightedIntervalSobolevSeminorm_const_one (a b : ℝ) (m : ℕ) (v : ℝ → ℂ) :
    weightedIntervalSobolevSeminorm a b (fun _ ↦ 1) m v =
      (eLpNorm (iteratedDeriv m v) 2 (volume.restrict (Set.Ioo a b))).toReal := by
  rw [weightedIntervalSobolevSeminorm_apply, restrict_withDensity_const_one]

/-- Reduction of `weightedIntervalSobolevNorm` at unit weight $\omega \equiv 1$. -/
theorem weightedIntervalSobolevNorm_const_one (a b : ℝ) (m : ℕ) (v : ℝ → ℂ) :
    weightedIntervalSobolevNorm a b (fun _ ↦ 1) m v =
      Real.sqrt (∑ k ∈ Finset.range (m + 1),
        (eLpNorm (iteratedDeriv k v) 2 (volume.restrict (Set.Ioo a b))).toReal ^ 2) := by
  simp only [weightedIntervalSobolevNorm_apply, restrict_withDensity_const_one]

/-! ### 4. Whole-Line Bilinear Form $a_{pq}^\mu(u, v)$, Integration by Parts, and Coercivity -/

/-- Weak sesquilinear/bilinear form $a_{pq}^\mu(u, v)$ for the whole-line tempered fractional
diffusion equation. -/
def wholeLineBilinearForm (μ lam p q : ℝ) (u v : Lp ℂ 2 (volume : Measure ℝ)) : ℂ :=
  if μ ≤ 1 then
    (p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp μ lam u x * star (v x)) +
      (q : ℂ) * (∫ x : ℝ, u x * star (temperedDerivLeftInfLp μ lam v x)) -
      ((lam ^ μ : ℝ) : ℂ) * ∫ x : ℝ, u x * star (v x)
  else
    -((p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
          star (temperedDerivRightInfLp 1 lam v x)) +
        (q : ℂ) * (∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
          star (temperedDerivLeftInfLp (μ - 1) lam v x))) +
      ((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) +
      (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ) * ∫ x : ℝ, derivLp lam u x * star (v x)

/-- Unapplied definitional unfolding of `wholeLineBilinearForm`. -/
theorem wholeLineBilinearForm_def :
    wholeLineBilinearForm = fun (μ lam p q : ℝ) (u v : Lp ℂ 2 (volume : Measure ℝ)) ↦
      if μ ≤ 1 then
        (p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp μ lam u x * star (v x)) +
          (q : ℂ) * (∫ x : ℝ, u x * star (temperedDerivLeftInfLp μ lam v x)) -
          ((lam ^ μ : ℝ) : ℂ) * ∫ x : ℝ, u x * star (v x)
      else
        -((p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
              star (temperedDerivRightInfLp 1 lam v x)) +
            (q : ℂ) * (∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
              star (temperedDerivLeftInfLp (μ - 1) lam v x))) +
          ((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) +
          (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ) *
            ∫ x : ℝ, derivLp lam u x * star (v x) := by rfl

/-- Sub-ballistic ($\mu \le 1$) branch of `wholeLineBilinearForm`. -/
@[simp, grind =]
theorem wholeLineBilinearForm_of_le_one {μ : ℝ} (hμ : μ ≤ 1) (lam p q : ℝ)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q u v =
      (p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp μ lam u x * star (v x)) +
        (q : ℂ) * (∫ x : ℝ, u x * star (temperedDerivLeftInfLp μ lam v x)) -
        ((lam ^ μ : ℝ) : ℂ) * ∫ x : ℝ, u x * star (v x) := by
  rw [wholeLineBilinearForm]; split_ifs; rfl

/-- Super-diffusive ($\mu > 1$) branch of `wholeLineBilinearForm` in terms of `derivLp`. -/
theorem wholeLineBilinearForm_eq_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam p q : ℝ)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q u v =
      -((p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
            star (temperedDerivRightInfLp 1 lam v x)) +
          (q : ℂ) * (∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
            star (temperedDerivLeftInfLp (μ - 1) lam v x))) +
        ((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) +
        (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ) * ∫ x : ℝ, derivLp lam u x * star (v x) := by
  rw [wholeLineBilinearForm]; split_ifs with h
  · exact absurd hμ (not_lt.mpr h)
  · rfl

/-- Simp-normal super-diffusive ($\mu > 1$) branch of `wholeLineBilinearForm`. -/
@[simp, grind =]
theorem wholeLineBilinearForm_of_one_lt {μ : ℝ} (hμ : 1 < μ) (lam p q : ℝ)
    (u v : Lp ℂ 2 (volume : Measure ℝ)) :
    wholeLineBilinearForm μ lam p q u v =
      -((p : ℂ) * (∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
            star (temperedDerivRightInfLp 1 lam v x)) +
          (q : ℂ) * (∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
            star (temperedDerivLeftInfLp (μ - 1) lam v x))) +
        ((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) +
        (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ) *
          ∫ x : ℝ, (temperedDerivLeftInfLp 1 lam u - (lam : ℂ) • u) x * star (v x) := by
  simpa only [derivLp_apply] using wholeLineBilinearForm_eq_of_one_lt hμ lam p q u v

private lemma integrable_lp_mul_star (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * star (g x)) volume :=
  (Lp.memLp f).integrable_mul <| (Lp.memLp g).congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (.of_forall fun x ↦ by simp [RCLike.star_def])

private lemma integral_sub_smul_lp_mul_star (a u v : Lp ℂ 2 (volume : Measure ℝ)) (c : ℂ) :
    ∫ x : ℝ, (a - c • u) x * star (v x) =
      (∫ x : ℝ, a x * star (v x)) - c * ∫ x : ℝ, u x * star (v x) := by
  have hcongr : ∫ x : ℝ, (a - c • u) x * star (v x) =
      ∫ x : ℝ, (a x * star (v x) - c * (u x * star (v x))) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub a (c • u), Lp.coeFn_smul c u] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2, Pi.smul_apply, smul_eq_mul]; ring
  rw [hcongr, integral_sub (integrable_lp_mul_star a v)
    ((integrable_lp_mul_star u v).const_mul c), integral_const_mul]

private lemma integral_add_smul_lp_mul_star (a u v : Lp ℂ 2 (volume : Measure ℝ)) (c : ℂ) :
    ∫ x : ℝ, (a + c • u) x * star (v x) =
      (∫ x : ℝ, a x * star (v x)) + c * ∫ x : ℝ, u x * star (v x) := by
  simpa only [neg_smul, sub_neg_eq_add, neg_mul] using integral_sub_smul_lp_mul_star a u v (-c)

private lemma integral_comb_lp_mul_star (p q : ℝ) (a b v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫ x : ℝ, ((p : ℂ) * a x + (q : ℂ) * b x) * star (v x) =
      (p : ℂ) * (∫ x : ℝ, a x * star (v x)) + (q : ℂ) * ∫ x : ℝ, b x * star (v x) := by
  have heq : (fun x : ℝ ↦ ((p : ℂ) * a x + (q : ℂ) * b x) * star (v x)) =
      fun x : ℝ ↦ (p : ℂ) * (a x * star (v x)) + (q : ℂ) * (b x * star (v x)) :=
    funext fun _ ↦ by ring
  rw [heq, integral_add ((integrable_lp_mul_star a v).const_mul _)
    ((integrable_lp_mul_star b v).const_mul _), integral_const_mul, integral_const_mul]

private lemma integral_temperedDerivLeft_mul_star_right {a b lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev a lam u) (hv : MemTemperedSobolev b lam v) :
    ∫ x : ℝ, temperedDerivLeftInfLp a lam u x * star (temperedDerivRightInfLp b lam v x) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ ((a + b : ℝ) : ℂ) *
          angularFourierLp u ω * star (angularFourierLp v ω) := by
  rw [integral_mul_conj_eq_angularFourierLp]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
    coeFn_angularFourierLp_temperedDerivRightInfLp hlam hv] with ω h1 h2
  rw [h1, h2, star_mul', star_sub_I_cpow hlam]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  rw [Complex.ofReal_add, Complex.cpow_add _ _ hz]; ring

private lemma integral_temperedDerivRight_mul_star_left {a b lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev a lam u) (hv : MemTemperedSobolev b lam v) :
    ∫ x : ℝ, temperedDerivRightInfLp a lam u x * star (temperedDerivLeftInfLp b lam v x) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ ((a + b : ℝ) : ℂ) *
          angularFourierLp u ω * star (angularFourierLp v ω) := by
  rw [integral_mul_conj_eq_angularFourierLp]
  refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
    coeFn_angularFourierLp_temperedDerivLeftInfLp hv] with ω h1 h2
  rw [h1, h2, star_mul', star_add_I_cpow hlam]
  have hz : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  rw [Complex.ofReal_add, Complex.cpow_add _ _ hz]; ring

/-- Integration-by-parts equivalence between $a_{pq}^\mu(u, v)$ and the strong diffusion
operator in the sub-ballistic regime $\mu \le 1$ ($k = 1$, $-(-1)^1 = +1$). -/
theorem wholeLineBilinearForm_eq_strong_lt_one {μ lam p q : ℝ}
    (hμ1 : μ ≤ 1) (hlam : 0 < lam) (hpq : p + q = 1)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) (hv : MemTemperedSobolev 1 lam v) :
    wholeLineBilinearForm μ lam p q u v =
      ∫ x : ℝ, ((p : ℂ) * temperedDiffusionOpLeft μ lam u x +
        (q : ℂ) * temperedDiffusionOpRight μ lam u x) * star (v x) := by
  rw [wholeLineBilinearForm_of_le_one hμ1,
    ← integral_temperedDerivRightInfLp_mul_conj hlam hu (hv.mono hμ1 hlam),
    integral_comb_lp_mul_star, temperedDiffusionOpLeft_of_le_one hμ1,
    temperedDiffusionOpRight_of_le_one hμ1, integral_sub_smul_lp_mul_star,
    integral_sub_smul_lp_mul_star]
  have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
  linear_combination ((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) * hpqC

/-- Integration-by-parts equivalence between $a_{pq}^\mu(u, v)$ and the strong diffusion
operator in the super-diffusive regime $1 < \mu \le 2$ ($k = 2$, $-(-1)^2 = -1$). -/
theorem wholeLineBilinearForm_eq_strong_one_lt {μ lam p q : ℝ}
    (hμ1 : 1 < μ) (hμ2 : μ ≤ 2) (hlam : 0 < lam) (hpq : p + q = 1)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) (hv : MemTemperedSobolev 1 lam v) :
    wholeLineBilinearForm μ lam p q u v =
      -∫ x : ℝ, ((p : ℂ) * temperedDiffusionOpLeft μ lam u x +
        (q : ℂ) * temperedDiffusionOpRight μ lam u x) * star (v x) := by
  have hu1 : MemTemperedSobolev 1 lam u := hu.mono hμ1.le hlam
  have hu_m1 : MemTemperedSobolev (μ - 1) lam u := hu1.mono (by linarith) hlam
  have hv_m1 : MemTemperedSobolev (μ - 1) lam v := hv.mono (by linarith) hlam
  have hibp_L : ∫ x : ℝ, temperedDerivLeftInfLp μ lam u x * star (v x) =
      ∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
        star (temperedDerivRightInfLp 1 lam v x) := by
    rw [integral_temperedDerivLeft_mul_star_right hlam hu_m1 hv, sub_add_cancel,
      integral_mul_conj_eq_angularFourierLp (temperedDerivLeftInfLp μ lam u) v]
    refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu] with ω h1; rw [h1]
  have hibp_R : ∫ x : ℝ, temperedDerivRightInfLp μ lam u x * star (v x) =
      ∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
        star (temperedDerivLeftInfLp (μ - 1) lam v x) := by
    rw [integral_temperedDerivRight_mul_star_left hlam hu1 hv_m1, add_sub_cancel,
      integral_mul_conj_eq_angularFourierLp (temperedDerivRightInfLp μ lam u) v]
    refine congrArg ((2 * Real.pi : ℂ)⁻¹ * ·) (integral_congr_ae ?_)
    filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu] with ω h1; rw [h1]
  rw [wholeLineBilinearForm_eq_of_one_lt hμ1, integral_comb_lp_mul_star,
    temperedDiffusionOpLeft_eq_sub_derivLp hμ1, temperedDiffusionOpRight_eq_add_derivLp hμ1,
    integral_sub_smul_lp_mul_star, integral_sub_smul_lp_mul_star,
    integral_sub_smul_lp_mul_star, integral_add_smul_lp_mul_star, hibp_L, hibp_R]
  have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
  rw [show (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ) =
    ((p : ℂ) - (q : ℂ)) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) by push_cast; ring]
  linear_combination -((lam ^ μ : ℝ) : ℂ) * (∫ x : ℝ, u x * star (v x)) * hpqC

/-- Plancherel angular-Fourier representation of $a_{pq}^\mu(u, v)$ in the sub-ballistic regime
$\mu \le 1$ for $p + q = 1$, $\lambda > 0$, and $u, v \in W_\lambda^{\mu, 2}(\mathbb{R})$. -/
theorem wholeLineBilinearForm_eq_fourier_of_le_one {μ lam p q : ℝ}
    (hμ1 : μ ≤ 1) (hlam : 0 < lam) (hpq : p + q = 1)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev μ lam u) (hv : MemTemperedSobolev μ lam v) :
    Integrable (fun ω : ℝ ↦
        ((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
          (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
          angularFourierLp u ω * star (angularFourierLp v ω)) volume ∧
      wholeLineBilinearForm μ lam p q u v =
        (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
          ((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
            (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
            angularFourierLp u ω * star (angularFourierLp v ω) := by
  set U := angularFourierLp u; set V := angularFourierLp v
  set DL := angularFourierLp (temperedDerivLeftInfLp μ lam u)
  set VL := angularFourierLp (temperedDerivLeftInfLp μ lam v)
  have hi1 : Integrable (fun ω : ℝ ↦ (p : ℂ) * (DL ω * star (V ω))) volume :=
    (integrable_lp_mul_star DL V).const_mul _
  have hi2 : Integrable (fun ω : ℝ ↦ (q : ℂ) * (U ω * star (VL ω))) volume :=
    (integrable_lp_mul_star U VL).const_mul _
  have hi3 : Integrable (fun ω : ℝ ↦ ((lam ^ μ : ℝ) : ℂ) * (U ω * star (V ω))) volume :=
    (integrable_lp_mul_star U V).const_mul _
  have hi12 : Integrable (fun ω : ℝ ↦
      (p : ℂ) * (DL ω * star (V ω)) + (q : ℂ) * (U ω * star (VL ω))) volume := hi1.add hi2
  have hae : (fun ω : ℝ ↦
        (p : ℂ) * (DL ω * star (V ω)) + (q : ℂ) * (U ω * star (VL ω)) -
          ((lam ^ μ : ℝ) : ℂ) * (U ω * star (V ω))) =ᵐ[volume]
      fun ω : ℝ ↦ ((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * U ω * star (V ω) := by
    have hqC : (q : ℂ) = 1 - (p : ℂ) := by rw [show q = 1 - p by linarith]; push_cast; ring
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu,
      coeFn_angularFourierLp_temperedDerivLeftInfLp hv] with ω h1 h2
    dsimp only [U, V, DL, VL]
    rw [h1, h2, star_mul', star_add_I_cpow hlam, temperedDiffSymbolLeft_of_le_one hμ1,
      temperedDiffSymbolRight_of_le_one hμ1, hqC]; ring
  refine ⟨(hi12.sub hi3).congr hae, ?_⟩
  rw [wholeLineBilinearForm_of_le_one hμ1,
    integral_mul_conj_eq_angularFourierLp (temperedDerivLeftInfLp μ lam u) v,
    integral_mul_conj_eq_angularFourierLp u (temperedDerivLeftInfLp μ lam v),
    integral_mul_conj_eq_angularFourierLp u v, ← integral_congr_ae hae,
    integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [U, V, DL, VL]; ring

/-- Plancherel angular-Fourier representation of $a_{pq}^\mu(u, v)$ in the super-diffusive regime
$1 < \mu \le 2$ for $p + q = 1$, $\lambda > 0$, and $u, v \in W_\lambda^{1, 2}(\mathbb{R})$. -/
theorem wholeLineBilinearForm_eq_fourier_of_one_lt {μ lam p q : ℝ}
    (hμ1 : 1 < μ) (hμ2 : μ ≤ 2) (hlam : 0 < lam) (hpq : p + q = 1)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : MemTemperedSobolev 1 lam u) (hv : MemTemperedSobolev 1 lam v) :
    Integrable (fun ω : ℝ ↦
        -((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
          (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
          angularFourierLp u ω * star (angularFourierLp v ω)) volume ∧
      wholeLineBilinearForm μ lam p q u v =
        (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
          -((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
            (q : ℂ) * temperedDiffSymbolRight μ lam ω) *
            angularFourierLp u ω * star (angularFourierLp v ω) := by
  have hu_m1 : MemTemperedSobolev (μ - 1) lam u := hu.mono (by linarith) hlam
  have hv_m1 : MemTemperedSobolev (μ - 1) lam v := hv.mono (by linarith) hlam
  set U := angularFourierLp u; set V := angularFourierLp v
  set U_L := angularFourierLp (temperedDerivLeftInfLp (μ - 1) lam u)
  set V_R := angularFourierLp (temperedDerivRightInfLp 1 lam v)
  set U_R := angularFourierLp (temperedDerivRightInfLp 1 lam u)
  set V_L := angularFourierLp (temperedDerivLeftInfLp (μ - 1) lam v)
  set U_D := angularFourierLp (derivLp lam u)
  set c_dr : ℂ := (((p - q) * μ * lam ^ (μ - 1) : ℝ) : ℂ)
  have hi1 : Integrable (fun ω ↦ (p : ℂ) * (U_L ω * star (V_R ω))) volume :=
    (integrable_lp_mul_star U_L V_R).const_mul _
  have hi2 : Integrable (fun ω ↦ (q : ℂ) * (U_R ω * star (V_L ω))) volume :=
    (integrable_lp_mul_star U_R V_L).const_mul _
  have hi3 : Integrable (fun ω ↦ ((lam ^ μ : ℝ) : ℂ) * (U ω * star (V ω))) volume :=
    (integrable_lp_mul_star U V).const_mul _
  have hi4 : Integrable (fun ω ↦ c_dr * (U_D ω * star (V ω))) volume :=
    (integrable_lp_mul_star U_D V).const_mul _
  have hi12 : Integrable (fun ω ↦
      (p : ℂ) * (U_L ω * star (V_R ω)) + (q : ℂ) * (U_R ω * star (V_L ω))) volume := hi1.add hi2
  have hi12n : Integrable (fun ω ↦
      -((p : ℂ) * (U_L ω * star (V_R ω)) + (q : ℂ) * (U_R ω * star (V_L ω)))) volume := hi12.neg
  have hi123 : Integrable (fun ω ↦
      -((p : ℂ) * (U_L ω * star (V_R ω)) + (q : ℂ) * (U_R ω * star (V_L ω))) +
        ((lam ^ μ : ℝ) : ℂ) * (U ω * star (V ω))) volume := hi12n.add hi3
  have hae : (fun ω : ℝ ↦
        -((p : ℂ) * (U_L ω * star (V_R ω)) + (q : ℂ) * (U_R ω * star (V_L ω))) +
          ((lam ^ μ : ℝ) : ℂ) * (U ω * star (V ω)) +
          c_dr * (U_D ω * star (V ω))) =ᵐ[volume]
      fun ω : ℝ ↦ -((p : ℂ) * temperedDiffSymbolLeft μ lam ω +
        (q : ℂ) * temperedDiffSymbolRight μ lam ω) * U ω * star (V ω) := by
    have hqC : (q : ℂ) = 1 - (p : ℂ) := by rw [show q = 1 - p by linarith]; push_cast; ring
    have hc_dr : c_dr = ((p : ℂ) - (q : ℂ)) * ((μ * lam ^ (μ - 1) : ℝ) : ℂ) := by
      dsimp only [c_dr]; push_cast; ring
    filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu_m1,
      coeFn_angularFourierLp_temperedDerivRightInfLp hlam hv,
      coeFn_angularFourierLp_temperedDerivRightInfLp hlam hu,
      coeFn_angularFourierLp_temperedDerivLeftInfLp hv_m1,
      coeFn_angularFourierLp_derivLp hu] with ω hUL hVR hUR hVL hUD
    dsimp only [U, V, U_L, V_R, U_R, V_L, U_D]
    rw [hUL, hVR, hUR, hVL, hUD, star_mul', star_mul', star_sub_I_cpow hlam,
      star_add_I_cpow hlam, temperedDiffSymbolLeft_of_one_lt hμ1,
      temperedDiffSymbolRight_of_one_lt hμ1]
    have hzL : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
      fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    have hzR : (lam : ℂ) - Complex.I * (ω : ℂ) ≠ 0 :=
      fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
    rw [show ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (μ : ℂ) =
          ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ ((μ - 1 : ℝ) : ℂ) *
            ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ ((1 : ℝ) : ℂ) by
          rw [← Complex.cpow_add _ _ hzL]; congr 1; push_cast; ring,
      show ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ (μ : ℂ) =
          ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ ((1 : ℝ) : ℂ) *
            ((lam : ℂ) - Complex.I * (ω : ℂ)) ^ ((μ - 1 : ℝ) : ℂ) by
          rw [← Complex.cpow_add _ _ hzR]; congr 1; push_cast; ring,
      hc_dr, hqC]
    ring
  refine ⟨(hi123.add hi4).congr hae, ?_⟩
  rw [wholeLineBilinearForm_eq_of_one_lt hμ1,
    integral_mul_conj_eq_angularFourierLp (temperedDerivLeftInfLp (μ - 1) lam u)
      (temperedDerivRightInfLp 1 lam v),
    integral_mul_conj_eq_angularFourierLp (temperedDerivRightInfLp 1 lam u)
      (temperedDerivLeftInfLp (μ - 1) lam v),
    integral_mul_conj_eq_angularFourierLp u v,
    integral_mul_conj_eq_angularFourierLp (derivLp lam u) v,
    ← integral_congr_ae hae, integral_add hi123 hi4, integral_add hi12n hi3,
    integral_neg, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [U, V, U_L, V_R, U_R, V_L, U_D, c_dr]; ring

private lemma re_wholeLine_fourier_diag {z : ℂ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    {m : ℝ → ℂ} (hm : Integrable (fun ω : ℝ ↦ m ω * angularFourierLp u ω *
      star (angularFourierLp u ω)) volume)
    (hz : z = (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
      m ω * angularFourierLp u ω * star (angularFourierLp u ω)) :
    Integrable (fun ω : ℝ ↦ (m ω).re * ‖angularFourierLp u ω‖ ^ 2) volume ∧
      z.re = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, (m ω).re * ‖angularFourierLp u ω‖ ^ 2 := by
  have hpoint : ∀ ω : ℝ,
      (m ω * angularFourierLp u ω * star (angularFourierLp u ω)).re =
        (m ω).re * ‖angularFourierLp u ω‖ ^ 2 := fun ω ↦ by
    rw [mul_assoc, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine ⟨(Complex.reCLM.integrable_comp hm).congr (.of_forall hpoint), ?_⟩
  have hinv : ((2 * Real.pi : ℂ)⁻¹).re = (2 * Real.pi)⁻¹ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
  have him : ((2 * Real.pi : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hz, Complex.mul_re, hinv, him, zero_mul, sub_zero, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm hm]
  exact congrArg ((2 * Real.pi)⁻¹ * ·) (integral_congr_ae (.of_forall hpoint))

private lemma accretive_of_fourier_weight {w : ℝ → ℝ} {val : ℝ}
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hw_nn : ∀ ω : ℝ, 0 ≤ w ω) (hw_pos : ∀ ω : ℝ, ω ≠ 0 → 0 < w ω)
    (hint : Integrable (fun ω : ℝ ↦ w ω * ‖angularFourierLp u ω‖ ^ 2) volume)
    (hval : val = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, w ω * ‖angularFourierLp u ω‖ ^ 2) :
    0 ≤ val ∧ (val = 0 ↔ u = 0) := by
  have hnn_fn : ∀ ω : ℝ, 0 ≤ w ω * ‖angularFourierLp u ω‖ ^ 2 :=
    fun ω ↦ mul_nonneg (hw_nn ω) (sq_nonneg _)
  refine ⟨hval ▸ mul_nonneg (by positivity) (integral_nonneg hnn_fn),
    ⟨fun h0 ↦ ?_, fun hu0 ↦ ?_⟩⟩
  · rw [hval] at h0
    have hint0 : ∫ ω : ℝ, w ω * ‖angularFourierLp u ω‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnn_fn) hint).mp hint0
    have hae_ne : ∀ᵐ ω : ℝ, ω ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
    refine angularFourierLp.map_eq_zero_iff.mp (Lp.ext ?_)
    filter_upwards [hae0, hae_ne, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)]
      with ω hω0 hω_ne hz
    dsimp only [Pi.zero_apply] at hω0; rw [hz, Pi.zero_apply]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hω0).resolve_left (hw_pos ω hω_ne).ne'))
  · subst hu0; rw [hval, map_zero]
    have hzero : ∫ ω : ℝ, w ω * ‖(0 : Lp ℂ 2 (volume : Measure ℝ)) ω‖ ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ω hω; rw [hω]; simp
    rw [hzero, mul_zero]

/-- Plancherel $L^2$-accretivity and strict definiteness of $a_{pq}^\mu(u, u)$ in the
sub-ballistic regime $0 < \mu < 1$. -/
theorem wholeLineBilinearForm_accretive_lt_one {μ lam p q : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev μ lam u) :
    0 ≤ (wholeLineBilinearForm μ lam p q u u).re ∧
      ((wholeLineBilinearForm μ lam p q u u).re = 0 ↔ u = 0) := by
  obtain ⟨hint_c, hrep_c⟩ := wholeLineBilinearForm_eq_fourier_of_le_one hμ1.le hlam hpq hu hu
  obtain ⟨hint_r, hrep_r⟩ := re_wholeLine_fourier_diag hint_c hrep_c
  refine accretive_of_fourier_weight (fun ω ↦ ?_) (fun ω hω ↦ ?_) hint_r hrep_r
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact add_nonneg (mul_nonneg hp (re_temperedDiffSymbolLeft_nonneg hμ0.le hμ1.le hlam ω))
      (mul_nonneg hq (re_temperedDiffSymbolRight_nonneg hμ0.le hμ1.le hlam ω))
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact convex_comb_pos hp hq hpq (re_temperedDiffSymbolLeft_pos hμ0 hμ1 hlam hω)
      (re_temperedDiffSymbolRight_pos hμ0 hμ1 hlam hω)

/-- Plancherel $L^2$-accretivity and strict definiteness of $a_{pq}^\mu(u, u)$ in the
super-diffusive regime $1 < \mu < 2$. -/
theorem wholeLineBilinearForm_accretive_one_lt {μ lam p q : ℝ}
    (hμ1 : 1 < μ) (hμ2 : μ < 2) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u) :
    0 ≤ (wholeLineBilinearForm μ lam p q u u).re ∧
      ((wholeLineBilinearForm μ lam p q u u).re = 0 ↔ u = 0) := by
  obtain ⟨hint_c, hrep_c⟩ :=
    wholeLineBilinearForm_eq_fourier_of_one_lt hμ1 hμ2.le hlam hpq hu hu
  obtain ⟨hint_r, hrep_r⟩ := re_wholeLine_fourier_diag hint_c hrep_c
  refine accretive_of_fourier_weight (fun ω ↦ ?_) (fun ω hω ↦ ?_) hint_r hrep_r
  · simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp (re_temperedDiffSymbolLeft_nonpos hμ1.le hμ2 hlam ω))
      (mul_nonpos_of_nonneg_of_nonpos hq (re_temperedDiffSymbolRight_nonpos hμ1.le hμ2 hlam ω))]
  · simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hpos := convex_comb_pos hp hq hpq
      (neg_pos.mpr (re_temperedDiffSymbolLeft_neg hμ1 hμ2 hlam hω))
      (neg_pos.mpr (re_temperedDiffSymbolRight_neg hμ1 hμ2 hlam hω))
    linarith

/-- Unified Plancherel accretivity and strict definiteness of $a_{pq}^\mu(u, u)$ across
$(0, 1) \cup (1, 2)$ on the natural energy space. -/
theorem wholeLineBilinearForm_accretive {μ lam p q : ℝ} (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : (0 < μ ∧ μ < 1 ∧ MemTemperedSobolev μ lam u) ∨
      (1 < μ ∧ μ < 2 ∧ MemTemperedSobolev 1 lam u)) :
    0 ≤ (wholeLineBilinearForm μ lam p q u u).re ∧
      ((wholeLineBilinearForm μ lam p q u u).re = 0 ↔ u = 0) := by
  rcases hu with ⟨hμ0, hμ1, hu'⟩ | ⟨hμ1, hμ2, hu'⟩
  · exact wholeLineBilinearForm_accretive_lt_one hμ0 hμ1 hlam hp hq hpq hu'
  · exact wholeLineBilinearForm_accretive_one_lt hμ1 hμ2 hlam hp hq hpq hu'

/-- Directional reflection duality $a_{pq}^\mu(D_{-1} u, D_{-1} v) = a_{qp}^\mu(u, v)$. -/
theorem wholeLineBilinearForm_dilateNeg {μ lam : ℝ} (hlam : 0 < lam) (p q : ℝ)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (huv : (μ ≤ 1 ∧ MemTemperedSobolev μ lam u ∧ MemTemperedSobolev μ lam v) ∨
      (1 < μ ∧ μ ≤ 2 ∧ MemTemperedSobolev 1 lam u ∧ MemTemperedSobolev 1 lam v)) :
    wholeLineBilinearForm μ lam p q (dilateNeg u) (dilateNeg v) =
      wholeLineBilinearForm μ lam q p u v := by
  rcases huv with ⟨hμ1, hu, hv⟩ | ⟨hμ1, hμ2, hu, hv⟩
  · rw [wholeLineBilinearForm_of_le_one hμ1, wholeLineBilinearForm_of_le_one hμ1,
      temperedDerivLeftInfLp_dilateNeg hlam hu, temperedDerivLeftInfLp_dilateNeg hlam hv,
      integral_dilateNeg_mul_conj, integral_dilateNeg_mul_conj, integral_dilateNeg_mul_conj,
      integral_temperedDerivRightInfLp_mul_conj hlam hu hv,
      ← integral_temperedDerivLeftInfLp_mul_conj hlam hu hv]; ring
  · have hu_m1 : MemTemperedSobolev (μ - 1) lam u := hu.mono (by linarith) hlam
    have hv_m1 : MemTemperedSobolev (μ - 1) lam v := hv.mono (by linarith) hlam
    rw [wholeLineBilinearForm_eq_of_one_lt hμ1, wholeLineBilinearForm_eq_of_one_lt hμ1,
      temperedDerivLeftInfLp_dilateNeg hlam hu_m1, temperedDerivRightInfLp_dilateNeg hlam hv,
      temperedDerivRightInfLp_dilateNeg hlam hu, temperedDerivLeftInfLp_dilateNeg hlam hv_m1,
      derivLp_dilateNeg hlam hu, integral_dilateNeg_mul_conj, integral_dilateNeg_mul_conj,
      integral_dilateNeg_mul_conj]
    have hneg_deriv : ∫ x : ℝ, (-dilateNeg (derivLp lam u)) x * star (dilateNeg v x) =
        -∫ x : ℝ, derivLp lam u x * star (v x) := by
      have hc : ∫ x : ℝ, (-dilateNeg (derivLp lam u)) x * star (dilateNeg v x) =
          ∫ x : ℝ, -(dilateNeg (derivLp lam u) x * star (dilateNeg v x)) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (dilateNeg (derivLp lam u))] with x hx
        rw [hx, Pi.neg_apply, neg_mul]
      rw [hc, integral_neg, integral_dilateNeg_mul_conj]
    have hswap1 : ∫ x : ℝ, temperedDerivRightInfLp (μ - 1) lam u x *
          star (temperedDerivLeftInfLp 1 lam v x) =
        ∫ x : ℝ, temperedDerivRightInfLp 1 lam u x *
          star (temperedDerivLeftInfLp (μ - 1) lam v x) := by
      rw [integral_temperedDerivRight_mul_star_left hlam hu_m1 hv,
        integral_temperedDerivRight_mul_star_left hlam hu hv_m1, add_comm]
    have hswap2 : ∫ x : ℝ, temperedDerivLeftInfLp 1 lam u x *
          star (temperedDerivRightInfLp (μ - 1) lam v x) =
        ∫ x : ℝ, temperedDerivLeftInfLp (μ - 1) lam u x *
          star (temperedDerivRightInfLp 1 lam v x) := by
      rw [integral_temperedDerivLeft_mul_star_right hlam hu hv_m1,
        integral_temperedDerivLeft_mul_star_right hlam hu_m1 hv, add_comm]
    rw [hneg_deriv, hswap1, hswap2]; push_cast; ring

/-- Reflection symmetry at balanced weights $p = q = 1 / 2$:
$a_{1/2, 1/2}^\mu(D_{-1} u, D_{-1} v) = a_{1/2, 1/2}^\mu(u, v)$. -/
theorem wholeLineBilinearForm_symmetric_half {μ lam : ℝ} (hlam : 0 < lam)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (huv : (μ ≤ 1 ∧ MemTemperedSobolev μ lam u ∧ MemTemperedSobolev μ lam v) ∨
      (1 < μ ∧ μ ≤ 2 ∧ MemTemperedSobolev 1 lam u ∧ MemTemperedSobolev 1 lam v)) :
    wholeLineBilinearForm μ lam (1 / 2) (1 / 2) (dilateNeg u) (dilateNeg v) =
      wholeLineBilinearForm μ lam (1 / 2) (1 / 2) u v :=
  wholeLineBilinearForm_dilateNeg hlam (1 / 2) (1 / 2) huv

/-- Hermitian transpose duality $\overline{a_{pq}^\mu(u, v)} = a_{qp}^\mu(v, u)$ across both
regimes. -/
theorem star_wholeLineBilinearForm {μ lam : ℝ} (p q : ℝ)
    {u v : Lp ℂ 2 (volume : Measure ℝ)}
    (huv : μ ≤ 1 ∨ (1 < μ ∧ MemTemperedSobolev 1 lam u ∧ MemTemperedSobolev 1 lam v)) :
    star (wholeLineBilinearForm μ lam p q u v) = wholeLineBilinearForm μ lam q p v u := by
  have hconj_int : ∀ f g : Lp ℂ 2 (volume : Measure ℝ),
      star (∫ x : ℝ, f x * star (g x)) = ∫ x : ℝ, g x * star (f x) := fun f g ↦ by
    rw [RCLike.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun x ↦ by simp [mul_comm])
  rcases huv with hμ1 | ⟨hμ1, hu, hv⟩
  · rw [wholeLineBilinearForm_of_le_one hμ1, wholeLineBilinearForm_of_le_one hμ1,
      star_sub, star_add, star_mul', star_mul', star_mul', hconj_int, hconj_int, hconj_int]
    simp only [RCLike.star_def, Complex.conj_ofReal]; ring
  · rw [wholeLineBilinearForm_eq_of_one_lt hμ1, wholeLineBilinearForm_eq_of_one_lt hμ1,
      star_add, star_add, star_neg, star_add, star_mul', star_mul', star_mul', star_mul',
      hconj_int, hconj_int, hconj_int, hconj_int, integral_derivLp_mul_conj hv hu]
    simp only [RCLike.star_def, Complex.conj_ofReal]; push_cast; ring

/-- Concrete non-vacuity witness: for every $\mu \in (0, 1) \cup (1, 2)$, $\lambda > 0$, and
convex weights $p, q \ge 0$ with $p + q = 1$, there exists a non-zero profile
$u \in W_\lambda^{\mu, 2}(\mathbb{R}) \cap W_\lambda^{1, 2}(\mathbb{R})$ with strictly positive
dissipation $\mathrm{Re}\,a_{pq}^\mu(u, u) > 0$. -/
theorem exists_strictly_pos_wholeLineBilinearForm {μ lam p q : ℝ}
    (hμ : (0 < μ ∧ μ < 1) ∨ (1 < μ ∧ μ < 2)) (hlam : 0 < lam)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∃ u : Lp ℂ 2 (volume : Measure ℝ), u ≠ 0 ∧
      MemTemperedSobolev μ lam u ∧ MemTemperedSobolev 1 lam u ∧
      0 < (wholeLineBilinearForm μ lam p q u u).re := by
  have hw_mem : MemLp ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet (1 : ℂ)
      (Or.inr measure_Ioo_lt_top.ne)
  let w : Lp ℂ 2 (volume : Measure ℝ) := hw_mem.toLp _
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hae : ((Set.Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ)) =ᵐ[volume] 0 := by
      filter_upwards [hw_mem.coeFn_toLp.symm,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx1 hx2
      rw [hx1]; change w x = 0; rw [h0, hx2, Pi.zero_apply]
    have hm0 : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun x hx ↦ by
        change ¬ ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) x = 0)
        simp [Set.indicator_of_mem hx]) (ae_iff.mp hae)
    rw [Real.volume_Ioo] at hm0; norm_num at hm0
  let s : ℝ := max μ 1
  have hs0 : 0 ≤ s := le_trans zero_le_one (le_max_right μ 1)
  let u : Lp ℂ 2 (volume : Measure ℝ) := temperedIntegralLeftInfLp s lam w
  have hu_s : MemTemperedSobolev s lam u :=
    memTemperedSobolev_temperedIntegralLeftInfLp hs0 hlam w
  have hu_μ : MemTemperedSobolev μ lam u := hu_s.mono (le_max_left μ 1) hlam
  have hu_1 : MemTemperedSobolev 1 lam u := hu_s.mono (le_max_right μ 1) hlam
  have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne <| by
    have hinv := temperedDerivLeftInfLp_temperedIntegralLeftInfLp hs0 hlam w
    have hd0 : temperedDerivLeftInfLp s lam (0 : Lp ℂ 2 (volume : Measure ℝ)) = 0 := by
      apply angularFourierLp.injective; rw [map_zero]; apply Lp.ext
      filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp
          (temperedSobolevSubmodule s lam).zero_mem,
        Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ω h1 h2
      rw [h1, map_zero, h2, Pi.zero_apply, mul_zero]
    rw [show temperedIntegralLeftInfLp s lam w = u from rfl, h0, hd0] at hinv; exact hinv.symm
  have hacc := wholeLineBilinearForm_accretive hlam hp hq hpq
    (hμ.imp (fun h ↦ ⟨h.1, h.2, hu_μ⟩) (fun h ↦ ⟨h.1, h.2, hu_1⟩))
  exact ⟨u, hu_ne, hu_μ, hu_1, lt_of_le_of_ne hacc.1 fun h0 ↦ hu_ne (hacc.2.mp h0.symm)⟩

end Papers.arxiv_1703_04942
