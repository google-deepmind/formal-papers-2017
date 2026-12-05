module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Ferrari, Anna Scaglione, "An Active
   Sequential Xampling Detector for Spectrum Sensing", arXiv:1707.00566 (v2),
   https://arxiv.org/abs/1707.00566. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Xampling Signal Model and Observation Law

This module formalizes the analog multiband signal model, sub-Nyquist VCO mixing and low-pass
filter (LPF) baseband projection, and conditional sample observation distributions from Section 2
of Ferrari and Scaglione, *An Active Sequential Xampling Detector for Spectrum Sensing*
(`arXiv:1707.00566v2`).

1. **Sinc-modulated multiband basis and $L^2(\mathbb{R}, \mathbb{C})$ orthogonality**:
   For channel bandwidth $R_s > 0$ and integer band/time indices $i, k \in \mathbb{Z}$, the
   modulated sinc atoms $\psi_{i,k}(t) = e^{2\pi i R_s i t} \mathrm{sinc}(\pi(R_s t - k))$
   (`sincAtom`) arise as the inverse Fourier transform $\mathcal{F}^-$ of the frequency-localized
   complex exponentials `sincAtomSpectrum` supported on $[R_s i - R_s/2, R_s i + R_s/2]$. Using
   Plancherel unitarity on $L^2(\mathbb{R}, \mathbb{C})$ (`Lp.inner_fourier_eq`) via tempered
   distributions, we prove square-integrability and exact $L^2$ orthogonality:
   $\int_{\mathbb{R}} \overline{\psi_{i,k}(t)}\,\psi_{i',k'}(t)\,\mathrm{d}t =
   R_s^{-1}\mathbf{1}_{i=i' \land k=k'}$.
2. **Analog mixing and LPF baseband projection**:
   Defining the complex mixing weights `mixingCoeff`, multiband baseband-to-RF synthesis
   `multibandSignal`, and VCO mixing waveform `mixingSignal`, we show that
   $|a_{ki}|^2 = b_{ki}$ independently of the VCO phases (`normSq_mixingCoeff`), and prove that
   mixing `multibandSignal` with `mixingSignal` followed by ideal LPF sampling at $t = k / R_s$
   extracts $\sum_i a_i s_i x_i[k]$ (`integral_multiband_mul_mixing_mul_lpf_eq`).
3. **Sample distributions and non-Gaussian variance invariance**:
   Defining the variance parameter `thetaParam`
   ($\theta(\mathbf{b}, \mathbf{s}) = \sum_i b_i (s_i \varphi_i + n_i)$), we prove that linear
   mixing of independent proper complex Gaussian sub-band projections produces a proper complex
   Gaussian sample $c[k] \sim \mathcal{CN}(0, \theta)$ (`hasLaw_mixedSample_properComplexGaussian`),
   and when $\theta > 0$ its squared modulus $y[k] = |c[k]|^2$ follows the exponential law of
   rate $\theta^{-1}$ (`hasLaw_energySample_expMeasure`), with mean $\theta$ and variance
   $\theta^2$. Finally, without Gaussianity, any zero-mean, square-integrable, pairwise orthogonal
   sub-band components with second moments $s_i \varphi_i + n_i$ yield second moment $\theta$
   for the mixed sample (`integral_norm_sq_linearCombo_eq_thetaParam`).

## Main declarations

* `sincAtom`, `sincAtomSpectrum`, `integrable_sincAtomSpectrum`, `memLp_two_sincAtomSpectrum`,
  `fourierInv_sincAtomSpectrum`, `memLp_two_sincAtom`, `integrable_conj_sincAtom_mul_sincAtom`,
  `integral_star_sincAtom_mul_sincAtom`
* `mixingCoeff`, `multibandSignal`, `mixingSignal`, `normSq_mixingCoeff`,
  `integral_multiband_mul_mixing_mul_lpf_eq`, `convolution_multiband_mul_mixing_lpf_eq`
* `thetaParam`, `hasLaw_mixedSample_properComplexGaussian`, `hasLaw_energySample_expMeasure`,
  `integral_energySample_eq_thetaParam`, `variance_energySample_eq_thetaParam_sq`,
  `integral_norm_sq_linearCombo_eq_thetaParam`, `centered_norm_sq_linearCombo_eq_thetaParam`

## Source correspondence (`Active_Sequential_Sampling_DOUBLE.tex`)

* Eq. (3), lines 434–440: `sincAtom`, `sincAtomSpectrum`, `integral_star_sincAtom_mul_sincAtom`
* Eqs. (1)–(2), (4)–(7): `mixingCoeff`, `multibandSignal`, `mixingSignal`, `normSq_mixingCoeff`,
  `integral_multiband_mul_mixing_mul_lpf_eq`
* Eqs. (14)–(15), lines 442–464: `thetaParam`, `hasLaw_mixedSample_properComplexGaussian`,
  `hasLaw_energySample_expMeasure`, `integral_energySample_eq_thetaParam`,
  `variance_energySample_eq_thetaParam_sq`
* Remark 1 (lines 465–471): `integral_norm_sq_linearCombo_eq_thetaParam`,
  `centered_norm_sq_linearCombo_eq_thetaParam`

## Formalization notes / conventions

* Eq. (14) (line 457) writes $\theta[k] = \theta(\mathbf{b}_k, \mathbf{s}) \triangleq
  \mathbf{b}_k^T(\boldsymbol{\varphi} + \mathbf{n})$, omitting the state factor $s_i$ that
  appears in the conditional variance model $Y_{ki} \sim \mathcal{CN}(0, s_i\varphi_i + n_i)$
  (line 447) and in the group-testing hypothesis specification Eq. (30) (line 720).
  `thetaParam` preserves the exact $s_i$ dependence $\sum_i b_i ((s_i ? \varphi_i : 0) + n_i)$.
* Eq. (2) (line 388, expanding Eq. (1)) modulates $x_i(t)$ by $e^{-j 2\pi R_s (i-1) t}$ so that
  mixing with $g_k(t)$ (Eq. (4), line 417, using $e^{+j 2\pi R_s (i-1) t}$) downconverts band $i$
  to baseband, whereas Eq. (9) (line 439) prints $+j$ in the exponent. Here `multibandSignal`
  follows Eq. (2), and integer indices `i, k : ℤ` absorb the $i-1$ and $k-1$ shifts.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set TemperedDistribution TauCeti.Probability
open scoped ENNReal FourierTransform InnerProductSpace ComplexOrder Matrix SchwartzMap

namespace Papers.arxiv_1707_00566

/-! ### 1. Sinc-Modulated Multiband Basis and $L^2(\mathbb{R}, \mathbb{C})$ Orthogonality -/

/-- Sinc-modulated multiband basis atom at band index `i` and sample index `k` with single-band
bandwidth `R_s`. -/
def sincAtom (R_s : ℝ) (i k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) *
    (Real.sinc (Real.pi * (R_s * t - k)) : ℂ)

theorem sincAtom_def (R_s : ℝ) (i k : ℤ) :
    sincAtom R_s i k = fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) *
        (Real.sinc (Real.pi * (R_s * t - k)) : ℂ) := by
  unfold sincAtom; rfl

@[simp, grind =]
theorem sincAtom_apply (R_s : ℝ) (i k : ℤ) (t : ℝ) :
    sincAtom R_s i k t =
      Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) *
        (Real.sinc (Real.pi * (R_s * t - k)) : ℂ) := by
  unfold sincAtom; rfl

/-- Frequency-domain spectrum of `sincAtom R_s i k`, supported on `[R_s * i - R_s / 2, R_s * i +
R_s / 2]`. -/
def sincAtomSpectrum (R_s : ℝ) (i k : ℤ) (ξ : ℝ) : ℂ :=
  Set.indicator (Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2))
    (fun ξ ↦ (R_s : ℂ)⁻¹ *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((k : ℂ) / (R_s : ℂ)))) ξ

theorem sincAtomSpectrum_def (R_s : ℝ) (i k : ℤ) :
    sincAtomSpectrum R_s i k =
      Set.indicator (Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2))
        (fun ξ ↦ (R_s : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((k : ℂ) / (R_s : ℂ)))) := by
  unfold sincAtomSpectrum; rfl

@[simp, grind =]
theorem sincAtomSpectrum_apply (R_s : ℝ) (i k : ℤ) (ξ : ℝ) :
    sincAtomSpectrum R_s i k ξ =
      Set.indicator (Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2))
        (fun ξ ↦ (R_s : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((k : ℂ) / (R_s : ℂ)))) ξ := by
  unfold sincAtomSpectrum; rfl

/-- The frequency-domain atom `sincAtomSpectrum R_s i k` is integrable on `ℝ`. -/
theorem integrable_sincAtomSpectrum (R_s : ℝ) (i k : ℤ) :
    Integrable (sincAtomSpectrum R_s i k) volume := by
  have hcont : Continuous fun ξ : ℝ ↦
      (R_s : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((k : ℂ) / (R_s : ℂ))) :=
    by fun_prop
  exact (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc

/-- The frequency-domain atom `sincAtomSpectrum R_s i k` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_sincAtomSpectrum (R_s : ℝ) (i k : ℤ) :
    MemLp (sincAtomSpectrum R_s i k) 2 volume := by
  have hint := integrable_sincAtomSpectrum R_s i k
  refine (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr ?_
  have hcont_sq : Continuous fun ξ : ℝ ↦
      ‖(R_s : ℂ)⁻¹ *
        Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * ((k : ℂ) / (R_s : ℂ)))‖ ^ 2 := by
    fun_prop
  have hind := (hcont_sq.integrableOn_Icc (μ := volume) (a := R_s * i - R_s / 2)
    (b := R_s * i + R_s / 2)).integrable_indicator measurableSet_Icc
  refine hind.congr (.of_forall fun ξ ↦ ?_)
  simp only [sincAtomSpectrum_apply]
  by_cases hξ : ξ ∈ Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2) <;> simp [hξ]

private lemma fourierInv_apply_eq (g : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ g t = ∫ ξ : ℝ, g ξ * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private lemma exp_two_pi_I_int_mul (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

/-- For `0 < R_s`, the inverse Fourier integral of `sincAtomSpectrum R_s i k` equals
`sincAtom R_s i k` pointwise on `ℝ`. -/
theorem fourierInv_sincAtomSpectrum {R_s : ℝ} (hR : 0 < R_s) (i k : ℤ) (t : ℝ) :
    𝓕⁻ (sincAtomSpectrum R_s i k) t = sincAtom R_s i k t := by
  set a : ℝ := R_s * i - R_s / 2
  set b : ℝ := R_s * i + R_s / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hba : b - a = R_s := by dsimp [a, b]; ring
  have hR_ne : (R_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [fourierInv_apply_eq]
  have hint_ind :
      (fun ξ : ℝ ↦ sincAtomSpectrum R_s i k ξ *
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) =
      Set.indicator (Set.Icc a b) fun ξ : ℝ ↦
        (R_s : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) - (k : ℂ) / (R_s : ℂ)) * (ξ : ℂ)) := by
    ext ξ
    simp only [sincAtomSpectrum_apply]
    by_cases hξ : ξ ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, zero_mul]
  rw [hint_ind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
  by_cases htk : R_s * t - k = 0
  · have hmul_int : (R_s : ℂ) * (t : ℂ) = (k : ℂ) := by
      have h1 : (R_s : ℂ) * (t : ℂ) - (k : ℂ) = 0 := by exact_mod_cast htk
      exact sub_eq_zero.mp h1
    have htk' : (t : ℂ) - (k : ℂ) / (R_s : ℂ) = 0 := by
      rw [← hmul_int, mul_comm (R_s : ℂ), mul_div_cancel_right₀ _ hR_ne, sub_self]
    simp only [htk', mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, hba,
      Complex.real_smul, mul_one]
    rw [inv_mul_cancel₀ hR_ne, sincAtom_apply, htk, mul_zero, Real.sinc_zero, Complex.ofReal_one,
      mul_one]
    have hphase : 2 * (Real.pi : ℂ) * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ) =
        2 * Real.pi * Complex.I * ((i * k : ℤ) : ℂ) := by
      calc 2 * (Real.pi : ℂ) * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)
          = 2 * Real.pi * Complex.I * (i : ℂ) * ((R_s : ℂ) * (t : ℂ)) := by ring
        _ = 2 * Real.pi * Complex.I * ((i * k : ℤ) : ℂ) := by rw [hmul_int]; push_cast; ring
    rw [hphase, exp_two_pi_I_int_mul (i * k)]
  · set w : ℝ := R_s * t - k
    set c : ℂ := 2 * Real.pi * Complex.I * ((t : ℂ) - (k : ℂ) / (R_s : ℂ))
    have hc_eq : c = 2 * Real.pi * Complex.I * (w : ℂ) / (R_s : ℂ) := by
      dsimp [c, w]; push_cast; field_simp [hR_ne]
    have hw_ne : w ≠ 0 := htk
    have hc_ne : c ≠ 0 := by
      rw [hc_eq]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hw_ne)) hR_ne
    let F : ℝ → ℂ := fun ξ ↦ Complex.exp (c * (ξ : ℂ)) / c
    have hderiv : ∀ ξ ∈ Set.uIcc a b, HasDerivAt F (Complex.exp (c * (ξ : ℂ))) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
      simpa [F, mul_div_cancel_right₀ _ hc_ne] using (hlin.cexp).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b)]
    dsimp [F]
    set u : ℂ := 2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)
    set z : ℂ := ((Real.pi * w : ℝ) : ℂ)
    have hu_exp : Complex.exp (c * ((R_s * i : ℝ) : ℂ)) = Complex.exp u := by
      have harg : c * ((R_s * i : ℝ) : ℂ) = u - 2 * Real.pi * Complex.I * ((i * k : ℤ) : ℂ) := by
        rw [hc_eq]; dsimp [u, w]; push_cast; field_simp [hR_ne]
      rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, exp_two_pi_I_int_mul (i * k),
        inv_one, mul_one]
    have hcb : c * (b : ℂ) = c * ((R_s * i : ℝ) : ℂ) + z * Complex.I := by
      rw [hc_eq]; dsimp [b, z, w]; push_cast; field_simp [hR_ne]
    have hca : c * (a : ℂ) = c * ((R_s * i : ℝ) : ℂ) + -(z * Complex.I) := by
      rw [hc_eq]; dsimp [a, z, w]; push_cast; field_simp [hR_ne]; ring
    rw [← sub_div, hcb, hca, Complex.exp_add, Complex.exp_add, hu_exp, ← mul_sub]
    have hsin : Complex.exp (z * Complex.I) - Complex.exp (-(z * Complex.I)) =
        2 * Complex.I * Complex.sin z := by
      rw [Complex.exp_mul_I, show -(z * Complex.I) = (-z) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hsin, sincAtom_apply]
    have hpiw_ne : Real.pi * w ≠ 0 := mul_ne_zero Real.pi_ne_zero hw_ne
    rw [Real.sinc_of_ne_zero hpiw_ne, Complex.ofReal_div, Complex.ofReal_sin]
    change (R_s : ℂ)⁻¹ * (Complex.exp u * (2 * Complex.I * Complex.sin z) / c) =
      Complex.exp u * (Complex.sin z / z)
    rw [hc_eq]
    have hz_ne : z ≠ 0 := Complex.ofReal_ne_zero.mpr hpiw_ne
    dsimp [z]
    push_cast
    field_simp [hR_ne, hz_ne, Complex.I_ne_zero]

private lemma coeFn_fourierInv_sincAtomSpectrum_toLp {R_s : ℝ} (hR : 0 < R_s) (i k : ℤ) :
    (⇑(𝓕⁻ ((memLp_two_sincAtomSpectrum R_s i k).toLp (sincAtomSpectrum R_s i k)) :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] sincAtom R_s i k := by
  have hint := integrable_sincAtomSpectrum R_s i k
  have hmem := memLp_two_sincAtomSpectrum R_s i k
  have hcont : Continuous (sincAtom R_s i k) := by
    unfold sincAtom
    fun_prop
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hcont.locallyIntegrable fun φ ↦ ?_
  change ((𝓕⁻ (hmem.toLp (sincAtomSpectrum R_s i k)) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) φ =
    _
  rw [← Lp.fourierInv_toTemperedDistribution_eq,
    Lp.fourierInv_toTemperedDistribution_apply _ hint hmem.coeFn_toLp φ]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [fourierInv_sincAtomSpectrum hR i k t]

/-- For `0 < R_s`, `sincAtom R_s i k` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_sincAtom {R_s : ℝ} (hR : 0 < R_s) (i k : ℤ) :
    MemLp (sincAtom R_s i k) 2 volume :=
  (Lp.memLp _).ae_eq (coeFn_fourierInv_sincAtomSpectrum_toLp hR i k)

/-- For `0 < R_s`, the conjugate product `t ↦ star (sincAtom R_s i k t) * sincAtom R_s i' k' t` is
integrable on `ℝ`. -/
theorem integrable_conj_sincAtom_mul_sincAtom {R_s : ℝ} (hR : 0 < R_s) (i k i' k' : ℤ) :
    Integrable (fun t : ℝ ↦ star (sincAtom R_s i k t) * sincAtom R_s i' k' t) volume := by
  have hconj : MemLp (fun t : ℝ ↦ star (sincAtom R_s i k t)) 2 volume := by
    simpa only [Function.comp_def, Complex.star_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] using
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_two_sincAtom hR i k)
  exact hconj.integrable_mul (memLp_two_sincAtom hR i' k')

/-- **Exact $L^2(\mathbb{R}, \mathbb{C})$ orthogonality of the sinc-modulated multiband basis**:
for `0 < R_s`, `∫ t : ℝ, star (sincAtom R_s i k t) * sincAtom R_s i' k' t` equals
`(R_s : ℂ)⁻¹` when `i = i' ∧ k = k'` and `0` otherwise. -/
theorem integral_star_sincAtom_mul_sincAtom {R_s : ℝ} (hR : 0 < R_s) (i k i' k' : ℤ) :
    ∫ t : ℝ, star (sincAtom R_s i k t) * sincAtom R_s i' k' t =
      if i = i' ∧ k = k' then (R_s : ℂ)⁻¹ else 0 := by
  let F : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_two_sincAtomSpectrum R_s i k).toLp (sincAtomSpectrum R_s i k)
  let G : Lp ℂ 2 (volume : Measure ℝ) :=
    (memLp_two_sincAtomSpectrum R_s i' k').toLp (sincAtomSpectrum R_s i' k')
  have hu : (⇑(𝓕⁻ F : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] sincAtom R_s i k :=
    coeFn_fourierInv_sincAtomSpectrum_toLp hR i k
  have hv : (⇑(𝓕⁻ G : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] sincAtom R_s i' k' :=
    coeFn_fourierInv_sincAtomSpectrum_toLp hR i' k'
  have hL : ∫ t : ℝ, star (sincAtom R_s i k t) * sincAtom R_s i' k' t =
      ⟪(𝓕⁻ F : Lp ℂ 2 (volume : Measure ℝ)), (𝓕⁻ G : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with t ht ht'
    simp only [RCLike.inner_apply', Complex.star_def, ht, ht']
  have hunitary :
      ⟪(𝓕⁻ F : Lp ℂ 2 (volume : Measure ℝ)), (𝓕⁻ G : Lp ℂ 2 (volume : Measure ℝ))⟫_ℂ =
        ⟪F, G⟫_ℂ := by
    rw [← Lp.inner_fourier_eq, FourierInvPair.fourier_fourierInv_eq,
      FourierInvPair.fourier_fourierInv_eq]
  have hR_inner : ⟪F, G⟫_ℂ =
      ∫ ξ : ℝ, star (sincAtomSpectrum R_s i k ξ) * sincAtomSpectrum R_s i' k' ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_sincAtomSpectrum R_s i k).coeFn_toLp,
      (memLp_two_sincAtomSpectrum R_s i' k').coeFn_toLp] with ξ hξ1 hξ2
    simp only [F, G, RCLike.inner_apply', Complex.star_def, hξ1, hξ2]
  rw [hL, hunitary, hR_inner]
  by_cases hi : i = i'
  · subst hi
    set a : ℝ := R_s * i - R_s / 2
    set b : ℝ := R_s * i + R_s / 2
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hba : b - a = R_s := by dsimp [a, b]; ring
    have hR_ne : (R_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hprod_eq :
        (fun ξ : ℝ ↦ star (sincAtomSpectrum R_s i k ξ) * sincAtomSpectrum R_s i k' ξ) =
          Set.indicator (Set.Icc a b) fun ξ : ℝ ↦
            ((R_s : ℂ)⁻¹) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * (((k - k' : ℤ) : ℂ) / (R_s : ℂ)) *
                (ξ : ℂ)) := by
      ext ξ
      simp only [sincAtomSpectrum_apply]
      by_cases hξ : ξ ∈ Set.Icc a b
      · have hξ' : ξ ∈ Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2) := hξ
        rw [Set.indicator_of_mem hξ', Set.indicator_of_mem hξ', Set.indicator_of_mem hξ]
        simp only [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal,
          ← Complex.exp_conj, map_neg, map_mul, map_div₀, map_ofNat, map_intCast,
          Complex.conj_I]
        rw [mul_mul_mul_comm, ← Complex.exp_add, ← sq]
        congr 2
        push_cast
        ring
      · have hξ' : ξ ∉ Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2) := hξ
        rw [Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ,
          star_zero, zero_mul]
    rw [hprod_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
    by_cases hk : k = k'
    · subst hk
      simp only [sub_self, Int.cast_zero, zero_div, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, hba, Complex.real_smul, mul_one, true_and, ↓reduceIte]
      rw [sq, mul_assoc, inv_mul_cancel₀ hR_ne, mul_one]
    · have hk_ne : ((k - k' : ℤ) : ℂ) ≠ 0 :=
        Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk)
      set c : ℂ := 2 * Real.pi * Complex.I * (((k - k' : ℤ) : ℂ) / (R_s : ℂ))
      have hc_ne : c ≠ 0 := by
        dsimp [c]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (div_ne_zero hk_ne hR_ne)
      let H : ℝ → ℂ := fun ξ ↦ Complex.exp (c * (ξ : ℂ)) / c
      have hderiv : ∀ ξ ∈ Set.uIcc a b, HasDerivAt H (Complex.exp (c * (ξ : ℂ))) ξ :=
        fun ξ _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ξ := by
            simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
          simpa [H, mul_div_cancel_right₀ _ hc_ne] using (hlin.cexp).div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b)]
      dsimp [H]
      have hcb : c * (b : ℂ) = c * (a : ℂ) + 2 * Real.pi * Complex.I * ((k - k' : ℤ) : ℂ) := by
        have hbaC : (b : ℂ) - (a : ℂ) = (R_s : ℂ) := by exact_mod_cast hba
        calc c * (b : ℂ) = c * (a : ℂ) + c * ((b : ℂ) - (a : ℂ)) := by ring
          _ = c * (a : ℂ) + 2 * Real.pi * Complex.I * ((k - k' : ℤ) : ℂ) := by
              rw [hbaC]; dsimp [c]; field_simp [hR_ne]
      rw [← sub_div, hcb, Complex.exp_add, exp_two_pi_I_int_mul (k - k'), mul_one, sub_self,
        zero_div, mul_zero, ite_eq_right (by simp [hk])]
  · have hne1 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ R_s * i + R_s / 2 :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    have hne2 : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ≠ R_s * i - R_s / 2 :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    have hae : (fun ξ : ℝ ↦ star (sincAtomSpectrum R_s i k ξ) * sincAtomSpectrum R_s i' k' ξ) =ᵐ[
        volume] 0 := by
      filter_upwards [hne1, hne2] with ξ h1 h2
      simp only [Pi.zero_apply, sincAtomSpectrum_apply]
      by_cases hm1 : ξ ∈ Set.Icc (R_s * i - R_s / 2) (R_s * i + R_s / 2)
      · by_cases hm2 : ξ ∈ Set.Icc (R_s * i' - R_s / 2) (R_s * i' + R_s / 2)
        · exfalso
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · have hcast : (i : ℝ) + 1 ≤ (i' : ℝ) := by
              exact_mod_cast Int.add_one_le_iff.mpr hlt
            have hle : R_s * i + R_s / 2 ≤ R_s * i' - R_s / 2 := by nlinarith
            exact h1 (le_antisymm hm1.2 (hle.trans hm2.1))
          · have hcast : (i' : ℝ) + 1 ≤ (i : ℝ) := by
              exact_mod_cast Int.add_one_le_iff.mpr hgt
            have hle : R_s * i' + R_s / 2 ≤ R_s * i - R_s / 2 := by nlinarith
            exact h2 (le_antisymm (hm2.2.trans hle) hm1.1)
        · rw [Set.indicator_of_notMem hm2, mul_zero]
      · rw [Set.indicator_of_notMem hm1, star_zero, zero_mul]
    rw [integral_congr_ae hae, ite_eq_right (by simp [hi])]
    simp

/-! ### 2. Analog Mixing and LPF Baseband Projection -/

/-- Complex mixing coefficient `√(b i) * exp (I * phase i)` synthesized by the VCO bank for
sub-band `i`. -/
def mixingCoeff {ι : Type*} (b phase : ι → ℝ) (i : ι) : ℂ :=
  (Real.sqrt (b i) : ℂ) * Complex.exp (Complex.I * (phase i : ℂ))

theorem mixingCoeff_def {ι : Type*} (b phase : ι → ℝ) :
    mixingCoeff b phase = fun i : ι ↦
      (Real.sqrt (b i) : ℂ) * Complex.exp (Complex.I * (phase i : ℂ)) := by
  unfold mixingCoeff; rfl

@[simp, grind =]
theorem mixingCoeff_apply {ι : Type*} (b phase : ι → ℝ) (i : ι) :
    mixingCoeff b phase i =
      (Real.sqrt (b i) : ℂ) * Complex.exp (Complex.I * (phase i : ℂ)) := by
  unfold mixingCoeff; rfl

/-- Phase-invariance of the sensing weights: for `0 ≤ b i`, `‖mixingCoeff b phase i‖ ^ 2 = b i`,
so the sensing coefficient is independent of the VCO oscillator phase. -/
theorem normSq_mixingCoeff {ι : Type*} {b phase : ι → ℝ} {i : ι} (hb : 0 ≤ b i) :
    ‖mixingCoeff b phase i‖ ^ 2 = b i := by
  rw [mixingCoeff_apply, norm_mul, mul_comm Complex.I (phase i : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hb]

/-- Active-tone support invariance: when the analog mixer activates tones over a finite subset
`active` with `a i = ∑ u ∈ active, (if i = u then mixingCoeff b phase u else 0)`, `‖a i‖ ^ 2`
equals `b i` on `active` and `0` elsewhere. -/
theorem normSq_activeMixingCoeff {ι : Type*} [DecidableEq ι] (active : Finset ι)
    {b phase : ι → ℝ} (hb : ∀ u ∈ active, 0 ≤ b u) (i : ι) :
    ‖∑ u ∈ active, (if i = u then mixingCoeff b phase u else 0)‖ ^ 2 =
      if i ∈ active then b i else 0 := by
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · exact normSq_mixingCoeff (hb i hi)
  · simp

/-- Multiband analog signal synthesized over sub-bands `bands` and symbol indices `samples` with
channel occupancy `s`, sub-band symbols `xCoeff`, and sub-band bandwidth `R_s`. -/
def multibandSignal (R_s : ℝ) (bands samples : Finset ℤ) (s : ℤ → Bool)
    (xCoeff : ℤ → ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ bands, (if s i then (1 : ℂ) else 0) *
    (∑ m ∈ samples, xCoeff i m * (Real.sinc (Real.pi * (R_s * t - m)) : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ))

theorem multibandSignal_def (R_s : ℝ) (bands samples : Finset ℤ) (s : ℤ → Bool)
    (xCoeff : ℤ → ℤ → ℂ) :
    multibandSignal R_s bands samples s xCoeff = fun t : ℝ ↦
      ∑ i ∈ bands, (if s i then (1 : ℂ) else 0) *
        (∑ m ∈ samples, xCoeff i m * (Real.sinc (Real.pi * (R_s * t - m)) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) := by
  unfold multibandSignal; rfl

@[simp, grind =]
theorem multibandSignal_apply (R_s : ℝ) (bands samples : Finset ℤ) (s : ℤ → Bool)
    (xCoeff : ℤ → ℤ → ℂ) (t : ℝ) :
    multibandSignal R_s bands samples s xCoeff t =
      ∑ i ∈ bands, (if s i then (1 : ℂ) else 0) *
        (∑ m ∈ samples, xCoeff i m * (Real.sinc (Real.pi * (R_s * t - m)) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) := by
  unfold multibandSignal; rfl

/-- Analog mixing waveform `g(t) = ∑ j ∈ bands, a j * exp (2π I R_s j t)` generated by the VCO
bank. -/
def mixingSignal (R_s : ℝ) (bands : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ bands, a j * Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (j : ℂ) * (t : ℂ))

theorem mixingSignal_def (R_s : ℝ) (bands : Finset ℤ) (a : ℤ → ℂ) :
    mixingSignal R_s bands a = fun t : ℝ ↦
      ∑ j ∈ bands, a j * Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (j : ℂ) * (t : ℂ)) := by
  unfold mixingSignal; rfl

@[simp, grind =]
theorem mixingSignal_apply (R_s : ℝ) (bands : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    mixingSignal R_s bands a t =
      ∑ j ∈ bands, a j * Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (j : ℂ) * (t : ℂ)) := by
  unfold mixingSignal; rfl

private lemma star_sincAtom_mul_sincAtom (R_s : ℝ) (i m j k : ℤ) (t : ℝ) :
    star (sincAtom R_s i m t) * sincAtom R_s j k t =
      (Real.sinc (Real.pi * (R_s * t - m)) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (R_s : ℂ) * (i : ℂ) * (t : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (R_s : ℂ) * (j : ℂ) * (t : ℂ)) *
        (Real.sinc (Real.pi * (R_s * t - k)) : ℂ) := by
  rw [sincAtom_apply, sincAtom_apply]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    map_ofNat, map_intCast, Complex.conj_I, mul_neg, neg_mul]
  ring

private lemma multiband_mul_mixing_mul_lpf_eq_sum (R_s : ℝ) (bands samples : Finset ℤ)
    (s : ℤ → Bool) (xCoeff : ℤ → ℤ → ℂ) (a : ℤ → ℂ) (k : ℤ) (t : ℝ) :
    multibandSignal R_s bands samples s xCoeff t * mixingSignal R_s bands a t *
        ((R_s * Real.sinc (Real.pi * (R_s * t - k)) : ℝ) : ℂ) =
      ∑ i ∈ bands, ∑ j ∈ bands, ∑ m ∈ samples,
        (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
          (star (sincAtom R_s i m t) * sincAtom R_s j k t) := by
  rw [multibandSignal_apply, mixingSignal_apply, Complex.ofReal_mul]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [star_sincAtom_mul_sincAtom]
  ring

/-- **Baseband projection of the mixed multiband signal**: for `0 < R_s` and `k ∈ samples`,
mixing `multibandSignal` with `mixingSignal` and projecting against the ideal LPF kernel
`t ↦ R_s * sinc (π * (R_s * t - k))` extracts
`∑ i ∈ bands, a i * (if s i then 1 else 0) * xCoeff i k`. -/
theorem integral_multiband_mul_mixing_mul_lpf_eq {R_s : ℝ} (hR : 0 < R_s)
    (bands samples : Finset ℤ) (s : ℤ → Bool) (xCoeff : ℤ → ℤ → ℂ) (a : ℤ → ℂ)
    {k : ℤ} (hk : k ∈ samples) :
    ∫ t : ℝ, multibandSignal R_s bands samples s xCoeff t * mixingSignal R_s bands a t *
        ((R_s * Real.sinc (Real.pi * (R_s * t - k)) : ℝ) : ℂ) =
      ∑ i ∈ bands, a i * (if s i then (1 : ℂ) else 0) * xCoeff i k := by
  have hint : ∀ i ∈ bands, ∀ j ∈ bands, ∀ m ∈ samples,
      Integrable (fun t : ℝ ↦
        (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
          (star (sincAtom R_s i m t) * sincAtom R_s j k t)) volume := fun i _ j _ m _ ↦
    (integrable_conj_sincAtom_mul_sincAtom hR i m j k).const_mul _
  have h1 : ∀ i ∈ bands, ∀ j ∈ bands,
      Integrable (fun t : ℝ ↦ ∑ m ∈ samples,
        (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
          (star (sincAtom R_s i m t) * sincAtom R_s j k t)) volume := fun i hi j hj ↦
    integrable_finsetSum samples fun m hm ↦ hint i hi j hj m hm
  have h2 : ∀ i ∈ bands,
      Integrable (fun t : ℝ ↦ ∑ j ∈ bands, ∑ m ∈ samples,
        (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
          (star (sincAtom R_s i m t) * sincAtom R_s j k t)) volume := fun i hi ↦
    integrable_finsetSum bands fun j hj ↦ h1 i hi j hj
  simp_rw [multiband_mul_mixing_mul_lpf_eq_sum]
  rw [integral_finsetSum bands h2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum bands (h1 i hi)]
  have hinner : ∀ j ∈ bands,
      (∫ t : ℝ, ∑ m ∈ samples,
        (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
          (star (sincAtom R_s i m t) * sincAtom R_s j k t)) =
      if i = j then a j * (if s i then (1 : ℂ) else 0) * xCoeff i k else 0 := by
    intro j hj
    rw [integral_finsetSum samples (hint i hi j hj)]
    have hterm : ∀ m ∈ samples,
        (∫ t : ℝ,
          (a j * (if s i then (1 : ℂ) else 0) * xCoeff i m * (R_s : ℂ)) *
            (star (sincAtom R_s i m t) * sincAtom R_s j k t)) =
        if k = m then (if i = j then a j * (if s i then (1 : ℂ) else 0) * xCoeff i m else 0)
        else 0 := by
      intro m _
      rw [integral_const_mul, integral_star_sincAtom_mul_sincAtom hR i m j k]
      by_cases hij : i = j <;> by_cases hkm : k = m
      · subst hij; subst hkm
        simp [mul_assoc, Complex.ofReal_ne_zero.mpr hR.ne']
      · simp [hij, hkm, Ne.symm hkm]
      · simp [hij, hkm]
      · simp [hij, hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    simp only [hk, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq]
  simp only [hi, ↓reduceIte]

/-- **Convolution form of LPF sampling** at `t = k / R_s` (`T_s = R_s⁻¹`): convolving the mixed
signal with the ideal LPF impulse response `τ ↦ R_s * sinc (π * R_s * τ)` and sampling at `k / R_s`
equals `∑ i ∈ bands, a i * (if s i then 1 else 0) * xCoeff i k`. -/
theorem convolution_multiband_mul_mixing_lpf_eq {R_s : ℝ} (hR : 0 < R_s)
    (bands samples : Finset ℤ) (s : ℤ → Bool) (xCoeff : ℤ → ℤ → ℂ) (a : ℤ → ℂ)
    {k : ℤ} (hk : k ∈ samples) :
    ∫ τ : ℝ, multibandSignal R_s bands samples s xCoeff τ * mixingSignal R_s bands a τ *
        ((R_s * Real.sinc (Real.pi * R_s * ((k : ℝ) * R_s⁻¹ - τ)) : ℝ) : ℂ) =
      ∑ i ∈ bands, a i * (if s i then (1 : ℂ) else 0) * xCoeff i k := by
  have heq : (fun τ : ℝ ↦
      multibandSignal R_s bands samples s xCoeff τ * mixingSignal R_s bands a τ *
        ((R_s * Real.sinc (Real.pi * R_s * ((k : ℝ) * R_s⁻¹ - τ)) : ℝ) : ℂ)) =
      fun τ : ℝ ↦
        multibandSignal R_s bands samples s xCoeff τ * mixingSignal R_s bands a τ *
          ((R_s * Real.sinc (Real.pi * (R_s * τ - k)) : ℝ) : ℂ) := by
    ext τ
    have harg : Real.pi * R_s * ((k : ℝ) * R_s⁻¹ - τ) = -(Real.pi * (R_s * τ - k)) := by
      field_simp [hR.ne']
      ring
    rw [harg, Real.sinc_neg]
  rw [heq]
  exact integral_multiband_mul_mixing_mul_lpf_eq hR bands samples s xCoeff a hk

/-! ### 3. Sample Laws and Non-Gaussian Variance Invariance (Remark 1) -/

/-- Effective conditional variance parameter `θ(b, s) = ∑ i, b i * ((if s i then φ i else 0) + n i)`
for sensing vector `b`, occupancy state `s`, signal powers `φ`, and noise powers `n`. -/
def thetaParam {ι : Type*} [Fintype ι] (b : ι → ℝ) (s : ι → Bool) (φ n : ι → ℝ) : ℝ :=
  ∑ i, b i * ((if s i then φ i else 0) + n i)

theorem thetaParam_def {ι : Type*} [Fintype ι] (b : ι → ℝ) (s : ι → Bool) :
    thetaParam b s = fun φ n ↦ ∑ i, b i * ((if s i then φ i else 0) + n i) := by
  unfold thetaParam; rfl

@[simp, grind =]
theorem thetaParam_apply {ι : Type*} [Fintype ι] (b : ι → ℝ) (s : ι → Bool) (φ n : ι → ℝ) :
    thetaParam b s φ n = ∑ i, b i * ((if s i then φ i else 0) + n i) := by
  unfold thetaParam; rfl

/-- Nonnegativity of `thetaParam` when sensing weights, signal powers, and noise powers are
nonnegative. -/
theorem thetaParam_nonneg {ι : Type*} [Fintype ι] {b : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i) :
    0 ≤ thetaParam b s φ n := by
  rw [thetaParam_apply]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (add_nonneg ?_ (hn i))
  split_ifs
  · exact hφ i
  · exact le_rfl

private lemma diagonal_state_cov_posSemidef {ι : Type*} [DecidableEq ι]
    {s : ι → Bool} {φ n : ι → ℝ} (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i) :
    (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨?_, by simp⟩
  refine add_nonneg ?_ (hn i)
  split_ifs
  · exact hφ i
  · exact le_rfl

private lemma mixedSample_cov_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b phase : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (s : ι → Bool) (φ n : ι → ℝ) :
    (Matrix.of fun (_ : Fin 1) i ↦ mixingCoeff b phase i) *
        (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ)) *
        (Matrix.of fun (_ : Fin 1) i ↦ mixingCoeff b phase i)ᴴ =
      Matrix.of fun _ _ : Fin 1 ↦ (thetaParam b s φ n : ℂ) := by
  ext a b'
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [thetaParam_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_mul, ← normSq_mixingCoeff (phase := phase) (hb i)]
  have hnorm : ((‖mixingCoeff b phase i‖ ^ 2 : ℝ) : ℂ) =
      mixingCoeff b phase i * star (mixingCoeff b phase i) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm]
  ring

/-- **Conditional complex Gaussian law of the mixed baseband sample**: if `Y` has independent
diagonal proper complex Gaussian law with coordinate variances `(if s i then φ i else 0) + n i`,
then the linear combination `∑ i, mixingCoeff b phase i * Y ω i` has centered proper complex
Gaussian law with variance `thetaParam b s φ n`. -/
theorem hasLaw_mixedSample_properComplexGaussian {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    HasLaw (fun ω (_ : Fin 1) ↦ ∑ i, mixingCoeff b phase i * Y ω i)
      (properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ (thetaParam b s φ n : ℂ))) P := by
  let L : Matrix (Fin 1) ι ℂ := Matrix.of fun _ i ↦ mixingCoeff b phase i
  have hC := diagonal_state_cov_posSemidef (s := s) hφ hn
  have haff := hY.affine_properComplexGaussianMeasure hC L 0
  have hfun : (fun ω ↦ L *ᵥ Y ω + 0) =
      fun ω (_ : Fin 1) ↦ ∑ i, mixingCoeff b phase i * Y ω i := by
    ext ω _
    simp [L, Matrix.mulVec, dotProduct]
  have hm : L *ᵥ (0 : ι → ℂ) + 0 = 0 := by simp
  rw [hfun, hm, mixedSample_cov_eq hb s φ n] at haff
  exact haff

/-- **Exponential law of the energy sample**: when `0 < thetaParam b s φ n`, the energy
statistic `‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2` has law `expMeasure (thetaParam b s φ n)⁻¹`. -/
theorem hasLaw_energySample_expMeasure {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (htheta : 0 < thetaParam b s φ n)
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    HasLaw (fun ω ↦ ‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2)
      (expMeasure (thetaParam b s φ n)⁻¹) P := by
  let L : Matrix (Fin 1) ι ℂ := Matrix.of fun _ i ↦ mixingCoeff b phase i
  have hC₁ : (Matrix.of fun _ _ : Fin 1 ↦ (thetaParam b s φ n : ℂ)).PosSemidef := by
    rw [← mixedSample_cov_eq (phase := phase) hb s φ n]
    exact (diagonal_state_cov_posSemidef (s := s) hφ hn).mul_mul_conjTranspose_same L
  have hmod := (hasLaw_mixedSample_properComplexGaussian hb hφ hn hY
    (phase := phase)).norm_sq_sub_eval_properComplexGaussianMeasure hC₁ 0
  simp only [Pi.zero_apply, sub_zero, Matrix.of_apply, Complex.ofReal_re] at hmod
  rwa [expMeasure_map_const_mul (r := 1) htheta, one_div] at hmod

/-- **Expectation of the energy sample**: under the hypotheses of `hasLaw_energySample_expMeasure`,
`𝔼[y] = thetaParam b s φ n`. -/
theorem integral_energySample_eq_thetaParam {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (htheta : 0 < thetaParam b s φ n)
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    ∫ ω, ‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2 ∂P = thetaParam b s φ n := by
  have hlaw := hasLaw_energySample_expMeasure hb hφ hn htheta hY (phase := phase)
  rw [hlaw.integral_eq, TauCeti.Probability.integral_id_expMeasure (inv_pos.mpr htheta), inv_inv]

/-- **Variance of the energy sample**: under the hypotheses of `hasLaw_energySample_expMeasure`,
`Var[y] = (thetaParam b s φ n) ^ 2`. -/
theorem variance_energySample_eq_thetaParam_sq {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ι → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hφ : ∀ i, 0 ≤ φ i) (hn : ∀ i, 0 ≤ n i)
    (htheta : 0 < thetaParam b s φ n)
    (hY : HasLaw Y (properComplexGaussianMeasure 0
      (Matrix.diagonal fun i ↦ (((if s i then φ i else 0) + n i : ℝ) : ℂ))) P) :
    Var[fun ω ↦ ‖∑ i, mixingCoeff b phase i * Y ω i‖ ^ 2; P] = thetaParam b s φ n ^ 2 := by
  have hlaw := hasLaw_energySample_expMeasure hb hφ hn htheta hY (phase := phase)
  rw [hlaw.variance_eq, TauCeti.Probability.variance_id_expMeasure (inv_pos.mpr htheta), inv_pow,
    inv_inv]

/-- **Second-moment invariance without Gaussianity**: for any square-integrable, pairwise
orthogonal (`∫ star (Z i ω) * Z j ω ∂P = 0` for `i ≠ j`) random variables `Z` with
`∫ ‖Z i ω‖ ^ 2 ∂P = (if s i then φ i else 0) + n i`, the mixed sample has second moment
`thetaParam b s φ n`. -/
theorem integral_norm_sq_linearCombo_eq_thetaParam {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hZ_mem : ∀ i, MemLp (Z i) 2 P)
    (horth : ∀ i j, i ≠ j → ∫ ω, star (Z i ω) * Z j ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = (if s i then φ i else 0) + n i) :
    ∫ ω, ‖∑ i, mixingCoeff b phase i * Z i ω‖ ^ 2 ∂P = thetaParam b s φ n := by
  classical
  have hconj_mem : ∀ i, MemLp (fun ω ↦ star (Z i ω)) 2 P := fun i ↦ by
    simpa only [Function.comp_def, Complex.star_def, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] using Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hZ_mem i)
  have hint_prod : ∀ i j, Integrable (fun ω ↦ star (Z i ω) * Z j ω) P := fun i j ↦
    (hconj_mem i).integrable_mul (hZ_mem j)
  have hint_term : ∀ i j, Integrable (fun ω ↦
      (star (mixingCoeff b phase i) * mixingCoeff b phase j) *
        (star (Z i ω) * Z j ω)) P := fun i j ↦
    (hint_prod i j).const_mul _
  have hint_sum : ∀ i, Integrable (fun ω ↦ ∑ j,
      (star (mixingCoeff b phase i) * mixingCoeff b phase j) *
        (star (Z i ω) * Z j ω)) P := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j
  have hexpand : ∀ ω, ((‖∑ i, mixingCoeff b phase i * Z i ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (star (mixingCoeff b phase i) * mixingCoeff b phase j) *
        (star (Z i ω) * Z j ω) := fun ω ↦ by
    have hnorm : ((‖∑ i, mixingCoeff b phase i * Z i ω‖ ^ 2 : ℝ) : ℂ) =
        star (∑ i, mixingCoeff b phase i * Z i ω) *
          (∑ j, mixingCoeff b phase j * Z j ω) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hnorm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul']
    ring
  apply Complex.ofReal_inj.mp
  rw [← integral_complex_ofReal]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_sum i]
  rw [thetaParam_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_term i j]
  have hinner : ∀ j,
      (∫ ω, (star (mixingCoeff b phase i) * mixingCoeff b phase j) *
        (star (Z i ω) * Z j ω) ∂P) =
        if i = j then (b i : ℂ) * (((if s i then φ i else 0) + n i : ℝ) : ℂ) else 0 := by
    intro j
    rw [integral_const_mul]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have hZsq : (fun ω ↦ star (Z i ω) * Z i ω) = fun ω ↦ ((‖Z i ω‖ ^ 2 : ℝ) : ℂ) := by
        ext ω
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
      have hcsq : star (mixingCoeff b phase i) * mixingCoeff b phase i = (b i : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          normSq_mixingCoeff (hb i)]
      rw [hZsq, integral_complex_ofReal, hvar i, hcsq]
    · rw [ite_eq_right hij, horth i j hij, mul_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Complex.ofReal_mul]

/-- The mixed combination `∑ i, mixingCoeff b phase i * Z i ω` of zero-mean square-integrable
random variables has zero mean. -/
theorem integral_linearCombo_eq_zero {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ι → Ω → ℂ} {b phase : ι → ℝ}
    (hZ_mem : ∀ i, MemLp (Z i) 2 P) (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0) :
    ∫ ω, ∑ i, mixingCoeff b phase i * Z i ω ∂P = 0 := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ mixingCoeff b phase i * Z i ω) P := fun i _ ↦
    ((hZ_mem i).integrable one_le_two).const_mul _
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hmean i, mul_zero]

/-- **Centered variance invariance without Gaussianity**: if in addition `Z` has zero mean on a
finite measure space, the centered second moment `∫ ‖C - 𝔼[C]‖² ∂P` of the mixed sample
`C = ∑ i, mixingCoeff b phase i * Z i` equals `thetaParam b s φ n`. -/
theorem centered_norm_sq_linearCombo_eq_thetaParam {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Z : ι → Ω → ℂ}
    {b phase : ι → ℝ} {s : ι → Bool} {φ n : ι → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hZ_mem : ∀ i, MemLp (Z i) 2 P)
    (hmean : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (horth : ∀ i j, i ≠ j → ∫ ω, star (Z i ω) * Z j ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂P = (if s i then φ i else 0) + n i) :
    ∫ ω, ‖(∑ i, mixingCoeff b phase i * Z i ω) -
        ∫ ω', (∑ i, mixingCoeff b phase i * Z i ω') ∂P‖ ^ 2 ∂P =
      thetaParam b s φ n := by
  simp_rw [integral_linearCombo_eq_zero hZ_mem hmean, sub_zero]
  exact integral_norm_sq_linearCombo_eq_thetaParam hb hZ_mem horth hvar

end Papers.arxiv_1707_00566
