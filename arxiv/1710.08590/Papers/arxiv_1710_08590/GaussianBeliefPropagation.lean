module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Nan Wu, Qinghua Guo, Yonghui
   Li, Chengwen Xing, Jingming Kuang, "Iterative Receivers for Downlink MIMO-SCMA: Message
   Passing and Distributed Cooperative Detection", arXiv:1710.08590 (v1),
   https://arxiv.org/abs/1710.08590. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_08590.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gaussian Belief Propagation and Complex Expectation Propagation

Real and circular complex Gaussian densities, expectation propagation (EP) moment matching over
complex constellations, scalar BP mean/variance update rules on the stretched factor graph, and
Case 1 errata witnesses from Section III.B (`MIMO-SCMA_wu.tex:204–268`, `arXiv:1710.08590v1`)
under standard Lean axioms. Continuous Lebesgue integral derivations and Algorithm 1
(`Stretch-BP-EP`) live in `Papers/arxiv_1710_08590/StretchBpEpAlgorithm.lean`.
-/

public section

open scoped BigOperators
open MeasureTheory

namespace Papers.arxiv_1710_08590

/-! ### Real and Complex Circular Gaussian Densities and Normalization Integrals -/

/-- Parameterized complex Gaussian message with complex mean and real variance. -/
@[ext] structure GaussianMsg where
  /-- Mean of the Gaussian message. -/ mean : ℂ
  /-- Variance of the Gaussian message. -/ var : ℝ

/-- Embed a real Gaussian parameter pair $(m, v)$ into `GaussianMsg`. -/
def GaussianMsg.ofReal (m v : ℝ) : GaussianMsg := ⟨(m : ℂ), v⟩
@[simp, grind =] theorem GaussianMsg.ofReal_mean (m v : ℝ) :
    (GaussianMsg.ofReal m v).mean = (m : ℂ) := by rfl
@[simp, grind =] theorem GaussianMsg.ofReal_var (m v : ℝ) :
    (GaussianMsg.ofReal m v).var = v := by rfl

/-- Unnormalized scalar real Gaussian kernel $\exp(-(x - m)^2 / (2 v))$. -/
noncomputable def gaussianKernel (m v x : ℝ) : ℝ := Real.exp (- (x - m) ^ 2 / (2 * v))
theorem gaussianKernel_def (m v x : ℝ) :
    gaussianKernel m v x = Real.exp (- (x - m) ^ 2 / (2 * v)) := by rfl
theorem gaussianKernel_pos (m v x : ℝ) : 0 < gaussianKernel m v x := Real.exp_pos _

/-- Power-scaling law for real Gaussian kernels when $\gamma \neq 0$. -/
theorem gaussianKernel_rpow (m v : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    (gaussianKernel m v x) ^ γ = gaussianKernel m (v / γ) x := by
  rw [gaussianKernel_def, gaussianKernel_def, ← Real.exp_mul]; congr 1; field_simp [hγ]

/-- Algebraic product of two powered real Gaussian kernels. -/
theorem gaussianKernel_rpow_mul (m₁ : ℝ) {v₁ γ₁ : ℝ} (m₂ : ℝ) {v₂ γ₂ : ℝ} (x : ℝ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hp : γ₁ / v₁ + γ₂ / v₂ ≠ 0) :
    (gaussianKernel m₁ v₁ x) ^ γ₁ * (gaussianKernel m₂ v₂ x) ^ γ₂ =
      gaussianKernel m₁ (v₁ / γ₁ + v₂ / γ₂) m₂ * gaussianKernel
        ((γ₁ / v₁ + γ₂ / v₂)⁻¹ * (γ₁ * m₁ / v₁ + γ₂ * m₂ / v₂)) (γ₁ / v₁ + γ₂ / v₂)⁻¹ x := by
  rw [gaussianKernel_rpow m₁ v₁ hγ₁, gaussianKernel_rpow m₂ v₂ hγ₂]
  simp only [gaussianKernel_def, ← Real.exp_add]
  have hp₁ : γ₁ / v₁ ≠ 0 := div_ne_zero hγ₁ hv₁; have hp₂ : γ₂ / v₂ ≠ 0 := div_ne_zero hγ₂ hv₂
  set p₁ := γ₁ / v₁; set p₂ := γ₂ / v₂
  rw [← inv_div γ₁ v₁, ← inv_div γ₂ v₂, show γ₁ * m₁ / v₁ = p₁ * m₁ by ring,
    show γ₂ * m₂ / v₂ = p₂ * m₂ by ring,
    show p₁⁻¹ + p₂⁻¹ = (p₁ + p₂) / (p₁ * p₂) by field_simp [hp₁, hp₂]; ring]
  congr 1; field_simp [hp₁, hp₂, hp]; dsimp only [p₁, p₂]; field_simp [hv₁, hv₂]; ring

/-- Normalized real Gaussian density $(2 \pi v)^{-1/2} \exp(-(x - m)^2 / (2 v))$. -/
noncomputable def gaussianPDF (m v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * gaussianKernel m v x
theorem gaussianPDF_def (m v x : ℝ) :
    gaussianPDF m v x = (Real.sqrt (2 * Real.pi * v))⁻¹ * gaussianKernel m v x := by rfl
theorem gaussianPDF_eq_gaussianPDFReal (m : ℝ) {v : ℝ} (hv : 0 ≤ v) (x : ℝ) :
    gaussianPDF m v x = ProbabilityTheory.gaussianPDFReal m (⟨v, hv⟩ : NNReal) x := by
  rw [gaussianPDF_def, gaussianKernel_def,
    ProbabilityTheory.gaussianPDFReal_def m (⟨v, hv⟩ : NNReal)]; rfl
theorem integrable_gaussianPDF (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : Integrable (gaussianPDF m v) := by
  rw [show gaussianPDF m v = ProbabilityTheory.gaussianPDFReal m (⟨v, hv⟩ : NNReal) from
    funext (gaussianPDF_eq_gaussianPDFReal m hv)]
  exact ProbabilityTheory.integrable_gaussianPDFReal m (⟨v, hv⟩ : NNReal)

/-- Normalization of the real Gaussian density for $v > 0$. -/
theorem integral_gaussianPDF (m : ℝ) {v : ℝ} (hv : 0 < v) : ∫ x : ℝ, gaussianPDF m v x = 1 := by
  rw [show gaussianPDF m v = ProbabilityTheory.gaussianPDFReal m (⟨v, hv.le⟩ : NNReal) from
    funext (gaussianPDF_eq_gaussianPDFReal m hv.le)]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one m (ne_of_apply_ne NNReal.toReal hv.ne')

/-- Exact product identity for two real Gaussian densities with $v_1, v_2 > 0$. -/
theorem gaussianPDF_mul_eq (m₁ : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁) (m₂ : ℝ) {v₂ : ℝ} (hv₂ : 0 < v₂)
    (x : ℝ) : gaussianPDF m₁ v₁ x * gaussianPDF m₂ v₂ x = gaussianPDF m₁ (v₁ + v₂) m₂ *
      gaussianPDF ((v₁⁻¹ + v₂⁻¹)⁻¹ * (m₁ / v₁ + m₂ / v₂)) (v₁⁻¹ + v₂⁻¹)⁻¹ x := by
  have hsum : v₁⁻¹ + v₂⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hv₁) (inv_pos.mpr hv₂)).ne'
  have hker := gaussianKernel_rpow_mul m₁ m₂ x hv₁.ne' hv₂.ne' one_ne_zero one_ne_zero
    (by simpa only [one_div] using hsum)
  simp only [Real.rpow_one, div_one, one_mul, one_div] at hker
  have hnorm : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v₁ + v₂)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₁⁻¹ + v₂⁻¹)⁻¹))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp [hv₁.ne', hv₂.ne', hsum]; ring
  simp only [gaussianPDF_def]; rw [mul_mul_mul_comm, hnorm, hker]; ring

/-- Exact convolution of two 1D real Gaussian densities. -/
theorem integral_gaussianPDF_mul_sub (m₁ : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁)
    (m₂ : ℝ) {v₂ : ℝ} (hv₂ : 0 < v₂) (x : ℝ) :
    ∫ y : ℝ, gaussianPDF m₁ v₁ y * gaussianPDF m₂ v₂ (x - y) =
      gaussianPDF (m₁ + m₂) (v₁ + v₂) x := by
  simp_rw [show ∀ y, gaussianPDF m₂ v₂ (x - y) = gaussianPDF (x - m₂) v₂ y from fun y ↦ by
      simp only [gaussianPDF_def, gaussianKernel_def]; congr 3; ring,
    fun y ↦ gaussianPDF_mul_eq m₁ hv₁ (x - m₂) hv₂ y,
    show gaussianPDF m₁ (v₁ + v₂) (x - m₂) = gaussianPDF (m₁ + m₂) (v₁ + v₂) x by
      simp only [gaussianPDF_def, gaussianKernel_def, sub_add_eq_sub_sub_swap]]
  rw [integral_const_mul,
    integral_gaussianPDF _ (inv_pos.mpr (add_pos (inv_pos.mpr hv₁) (inv_pos.mpr hv₂))), mul_one]

/-- Unnormalized circular complex Gaussian kernel $\exp(-\|x - m\|^2 / v)$. -/
noncomputable def complexGaussianKernel (m : ℂ) (v : ℝ) (x : ℂ) : ℝ :=
  Real.exp (- ‖x - m‖ ^ 2 / v)
theorem complexGaussianKernel_def (m : ℂ) (v : ℝ) (x : ℂ) :
    complexGaussianKernel m v x = Real.exp (- ‖x - m‖ ^ 2 / v) := by rfl
theorem complexGaussianKernel_pos (m : ℂ) (v : ℝ) (x : ℂ) :
    0 < complexGaussianKernel m v x := Real.exp_pos _
@[simp, grind =] theorem complexGaussianKernel_self (m : ℂ) (v : ℝ) :
    complexGaussianKernel m v m = 1 := by rw [complexGaussianKernel_def]; simp
theorem complexGaussianKernel_le_one {v : ℝ} (hv : 0 ≤ v) (m x : ℂ) :
    complexGaussianKernel m v x ≤ 1 := by
  rw [complexGaussianKernel_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) hv
theorem complexGaussianKernel_ofReal (m v x : ℝ) :
    complexGaussianKernel (m : ℂ) (2 * v) (x : ℂ) = gaussianKernel m v x := by
  rw [complexGaussianKernel_def, gaussianKernel_def, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem complexGaussianKernel_eq_mul_gaussianKernel (m : ℂ) (v : ℝ) (x : ℂ) :
    complexGaussianKernel m v x =
      gaussianKernel m.re (v / 2) x.re * gaussianKernel m.im (v / 2) x.im := by
  rw [complexGaussianKernel_def, gaussianKernel_def, gaussianKernel_def, ← Real.exp_add]
  congr 1; rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  field_simp; ring

/-- Power-scaling law for circular complex Gaussian kernels when $\gamma \neq 0$. -/
theorem complexGaussianKernel_rpow (m : ℂ) (v : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (x : ℂ) :
    (complexGaussianKernel m v x) ^ γ = complexGaussianKernel m (v / γ) x := by
  rw [complexGaussianKernel_def, complexGaussianKernel_def, ← Real.exp_mul]; congr 1
  field_simp [hγ]

/-- Algebraic product identity for two powered circular complex Gaussian kernels. -/
theorem complexGaussianKernel_rpow_mul (m₁ : ℂ) {v₁ γ₁ : ℝ} (m₂ : ℂ) {v₂ γ₂ : ℝ} (x : ℂ)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hp : γ₁ / v₁ + γ₂ / v₂ ≠ 0) :
    (complexGaussianKernel m₁ v₁ x) ^ γ₁ * (complexGaussianKernel m₂ v₂ x) ^ γ₂ =
      complexGaussianKernel m₁ (v₁ / γ₁ + v₂ / γ₂) m₂ * complexGaussianKernel
        ((((γ₁ / v₁ + γ₂ / v₂)⁻¹ : ℝ) : ℂ) *
          (((γ₁ / v₁ : ℝ) : ℂ) * m₁ + ((γ₂ / v₂ : ℝ) : ℂ) * m₂))
        (γ₁ / v₁ + γ₂ / v₂)⁻¹ x := by
  rw [complexGaussianKernel_rpow m₁ v₁ hγ₁, complexGaussianKernel_rpow m₂ v₂ hγ₂]
  simp only [complexGaussianKernel_def, ← Real.exp_add]; congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im]
  have hp₁ : γ₁ / v₁ ≠ 0 := div_ne_zero hγ₁ hv₁; have hp₂ : γ₂ / v₂ ≠ 0 := div_ne_zero hγ₂ hv₂
  set p₁ := γ₁ / v₁; set p₂ := γ₂ / v₂
  rw [← inv_div γ₁ v₁, ← inv_div γ₂ v₂,
    show p₁⁻¹ + p₂⁻¹ = (p₁ + p₂) / (p₁ * p₂) by field_simp [hp₁, hp₂]; ring]
  field_simp [hp₁, hp₂, hp]; dsimp only [p₁, p₂]; field_simp [hv₁, hv₂]; ring

/-- Normalized circular complex Gaussian density $(\pi v)^{-1} \exp(-\|x - m\|^2 / v)$. -/
noncomputable def complexGaussianPDF (m : ℂ) (v : ℝ) (x : ℂ) : ℝ :=
  (Real.pi * v)⁻¹ * complexGaussianKernel m v x
theorem complexGaussianPDF_def (m : ℂ) (v : ℝ) (x : ℂ) :
    complexGaussianPDF m v x = (Real.pi * v)⁻¹ * complexGaussianKernel m v x := by rfl
theorem complexGaussianPDF_nonneg (m : ℂ) {v : ℝ} (hv : 0 ≤ v) (x : ℂ) :
    0 ≤ complexGaussianPDF m v x :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hv)) (complexGaussianKernel_pos m v x).le
theorem complexGaussianPDF_le_prefactor (m : ℂ) {v : ℝ} (hv : 0 ≤ v) (x : ℂ) :
    complexGaussianPDF m v x ≤ (Real.pi * v)⁻¹ := by
  rw [complexGaussianPDF_def]
  simpa using mul_le_mul_of_nonneg_left (complexGaussianKernel_le_one hv m x) (by positivity)
theorem complexGaussianPDF_eq_mul_gaussianPDF (m : ℂ) {v : ℝ} (hv : 0 ≤ v) (x : ℂ) :
    complexGaussianPDF m v x = gaussianPDF m.re (v / 2) x.re * gaussianPDF m.im (v / 2) x.im := by
  rw [complexGaussianPDF_def, gaussianPDF_def, gaussianPDF_def,
    complexGaussianKernel_eq_mul_gaussianKernel]
  have hnorm : (Real.pi * v)⁻¹ =
      (Real.sqrt (2 * Real.pi * (v / 2)))⁻¹ * (Real.sqrt (2 * Real.pi * (v / 2)))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul (by positivity),
      show 2 * Real.pi * (v / 2) * (2 * Real.pi * (v / 2)) = (Real.pi * v) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg Real.pi_pos.le hv)]
  rw [hnorm]; ring
theorem integrable_complexGaussianPDF (m : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (complexGaussianPDF m v) := by
  have hf : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDF m.re (v / 2) p.1 * gaussianPDF m.im (v / 2) p.2) := by
    rw [Measure.volume_eq_prod]
    exact (integrable_gaussianPDF m.re (by linarith)).mul_prod
      (integrable_gaussianPDF m.im (by linarith))
  convert Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hf using 1
  ext x; simp [complexGaussianPDF_eq_mul_gaussianPDF m hv x]

/-- Normalization of the circular complex Gaussian density for $v > 0$. -/
theorem integral_complexGaussianPDF (m : ℂ) {v : ℝ} (hv : 0 < v) :
    ∫ x : ℂ, complexGaussianPDF m v x = 1 := by
  have hcomp : ∫ x : ℂ, complexGaussianPDF m v x =
      ∫ p : ℝ × ℝ, gaussianPDF m.re (v / 2) p.1 * gaussianPDF m.im (v / 2) p.2 := by
    rw [← Complex.volume_preserving_equiv_real_prod.integral_comp']
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [complexGaussianPDF_eq_mul_gaussianPDF m hv.le x])
  rw [hcomp, Measure.volume_eq_prod, MeasureTheory.integral_prod_mul,
    integral_gaussianPDF m.re (by linarith), integral_gaussianPDF m.im (by linarith), mul_one]

private lemma complexGaussianPDF_zero_sub_eq (a : ℂ) (v : ℝ) (m b : ℂ) :
    complexGaussianPDF a v (m - b) = complexGaussianPDF (m - a) v b := by
  simp only [complexGaussianPDF_def, complexGaussianKernel_def, norm_sub_rev]; congr 3; ring

/-- Exact product identity for two circular complex Gaussian densities with $v_1, v_2 > 0$. -/
theorem complexGaussianPDF_mul_eq (m₁ : ℂ) {v₁ : ℝ} (hv₁ : 0 < v₁)
    (m₂ : ℂ) {v₂ : ℝ} (hv₂ : 0 < v₂) (x : ℂ) :
    complexGaussianPDF m₁ v₁ x * complexGaussianPDF m₂ v₂ x =
      complexGaussianPDF m₁ (v₁ + v₂) m₂ * complexGaussianPDF
        ((((v₁⁻¹ + v₂⁻¹)⁻¹ : ℝ) : ℂ) * (((v₁⁻¹ : ℝ) : ℂ) * m₁ + ((v₂⁻¹ : ℝ) : ℂ) * m₂))
        (v₁⁻¹ + v₂⁻¹)⁻¹ x := by
  have hsum : v₁⁻¹ + v₂⁻¹ ≠ 0 := (add_pos (inv_pos.mpr hv₁) (inv_pos.mpr hv₂)).ne'
  have hker := complexGaussianKernel_rpow_mul m₁ m₂ x hv₁.ne' hv₂.ne' one_ne_zero one_ne_zero
    (by simpa only [one_div] using hsum)
  simp only [Real.rpow_one, div_one, one_div] at hker
  have hnorm : (Real.pi * v₁)⁻¹ * (Real.pi * v₂)⁻¹ =
      (Real.pi * (v₁ + v₂))⁻¹ * (Real.pi * (v₁⁻¹ + v₂⁻¹)⁻¹)⁻¹ := by
    field_simp [Real.pi_ne_zero, hv₁.ne', hv₂.ne', hsum]; ring
  simp only [complexGaussianPDF_def]; rw [mul_mul_mul_comm, hnorm, hker]; ring

/-- Exact convolution of two circular complex Gaussian densities. -/
theorem integral_complexGaussianPDF_mul_sub (m₁ : ℂ) {v₁ : ℝ} (hv₁ : 0 < v₁)
    (m₂ : ℂ) {v₂ : ℝ} (hv₂ : 0 < v₂) (x : ℂ) :
    ∫ y : ℂ, complexGaussianPDF m₁ v₁ y * complexGaussianPDF m₂ v₂ (x - y) =
      complexGaussianPDF (m₁ + m₂) (v₁ + v₂) x := by
  simp_rw [complexGaussianPDF_zero_sub_eq m₂ v₂ x,
    fun y ↦ complexGaussianPDF_mul_eq m₁ hv₁ (x - m₂) hv₂ y,
    show complexGaussianPDF m₁ (v₁ + v₂) (x - m₂) = complexGaussianPDF (m₁ + m₂) (v₁ + v₂) x by
      simp only [complexGaussianPDF_def, complexGaussianKernel_def, sub_add_eq_sub_sub_swap]]
  rw [integral_const_mul,
    integral_complexGaussianPDF _ (inv_pos.mpr (add_pos (inv_pos.mpr hv₁) (inv_pos.mpr hv₂))),
    mul_one]

/-- Change of variables for complex multiplication on $\mathbb{C}$ when $c \neq 0$. -/
theorem integral_complex_comp_mul {c : ℂ} (hc : c ≠ 0) (f : ℂ → ℝ) :
    ∫ x : ℂ, f (c * x) = (‖c‖ ^ 2)⁻¹ * ∫ y : ℂ, f y := by
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  let u : ℂ := c / (‖c‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c)]
    exact div_self hcn
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun x ↦ u * x, invFun := fun x ↦ u⁻¹ * x
      left_inv := fun x ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
      right_inv := fun x ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      map_add' := fun x y ↦ mul_add u x y
      map_smul' := fun r x ↦ by simp only [RingHom.id_apply, Complex.real_smul]; ring
      norm_map' := fun x ↦ by change ‖u * x‖ = ‖x‖; rw [norm_mul, hu, one_mul] }
  simp_rw [show ∀ x : ℂ, c * x = ‖c‖ • rot x from fun x ↦ by
    change c * x = (‖c‖ : ℂ) * (u * x)
    dsimp [u]; rw [← mul_assoc, mul_div_cancel₀ c (Complex.ofReal_ne_zero.mpr hcn)]]
  rw [rot.measurePreserving.integral_comp rot.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun y ↦ f (‖c‖ • y)),
    Measure.integral_comp_smul_of_nonneg (μ := volume) f ‖c‖ (hR := norm_nonneg c),
    Complex.finrank_real_complex, smul_eq_mul]

/-- Scaling a circular complex Gaussian density by $c \neq 0$. -/
theorem complexGaussianPDF_inv_mul {m : ℂ} {v : ℝ} {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    complexGaussianPDF m v (c⁻¹ * x) = ‖c‖ ^ 2 * complexGaussianPDF (c * m) (‖c‖ ^ 2 * v) x := by
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [complexGaussianPDF_def, complexGaussianPDF_def, complexGaussianKernel_def,
    complexGaussianKernel_def, show ‖c⁻¹ * x - m‖ = ‖c‖⁻¹ * ‖x - c * m‖ by
      rw [show c⁻¹ * x - m = c⁻¹ * (x - c * m) by
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc, one_mul], norm_mul, norm_inv],
    show (Real.pi * v)⁻¹ = ‖c‖ ^ 2 * (Real.pi * (‖c‖ ^ 2 * v))⁻¹ by field_simp [hcn],
    show - (‖c‖⁻¹ * ‖x - c * m‖) ^ 2 / v = - ‖x - c * m‖ ^ 2 / (‖c‖ ^ 2 * v) by
      rw [mul_pow, inv_pow]; field_simp [hcn]]
  ring
theorem complexGaussianPDF_mul {m : ℂ} {v : ℝ} {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    complexGaussianPDF m v (c * x) =
      (‖c‖ ^ 2)⁻¹ * complexGaussianPDF (c⁻¹ * m) ((‖c‖ ^ 2)⁻¹ * v) x := by
  simpa only [inv_inv, norm_inv, inv_pow] using complexGaussianPDF_inv_mul (inv_ne_zero hc) x

/-! ### Expectation Propagation Moment Matching over Complex Constellations -/

/-- Unnormalized discrete posterior weight in EP. -/
noncomputable def epPosteriorWeight {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) (i : Fin M) : ℝ := p i * complexGaussianKernel m_phi v_phi (χ i)
theorem epPosteriorWeight_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ) (v_phi : ℝ)
    (i : Fin M) : epPosteriorWeight χ p m_phi v_phi i =
      p i * complexGaussianKernel m_phi v_phi (χ i) := by rfl
theorem epPosteriorWeight_nonneg {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (χ : Fin M → ℂ) (m_phi : ℂ) (v_phi : ℝ) (i : Fin M) :
    0 ≤ epPosteriorWeight χ p m_phi v_phi i :=
  mul_nonneg (hp i) (complexGaussianKernel_pos m_phi v_phi (χ i)).le
theorem epPosteriorWeight_ofReal {M : ℕ} (χ p : Fin M → ℝ) (m_phi v_phi : ℝ) (i : Fin M) :
    epPosteriorWeight (fun j ↦ (χ j : ℂ)) p (m_phi : ℂ) (2 * v_phi) i =
      p i * gaussianKernel m_phi v_phi (χ i) := by
  rw [epPosteriorWeight_def, complexGaussianKernel_ofReal]

/-- Partition sum $Z = \sum_{i=1}^M w_i$ of the discrete posterior belief in EP. -/
noncomputable def epPosteriorPartition {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) : ℝ := ∑ i : Fin M, epPosteriorWeight χ p m_phi v_phi i
theorem epPosteriorPartition_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ)
    (v_phi : ℝ) : epPosteriorPartition χ p m_phi v_phi =
      ∑ i : Fin M, epPosteriorWeight χ p m_phi v_phi i := by rfl
theorem epPosteriorPartition_nonneg {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (χ : Fin M → ℂ) (m_phi : ℂ) (v_phi : ℝ) : 0 ≤ epPosteriorPartition χ p m_phi v_phi :=
  Finset.sum_nonneg fun i _ ↦ epPosteriorWeight_nonneg hp χ m_phi v_phi i
theorem epPosteriorPartition_pos {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp_pos : ∃ i, 0 < p i) (χ : Fin M → ℂ) (m_phi : ℂ) (v_phi : ℝ) :
    0 < epPosteriorPartition χ p m_phi v_phi := by
  obtain ⟨i₀, hi₀⟩ := hp_pos; rw [epPosteriorPartition_def]
  exact Finset.sum_pos' (fun i _ ↦ epPosteriorWeight_nonneg hp χ m_phi v_phi i)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (complexGaussianKernel_pos m_phi v_phi (χ i₀))⟩

/-- Normalized discrete posterior belief mean $\frac{1}{Z} \sum_{i=1}^M \chi_i w_i$ in EP. -/
noncomputable def epBeliefMean {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) : ℂ :=
  (∑ i : Fin M, (epPosteriorWeight χ p m_phi v_phi i : ℂ) * χ i) /
    (epPosteriorPartition χ p m_phi v_phi : ℂ)
theorem epBeliefMean_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ) (v_phi : ℝ) :
    epBeliefMean χ p m_phi v_phi = (∑ i : Fin M, (epPosteriorWeight χ p m_phi v_phi i : ℂ) * χ i) /
      (epPosteriorPartition χ p m_phi v_phi : ℂ) := by rfl

/-- Normalized discrete posterior belief variance $\frac{1}{Z} \sum_i w_i \|\chi_i\|^2 - \|m\|^2$.
-/
noncomputable def epBeliefVar {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) : ℝ :=
  (∑ i : Fin M, epPosteriorWeight χ p m_phi v_phi i * ‖χ i‖ ^ 2) /
    epPosteriorPartition χ p m_phi v_phi - ‖epBeliefMean χ p m_phi v_phi‖ ^ 2
theorem epBeliefVar_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ) (v_phi : ℝ) :
    epBeliefVar χ p m_phi v_phi = (∑ i : Fin M, epPosteriorWeight χ p m_phi v_phi i * ‖χ i‖ ^ 2) /
      epPosteriorPartition χ p m_phi v_phi - ‖epBeliefMean χ p m_phi v_phi‖ ^ 2 := by rfl

/-- When $Z \neq 0$, `epBeliefVar` equals $\frac{1}{Z} \sum_i w_i \|\chi_i - m\|^2$. -/
theorem epBeliefVar_eq_centered_sum {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) (hZ : epPosteriorPartition χ p m_phi v_phi ≠ 0) :
    epBeliefVar χ p m_phi v_phi = (∑ i : Fin M, epPosteriorWeight χ p m_phi v_phi i *
      ‖χ i - epBeliefMean χ p m_phi v_phi‖ ^ 2) / epPosteriorPartition χ p m_phi v_phi := by
  set Z := epPosteriorPartition χ p m_phi v_phi
  set μ := epBeliefMean χ p m_phi v_phi; set w := epPosteriorWeight χ p m_phi v_phi
  have hsum_c : ∑ i : Fin M, (w i : ℂ) * χ i = μ * (Z : ℂ) :=
    (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hZ)).symm
  have hsum_re : ∑ i : Fin M, w i * (χ i).re = μ.re * Z := by
    simpa [Complex.mul_re] using congrArg Complex.re hsum_c
  have hsum_im : ∑ i : Fin M, w i * (χ i).im = μ.im * Z := by
    simpa [Complex.mul_im] using congrArg Complex.im hsum_c
  rw [epBeliefVar_def]
  change (∑ i : Fin M, w i * ‖χ i‖ ^ 2) / Z - ‖μ‖ ^ 2 = (∑ i : Fin M, w i * ‖χ i - μ‖ ^ 2) / Z
  simp_rw [show ∀ i : Fin M, w i * ‖χ i - μ‖ ^ 2 = w i * ‖χ i‖ ^ 2 -
      2 * μ.re * (w i * (χ i).re) - 2 * μ.im * (w i * (χ i).im) + ‖μ‖ ^ 2 * w i from fun i ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_re, hsum_im, show ∑ i : Fin M, w i = Z from rfl, Complex.sq_norm, Complex.normSq_apply]
  field_simp [hZ]; ring

/-- Nonnegativity of `epBeliefVar` under nonnegative prior weights. -/
theorem epBeliefVar_nonneg {M : ℕ} {p : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (χ : Fin M → ℂ) (m_phi : ℂ) (v_phi : ℝ) : 0 ≤ epBeliefVar χ p m_phi v_phi := by
  by_cases hZ : epPosteriorPartition χ p m_phi v_phi = 0
  · rw [epBeliefVar_def, epBeliefMean_def]; simp [hZ]
  · rw [epBeliefVar_eq_centered_sum χ p m_phi v_phi hZ]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (epPosteriorWeight_nonneg hp χ m_phi v_phi i) (sq_nonneg _))
      (epPosteriorPartition_nonneg hp χ m_phi v_phi)

/-- Unnormalized discrete posterior belief mean using prefactor $(2 \pi v_{\phi \to x})^{-1}$. -/
noncomputable def paperEpBeliefMean {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) : ℂ := (((2 * Real.pi * v_phi)⁻¹ : ℝ) : ℂ) *
  ∑ i : Fin M, (p i * complexGaussianKernel m_phi v_phi (χ i) : ℂ) * χ i
theorem paperEpBeliefMean_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ) (v_phi : ℝ) :
    paperEpBeliefMean χ p m_phi v_phi = (((2 * Real.pi * v_phi)⁻¹ : ℝ) : ℂ) *
      ∑ i : Fin M, (p i * complexGaussianKernel m_phi v_phi (χ i) : ℂ) * χ i := by rfl

/-- Unnormalized discrete posterior belief variance without dividing by the partition sum $Z$. -/
noncomputable def paperEpBeliefVar {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ)
    (m_phi : ℂ) (v_phi : ℝ) : ℝ := (2 * Real.pi * v_phi)⁻¹ *
  (∑ i : Fin M, ‖χ i‖ ^ 2 * p i * complexGaussianKernel m_phi v_phi (χ i)) -
    ‖paperEpBeliefMean χ p m_phi v_phi‖ ^ 2
theorem paperEpBeliefVar_def {M : ℕ} (χ : Fin M → ℂ) (p : Fin M → ℝ) (m_phi : ℂ) (v_phi : ℝ) :
    paperEpBeliefVar χ p m_phi v_phi = (2 * Real.pi * v_phi)⁻¹ *
      (∑ i : Fin M, ‖χ i‖ ^ 2 * p i * complexGaussianKernel m_phi v_phi (χ i)) -
        ‖paperEpBeliefMean χ p m_phi v_phi‖ ^ 2 := by rfl

/-- Witness showing `paperEpBeliefVar < 0` on a normalized singleton prior. -/
theorem paperEpBeliefVar_neg_witness :
    ∃ (χ : Fin 1 → ℂ) (p : Fin 1 → ℝ) (m_phi : ℂ) (v_phi : ℝ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ 0 < v_phi ∧ paperEpBeliefVar χ p m_phi v_phi < 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, 1, (4 * Real.pi)⁻¹,
    fun _ ↦ zero_le_one, by simp, inv_pos.mpr (by positivity), ?_⟩
  rw [paperEpBeliefVar_def, paperEpBeliefMean_def,
    show 2 * Real.pi * (4 * Real.pi)⁻¹ = 2⁻¹ by field_simp [Real.pi_ne_zero]; norm_num]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    complexGaussianKernel_self, norm_one, one_pow, mul_one]; norm_num

/-- Witness showing that using $(m - \chi_i)^2$ instead of $\|m - \chi_i\|^2$ in the complex EP
exponent fails for complex constellations: at $(m, \chi, v) = (0, \mathrm{i}, 1)$ we have
$(m - \chi)^2 = -1$ and $\exp(-((m - \chi)^2).\mathrm{re}/v) = e > 1$, whereas the true complex
Gaussian weight is $\exp(-\|m - \chi\|^2/v) = e^{-1} < 1$; and at $(m, \chi) = (1, \mathrm{i})$
the algebraic square has imaginary part $-2 \neq 0$, so $(m - \chi)^2$ is not real. -/
theorem paperEpBelief_complex_nonmodulus_witness :
    ((0 : ℂ) - Complex.I) ^ 2 = (-1 : ℂ) ∧
    Real.exp (- (((0 : ℂ) - Complex.I) ^ 2).re / 1) = Real.exp 1 ∧
    1 < Real.exp (- (((0 : ℂ) - Complex.I) ^ 2).re / 1) ∧
    complexGaussianKernel 0 1 Complex.I = Real.exp (-1) ∧
    complexGaussianKernel 0 1 Complex.I < 1 ∧
    (((1 : ℂ) - Complex.I) ^ 2).im = -2 ∧
    (((1 : ℂ) - Complex.I) ^ 2).im ≠ 0 := by
  have hsq0 : ((0 : ℂ) - Complex.I) ^ 2 = (-1 : ℂ) := by simp [sq]
  have hker : complexGaussianKernel 0 1 Complex.I = Real.exp (-1) := by
    rw [complexGaussianKernel_def]; simp
  have him : (((1 : ℂ) - Complex.I) ^ 2).im = -2 := by
    simp [sq, Complex.mul_im]; norm_num
  refine ⟨hsq0, ?_, ?_, hker, ?_, him, ?_⟩
  · simp
  · simp [Real.one_lt_exp_iff]
  · rw [hker, Real.exp_lt_one_iff]; norm_num
  · rw [him]; norm_num

/-- Extrinsic EP variance update $v_{x \to \phi} = v_x v_{\phi \to x} / (v_{\phi \to x} - v_x)$. -/
noncomputable def epExtrinsicVar (v_x v_phi_to_x : ℝ) : ℝ := (v_x * v_phi_to_x) / (v_phi_to_x - v_x)
@[simp, grind =] theorem epExtrinsicVar_apply (v_x v_phi_to_x : ℝ) :
    epExtrinsicVar v_x v_phi_to_x = (v_x * v_phi_to_x) / (v_phi_to_x - v_x) := by rfl

/-- Extrinsic EP complex mean update
$m_{x \to \phi} = v_{x \to \phi} (m_x / v_x - m_{\phi \to x} / v_{\phi \to x})$. -/
noncomputable def epExtrinsicMean (m_x : ℂ) (v_x : ℝ) (m_phi_to_x : ℂ) (v_phi_to_x : ℝ) : ℂ :=
  (epExtrinsicVar v_x v_phi_to_x : ℂ) * (m_x / (v_x : ℂ) - m_phi_to_x / (v_phi_to_x : ℂ))
@[simp, grind =] theorem epExtrinsicMean_apply (m_x : ℂ) (v_x : ℝ) (m_phi_to_x : ℂ)
    (v_phi_to_x : ℝ) : epExtrinsicMean m_x v_x m_phi_to_x v_phi_to_x =
      (epExtrinsicVar v_x v_phi_to_x : ℂ) *
        (m_x / (v_x : ℂ) - m_phi_to_x / (v_phi_to_x : ℂ)) := by rfl
theorem epExtrinsicVar_pos {v_x v_phi_to_x : ℝ} (hv_x : 0 < v_x) (hlt : v_x < v_phi_to_x) :
    0 < epExtrinsicVar v_x v_phi_to_x := by
  rw [epExtrinsicVar_apply]; have := sub_pos.mpr hlt; have := lt_trans hv_x hlt; positivity

/-- Exact circular complex Gaussian kernel division identity for EP extrinsic updates. -/
theorem complexGaussianKernel_epExtrinsic_mul (m_x : ℂ) {v_x : ℝ} (m_phi_to_x : ℂ)
    {v_phi_to_x : ℝ} (x : ℂ) (hv_x : v_x ≠ 0) (hv_phi : v_phi_to_x ≠ 0)
    (hdiff : v_phi_to_x - v_x ≠ 0) :
    complexGaussianKernel (epExtrinsicMean m_x v_x m_phi_to_x v_phi_to_x)
        (epExtrinsicVar v_x v_phi_to_x) x * complexGaussianKernel m_phi_to_x v_phi_to_x x =
      Real.exp (- ‖m_x - m_phi_to_x‖ ^ 2 / (v_phi_to_x - v_x)) *
        complexGaussianKernel m_x v_x x := by
  rw [complexGaussianKernel_def, complexGaussianKernel_def, complexGaussianKernel_def,
    epExtrinsicMean_apply, epExtrinsicVar_apply, ← Real.exp_add, ← Real.exp_add]
  congr 1; simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp [hv_x, hv_phi, hdiff]; ring

/-- Exact scalar real Gaussian kernel division identity for EP extrinsic updates. -/
theorem gaussianKernel_epExtrinsic_mul (m_x : ℝ) {v_x : ℝ} (m_phi_to_x : ℝ)
    {v_phi_to_x : ℝ} (x : ℝ) (hv_x : v_x ≠ 0) (hv_phi : v_phi_to_x ≠ 0)
    (hdiff : v_phi_to_x - v_x ≠ 0) :
    gaussianKernel (epExtrinsicMean (m_x : ℂ) v_x (m_phi_to_x : ℂ) v_phi_to_x).re
        (epExtrinsicVar v_x v_phi_to_x) x * gaussianKernel m_phi_to_x v_phi_to_x x =
      Real.exp (- (m_x - m_phi_to_x) ^ 2 / (2 * (v_phi_to_x - v_x))) *
        gaussianKernel m_x v_x x := by
  rw [gaussianKernel_def, gaussianKernel_def, gaussianKernel_def,
    epExtrinsicMean_apply, epExtrinsicVar_apply, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.div_ofReal_re, Complex.ofReal_re]
  field_simp [hv_x, hv_phi, hdiff]; ring

/-! ### Stretched Factor Graph BP Update Rules over $\mathbb{C}$ -/

/-- Outgoing BP mean $m_{\phi_j^n \to x_{k,j}^n}$. -/
def bpPhiToXMean {K : ℕ} (m_s_to_phi : ℂ) (m_x_to_phi : Fin K → ℂ) (k : Fin K) : ℂ :=
  m_s_to_phi - ∑ k' ∈ Finset.univ.erase k, m_x_to_phi k'
@[simp, grind =] theorem bpPhiToXMean_apply {K : ℕ} (m_s : ℂ) (m_x : Fin K → ℂ) (k : Fin K) :
    bpPhiToXMean m_s m_x k = m_s - ∑ k' ∈ Finset.univ.erase k, m_x k' := by rfl

/-- Outgoing BP variance $v_{\phi_j^n \to x_{k,j}^n}$. -/
def bpPhiToXVar {K : ℕ} (v_s_to_phi : ℝ) (v_x_to_phi : Fin K → ℝ) (k : Fin K) : ℝ :=
  v_s_to_phi + ∑ k' ∈ Finset.univ.erase k, v_x_to_phi k'
@[simp, grind =] theorem bpPhiToXVar_apply {K : ℕ} (v_s : ℝ) (v_x : Fin K → ℝ) (k : Fin K) :
    bpPhiToXVar v_s v_x k = v_s + ∑ k' ∈ Finset.univ.erase k, v_x k' := by rfl
theorem bpPhiToXVar_pos {K : ℕ} {v_s_to_phi : ℝ} {v_x_to_phi : Fin K → ℝ}
    (hs : 0 < v_s_to_phi) (hx : ∀ k', 0 ≤ v_x_to_phi k') (k : Fin K) :
    0 < bpPhiToXVar v_s_to_phi v_x_to_phi k :=
  add_pos_of_pos_of_nonneg hs (Finset.sum_nonneg fun k' _ ↦ hx k')

/-- Outgoing BP mean $m_{\phi_j^n \to s_j^n} = \sum_{k=1}^K m_{x_{k,j}^n \to \phi_j^n}$. -/
def bpPhiToSMean {K : ℕ} (m_x_to_phi : Fin K → ℂ) : ℂ := ∑ k : Fin K, m_x_to_phi k
@[simp, grind =] theorem bpPhiToSMean_apply {K : ℕ} (m_x : Fin K → ℂ) :
    bpPhiToSMean m_x = ∑ k, m_x k := by rfl

/-- Corrected outgoing BP variance $v_{\phi_j^n \to s_j^n}$. -/
def bpPhiToSVar {K : ℕ} (v_x_to_phi : Fin K → ℝ) : ℝ := ∑ k : Fin K, v_x_to_phi k
@[simp, grind =] theorem bpPhiToSVar_apply {K : ℕ} (v_x : Fin K → ℝ) :
    bpPhiToSVar v_x = ∑ k, v_x k := by rfl
theorem bpPhiToSVar_pos {K : ℕ} {v_x_to_phi : Fin K → ℝ} (hK : 0 < K)
    (hx : ∀ k, 0 < v_x_to_phi k) : 0 < bpPhiToSVar v_x_to_phi :=
  Finset.sum_pos (fun k _ ↦ hx k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

/-- Literal self-excluding variance expression $\sum_{k \neq k} v_{x_{k,j}^n \to \phi_j^n}$. -/
def paperBpPhiToSVar {K : ℕ} (v_x_to_phi : Fin K → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ≠ k), v_x_to_phi k
theorem paperBpPhiToSVar_def {K : ℕ} (v_x : Fin K → ℝ) : paperBpPhiToSVar v_x =
    ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ k ≠ k), v_x k := by rfl

/-- The literal self-excluding variance sum vanishes identically. -/
theorem paperBpPhiToSVar_eq_zero {K : ℕ} (v_x_to_phi : Fin K → ℝ) :
    paperBpPhiToSVar v_x_to_phi = 0 := by rw [paperBpPhiToSVar_def]; simp

/-- Outgoing BP mean $m_{\psi_{k,j}^n \to s_j^{n-l}}$ from multipath factor node
$\psi_{k,j}^n$. -/
noncomputable def bpPsiToSMean {L : ℕ} (h_kj : Fin L → ℂ) (m_r_to_psi : ℂ)
    (m_s_to_psi : Fin L → ℂ) (l : Fin L) : ℂ :=
  (h_kj l)⁻¹ * (m_r_to_psi - ∑ l' ∈ Finset.univ.erase l, h_kj l' * m_s_to_psi l')
@[simp, grind =] theorem bpPsiToSMean_apply {L : ℕ} (h : Fin L → ℂ) (m_r : ℂ) (m_s : Fin L → ℂ)
    (l : Fin L) : bpPsiToSMean h m_r m_s l =
      (h l)⁻¹ * (m_r - ∑ l' ∈ Finset.univ.erase l, h l' * m_s l') := by rfl

/-- Outgoing BP variance $v_{\psi_{k,j}^n \to s_j^{n-l}}$ using squared channel moduli. -/
noncomputable def bpPsiToSVar {L : ℕ} (h_kj : Fin L → ℂ) (v_r_to_psi : ℝ)
    (v_s_to_psi : Fin L → ℝ) (l : Fin L) : ℝ :=
  (v_r_to_psi + ∑ l' ∈ Finset.univ.erase l, ‖h_kj l'‖ ^ 2 * v_s_to_psi l') / ‖h_kj l‖ ^ 2
@[simp, grind =] theorem bpPsiToSVar_apply {L : ℕ} (h : Fin L → ℂ) (v_r : ℝ) (v_s : Fin L → ℝ)
    (l : Fin L) : bpPsiToSVar h v_r v_s l =
      (v_r + ∑ l' ∈ Finset.univ.erase l, ‖h l'‖ ^ 2 * v_s l') / ‖h l‖ ^ 2 := by rfl
theorem bpPsiToSVar_eq_normSq {L : ℕ} (h_kj : Fin L → ℂ) (v_r_to_psi : ℝ)
    (v_s_to_psi : Fin L → ℝ) (l : Fin L) : bpPsiToSVar h_kj v_r_to_psi v_s_to_psi l =
      (v_r_to_psi + ∑ l' ∈ Finset.univ.erase l, Complex.normSq (h_kj l') * v_s_to_psi l') /
        Complex.normSq (h_kj l) := by rw [bpPsiToSVar_apply]; simp only [Complex.sq_norm]
theorem bpPsiToSVar_pos {L : ℕ} (h_kj : Fin L → ℂ) {v_r_to_psi : ℝ} {v_s_to_psi : Fin L → ℝ}
    (hr : 0 < v_r_to_psi) (hs : ∀ l', 0 ≤ v_s_to_psi l') {l : Fin L} (hl : h_kj l ≠ 0) :
    0 < bpPsiToSVar h_kj v_r_to_psi v_s_to_psi l :=
  div_pos (add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun l' _ ↦
    mul_nonneg (sq_nonneg _) (hs l'))) (sq_pos_of_pos (norm_pos_iff.mpr hl))

/-- Outgoing BP mean $m_{\psi_{k,j}^n \to r_{k,j}^n}$. -/
def bpPsiToRMean {L : ℕ} (h_kj : Fin L → ℂ) (m_s_to_psi : Fin L → ℂ) : ℂ :=
  ∑ l : Fin L, h_kj l * m_s_to_psi l
@[simp, grind =] theorem bpPsiToRMean_apply {L : ℕ} (h : Fin L → ℂ) (m_s : Fin L → ℂ) :
    bpPsiToRMean h m_s = ∑ l, h l * m_s l := by rfl
theorem bpPsiToRMean_eq_auxiliarySignal {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (k : Fin K) (j : Fin J) :
    bpPsiToRMean (fun l ↦ h l j k) (fun l ↦ s l j) = auxiliarySignal h s k j := by
  rw [bpPsiToRMean_apply, auxiliarySignal_apply]

/-- Corrected outgoing BP variance $v_{\psi_{k,j}^n \to r_{k,j}^n}$. -/
noncomputable def bpPsiToRVar {L : ℕ} (h_kj : Fin L → ℂ) (v_s_to_psi : Fin L → ℝ) : ℝ :=
  ∑ l : Fin L, ‖h_kj l‖ ^ 2 * v_s_to_psi l
@[simp, grind =] theorem bpPsiToRVar_apply {L : ℕ} (h : Fin L → ℂ) (v_s : Fin L → ℝ) :
    bpPsiToRVar h v_s = ∑ l, ‖h l‖ ^ 2 * v_s l := by rfl
theorem bpPsiToRVar_eq_normSq {L : ℕ} (h_kj : Fin L → ℂ) (v_s_to_psi : Fin L → ℝ) :
    bpPsiToRVar h_kj v_s_to_psi = ∑ l : Fin L, Complex.normSq (h_kj l) * v_s_to_psi l := by
  rw [bpPsiToRVar_apply]; simp only [Complex.sq_norm]
theorem bpPsiToRVar_pos {L : ℕ} (h_kj : Fin L → ℂ) {v_s_to_psi : Fin L → ℝ}
    (hs : ∀ l, 0 < v_s_to_psi l) (hl : ∃ l, h_kj l ≠ 0) : 0 < bpPsiToRVar h_kj v_s_to_psi := by
  obtain ⟨l₀, hl₀⟩ := hl; rw [bpPsiToRVar_apply]
  exact Finset.sum_pos' (fun l _ ↦ mul_nonneg (sq_nonneg _) (hs l).le)
    ⟨l₀, Finset.mem_univ l₀, mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hl₀)) (hs l₀)⟩

/-- Literal un-squared channel tap variance formula $\sum_l h_{k,j}^l v_{s_j^{n-l} \to \psi}$. -/
def paperBpPsiToRVar {L : ℕ} (h_kj : Fin L → ℂ) (v_s_to_psi : Fin L → ℝ) : ℂ :=
  ∑ l : Fin L, h_kj l * (v_s_to_psi l : ℂ)
theorem paperBpPsiToRVar_def {L : ℕ} (h : Fin L → ℂ) (v_s : Fin L → ℝ) :
    paperBpPsiToRVar h v_s = ∑ l, h l * (v_s l : ℂ) := by rfl

/-- Witness showing `paperBpPsiToRVar` can have negative real part. -/
theorem paperBpPsiToRVar_neg_witness : ∃ (h_kj : Fin 1 → ℂ) (v_s_to_psi : Fin 1 → ℝ),
    (∀ l, 0 < v_s_to_psi l) ∧ (paperBpPsiToRVar h_kj v_s_to_psi).re < 0 :=
  ⟨fun _ ↦ (-1 : ℂ), fun _ ↦ 1, fun _ ↦ zero_lt_one, by rw [paperBpPsiToRVar_def]; simp⟩

/-- Witness showing `paperBpPsiToRVar` can be non-real for complex taps. -/
theorem paperBpPsiToRVar_im_ne_zero_witness : ∃ (h_kj : Fin 1 → ℂ) (v_s_to_psi : Fin 1 → ℝ),
    (∀ l, 0 < v_s_to_psi l) ∧ (paperBpPsiToRVar h_kj v_s_to_psi).im ≠ 0 :=
  ⟨fun _ ↦ Complex.I, fun _ ↦ 1, fun _ ↦ zero_lt_one, by rw [paperBpPsiToRVar_def]; simp⟩

/-- Outgoing BP variance $v_{s_j^n \to \psi_{k,j}^n}$. -/
noncomputable def bpSToPsiVar {L : ℕ} (v_phi_to_s : ℝ) (v_psi_to_s : Fin L → ℝ) : ℝ :=
  (v_phi_to_s⁻¹ + ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), (v_psi_to_s l)⁻¹)⁻¹
theorem bpSToPsiVar_def {L : ℕ} (v_phi : ℝ) (v_psi : Fin L → ℝ) : bpSToPsiVar v_phi v_psi =
    (v_phi⁻¹ + ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), (v_psi l)⁻¹)⁻¹ := by rfl
@[simp, grind =] theorem inv_bpSToPsiVar {L : ℕ} (v_phi : ℝ) (v_psi : Fin L → ℝ) :
    (bpSToPsiVar v_phi v_psi)⁻¹ =
      v_phi⁻¹ + ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), (v_psi l)⁻¹ := inv_inv _
theorem bpSToPsiVar_pos {L : ℕ} {v_phi_to_s : ℝ} {v_psi_to_s : Fin L → ℝ}
    (hphi : 0 < v_phi_to_s) (hpsi : ∀ l, 0 < v_psi_to_s l) :
    0 < bpSToPsiVar v_phi_to_s v_psi_to_s := by
  rw [bpSToPsiVar_def, inv_pos]
  exact add_pos_of_pos_of_nonneg (inv_pos.mpr hphi)
    (Finset.sum_nonneg fun l _ ↦ (inv_pos.mpr (hpsi l)).le)

/-- Outgoing BP complex mean $m_{s_j^n \to \psi_{k,j}^n}$. -/
noncomputable def bpSToPsiMean {L : ℕ} (m_phi_to_s : ℂ) (v_phi_to_s : ℝ)
    (m_psi_to_s : Fin L → ℂ) (v_psi_to_s : Fin L → ℝ) : ℂ :=
  (bpSToPsiVar v_phi_to_s v_psi_to_s : ℂ) * (m_phi_to_s / (v_phi_to_s : ℂ) +
    ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), m_psi_to_s l / (v_psi_to_s l : ℂ))
theorem bpSToPsiMean_def {L : ℕ} (m_phi : ℂ) (v_phi : ℝ) (m_psi : Fin L → ℂ) (v_psi : Fin L → ℝ) :
    bpSToPsiMean m_phi v_phi m_psi v_psi = (bpSToPsiVar v_phi v_psi : ℂ) * (m_phi / (v_phi : ℂ) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ 0 < l.val), m_psi l / (v_psi l : ℂ)) := by rfl

/-- Upward variance $v_{s_j^n \to \phi_j^n}$. -/
noncomputable def bpSToPhiVar {L : ℕ} (v_psi_to_s : Fin L → ℝ) : ℝ :=
  (∑ l : Fin L, (v_psi_to_s l)⁻¹)⁻¹
theorem bpSToPhiVar_def {L : ℕ} (v_psi : Fin L → ℝ) :
    bpSToPhiVar v_psi = (∑ l, (v_psi l)⁻¹)⁻¹ := by rfl
theorem bpSToPhiVar_pos {L : ℕ} (hL : 0 < L) {v_psi_to_s : Fin L → ℝ}
    (hpsi : ∀ l, 0 < v_psi_to_s l) : 0 < bpSToPhiVar v_psi_to_s := by
  rw [bpSToPhiVar_def, inv_pos]
  exact Finset.sum_pos (fun l _ ↦ inv_pos.mpr (hpsi l)) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Upward mean $m_{s_j^n \to \phi_j^n}$ from antenna variable node $s_j^n$ to $\phi_j^n$. -/
noncomputable def bpSToPhiMean {L : ℕ} (m_psi_to_s : Fin L → ℂ) (v_psi_to_s : Fin L → ℝ) : ℂ :=
  (bpSToPhiVar v_psi_to_s : ℂ) * ∑ l : Fin L, m_psi_to_s l / (v_psi_to_s l : ℂ)
theorem bpSToPhiMean_def {L : ℕ} (m_psi : Fin L → ℂ) (v_psi : Fin L → ℝ) :
    bpSToPhiMean m_psi v_psi = (bpSToPhiVar v_psi : ℂ) * ∑ l, m_psi l / (v_psi l : ℂ) := by rfl

/-- Outgoing BP mean $m_{f_k^n \to r_{k,j}^n}$. -/
def bpFToRMean {J : ℕ} (y_kn : ℂ) (m_r_to_f : Fin J → ℂ) (j : Fin J) : ℂ :=
  y_kn - ∑ j' ∈ Finset.univ.erase j, m_r_to_f j'
@[simp, grind =] theorem bpFToRMean_apply {J : ℕ} (y : ℂ) (m_r : Fin J → ℂ) (j : Fin J) :
    bpFToRMean y m_r j = y - ∑ j' ∈ Finset.univ.erase j, m_r j' := by rfl

/-- Outgoing BP variance $v_{f_k^n \to r_{k,j}^n}$. -/
def bpFToRVar {J : ℕ} (N₀ : ℝ) (v_r_to_f : Fin J → ℝ) (j : Fin J) : ℝ :=
  N₀ + ∑ j' ∈ Finset.univ.erase j, v_r_to_f j'
@[simp, grind =] theorem bpFToRVar_apply {J : ℕ} (N₀ : ℝ) (v_r : Fin J → ℝ) (j : Fin J) :
    bpFToRVar N₀ v_r j = N₀ + ∑ j' ∈ Finset.univ.erase j, v_r j' := by rfl
theorem bpFToRVar_pos {J : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀) {v_r_to_f : Fin J → ℝ}
    (hv : ∀ j', 0 ≤ v_r_to_f j') (j : Fin J) : 0 < bpFToRVar N₀ v_r_to_f j :=
  add_pos_of_pos_of_nonneg hN₀ (Finset.sum_nonneg fun j' _ ↦ hv j')


end Papers.arxiv_1710_08590
