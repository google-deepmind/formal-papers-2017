module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_1710_04864.ErrataBasic

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Errata Counterexamples for Ordinary Derivative and Modulation Sign

Counterexamples for the ordinary-derivative Boehmian incompatibility and literal Theorem 3.3(d)
formula when $a \neq 0$, and for the modulation sign discrepancy in Theorem 3.3(b) of S. K. Panchal
and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"* (`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.derivSmoothDeltaMap`: ordinary derivative of `smoothDeltaMap A n` in
  $C_c(\mathbb{R}, \mathbb{C})$.
- `Papers.arxiv_1710_04864.ordinary_deriv_not_boehmianPair`: counterexample to lines 118–125.
- `Papers.arxiv_1710_04864.literal_thm3d_fails`: counterexample to literal Theorem 3.3(d)
  (line 172).
- `Papers.arxiv_1710_04864.literal_thm3b_fails`,
  `Papers.arxiv_1710_04864.literal_thm3b_boehmian_fails`: counterexamples to the literal
  modulation sign in Theorem 3.3(b) (line 170).

## Source correspondence

- `main.tex`: Section 3 lines 118–125, 170, 172. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology
open scoped Real FourierTransform Matrix.SpecialLinearGroup

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
  Complex.ofRealCLM.hasDerivAt (x := x)

private lemma continuous_smoothDeltaBump_complex (k : ℕ) :
    Continuous (fun t : ℝ ↦ (smoothDeltaBump k t : ℂ)) :=
  Complex.continuous_ofReal.comp (smoothDeltaBump_contDiff k).continuous

private lemma integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume :=
  (integrable_exp_neg_mul_sq one_pos).congr (.of_forall fun _ ↦ by dsimp only; rw [neg_one_mul])

private lemma integrable_sq_mul_exp_neg_sq :
    Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-t ^ 2)) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num : (-1 : ℝ) < 2)).congr
    (.of_forall fun _ ↦ by dsimp only; rw [neg_one_mul, Real.rpow_two])

/-! ### 1. Ordinary-derivative counterexamples (lines 118–125, 172) -/

/-- Ordinary derivative of `smoothDeltaMap A n` in $C_c(\mathbb{R}, \mathbb{C})$. -/
def derivSmoothDeltaMap (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (n : ℕ) :
    CompactlySupportedContinuousMap ℝ ℂ where
  toFun t := deriv (smoothDeltaMap A n) t
  continuous_toFun := (smoothDeltaMap_contDiff A n).continuous_deriv (by simp)
  hasCompactSupport' := (smoothDeltaMap A n).hasCompactSupport.deriv

/-- Counterexample to lines 118–125: ordinary derivatives of `smoothDeltaSeq A` fail Boehmian
compatibility whenever $a \neq 0$ and $b \neq 0$. -/
theorem ordinary_deriv_not_boehmianPair {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (ha : paramA A ≠ 0) (hb : paramB A ≠ 0) :
    ∃ n : ℕ, L12.lctConv A (L12.ofCompactContinuous (derivSmoothDeltaMap A 1))
        (smoothDeltaSeq A n) ≠
      L12.lctConv A (smoothDeltaSeq A 1)
        (L12.ofCompactContinuous (derivSmoothDeltaMap A n)) := by
  by_contra hAll; push Not at hAll
  let α : ℝ := paramA A / paramB A; have hα : α ≠ 0 := div_ne_zero ha hb
  have hd_bump : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun x : ℝ ↦ (smoothDeltaBump k x : ℂ))
      ((deriv (smoothDeltaBump k) t : ℝ) : ℂ) t := fun k t ↦
    ((Complex.ofRealCLM.hasDerivAt (x := smoothDeltaBump k t)).scomp t
      ((smoothDeltaBump_contDiff k).differentiable (by simp) t).hasDerivAt).congr_deriv
      (by simp)
  have hderiv_map : ∀ t : ℝ, ∀ k : ℕ, deriv (smoothDeltaMap A k) t =
      -I * (α : ℂ) * (t : ℂ) * smoothDeltaMap A k t +
        lctChirp (-α) t * ((deriv (smoothDeltaBump k) t : ℝ) : ℂ) := fun t k ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ lctChirp (-α) x)
        (-I * (α : ℂ) * (t : ℂ) * lctChirp (-α) t) t := by
      have harg : HasDerivAt (fun x : ℝ ↦ (I / 2) * ((-α : ℝ) : ℂ) * (x : ℂ) ^ 2)
          (-I * (α : ℂ) * (t : ℂ)) t := by
        convert ((hasDerivAt_ofReal t).pow 2).const_mul ((I / 2) * ((-α : ℝ) : ℂ)) using 1
        push_cast; ring
      have hcexp := harg.cexp; simp_rw [← lctChirp_def] at hcexp; rwa [mul_comm] at hcexp
    have hfun : (⇑(smoothDeltaMap A k)) =
        (fun x : ℝ ↦ lctChirp (-α) x) * fun x : ℝ ↦ (smoothDeltaBump k x : ℂ) :=
      funext fun x ↦ smoothDeltaMap_apply A k x
    rw [hfun, (hd1.mul (hd_bump k t)).deriv]; dsimp only [Pi.mul_apply]; ring
  have hint_eb : ∀ k : ℕ, Integrable
      (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) volume := fun k ↦
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I)).mul
      (continuous_smoothDeltaBump_complex k)).integrable_of_hasCompactSupport
      ((smoothDeltaBump_hasCompactSupport k).comp_left Complex.ofReal_zero).mul_left
  have hint_tb : ∀ k : ℕ, Integrable
      (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) volume :=
    fun k ↦ ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * Complex.exp (-(t : ℂ) * I)).mul
      (continuous_smoothDeltaBump_complex k)).integrable_of_hasCompactSupport
      ((smoothDeltaBump_hasCompactSupport k).comp_left Complex.ofReal_zero).mul_left
  have hformula : ∀ k : ℕ, lctChi A (paramB A) *
      lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A k)) (paramB A) =
      -I * (α : ℂ) * (∫ t : ℝ, (t : ℂ) * Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) +
        I * (∫ t : ℝ, Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) := fun k ↦ by
    rw [lctChi_mul_lctFun_deltaSeq_eq_fourier hb, Real.fourier_real_eq]
    have hae : (fun t : ℝ ↦ Real.fourierChar (-(t * (paramB A / (2 * Real.pi * paramB A)))) •
        (lctChirp α t * (L12.ofCompactContinuous (derivSmoothDeltaMap A k) : ℝ → ℂ) t)) =ᵐ[volume]
        fun t : ℝ ↦ (-I * (α : ℂ)) *
          ((t : ℂ) * Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) +
          Complex.exp (-(t : ℂ) * I) * ((deriv (smoothDeltaBump k) t : ℝ) : ℂ) := by
      filter_upwards [L12.coeFn_ofCompactContinuous (derivSmoothDeltaMap A k)] with t ht
      rw [ht]; change Real.fourierChar _ • (lctChirp α t * deriv (smoothDeltaMap A k) t) = _
      rw [hderiv_map t k, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
        smoothDeltaMap_apply]
      have hexp :
          Complex.exp (↑(2 * Real.pi * -(t * (paramB A / (2 * Real.pi * paramB A)))) * I) =
            Complex.exp (-(t : ℂ) * I) := by
        congr 2; have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hb' := Complex.ofReal_ne_zero.mpr hb; push_cast; field_simp [hpi, hb']
      dsimp only [α] at hexp ⊢; rw [hexp]
      have hch : lctChirp (paramA A / paramB A) t * lctChirp (-(paramA A / paramB A)) t = 1 :=
        lctChirp_mul_neg _ _
      linear_combination (Complex.exp (-(t : ℂ) * I) *
        (-I * ((paramA A / paramB A : ℝ) : ℂ) * (t : ℂ) * (smoothDeltaBump k t : ℂ)) +
        Complex.exp (-(t : ℂ) * I) * ((deriv (smoothDeltaBump k) t : ℝ) : ℂ)) * hch
    have hint2 : Integrable (fun t : ℝ ↦
        Complex.exp (-(t : ℂ) * I) * ((deriv (smoothDeltaBump k) t : ℝ) : ℂ)) volume :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I)).mul
        (Complex.continuous_ofReal.comp
          ((smoothDeltaBump_contDiff k).continuous_deriv
            (by simp)))).integrable_of_hasCompactSupport
        ((smoothDeltaBump_hasCompactSupport k).deriv.comp_left Complex.ofReal_zero).mul_left
    have hibp : ∫ t : ℝ, Complex.exp (-(t : ℂ) * I) * ((deriv (smoothDeltaBump k) t : ℝ) : ℂ) =
        I * ∫ t : ℝ, Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ) := by
      have hd_e : ∀ t ∈ tsupport (fun t : ℝ ↦ (smoothDeltaBump k t : ℂ)),
          HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * I))
            (-I * Complex.exp (-(t : ℂ) * I)) t := fun t _ ↦ by
        simpa [mul_comm _ I] using ((hasDerivAt_ofReal t).neg.mul_const I).cexp
      rw [MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable hd_e (fun t _ ↦ hd_bump k t)
        hint2 (((hint_eb k).const_mul (-I)).congr (.of_forall fun _ ↦ by
          dsimp only [Pi.mul_apply]; ring)) (hint_eb k),
        show (fun t : ℝ ↦ (-I * Complex.exp (-(t : ℂ) * I)) * (smoothDeltaBump k t : ℂ)) =
          fun t : ℝ ↦ (-I) * (Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ)) by ext; ring,
        integral_const_mul]; ring
    rw [integral_congr_ae hae, integral_add ((hint_tb k).const_mul _) hint2,
      integral_const_mul, hibp]
  have heq_lct : ∀ n : ℕ,
      (lctChi A (paramB A) * lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A 1))
        (paramB A)) * (lctChi A (paramB A) * lctFun A (smoothDeltaSeq A n) (paramB A)) =
      (lctChi A (paramB A) * lctFun A (smoothDeltaSeq A 1) (paramB A)) *
        (lctChi A (paramB A) * lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A n))
          (paramB A)) := fun n ↦ by
    have hcon := congrArg (fun x : L12 ↦ lctChi A (paramB A) * lctFun A x (paramB A)) (hAll n)
    rw [lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) (paramB A),
      lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) (paramB A),
      lctFun_lctConvFun hb (L12.ofCompactContinuous _).integrable
        (smoothDeltaSeq A n).integrable _,
      lctFun_lctConvFun hb (smoothDeltaSeq A 1).integrable
        (L12.ofCompactContinuous _).integrable _] at hcon
    linear_combination hcon
  have htend_sm := tendsto_lctChi_mul_lctFun_deltaSeq hb
    (mem_deltaSeqSet_iff.mp (smoothDeltaSeq_mem_deltaSeqSet A)) (paramB A)
  have htend_t : Tendsto (fun n : ℕ ↦ ∫ t : ℝ, (t : ℂ) * Complex.exp (-(t : ℂ) * I) *
      (smoothDeltaBump n t : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (norm_integral_le_integral_norm _).trans ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    calc ∫ t : ℝ, ‖(t : ℂ) * Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump n t : ℂ)‖
      _ ≤ ∫ t : ℝ, (1 / ((n : ℝ) + 1)) * smoothDeltaBump n t := by
          refine integral_mono (hint_tb n).norm
            (((smoothDeltaBump_contDiff n).continuous.integrable_of_hasCompactSupport
              (smoothDeltaBump_hasCompactSupport n)).const_mul _) fun t ↦ ?_
          by_cases hgt : 1 / ((n : ℝ) + 1) < |t|
          · simp [smoothDeltaBump_eq_zero_of_lt n hgt]
          · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg (smoothDeltaBump_nonneg n t),
              show -(t : ℂ) * I = ((-t : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact mul_le_mul_of_nonneg_right (le_of_not_gt hgt) (smoothDeltaBump_nonneg n t)
      _ = 1 / ((n : ℝ) + 1) := by rw [integral_const_mul, smoothDeltaBump_integral, mul_one]
  have hsm_exp : ∀ k : ℕ, lctChi A (paramB A) * lctFun A (smoothDeltaSeq A k) (paramB A) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump k t : ℂ) := fun k ↦ by
    rw [lctChi_mul_lctFun_deltaSeq_eq_fourier hb, Real.fourier_real_eq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_smoothDeltaSeq A k] with t ht
    rw [ht, smoothDeltaMap_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      ← mul_assoc (lctChirp _ t), lctChirp_mul_neg, one_mul]
    congr 2; push_cast
    have hpi := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hb' := Complex.ofReal_ne_zero.mpr hb; field_simp [hpi, hb']
  have htend_deriv : Tendsto (fun n : ℕ ↦ lctChi A (paramB A) *
      lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A n)) (paramB A)) atTop (𝓝 I) := by
    simp_rw [hformula, ← hsm_exp]
    simpa only [mul_zero, zero_add, mul_one] using
      (tendsto_const_nhds.mul htend_t).add (tendsto_const_nhds.mul htend_sm)
  have ht_lhs : Tendsto (fun n ↦ (lctChi A (paramB A) *
      lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A 1)) (paramB A)) *
      (lctChi A (paramB A) * lctFun A (smoothDeltaSeq A n) (paramB A))) atTop
      (𝓝 (lctChi A (paramB A) *
        lctFun A (L12.ofCompactContinuous (derivSmoothDeltaMap A 1)) (paramB A))) := by
    simpa only [mul_one] using tendsto_const_nhds.mul htend_sm
  simp_rw [heq_lct] at ht_lhs
  have hlim_eq := tendsto_nhds_unique ht_lhs (tendsto_const_nhds.mul htend_deriv)
  rw [hformula 1, hsm_exp 1] at hlim_eq
  have hzero_int : ∫ t : ℝ, (t : ℂ) * Complex.exp (-(t : ℂ) * I) * (smoothDeltaBump 1 t : ℂ) =
      0 := ((mul_eq_zero.mp (by linear_combination hlim_eq : (-I * (α : ℂ)) * _ = 0)).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.ofReal_ne_zero.mpr hα)))
  have him_zero : ∫ t : ℝ, t * Real.sin t * smoothDeltaBump 1 t = 0 := by
    have him := congr_arg Complex.im hzero_int
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hint_tb 1),
      Complex.zero_im] at him
    have hneg : -(∫ t : ℝ, t * Real.sin t * smoothDeltaBump 1 t) = 0 := by
      rw [← integral_neg]
      refine him.symm.trans (integral_congr_ae (.of_forall fun t ↦ ?_)) |>.symm
      dsimp only [Complex.imCLM_apply]
      rw [← Complex.ofReal_neg, Complex.mul_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      simp only [Complex.ofReal_re, Complex.ofReal_im]; ring
    linarith
  have hnonneg : ∀ t : ℝ, 0 ≤ t * Real.sin t * smoothDeltaBump 1 t := fun t ↦ by
    by_cases hgt : 1 / ((1 : ℕ) + 1 : ℝ) < |t|
    · simp [smoothDeltaBump_eq_zero_of_lt 1 hgt]
    · have hle : |t| ≤ 1 / 2 := by have := le_of_not_gt hgt; norm_num at this; exact this
      refine mul_nonneg ?_ (smoothDeltaBump_nonneg 1 t)
      rcases le_or_gt 0 t with ht0 | ht0
      · exact mul_nonneg ht0
          (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [abs_le.mp hle, Real.two_le_pi]))
      · have hneg := mul_nonneg (neg_nonneg.mpr ht0.le) (Real.sin_nonneg_of_nonneg_of_le_pi
          (neg_nonneg.mpr ht0.le) (by linarith [abs_le.mp hle, Real.two_le_pi]))
        simpa [Real.sin_neg] using hneg
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg)
    (((by fun_prop : Continuous fun t : ℝ ↦ t * Real.sin t).mul
      (smoothDeltaBump_contDiff 1).continuous).integrable_of_hasCompactSupport
      (smoothDeltaBump_hasCompactSupport 1).mul_left)).mp him_zero
  have hae_b0 : smoothDeltaBump 1 =ᵐ[volume] 0 := by
    filter_upwards [hae0, (ae_iff.mpr (by simp) : ∀ᵐ t : ℝ ∂volume, t ≠ 0)] with t ht0 hne
    by_cases hgt : 1 / ((1 : ℕ) + 1 : ℝ) < |t|
    · exact smoothDeltaBump_eq_zero_of_lt 1 hgt
    · have hle : |t| ≤ 1 / 2 := by have := le_of_not_gt hgt; norm_num at this; exact this
      have hsin : Real.sin t ≠ 0 := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
            (by linarith [abs_le.mp hle, Real.two_le_pi])
          rw [Real.sin_neg] at this; linarith
        · exact (Real.sin_pos_of_pos_of_lt_pi hpos
            (by linarith [abs_le.mp hle, Real.two_le_pi])).ne'
      exact (mul_eq_zero.mp ht0).resolve_left (mul_ne_zero hne hsin)
  have hint1 : ∫ t : ℝ, smoothDeltaBump 1 t = 0 := by simp [integral_congr_ae hae_b0]
  linarith [smoothDeltaBump_integral 1]

/-- Counterexample to literal Theorem 3.3(d) (line 172). -/
theorem literal_thm3d_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (ha : paramA A ≠ 0) (hb : paramB A ≠ 0) :
    lctFun A (deriv^[2] (gaussChirpFun A)) 0 ≠
      (((I * (0 : ℂ) / (paramB A : ℂ)) ^ 2 + I * ((paramA A / paramB A : ℝ) : ℂ)) *
        lctFun A (gaussChirpFun A) 0) := by
  let α : ℝ := paramA A / paramB A; let c : ℂ := 1 + I * ((α / 2 : ℝ) : ℂ)
  have hgauss_eq : gaussChirpFun A = fun t : ℝ ↦ Complex.exp (-c * (t : ℂ) ^ 2) := by
    ext t; rw [gaussChirpFun_apply, lctChirp_apply, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; dsimp only [c, α]; push_cast; ring
  have hd_exp : ∀ t : ℝ,
      HasDerivAt (gaussChirpFun A) ((-2 * c * (t : ℂ)) * gaussChirpFun A t) t := fun t ↦ by
    rw [hgauss_eq]
    have harg : HasDerivAt (fun x : ℝ ↦ -c * (x : ℂ) ^ 2) (-2 * c * (t : ℂ)) t := by
      convert ((hasDerivAt_ofReal t).pow 2).const_mul (-c) using 1; ring
    simpa only [mul_comm _ (Complex.exp (-c * (t : ℂ) ^ 2))] using harg.cexp
  have hd2 : ∀ t : ℝ, deriv^[2] (gaussChirpFun A) t =
      (-2 * c + 4 * c ^ 2 * (t : ℂ) ^ 2) * gaussChirpFun A t := fun t ↦ by
    change deriv (deriv (gaussChirpFun A)) t = _
    rw [show deriv (gaussChirpFun A) = fun x : ℝ ↦ (-2 * c * (x : ℂ)) * gaussChirpFun A x from
      funext fun x ↦ (hd_exp x).deriv]
    have hx : HasDerivAt (fun x : ℝ ↦ (-2 * c * (x : ℂ))) (-2 * c) t := by
      simpa using (hasDerivAt_ofReal t).const_mul (-2 * c)
    have hd := (hx.mul (hd_exp t)).deriv
    change deriv (fun x : ℝ ↦ (-2 * c * (x : ℂ)) * gaussChirpFun A x) t = _ at hd
    rw [hd]; ring
  have hint_sq : ∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * Real.exp (-t ^ 2))
        (x ^ 2 * Real.exp (-x ^ 2) - (1 / 2 : ℝ) * Real.exp (-x ^ 2)) x := fun x ↦ by
      have hx1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2 : ℝ)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(1 / 2 : ℝ))
      have hx2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
        convert (hasDerivAt_pow 2 x).neg.exp using 1; simp only [Pi.neg_apply]; ring
      convert hx1.mul hx2 using 1; ring
    have htop : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg one_pos 1).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id))
      simpa only [neg_mul, one_mul, Real.rpow_one, mul_assoc, mul_zero] using
        (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul h1
    have hbot : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * t * Real.exp (-t ^ 2)) atBot (𝓝 0) := by
      simpa [Function.comp_def, neg_sq, mul_neg] using (htop.comp tendsto_neg_atBot_atTop).neg
    have h0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      (integrable_sq_mul_exp_neg_sq.sub (integrable_exp_neg_sq.const_mul _)) hbot htop
    rw [sub_zero, integral_sub integrable_sq_mul_exp_neg_sq (integrable_exp_neg_sq.const_mul _),
      sub_eq_zero, integral_const_mul,
      show ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ)]
      at h0
    linarith
  have hlhs : lctFun A (deriv^[2] (gaussChirpFun A)) 0 =
      MeasureTheory.lctNormConst (paramB A) * (Real.sqrt Real.pi : ℂ) *
        (I * (α : ℂ) - ((α : ℂ) ^ 2) / 2) := by
    rw [lctFun_eq_factored_integral hb]
    simp only [lctChirp_zero_right, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
    have hfun : (fun t : ℝ ↦ lctChirp α t * deriv^[2] (gaussChirpFun A) t) =
        fun t : ℝ ↦ (-2 * c) * (Real.exp (-t ^ 2) : ℂ) +
          (4 * c ^ 2) * ((t ^ 2 * Real.exp (-t ^ 2) : ℝ) : ℂ) := by
      ext t; rw [hd2 t, gaussChirpFun_apply, mul_left_comm (lctChirp α t),
        ← mul_assoc (lctChirp α t), lctChirp_mul_neg, one_mul]; push_cast; ring
    have h1 : Integrable (fun t : ℝ ↦ (-2 * c) * (Real.exp (-t ^ 2) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp integrable_exp_neg_sq).const_mul _
    have h2 : Integrable (fun t : ℝ ↦ (4 * c ^ 2) * ((t ^ 2 * Real.exp (-t ^ 2) : ℝ) : ℂ))
        volume :=
      (Complex.ofRealCLM.integrable_comp integrable_sq_mul_exp_neg_sq).const_mul _
    rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, hint_sq,
      show ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ)]
    dsimp only [c, α]; push_cast; ring_nf; simp only [I_sq]; ring
  have hrhs : lctFun A (gaussChirpFun A) 0 =
      MeasureTheory.lctNormConst (paramB A) * (Real.sqrt Real.pi : ℂ) := by
    rw [lctFun_gaussChirpFun hb 0]; simp
  rw [hlhs, hrhs]; intro heq
  rcases mul_eq_zero.mp (by linear_combination -heq :
      MeasureTheory.lctNormConst (paramB A) * (Real.sqrt Real.pi : ℂ) *
        (((α : ℂ) ^ 2) / 2) = 0) with hz | hsq
  · exact mul_ne_zero (lctNormConst_ne_zero hb)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') hz
  · exact div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (div_ne_zero ha hb)))
      two_ne_zero hsq

/-! ### 2. Modulation sign error (line 170) -/

private lemma lctFun_exp_mul {A : Matrix.SpecialLinearGroup (Fin 2) ℝ} (hb : paramB A ≠ 0)
    (k : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    lctFun A (fun t ↦ Complex.exp (I * (k : ℂ) * (t : ℂ)) * f t) u =
      Complex.exp (I * (paramD A : ℂ) * (k : ℂ) *
        (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) * lctFun A f (u - paramB A * k) := by
  rw [lctFun_of_ne_zero hb, lctFun_of_ne_zero hb,
    mul_left_comm (Complex.exp _) (MeasureTheory.lctNormConst (paramB A))]
  congr 1; rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [← mul_assoc (Complex.exp _), ← Complex.exp_add, ← mul_assoc (Complex.exp _),
    ← Complex.exp_add]
  congr 2; have hb' : (paramB A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hdet' : (paramA A : ℂ) * (paramD A : ℂ) - (paramB A : ℂ) * (paramC A : ℂ) = 1 := by
    exact_mod_cast det_params A
  push_cast; field_simp [hb']; ring

/-- Counterexample to literal Theorem 3.3(b) (line 170) on $\mathcal{L}^{1,2}(\mathbb{R})$. -/
theorem literal_thm3b_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (hd : paramD A ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    lctFun A (fun t ↦ Complex.exp (I * (k : ℂ) * (t : ℂ)) * gaussChirpFun A t)
        (Real.pi / (2 * paramD A * k) + paramB A * k / 2) ≠
      Complex.exp (-I * (paramD A : ℂ) * (k : ℂ) *
        (2 * ((Real.pi / (2 * paramD A * k) + paramB A * k / 2 : ℝ) : ℂ) -
          (paramB A : ℂ) * (k : ℂ)) / 2) *
        lctFun A (gaussChirpFun A)
          ((Real.pi / (2 * paramD A * k) + paramB A * k / 2) - paramB A * k) := by
  let u : ℝ := Real.pi / (2 * paramD A * k) + paramB A * k / 2
  change lctFun A (fun t ↦ Complex.exp (I * (k : ℂ) * (t : ℂ)) * gaussChirpFun A t) u ≠
    Complex.exp (-I * (paramD A : ℂ) * (k : ℂ) *
      (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) *
      lctFun A (gaussChirpFun A) (u - paramB A * k)
  rw [lctFun_exp_mul hb k (gaussChirpFun A) u]
  have hne_gauss : lctFun A (gaussChirpFun A) (u - paramB A * k) ≠ 0 := by
    rw [← lctFun_congr_ae hb (coeFn_l12Gauss A) (u - paramB A * k)]
    exact lctFun_l12Gauss_ne_zero hb (u - paramB A * k)
  have harg : (paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2 =
      ((Real.pi / 2 : ℝ) : ℂ) := by
    have hd' := Complex.ofReal_ne_zero.mpr hd; have hk' := Complex.ofReal_ne_zero.mpr hk
    dsimp only [u]; push_cast; field_simp [hd', hk']; ring
  have hplus : Complex.exp (I * (paramD A : ℂ) * (k : ℂ) *
      (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) = I := by
    rw [show I * (paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2 =
      I * ((paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) by ring,
      harg, mul_comm]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hminus : Complex.exp (-I * (paramD A : ℂ) * (k : ℂ) *
      (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2) = -I := by
    rw [show -I * (paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2 =
      -(I * ((paramD A : ℂ) * (k : ℂ) * (2 * (u : ℂ) - (paramB A : ℂ) * (k : ℂ)) / 2)) by ring,
      harg, mul_comm, Complex.exp_neg]; push_cast; rw [Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hplus, hminus]; intro h
  exact (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hne_gauss) (by linear_combination h)

/-- Disproof of the literal modulation sign in Theorem 3.3(b) in
$\mathcal{B}_{\mathcal{L}^{1,2}}$. -/
theorem literal_thm3b_boehmian_fails {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (hd : paramD A ≠ 0) {k : ℝ} (hk : k ≠ 0) :
    lctBoehmianCont A hb (embedL12 A hb (L12.ofFun
      (fun t ↦ Complex.exp (I * (k : ℂ) * (t : ℂ)) * gaussChirpFun A t)
      ((integrable_gaussChirpFun A).mono
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (integrable_gaussChirpFun A).aestronglyMeasurable) (.of_forall fun t ↦ by
        rw [norm_mul, show I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]))
      ((memLp_two_gaussChirpFun A).mono
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (memLp_two_gaussChirpFun A).aestronglyMeasurable) (.of_forall fun t ↦ by
        rw [norm_mul, show I * (k : ℂ) * (t : ℂ) = ((k * t : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]))))
      (Real.pi / (2 * paramD A * k) + paramB A * k / 2) ≠
      Complex.exp (-I * (paramD A : ℂ) * (k : ℂ) *
        (2 * ((Real.pi / (2 * paramD A * k) + paramB A * k / 2 : ℝ) : ℂ) -
          (paramB A : ℂ) * (k : ℂ)) / 2) *
        lctBoehmianCont A hb (embedL12 A hb (l12Gauss A))
          ((Real.pi / (2 * paramD A * k) + paramB A * k / 2) - paramB A * k) := by
  let u : ℝ := Real.pi / (2 * paramD A * k) + paramB A * k / 2
  rw [lctBoehmianCont_embed, lctBoehmianCont_embed,
    lctFun_congr_ae hb (L12.coeFn_ofFun _ _ _) u,
    lctFun_congr_ae hb (coeFn_l12Gauss A) (u - paramB A * k)]
  exact literal_thm3b_fails hb hd hk

end Papers.arxiv_1710_04864

end
