module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Niyazi Cankaya, Olcay Arslan, "On
   the Robustness and Asymptotic Properties for Maximum Likelihood Estimators of Parameters in
   Exponential Power and its Scale Mixture Form Distributions", arXiv:1707.05857 (v1),
   https://arxiv.org/abs/1707.05857. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05857.AsymptoticESGTFisher
public import Papers.arxiv_1707_05857.AsymptoticESGTScore

/-!
# ESt Fisher Information Matrix and Bartlett's Identity

This module establishes the exact ESt Fisher information matrix, centered `L²` score, integrable
log-likelihood Hessian, and Bartlett's information equality (`fisherInfoMatrix_estParamDensity`) for
`ESt(θ, σ, ε, ν)` (`arXiv:1707.05857v1`, Section 4.2, lines 497–524). It is publicly re-exported by
`Papers.arxiv_1707_05857.AsymptoticESGT`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Papers.arxiv_1707_05857

private lemma est_quadForm_sq_inv {θ σ ε ν : ℝ} (hσ : 0 < σ) (hε : ε ∈ Ioo (-1) 1)
    (hν : 0 < ν) (x : ℝ) :
    estQuadForm θ σ ε ν x ^ (-1 : ℤ) * estQuadForm θ σ ε ν x ^ (-1 : ℤ) =
      estQuadForm θ σ ε ν x ^ (-2 : ℤ) := by
  rw [← zpow_add₀ (estQuadForm_pos hσ hε hν x).ne']; norm_num

private lemma est_skew_inv_add {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    (1 - ε) ^ (-(1 : ℤ)) + (1 + ε) ^ (-(1 : ℤ)) = 2 / (1 - ε ^ 2) := by
  have h1 : 1 - ε ≠ 0 := by linarith [hε.2]
  have h2 : 1 + ε ≠ 0 := by linarith [hε.1]
  have h12 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  rw [_root_.zpow_neg_one, _root_.zpow_neg_one]
  field_simp [h1, h2, h12]; ring

private lemma est_skew_inv_cube_add {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) :
    (1 - ε) ^ (-(3 : ℤ)) + (1 + ε) ^ (-(3 : ℤ)) = 2 * (1 + 3 * ε ^ 2) / (1 - ε ^ 2) ^ 3 := by
  have h1 : 1 - ε ≠ 0 := by linarith [hε.2]
  have h2 : 1 + ε ≠ 0 := by linarith [hε.1]
  have h12 : 1 - ε ^ 2 ≠ 0 := by nlinarith [hε.1, hε.2]
  rw [_root_.zpow_neg, _root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
  field_simp [h1, h2, h12]; ring

private lemma integral_estMeasure_mul_eq (θ σ ε ν : ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂estMeasure θ σ ε ν = ∫ x, estPDFReal θ σ ε ν x * g x := by
  have hflt : ∀ᵐ x : ℝ ∂volume, estPDF θ σ ε ν x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [estMeasure_def, integral_withDensity_eq_integral_toReal_smul (measurable_estPDF _ _ _ _) hflt]
  simp [smul_eq_mul]

private lemma integrable_estMeasure_mul_iff (θ σ ε ν : ℝ) (g : ℝ → ℝ) :
    Integrable g (estMeasure θ σ ε ν) ↔
      Integrable (fun x ↦ estPDFReal θ σ ε ν x * g x) volume := by
  have hflt : ∀ᵐ x : ℝ ∂volume, estPDF θ σ ε ν x < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [estMeasure_def, integrable_withDensity_iff (measurable_estPDF _ _ _ _) hflt]
  simp only [toReal_estPDF]
  exact ⟨fun h ↦ by simpa [mul_comm] using h, fun h ↦ by simpa [mul_comm] using h⟩

private lemma estPDFReal_neg_integrable {θ σ ε ν : ℝ} {g : ℝ → ℝ}
    (hg : Integrable (fun x ↦ estPDFReal θ σ ε ν x * -g x)) :
    Integrable (fun x ↦ estPDFReal θ σ ε ν x * g x) := by
  refine hg.neg.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.neg_apply]; ring

private lemma abs_cube_mul_sign (y : ℝ) : |y| ^ (3 : ℕ) * Real.sign y = y ^ 3 := by
  calc
    |y| ^ (3 : ℕ) * Real.sign y = |y| ^ 2 * (|y| * Real.sign y) := by ring
    _ = y ^ 2 * y := by rw [sq_abs, abs_mul_sign]
    _ = y ^ 3 := by ring

private lemma abs_pow_four (y : ℝ) : |y| ^ (4 : ℕ) = y ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma estSF_00 (σ ε ν : ℝ) :
    estSingleFisherMatrix σ ε ν 0 0 = (ν + 1) / (σ ^ 2 * (ν + 3) * (1 - ε ^ 2)) := by
  rw [estSingleFisherMatrix_def]; rfl

private lemma estSF_11 (σ ε ν : ℝ) :
    estSingleFisherMatrix σ ε ν 1 1 = 2 * ν / (σ ^ 2 * (ν + 3)) := by
  rw [estSingleFisherMatrix_def]; rfl

private lemma estSF_22 (σ ε ν : ℝ) :
    estSingleFisherMatrix σ ε ν 2 2 = 3 * (ν + 1) / ((ν + 3) * (1 - ε ^ 2)) := by
  rw [estSingleFisherMatrix_def]; rfl

private lemma estSF_02 (σ ε ν : ℝ) :
    estSingleFisherMatrix σ ε ν 0 2 =
      -(4 * estNormalizingConst ν * (ν + 1) / (σ * (ν + 3) * (1 - ε ^ 2))) := by
  rw [estSingleFisherMatrix_def]; rfl

private lemma est_beta_ratios {ν : ℝ} (hν : 0 < ν) (σ : ℝ) :
    estNormalizingConst ν * ν ^ ((((0 : ℕ) : ℝ) + 1) / 2) * σ ^ (0 : ℕ) *
        ProbabilityTheory.beta ((((0 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((0 : ℕ) : ℝ)) / 2 + ((0 : ℕ) : ℝ)) = 1 ∧
    estNormalizingConst ν * ν ^ ((((0 : ℕ) : ℝ) + 1) / 2) * σ ^ (0 : ℕ) *
        ProbabilityTheory.beta ((((0 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((0 : ℕ) : ℝ)) / 2 + ((1 : ℕ) : ℝ)) = ν / (ν + 1) ∧
    estNormalizingConst ν * ν ^ ((((2 : ℕ) : ℝ) + 1) / 2) * σ ^ (2 : ℕ) *
        ProbabilityTheory.beta ((((2 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((2 : ℕ) : ℝ)) / 2 + ((1 : ℕ) : ℝ)) = ν / (ν + 1) * σ ^ 2 ∧
    estNormalizingConst ν * ν ^ ((((2 : ℕ) : ℝ) + 1) / 2) * σ ^ (2 : ℕ) *
        ProbabilityTheory.beta ((((2 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((2 : ℕ) : ℝ)) / 2 + ((2 : ℕ) : ℝ)) =
            ν ^ 2 / ((ν + 1) * (ν + 3)) * σ ^ 2 ∧
    estNormalizingConst ν * ν ^ ((((4 : ℕ) : ℝ) + 1) / 2) * σ ^ (4 : ℕ) *
        ProbabilityTheory.beta ((((4 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((4 : ℕ) : ℝ)) / 2 + ((2 : ℕ) : ℝ)) =
            3 * ν ^ 2 / ((ν + 1) * (ν + 3)) * σ ^ 4 ∧
    estNormalizingConst ν * ν ^ ((((3 : ℕ) : ℝ) + 1) / 2) * σ ^ (3 : ℕ) *
        ProbabilityTheory.beta ((((3 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((3 : ℕ) : ℝ)) / 2 + ((2 : ℕ) : ℝ)) =
            4 * estNormalizingConst ν * ν ^ 2 / ((ν + 1) * (ν + 3)) * σ ^ 3 ∧
    estNormalizingConst ν * ν ^ ((((1 : ℕ) : ℝ) + 1) / 2) * σ ^ (1 : ℕ) *
        ProbabilityTheory.beta ((((1 : ℕ) : ℝ) + 1) / 2)
          ((ν - ((1 : ℕ) : ℝ)) / 2 + ((2 : ℕ) : ℝ)) =
            2 * estNormalizingConst ν * ν / (ν + 3) * σ := by
  have hGhalf : Real.Gamma (1 / 2 : ℝ) = √Real.pi := Real.Gamma_one_half_eq
  have hG32 : Real.Gamma (3 / 2 : ℝ) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hGhalf]; ring
  have hG52 : Real.Gamma (5 / 2 : ℝ) = 3 * √Real.pi / 4 := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG32]; ring
  have hGν : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGν1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGν2 : Real.Gamma (ν / 2 + 1) = (ν / 2) * Real.Gamma (ν / 2) :=
    Real.Gamma_add_one (by linarith)
  have hGν3 : Real.Gamma ((ν + 1) / 2 + 1) = ((ν + 1) / 2) * Real.Gamma ((ν + 1) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hGν5 : Real.Gamma ((ν + 1) / 2 + 2) =
      ((ν + 3) / 2) * (((ν + 1) / 2) * Real.Gamma ((ν + 1) / 2)) := by
    rw [show (ν + 1) / 2 + 2 = ((ν + 1) / 2 + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), hGν3]; ring
  have hν_half : ν ^ ((1 : ℝ) / 2) = √ν := Real.sqrt_eq_rpow ν |>.symm
  have hν_3half : ν ^ ((3 : ℝ) / 2) = ν * √ν := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hν, Real.rpow_one, hν_half]
  have hν_5half : ν ^ ((5 : ℝ) / 2) = ν ^ 2 * √ν := by
    rw [show (5 : ℝ) / 2 = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hν, Real.rpow_natCast,
      hν_half]
  have hν_2 : ν ^ (((3 : ℝ) + 1) / 2) = ν ^ 2 := by
    rw [show ((3 : ℝ) + 1) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hν_1 : ν ^ (((1 : ℝ) + 1) / 2) = ν := by
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one]
  have hsqrt_mul : √(ν * Real.pi) = √ν * √Real.pi := Real.sqrt_mul hν.le Real.pi
  have hsqrt_ν : √ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hsqrt_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hν3 : ν + 3 ≠ 0 := by linarith
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero, sub_zero,
    pow_zero, pow_one, mul_one, ProbabilityTheory.beta]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [estNormalizingConst_def, hGhalf, show 1 / 2 + ν / 2 = (ν + 1) / 2 by ring, hν_half,
      hsqrt_mul]
    field_simp [hGν, hGν1, hsqrt_ν, hsqrt_pi]
  · rw [estNormalizingConst_def, hGhalf, show 1 / 2 + (ν / 2 + 1) = (ν + 1) / 2 + 1 by ring,
      hGν2, hGν3, hν_half, hsqrt_mul]
    field_simp [hGν, hGν1, hsqrt_ν, hsqrt_pi, hν1]
  · rw [estNormalizingConst_def, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
      show (ν - 2) / 2 + 1 = ν / 2 by ring, show 3 / 2 + ν / 2 = (ν + 1) / 2 + 1 by ring,
      hG32, hGν3, hν_3half, hsqrt_mul]
    field_simp [hGν, hGν1, hsqrt_ν, hsqrt_pi, hν1]
  · rw [estNormalizingConst_def, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
      show (ν - 2) / 2 + 2 = ν / 2 + 1 by ring, show 3 / 2 + (ν / 2 + 1) = (ν + 1) / 2 + 2 by ring,
      hG32, hGν2, hGν5, hν_3half, hsqrt_mul]
    field_simp [hGν, hGν1, hsqrt_ν, hsqrt_pi, hν1, hν3]
  · rw [estNormalizingConst_def, show ((4 : ℝ) + 1) / 2 = 5 / 2 by norm_num,
      show (ν - 4) / 2 + 2 = ν / 2 by ring, show 5 / 2 + ν / 2 = (ν + 1) / 2 + 2 by ring,
      hG52, hGν5, hν_5half, hsqrt_mul]
    field_simp [hGν, hGν1, hsqrt_ν, hsqrt_pi, hν1, hν3]; ring
  · rw [hν_2, show ((3 : ℝ) + 1) / 2 = 2 by norm_num, show (ν - 3) / 2 + 2 = (ν + 1) / 2 by ring,
      show 2 + (ν + 1) / 2 = (ν + 1) / 2 + 2 by ring, Real.Gamma_two, hGν5]
    field_simp [hGν1, hν1, hν3]; ring
  · rw [hν_1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one,
      show (ν - 1) / 2 + 2 = (ν + 1) / 2 + 1 by ring,
      show 1 + ((ν + 1) / 2 + 1) = (ν + 1) / 2 + 2 by ring, hGν3, hGν5]
    field_simp [hGν1, hν1, hν3]

private lemma est_11_eval {ν : ℝ} (hν : 0 < ν) {τ : EuclideanSpace ℝ (Fin 3)}
    (hτ : τ ∈ estParamSpace) {g : ℝ → ℝ} (c0 c1 c2 : ℝ)
    (hae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x * g x) =ᵐ[volume]
      fun x ↦ c0 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
        c1 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
        c2 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (0 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ)))) :
    Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x * g x) ∧
    (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x * g x) =
      c0 + c1 * (ν / (ν + 1) * τ 1 ^ 2) +
      c2 * (3 * ν ^ 2 / ((ν + 1) * (ν + 3)) * τ 1 ^ 4) := by
  have hσ : 0 < τ 1 := hτ.1
  have hε : τ 2 ∈ Ioo (-1) 1 := hτ.2
  obtain ⟨hb00, -, hb21, -, hb42, -, -⟩ := est_beta_ratios hν (τ 1)
  obtain ⟨hi_000, hv_000⟩ := integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν 0 0 0 0
    (by norm_num; linarith)
  obtain ⟨hi_210, hv_210⟩ := integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν 2 1 0 0
    (by norm_num; linarith)
  obtain ⟨hi_420, hv_420⟩ := integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν 4 2 0 0
    (by norm_num; linarith)
  have hi01 : Integrable (fun x ↦
      c0 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
          skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
          estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
      c1 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
          skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
          estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ)))) :=
    (hi_000.const_mul c0).add (hi_210.const_mul c1)
  have hi012 : Integrable (fun x ↦
      c0 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
          skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
          estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
      c1 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
          skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
          estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
      c2 * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
          skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (0 : ℤ)) *
          estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ)))) :=
    hi01.add (hi_420.const_mul c2)
  refine ⟨hi012.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add hi01 (hi_420.const_mul c2),
    integral_add (hi_000.const_mul c0) (hi_210.const_mul c1),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hv_000, hv_210, hv_420, hb00, hb21, hb42]
  simp only [pow_zero, sub_zero, zpow_one]
  ring

private lemma est_bartlett_and_hess_diag {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) (j : Fin 3) :
    Integrable (fun x ↦ logLikScore (estParamDensity ν) τ x j *
      logLikScore (estParamDensity ν) τ x j) (paramMeasure (estParamDensity ν) volume τ) ∧
    (∫ x, logLikScore (estParamDensity ν) τ x j * logLikScore (estParamDensity ν) τ x j
      ∂(paramMeasure (estParamDensity ν) volume τ)) = estSingleFisherMatrix (τ 1) (τ 2) ν j j ∧
    Integrable (fun x ↦ logLikHessian (estParamDensity ν) τ x j j)
      (paramMeasure (estParamDensity ν) volume τ) ∧
    (∫ x, -logLikHessian (estParamDensity ν) τ x j j
      ∂(paramMeasure (estParamDensity ν) volume τ)) = estSingleFisherMatrix (τ 1) (τ 2) ν j j := by
  have hσ : 0 < τ 1 := hτ.1
  have hε : τ 2 ∈ Ioo (-1) 1 := hτ.2
  have h1mε : 1 - τ 2 ≠ 0 := by linarith [hε.2]
  have h1pε : 1 + τ 2 ≠ 0 := by linarith [hε.1]
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hν3 : ν + 3 ≠ 0 := by linarith
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ τ 0 := by rw [ae_iff]; simp
  obtain ⟨-, hb01, hb21, hb22, hb42, -, -⟩ := est_beta_ratios hν (τ 1)
  have hker (r k p : ℕ) (m_s : ℤ) (hrk : (r : ℝ) < ν + 2 * (k : ℝ)) :=
    integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν r k p m_s hrk
  have hskew_sym := est_skew_inv_add hε
  obtain ⟨hi_012, hv_012⟩ := hker 0 1 0 2 (by norm_num; linarith)
  obtain ⟨hi_222, hv_222⟩ := hker 2 2 0 2 (by norm_num; linarith)
  obtain ⟨hi_212, hv_212⟩ := hker 2 1 0 2 (by norm_num; linarith)
  rw [paramMeasure_estParamDensity, integrable_estMeasure_mul_iff, integral_estMeasure_mul_eq,
    integrable_estMeasure_mul_iff, integral_estMeasure_mul_eq]
  fin_cases j
  · -- (0, 0)
    change Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 0)) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 0)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 0 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 0 0) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 0 0) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 0
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 0 *
            logLikScore (estParamDensity ν) τ x 0)) =ᵐ[volume]
        fun x ↦ ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (2 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_zero]
      rw [show ((2 : ℕ) : ℤ) + 2 = ((4 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast, sq_abs]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) / τ 1 ^ 2 *
            (((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) / τ 1 ^ 2))
            = ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]; field_simp [hν.ne', hs_ne, hσ.ne']
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 0 0) =ᵐ[volume]
        fun x ↦ ((ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (2 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (2 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_zero, one_mul, Nat.cast_one]
      rw [show ((0 : ℕ) : ℤ) + 2 = ((2 : ℕ) : ℤ) by rfl,
        show ((2 : ℕ) : ℤ) + 2 = ((4 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast, zpow_natCast, sq_abs]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(2 * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
                (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 4) -
              (ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q / τ 1 ^ 2)
            = ((ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                (1 / skewScaleFactor (τ 2) (x - τ 0) ^ 2 * q)) +
              (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]; ring
    have hh_int := ((hi_012.const_mul _).add (hi_222.const_mul _)).congr hae_h.symm
    refine ⟨(hi_222.const_mul _).congr hae_s.symm, ?_, estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [integral_congr_ae hae_s, integral_const_mul, hv_222, hb22, estSF_00]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]
    · rw [integral_congr_ae hae_h, integral_add (hi_012.const_mul _) (hi_222.const_mul _),
        integral_const_mul, integral_const_mul, hv_012, hv_222, hb01, hb22, estSF_00]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]; ring
  · -- (1, 1)
    change Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 1 * logLikScore (estParamDensity ν) τ x 1)) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 1 * logLikScore (estParamDensity ν) τ x 1)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 1 1 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 1 1) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 1 1) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 1 1
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 1 *
            logLikScore (estParamDensity ν) τ x 1)) =ᵐ[volume]
        fun x ↦ (1 / τ 1 ^ 2) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
          (-(2 * (ν + 1) / (ν * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 6)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).2.1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_zero, Nat.cast_zero, Nat.cast_one, add_zero, Int.neg_zero, zpow_zero,
        one_mul, div_one, sq_abs, abs_pow_four]
      rw [show ((2 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by rfl,
        show ((4 : ℕ) : ℤ) = ((4 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            ((-1 / τ 1 +
                ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                  (x - τ 0) ^ 2 / τ 1 ^ 3) *
              (-1 / τ 1 +
                ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                  (x - τ 0) ^ 2 / τ 1 ^ 3))
            = (1 / τ 1 ^ 2) * estPDFReal (τ 0) (τ 1) (τ 2) ν x +
              (-(2 * (ν + 1) / (ν * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 / skewScaleFactor (τ 2) (x - τ 0) ^ 2 * q)) +
              ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 6)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 4 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]; ring
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 1 1) =ᵐ[volume]
        fun x ↦ (-1 / τ 1 ^ 2) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
          (3 * (ν + 1) / (ν * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 6))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).2.2.2.2.1,
        estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_zero, Nat.cast_zero, Nat.cast_one, add_zero, Int.neg_zero, zpow_zero,
        one_mul, div_one, sq_abs, abs_pow_four]
      rw [show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(1 / τ 1 ^ 2 +
              2 * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
                (x - τ 0) ^ 4 / ((ν + 1) * τ 1 ^ 6) -
              3 * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                (x - τ 0) ^ 2 / τ 1 ^ 4)
            = (-1 / τ 1 ^ 2) * estPDFReal (τ 0) (τ 1) (τ 2) ν x +
              (3 * (ν + 1) / (ν * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 / skewScaleFactor (τ 2) (x - τ 0) ^ 2 * q)) +
              (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 6))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 4 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]; ring
    obtain ⟨hs_int, hs_eq⟩ := est_11_eval hν hτ _ _ _ hae_s
    obtain ⟨hh_int, hh_eq⟩ := est_11_eval hν hτ _ _ _ hae_h
    refine ⟨hs_int, ?_, estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [hs_eq, estSF_11]; field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]; ring
    · rw [hh_eq, estSF_11]; field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]; ring
  · -- (2, 2)
    change Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 2 * logLikScore (estParamDensity ν) τ x 2)) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 2 * logLikScore (estParamDensity ν) τ x 2)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 2 2 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 2 2) volume ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 2 2) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 2 2
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 2 *
            logLikScore (estParamDensity ν) τ x 2)) =ᵐ[volume]
        fun x ↦ ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (2 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikScore_estParamDensity hν hτ x).2.2, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      have hsgn_sq : Real.sign (x - τ 0) ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr hx)
      simp only [pow_zero, abs_pow_four]
      rw [show ((4 : ℕ) : ℤ) + 2 = ((6 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (-(((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) ^ 2 *
                Real.sign (x - τ 0) / (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))) *
              -(((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) ^ 2 *
                Real.sign (x - τ 0) / (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))))
            = ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 4 * Real.sign (x - τ 0) ^ 2 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 6 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x, hsgn_sq, mul_one]
    obtain ⟨hi_422, hv_422⟩ := hker 4 2 0 2 (by norm_num; linarith)
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 2 2) =ᵐ[volume]
        fun x ↦ ((ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (2 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          (2 * (ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (2 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).2.2.2.2.2.2.2.2,
        estWeight_eq_div_estQuadForm hσ hε hν x, sq_abs]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      have hsgn_sq : Real.sign (x - τ 0) ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr hx)
      simp only [pow_zero, Nat.cast_one]
      rw [show ((2 : ℕ) : ℤ) + 2 = ((4 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(-(2 * ν * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
                Real.sign (x - τ 0) ^ 2 * (x - τ 0) ^ 2 / ((ν + 1) * τ 1 ^ 2) +
              ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) ^ 2 *
                Real.sign (x - τ 0) ^ 2 /
                (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0) ^ 2)))
            = ((ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 * Real.sign (x - τ 0) ^ 2 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 4 * q)) +
              (2 * (ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 * Real.sign (x - τ 0) ^ 2 /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x, hsgn_sq, mul_one]
    have hh_int := ((hi_212.const_mul _).add (hi_222.const_mul _)).congr hae_h.symm
    refine ⟨(hi_422.const_mul _).congr hae_s.symm, ?_, estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [integral_congr_ae hae_s, integral_const_mul, hv_422, hb42, estSF_22]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]
    · rw [integral_congr_ae hae_h, integral_add (hi_212.const_mul _) (hi_222.const_mul _),
        integral_const_mul, integral_const_mul, hv_212, hv_222, hb21, hb22, estSF_22]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]; ring

private lemma est_bartlett_and_hess_offdiag {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace)
    {j k : Fin 3} (hjk : j ≠ k) :
    Integrable (fun x ↦ logLikScore (estParamDensity ν) τ x j *
      logLikScore (estParamDensity ν) τ x k) (paramMeasure (estParamDensity ν) volume τ) ∧
    (∫ x, logLikScore (estParamDensity ν) τ x j * logLikScore (estParamDensity ν) τ x k
      ∂(paramMeasure (estParamDensity ν) volume τ)) = estSingleFisherMatrix (τ 1) (τ 2) ν j k ∧
    Integrable (fun x ↦ logLikHessian (estParamDensity ν) τ x j k)
      (paramMeasure (estParamDensity ν) volume τ) ∧
    (∫ x, -logLikHessian (estParamDensity ν) τ x j k
      ∂(paramMeasure (estParamDensity ν) volume τ)) = estSingleFisherMatrix (τ 1) (τ 2) ν j k := by
  have hσ : 0 < τ 1 := hτ.1
  have hε : τ 2 ∈ Ioo (-1) 1 := hτ.2
  have h1mε : 1 - τ 2 ≠ 0 := by linarith [hε.2]
  have h1pε : 1 + τ 2 ≠ 0 := by linarith [hε.1]
  have hν1 : ν + 1 ≠ 0 := by linarith
  have hν3 : ν + 3 ≠ 0 := by linarith
  have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ τ 0 := by rw [ae_iff]; simp
  obtain ⟨-, -, -, -, -, hb32, hb12⟩ := est_beta_ratios hν (τ 1)
  have hker (r k p : ℕ) (m_s : ℤ) (hrk : (r : ℝ) < ν + 2 * (k : ℝ)) :=
    integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν r k p m_s hrk
  have hskew_sym := est_skew_inv_add hε
  obtain ⟨hi_111, hv_111⟩ := hker 1 1 1 1 (by norm_num; linarith)
  obtain ⟨hi_321, hv_321⟩ := hker 3 2 1 1 (by norm_num; linarith)
  rw [paramMeasure_estParamDensity, integrable_estMeasure_mul_iff, integral_estMeasure_mul_eq,
    integrable_estMeasure_mul_iff, integral_estMeasure_mul_eq]
  have hsym {a b : Fin 3}
      (hab_h : ∀ᵐ x : ℝ ∂volume,
        logLikHessian (estParamDensity ν) τ x b a =
          logLikHessian (estParamDensity ν) τ x a b)
      (h : Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x a * logLikScore (estParamDensity ν) τ x b)) ∧
        (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x a * logLikScore (estParamDensity ν) τ x b)) =
          estSingleFisherMatrix (τ 1) (τ 2) ν a b ∧
        Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikHessian (estParamDensity ν) τ x a b) ∧
        (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x a b) =
          estSingleFisherMatrix (τ 1) (τ 2) ν a b) :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x b * logLikScore (estParamDensity ν) τ x a)) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x b * logLikScore (estParamDensity ν) τ x a)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν b a ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x b a) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x b a) =
        estSingleFisherMatrix (τ 1) (τ 2) ν b a := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hsym_I : estSingleFisherMatrix (τ 1) (τ 2) ν b a =
        estSingleFisherMatrix (τ 1) (τ 2) ν a b := by
      simpa using (isHermitian_estSingleFisherMatrix (τ 1) (τ 2) ν).apply a b
    have hs_eq : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x b * logLikScore (estParamDensity ν) τ x a)) =
        fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x a * logLikScore (estParamDensity ν) τ x b) := by
      ext x; ring
    have hh_ae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikHessian (estParamDensity ν) τ x b a) =ᵐ[volume]
        fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikHessian (estParamDensity ν) τ x a b := by
      filter_upwards [hab_h] with x hx; rw [hx]
    have hnh_ae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x b a) =ᵐ[volume]
        fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x a b := by
      filter_upwards [hab_h] with x hx; rw [hx]
    refine ⟨hs_eq ▸ h1, ?_, h3.congr hh_ae.symm, ?_⟩
    · rw [hs_eq, h2, hsym_I]
    · rw [integral_congr_ae hnh_ae, h4, hsym_I]
  have h01 :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 1)) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 1)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 1 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 0 1) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 0 1) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 1 := by
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 0 *
            logLikScore (estParamDensity ν) τ x 1)) =ᵐ[volume]
        fun x ↦ (-((ν + 1) / (ν * τ 1 ^ 3))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (1 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((1 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 5)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (3 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((3 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).1, (logLikScore_estParamDensity hν hτ x).2.1,
        estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, abs_cube_mul_sign, abs_mul_sign]
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) + 1 = ((4 : ℕ) : ℤ) by rfl,
        zpow_natCast, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) / τ 1 ^ 2 *
              (-1 / τ 1 +
                ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                  (x - τ 0) ^ 2 / τ 1 ^ 3))
            = (-((ν + 1) / (ν * τ 1 ^ 3))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) / skewScaleFactor (τ 2) (x - τ 0) ^ 2 * q)) +
              ((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 5)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 3 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 0 1) =ᵐ[volume]
        fun x ↦ (2 * (ν + 1) / (ν * τ 1 ^ 3)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (1 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((1 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 5))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (3 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((3 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).2.1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, abs_cube_mul_sign, abs_mul_sign]
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, show (3 : ℤ) + 1 = ((4 : ℕ) : ℤ) by rfl,
        zpow_natCast, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(2 * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
                (x - τ 0) ^ 3 / ((ν + 1) * τ 1 ^ 5) -
              2 * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                (x - τ 0) / τ 1 ^ 3)
            = (2 * (ν + 1) / (ν * τ 1 ^ 3)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) / skewScaleFactor (τ 2) (x - τ 0) ^ 2 * q)) +
              (-(2 * (ν + 1) / (ν ^ 2 * τ 1 ^ 5))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 3 / skewScaleFactor (τ 2) (x - τ 0) ^ 4 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]
    have hh_int := ((hi_111.const_mul _).add (hi_321.const_mul _)).congr hae_h.symm
    refine ⟨((hi_111.const_mul _).add (hi_321.const_mul _)).congr hae_s.symm, ?_,
      estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [integral_congr_ae hae_s, integral_add (hi_111.const_mul _) (hi_321.const_mul _),
        integral_const_mul, integral_const_mul, hv_111, hv_321]
      simp [estSingleFisherMatrix_def]
    · rw [integral_congr_ae hae_h, integral_add (hi_111.const_mul _) (hi_321.const_mul _),
        integral_const_mul, integral_const_mul, hv_111, hv_321]
      simp [estSingleFisherMatrix_def]
  have h02 :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 2)) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 2)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 2 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 0 2) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 0 2) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 0 2 := by
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 0 *
            logLikScore (estParamDensity ν) τ x 2)) =ᵐ[volume]
        fun x ↦ (-((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (3 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((3 : ℕ) + (2 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikScore_estParamDensity hν hτ x).1, (logLikScore_estParamDensity hν hτ x).2.2,
        estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      have hsgn_sq : Real.sign (x - τ 0) ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr hx)
      have h3 : |x - τ 0| ^ (3 : ℕ) = (x - τ 0) ^ 3 * Real.sign (x - τ 0) := by
        calc
          |x - τ 0| ^ (3 : ℕ)
              = |x - τ 0| ^ 3 * (Real.sign (x - τ 0) ^ 2 * Real.sign (x - τ 0) ^ 2) := by
                rw [hsgn_sq]; ring
          _ = (|x - τ 0| * Real.sign (x - τ 0)) ^ 3 * Real.sign (x - τ 0) := by ring
          _ = (x - τ 0) ^ 3 * Real.sign (x - τ 0) := by rw [abs_mul_sign]
      simp only [pow_zero, Nat.cast_ofNat, h3]
      rw [show (3 : ℤ) + 2 = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) / τ 1 ^ 2 *
              -(((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) * (x - τ 0) ^ 2 *
                Real.sign (x - τ 0) / (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))))
            = (-((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 4))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 3 * Real.sign (x - τ 0) /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 5 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]; ring
    obtain ⟨hi_322, hv_322⟩ := hker 3 2 0 2 (by norm_num; linarith)
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 0 2) =ᵐ[volume]
        fun x ↦ (-(2 * (ν + 1) / (ν * τ 1 ^ 2))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (1 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((1 : ℕ) + (2 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).2.2.1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      have hsgn_sq : Real.sign (x - τ 0) ^ 2 = 1 := sign_sq_of_ne_zero (sub_ne_zero.mpr hx)
      have h_abs : (x - τ 0) * Real.sign (x - τ 0) = |x - τ 0| := by
        nth_rw 1 [← abs_mul_sign (x - τ 0)]; rw [mul_assoc, ← sq, hsgn_sq, mul_one]
      simp only [pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat]
      rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(2 * ν * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
              skewScaleFactor (τ 2) (x - τ 0) * Real.sign (x - τ 0) * (x - τ 0) /
              ((ν + 1) * τ 1 ^ 2))
            = (-(2 * (ν + 1) / (ν * τ 1 ^ 2))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) * Real.sign (x - τ 0) /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 3 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x, h_abs]; ring
    obtain ⟨hi_122, hv_122⟩ := hker 1 2 0 2 (by norm_num; linarith)
    have hh_int := (hi_122.const_mul _).congr hae_h.symm
    refine ⟨(hi_322.const_mul _).congr hae_s.symm, ?_, estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [integral_congr_ae hae_s, integral_const_mul, hv_322, hb32, estSF_02]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]
    · rw [integral_congr_ae hae_h, integral_const_mul, hv_122, hb12, estSF_02]
      simp only [pow_zero, one_mul, show (1 : ℤ) - 2 = -1 by rfl, hskew_sym]
      field_simp [hν.ne', hσ.ne', h1mε, h1pε, hν1, hν3]; ring
  have h12 :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 1 * logLikScore (estParamDensity ν) τ x 2)) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        (logLikScore (estParamDensity ν) τ x 1 * logLikScore (estParamDensity ν) τ x 2)) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 1 2 ∧
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikHessian (estParamDensity ν) τ x 1 2) ∧
      (∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        -logLikHessian (estParamDensity ν) τ x 1 2) =
        estSingleFisherMatrix (τ 1) (τ 2) ν 1 2 := by
    obtain ⟨hi_211, hv_211⟩ := hker 2 1 1 1 (by norm_num; linarith)
    have hae_s : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (logLikScore (estParamDensity ν) τ x 1 *
            logLikScore (estParamDensity ν) τ x 2)) =ᵐ[volume]
        fun x ↦ ((ν + 1) / (ν * τ 1 ^ 3)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) +
          (-((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 5))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (4 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((4 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).2.1, (logLikScore_estParamDensity hν hτ x).2.2,
        estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_one, sq_abs, abs_pow_four]
      rw [show ((2 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl,
        show ((4 : ℕ) : ℤ) + 1 = ((5 : ℕ) : ℤ) by rfl,
        show (-(2 : ℕ) : ℤ) = (-2 : ℤ) by rfl, zpow_natCast, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            ((-1 / τ 1 +
                ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                  (x - τ 0) ^ 2 / τ 1 ^ 3) *
              -(((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) *
                (x - τ 0) ^ 2 * Real.sign (x - τ 0) /
                (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))))
            = ((ν + 1) / (ν * τ 1 ^ 3)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 * Real.sign (x - τ 0) /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 3 * q)) +
              (-((ν + 1) ^ 2 / (ν ^ 2 * τ 1 ^ 5))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 4 * Real.sign (x - τ 0) /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 5 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']; ring
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]
    obtain ⟨hi_421, hv_421⟩ := hker 4 2 1 1 (by norm_num; linarith)
    have hae_h : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          -logLikHessian (estParamDensity ν) τ x 1 2) =ᵐ[volume]
        fun x ↦ (-(2 * (ν + 1) / (ν * τ 1 ^ 3))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (1 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(2 : ℕ) : ℤ))) := by
      filter_upwards [hae_ne] with x hx
      rw [(logLikHessian_estParamDensity hν hτ hx).2.2.2.2.2.1,
        estWeight_eq_div_estQuadForm hσ hε hν x, sq_abs]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_ofNat]
      rw [show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      set q := estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            -(2 * ν * ((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) * q) ^ 2 *
              skewScaleFactor (τ 2) (x - τ 0) * Real.sign (x - τ 0) * (x - τ 0) ^ 2 /
              ((ν + 1) * τ 1 ^ 3))
            = (-(2 * (ν + 1) / (ν * τ 1 ^ 3))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) ^ 2 * Real.sign (x - τ 0) /
                  skewScaleFactor (τ 2) (x - τ 0) ^ 3 * (q * q))) := by
              field_simp [hν.ne', hs_ne, hσ.ne', hν1]
        _ = _ := by rw [est_quadForm_sq_inv hσ hε hν x]
    obtain ⟨hi_221, hv_221⟩ := hker 2 2 1 1 (by norm_num; linarith)
    have hh_int := (hi_221.const_mul _).congr hae_h.symm
    refine ⟨((hi_211.const_mul _).add (hi_421.const_mul _)).congr hae_s.symm, ?_,
      estPDFReal_neg_integrable hh_int, ?_⟩
    · rw [integral_congr_ae hae_s, integral_add (hi_211.const_mul _) (hi_421.const_mul _),
        integral_const_mul, integral_const_mul, hv_211, hv_421]
      simp [estSingleFisherMatrix_def]
    · rw [integral_congr_ae hae_h, integral_const_mul, hv_221]
      simp [estSingleFisherMatrix_def]
  fin_cases j <;> fin_cases k <;> dsimp only
  · exact absurd rfl hjk
  · exact h01
  · exact h02
  · refine hsym ?_ h01
    filter_upwards [hae_ne] with x hx
    change logLikHessian (estParamDensity ν) τ x 1 0 = logLikHessian (estParamDensity ν) τ x 0 1
    rw [(logLikHessian_estParamDensity hν hτ hx).2.1,
      (logLikHessian_estParamDensity hν hτ hx).2.2.2.1]
  · exact absurd rfl hjk
  · exact h12
  · refine hsym ?_ h02
    filter_upwards [hae_ne] with x hx
    change logLikHessian (estParamDensity ν) τ x 2 0 = logLikHessian (estParamDensity ν) τ x 0 2
    rw [(logLikHessian_estParamDensity hν hτ hx).2.2.1,
      (logLikHessian_estParamDensity hν hτ hx).2.2.2.2.2.2.1]
  · refine hsym ?_ h12
    filter_upwards [hae_ne] with x hx
    change logLikHessian (estParamDensity ν) τ x 2 1 = logLikHessian (estParamDensity ν) τ x 1 2
    rw [(logLikHessian_estParamDensity hν hτ hx).2.2.2.2.2.1,
      (logLikHessian_estParamDensity hν hτ hx).2.2.2.2.2.2.2.1]
  · exact absurd rfl hjk

attribute [local fun_prop] measurable_real_sign in
/-- **Exact ESt Fisher information matrix and Bartlett's information identity**
(`MCOA3.tex`, Section 4.2): for `0 < ν` and `τ = (θ, σ, ε) ∈ estParamSpace`,
`fisherInfoMatrix (estParamDensity ν) volume τ = estSingleFisherMatrix σ ε ν`, the score is
centered and in `L²`, the log-likelihood Hessian is integrable, and
`E_τ[score_j * score_k] = fisherInfoMatrix (estParamDensity ν) volume τ j k`. -/
theorem fisherInfoMatrix_estParamDensity {ν : ℝ} (hν : 0 < ν)
    {τ : EuclideanSpace ℝ (Fin 3)} (hτ : τ ∈ estParamSpace) :
    fisherInfoMatrix (estParamDensity ν) volume τ = estSingleFisherMatrix (τ 1) (τ 2) ν ∧
    MemLp (logLikScore (estParamDensity ν) τ) 2
      (paramMeasure (estParamDensity ν) volume τ) ∧
    ∫ x, logLikScore (estParamDensity ν) τ x
      ∂(paramMeasure (estParamDensity ν) volume τ) = 0 ∧
    (∀ j k, Integrable (fun x ↦ logLikHessian (estParamDensity ν) τ x j k)
      (paramMeasure (estParamDensity ν) volume τ)) ∧
    (∀ j k, ∫ x, logLikScore (estParamDensity ν) τ x j * logLikScore (estParamDensity ν) τ x k
        ∂(paramMeasure (estParamDensity ν) volume τ) =
      fisherInfoMatrix (estParamDensity ν) volume τ j k) := by
  have hσ : 0 < τ 1 := hτ.1
  have hε : τ 2 ∈ Ioo (-1) 1 := hτ.2
  have : IsProbabilityMeasure (estMeasure (τ 0) (τ 1) (τ 2) ν) :=
    isProbabilityMeasure_estMeasure hσ hε hν
  have : IsFiniteMeasure (paramMeasure (estParamDensity ν) volume τ) := by
    rw [paramMeasure_estParamDensity]; infer_instance
  obtain ⟨hb00, -, hb21, -, -, -, -⟩ := est_beta_ratios hν (τ 1)
  have hker (r k p : ℕ) (m_s : ℤ) (hrk : (r : ℝ) < ν + 2 * (k : ℝ)) :=
    integrable_and_integral_est_kernel (θ := τ 0) hσ hε hν r k p m_s hrk
  have hmeas_score : AEStronglyMeasurable (logLikScore (estParamDensity ν) τ)
      (paramMeasure (estParamDensity ν) volume τ) := by
    have hm : Measurable (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x) := by
      have hm_pi : Measurable (fun x : ℝ ↦ fun i : Fin 3 ↦
          logLikScore (estParamDensity ν) τ x i) := by
        rw [measurable_pi_iff]; intro i; fin_cases i
        · change Measurable (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 0)
          have heq : (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 0) =
              fun x ↦ estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) / τ 1 ^ 2 :=
            funext fun x ↦ (logLikScore_estParamDensity hν hτ x).1
          rw [heq]; simp only [estWeight_def, skewScaleFactor_def]; fun_prop
        · change Measurable (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 1)
          have heq : (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 1) =
              fun x ↦ -1 / τ 1 +
                estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 / τ 1 ^ 3 :=
            funext fun x ↦ (logLikScore_estParamDensity hν hτ x).2.1
          rw [heq]; simp only [estWeight_def, skewScaleFactor_def]; fun_prop
        · change Measurable (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 2)
          have heq : (fun x : ℝ ↦ logLikScore (estParamDensity ν) τ x 2) =
              fun x ↦ -(estWeight ν (τ 0) (τ 1) (τ 2) x * (x - τ 0) ^ 2 *
                Real.sign (x - τ 0) / (τ 1 ^ 2 * skewScaleFactor (τ 2) (x - τ 0))) :=
            funext fun x ↦ (logLikScore_estParamDensity hν hτ x).2.2
          rw [heq]; simp only [estWeight_def, skewScaleFactor_def]; fun_prop
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp hm_pi
    exact hm.aestronglyMeasurable
  obtain ⟨hi_000, hv_000⟩ := hker 0 0 0 0 (by norm_num; linarith)
  obtain ⟨hi_111, hv_111⟩ := hker 1 1 1 1 (by norm_num; linarith)
  obtain ⟨hi_210, hv_210⟩ := hker 2 1 0 0 (by norm_num; linarith)
  obtain ⟨hi_211_1, hv_211_1⟩ := hker 2 1 1 1 (by norm_num; linarith)
  have hs0_int_val :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikScore (estParamDensity ν) τ x 0) ∧
      ∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x * logLikScore (estParamDensity ν) τ x 0 = 0 := by
    have hae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikScore (estParamDensity ν) τ x 0) =ᵐ[volume]
        fun x ↦ ((ν + 1) / (ν * τ 1 ^ 2)) *
          (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (1 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((1 : ℕ) + (1 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).1, estWeight_eq_div_estQuadForm hσ hε hν x]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_one]
      rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      calc
        estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (((ν + 1) / (ν * skewScaleFactor (τ 2) (x - τ 0) ^ 2) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ)) * (x - τ 0) / τ 1 ^ 2)
            = ((ν + 1) / (ν * τ 1 ^ 2)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
                ((x - τ 0) / skewScaleFactor (τ 2) (x - τ 0) ^ 2 *
                  estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-1 : ℤ))) := by
              field_simp [hν.ne', hs_ne, hσ.ne']
        _ = _ := by rw [abs_mul_sign]
    refine ⟨(hi_111.const_mul _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul, hv_111]
    simp [sub_self]
  have hs1_int_val :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikScore (estParamDensity ν) τ x 1) ∧
      ∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x * logLikScore (estParamDensity ν) τ x 1 = 0 := by
    have hae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikScore (estParamDensity ν) τ x 1) =ᵐ[volume]
        fun x ↦ (-1 / τ 1) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (0 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((0 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(0 : ℕ) : ℤ))) +
          ((ν + 1) / (ν * τ 1 ^ 3)) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
            (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (0 : ℕ) /
              skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (0 : ℤ)) *
              estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).2.1,
        estWeight_eq_div_estQuadForm hσ hε hν x, sq_abs]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_zero, Nat.cast_zero, Nat.cast_one, add_zero, Int.neg_zero, zpow_zero,
        one_mul, div_one, Nat.cast_ofNat, _root_.zpow_neg_one]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      field_simp [hν.ne', hs_ne, hσ.ne']
    have hν1 : ν + 1 ≠ 0 := by linarith
    refine ⟨((hi_000.const_mul _).add (hi_210.const_mul _)).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_add (hi_000.const_mul _) (hi_210.const_mul _),
      integral_const_mul, integral_const_mul, hv_000, hv_210, hb00, hb21]
    simp only [pow_zero, one_mul, sub_zero, zpow_one, one_div]
    field_simp [hν.ne', hσ.ne', hν1]; ring
  have hs2_int_val :
      Integrable (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
        logLikScore (estParamDensity ν) τ x 2) ∧
      ∫ x, estPDFReal (τ 0) (τ 1) (τ 2) ν x * logLikScore (estParamDensity ν) τ x 2 = 0 := by
    have hae : (fun x ↦ estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          logLikScore (estParamDensity ν) τ x 2) =ᵐ[volume]
        fun x ↦ (-((ν + 1) / (ν * τ 1 ^ 2))) * (estPDFReal (τ 0) (τ 1) (τ 2) ν x *
          (|x - τ 0| ^ (2 : ℕ) * Real.sign (x - τ 0) ^ (1 : ℕ) /
            skewScaleFactor (τ 2) (x - τ 0) ^ ((2 : ℕ) + (1 : ℤ)) *
            estQuadForm (τ 0) (τ 1) (τ 2) ν x ^ (-(1 : ℕ) : ℤ))) := by
      filter_upwards with x
      rw [(logLikScore_estParamDensity hν hτ x).2.2,
        estWeight_eq_div_estQuadForm hσ hε hν x, sq_abs]
      have hs_ne : skewScaleFactor (τ 2) (x - τ 0) ≠ 0 := (skewScaleFactor_pos hε _).ne'
      simp only [pow_one, Nat.cast_one, Nat.cast_ofNat, _root_.zpow_neg_one]
      rw [show (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
      field_simp [hν.ne', hs_ne, hσ.ne']
    refine ⟨(hi_211_1.const_mul _).congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul, hv_211_1]
    simp [sub_self]
  have hbart_and_hess (j k : Fin 3) :=
    if hjk : j = k then
      hjk ▸ est_bartlett_and_hess_diag hν hτ j
    else
      est_bartlett_and_hess_offdiag hν hτ hjk
  have hmem2 : MemLp (logLikScore (estParamDensity ν) τ) 2
      (paramMeasure (estParamDensity ν) volume τ) := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_score]
    have hnorm_sq (x : ℝ) : ‖logLikScore (estParamDensity ν) τ x‖ ^ 2 =
        logLikScore (estParamDensity ν) τ x 0 * logLikScore (estParamDensity ν) τ x 0 +
        logLikScore (estParamDensity ν) τ x 1 * logLikScore (estParamDensity ν) τ x 1 +
        logLikScore (estParamDensity ν) τ x 2 * logLikScore (estParamDensity ν) τ x 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hnorm_sq]
    exact ((hbart_and_hess 0 0).1.add (hbart_and_hess 1 1).1).add (hbart_and_hess 2 2).1
  have hscore_zero : ∫ x, logLikScore (estParamDensity ν) τ x
      ∂(paramMeasure (estParamDensity ν) volume τ) = 0 := by
    ext j
    have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
      (hmem2.integrable one_le_two)
    change (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∫ x, logLikScore (estParamDensity ν) τ x
        ∂(paramMeasure (estParamDensity ν) volume τ)) = 0
    rw [← hj]
    change ∫ x, logLikScore (estParamDensity ν) τ x j
      ∂(paramMeasure (estParamDensity ν) volume τ) = 0
    rw [paramMeasure_estParamDensity, integral_estMeasure_mul_eq]
    fin_cases j <;> dsimp only
    · exact hs0_int_val.2
    · exact hs1_int_val.2
    · exact hs2_int_val.2
  refine ⟨?_, hmem2, hscore_zero, fun j k ↦ (hbart_and_hess j k).2.2.1, fun j k ↦ ?_⟩
  · ext j k; rw [fisherInfoMatrix_apply]; exact (hbart_and_hess j k).2.2.2
  · rw [fisherInfoMatrix_apply, (hbart_and_hess j k).2.1, (hbart_and_hess j k).2.2.2]

end Papers.arxiv_1707_05857
