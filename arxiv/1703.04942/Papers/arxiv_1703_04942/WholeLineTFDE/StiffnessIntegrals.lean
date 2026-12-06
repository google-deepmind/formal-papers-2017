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

public import Papers.arxiv_1703_04942.GeneralizedLaguerre.Basic
public import Papers.arxiv_1703_04942.WholeLineTFDE.Operators
public import Papers.arxiv_1703_04942.WholeLineTFDE.TwoDomainBasis

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_1703_04942.WholeLineTFDE.TwoDomainDerivatives
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Closed-Form Two-Domain Stiffness Matrix Integrals (Appendix B)

Formalizes all six closed-form stiffness matrix integrals `(B.3)–(B.8)` from Appendix B
(`L4140–L4192`) of Chen–Shen–Wang (`arXiv:1703.04942v1`) for both the super-diffusive
($1 < \mu = 1 + s < 2$) and sub-diffusive ($0 < \mu = s < 1$) regimes, including the sign
repair in `(B.3)`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Appendix B (`L4140–L4192`, eqs. `(B.3)–(B.8)`):
  - `(B.3)` (repaired sign): `integral_temperedDeriv_phiStar_phiStar_super`.
  - `(B.4)`: `integral_temperedDeriv_phiStar_phiPos_super`.
  - `(B.5)`: `integral_temperedDeriv_phiNeg_phiPos_super`.
  - `(B.6)`: `integral_temperedDeriv_phiStar_phiStar_sub`.
  - `(B.7)`: `integral_temperedDeriv_phiStar_phiPos_sub`.
  - `(B.8)`: `integral_temperedDeriv_phiNeg_phiPos_sub`.

## Formalization notes

* In Appendix B, Eq. `(B.3)` (`L4139–L4144`), because
  ${}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast(x) =
  +2\lambda e^{-\lambda x}\mathbf{1}_{(0, \infty)}(x)$ (Eq. `(5.10)`), the integral
  $({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi^\ast, {}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast)$
  equals $+(1 - s)(2\lambda)^s$ rather than $(s - 1)(2\lambda)^s$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Real

namespace Papers.arxiv_1703_04942

/-! ### 5. All Six Closed-Form Appendix B Stiffness Matrix Integrals `(B.3)–(B.8)` -/

private lemma poly_eval_abs_le_of_nonneg_le {P : ℝ[X]} {x t : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ t) :
    |P.eval x| ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * t ^ j := by
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx0]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hxt j) (abs_nonneg _)

private lemma integral_Ioi_integral_Ioi_poly_swap {s lam : ℝ} (hs1 : s < 1) (hlam : 0 < lam)
    (P Q : ℝ[X]) :
    (∫ x in Ioi (0 : ℝ), ∫ t in Ioi x,
        P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)) =
      ∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-2 * lam * t) *
        ∫ x in Ioo (0 : ℝ) t, P.eval x * Q.eval (t - x) := by
  let K : ℝ → ℝ → ℝ := fun x t ↦
    if x < t then P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s) else 0
  have hK_swap : ∀ x ∈ Ioi (0 : ℝ),
      (∫ t in Ioi x, P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)) =
        ∫ t in Ioi (0 : ℝ), K x t := fun x (hx : 0 < x) ↦ by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    by_cases hxt : x < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hxt),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (hx.trans hxt))]
      simp [K, hxt]
    · by_cases ht0 : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_notMem (show t ∉ Ioi x from hxt), Set.indicator_of_mem ht0]
        simp [K, hxt]
      · rw [Set.indicator_of_notMem (show t ∉ Ioi x from hxt), Set.indicator_of_notMem ht0]
  have hm : Measurable (Function.uncurry K) := by
    have hP : Measurable fun p : ℝ × ℝ ↦ P.eval p.1 :=
      (P.continuous.comp continuous_fst).measurable
    have hQ : Measurable fun p : ℝ × ℝ ↦ Q.eval (p.2 - p.1) :=
      (Q.continuous.comp (continuous_snd.sub continuous_fst)).measurable
    have hexp : Measurable fun p : ℝ × ℝ ↦ Real.exp (-2 * lam * p.2) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable
    have hrpow : Measurable fun p : ℝ × ℝ ↦ p.2 ^ (-s) :=
      measurable_snd.pow_const (-s)
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      (((hP.mul hQ).mul hexp).mul hrpow) measurable_const
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine .of_forall fun t (_ : 0 < t) ↦ ?_
      have heq : (fun x : ℝ ↦ Function.uncurry K (x, t)) = (Iio t).indicator
          (fun x ↦ P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)) := by
        ext x; simp [K, Set.indicator, Set.mem_Iio]
      rw [heq, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
      have hc : Continuous fun x : ℝ ↦
          P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s) := by fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · let B : ℝ → ℝ := fun t ↦
        (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * t ^ j) *
          (∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k| * t ^ k) *
          Real.exp (-2 * lam * t) * t ^ (1 - s)
      have hB_int : IntegrableOn B (Ioi (0 : ℝ)) volume := by
        have hB_eq : Set.EqOn B (fun t : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
            ∑ k ∈ Finset.range (Q.natDegree + 1),
              (|P.coeff j| * |Q.coeff k|) *
                (t ^ (((j : ℝ) + (k : ℝ) + 2 - s) - 1) * Real.exp (-(2 * lam * t)))) (Ioi 0) := by
          intro t (ht : 0 < t)
          dsimp only [B]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow : t ^ j * t ^ k * t ^ (1 - s) = t ^ (((j : ℝ) + (k : ℝ) + 2 - s) - 1) := by
            rw [← Real.rpow_natCast t j, ← Real.rpow_natCast t k, ← Real.rpow_add ht,
              ← Real.rpow_add ht]
            congr 1; ring
          calc |P.coeff j| * t ^ j * (|Q.coeff k| * t ^ k) * Real.exp (-2 * lam * t) * t ^ (1 - s)
              = (|P.coeff j| * |Q.coeff k|) *
                  ((t ^ j * t ^ k * t ^ (1 - s)) * Real.exp (-(2 * lam * t))) := by
                rw [show -2 * lam * t = -(2 * lam * t) by ring]; ring
            _ = _ := by rw [hpow]
        refine IntegrableOn.congr_fun
          (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ ?_)
          hB_eq.symm measurableSet_Ioi
        exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
          (by linarith : (0 : ℝ) < (j : ℝ) + (k : ℝ) + 2 - s)
          (by positivity : 0 < 2 * lam)).const_mul _
      have hmeas_norm : StronglyMeasurable
          (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), ‖Function.uncurry K (x, t)‖) :=
        hm.norm.stronglyMeasurable.integral_prod_left
      refine hB_int.mono' hmeas_norm.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine .of_forall fun t (ht : 0 < t) ↦ ?_
      have hI : (fun x : ℝ ↦ ‖Function.uncurry K (x, t)‖) = (Iio t).indicator
          (fun x ↦ ‖P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)‖) := by
        ext x; by_cases hx : x < t <;> simp [K, hx]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hI,
        setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
      let M_t : ℝ := (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * t ^ j) *
        (∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k| * t ^ k) *
        Real.exp (-2 * lam * t) * t ^ (-s)
      have hmono : ∫ x in Ioo (0 : ℝ) t,
            ‖P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)‖ ≤
          ∫ _ in Ioo (0 : ℝ) t, M_t := by
        refine setIntegral_mono_on ?_ (integrableOn_const (hs := by
            rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) measurableSet_Ioo
          fun x hx ↦ ?_
        · have hc : Continuous fun x : ℝ ↦
              ‖P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s)‖ := by fun_prop
          exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        · simp only [norm_mul, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos (-2 * lam * t)), abs_of_pos (Real.rpow_pos_of_pos ht (-s))]
          have hP_le := poly_eval_abs_le_of_nonneg_le (P := P) (t := t) hx.1.le hx.2.le
          have hQ_le := poly_eval_abs_le_of_nonneg_le (P := Q) (t := t) (sub_nonneg.mpr hx.2.le)
            (by linarith [hx.1])
          have h1 := mul_le_mul hP_le hQ_le (abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) (Real.rpow_pos_of_pos ht _).le
      refine hmono.trans_eq ?_
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal ht.le, smul_eq_mul]
      dsimp only [M_t, B]
      have ht_pow : t * t ^ (-s) = t ^ (1 - s) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht, sub_eq_add_neg]
      calc t * ((∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * t ^ j) *
              (∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k| * t ^ k) *
              Real.exp (-2 * lam * t) * t ^ (-s))
          = (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * t ^ j) *
              (∑ k ∈ Finset.range (Q.natDegree + 1), |Q.coeff k| * t ^ k) *
              Real.exp (-2 * lam * t) * (t * t ^ (-s)) := by ring
        _ = _ := by rw [ht_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hK_swap, integral_integral_swap hK_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hI : (fun x : ℝ ↦ K x t) = (Iio t).indicator
      (fun x ↦ P.eval x * Q.eval (t - x) * (t ^ (-s) * Real.exp (-2 * lam * t))) := by
    ext x; by_cases hx : x < t <;> simp [K, hx]; ring
  rw [hI, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_mul_const]
  ring

private lemma integral_Ioo_genLaguerre_zero {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) t, (Polynomial.genLaguerre ℝ 0 m).eval (2 * lam * x) =
      (t / ((m : ℝ) + 1)) * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * t) := by
  let Q : ℝ[X] := Polynomial.X * Polynomial.genLaguerre ℝ 1 m
  let F : ℝ → ℝ := fun x ↦ (2 * lam)⁻¹ * Q.eval (2 * lam * x)
  have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (((m : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 m).eval (2 * lam * x)) x := fun x ↦ by
    have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * lam * y) (2 * lam) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * lam)
    have hd := ((Q.hasDerivAt (2 * lam * x)).comp x hd_lin).const_mul (2 * lam)⁻¹
    refine hd.congr_deriv ?_
    dsimp only [Q]
    rw [Polynomial.derivative_X_mul_genLaguerre_one ℝ m, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [h2lam]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ ((m : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 m).eval (2 * lam * x))
      volume 0 t :=
    (by fun_prop : Continuous fun x : ℝ ↦
      ((m : ℝ) + 1) * (Polynomial.genLaguerre ℝ 0 m).eval (2 * lam * x)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  have hF0 : F 0 = 0 := by simp [F, Q]
  have hFt : F t = t * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * t) := by
    dsimp only [F, Q]
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    field_simp [h2lam]
  rw [hF0, sub_zero, hFt] at hftc
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hm1, mul_comm]
  exact hftc

private lemma integral_Ioo_X_mul_genLaguerre_one {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t)
    (m : ℕ) :
    ∫ x in Ioo (0 : ℝ) t, x * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x) =
      (t ^ 2 / ((m : ℝ) + 2)) * (Polynomial.genLaguerre ℝ 2 m).eval (2 * lam * t) := by
  let Q : ℝ[X] := Polynomial.X ^ 2 * Polynomial.genLaguerre ℝ 2 m
  let F : ℝ → ℝ := fun x ↦ ((2 * lam) ^ 2)⁻¹ * Q.eval (2 * lam * x)
  have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (((m : ℝ) + 2) * (x * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x))) x := fun x ↦ by
    have hd_lin : HasDerivAt (fun y : ℝ ↦ 2 * lam * y) (2 * lam) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * lam)
    have hd := ((Q.hasDerivAt (2 * lam * x)).comp x hd_lin).const_mul ((2 * lam) ^ 2)⁻¹
    refine hd.congr_deriv ?_
    dsimp only [Q]
    rw [Polynomial.derivative_X_sq_mul_genLaguerre_two ℝ m, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [h2lam]
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ ((m : ℝ) + 2) * (x * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x)))
      volume 0 t :=
    (by fun_prop : Continuous fun x : ℝ ↦
      ((m : ℝ) + 2) * (x * (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x))).intervalIntegrable
      0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  have hF0 : F 0 = 0 := by simp [F, Q]
  have hFt : F t = t ^ 2 * (Polynomial.genLaguerre ℝ 2 m).eval (2 * lam * t) := by
    dsimp only [F, Q]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [h2lam]
  rw [hF0, sub_zero, hFt] at hftc
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hm2, mul_comm]
  exact hftc

private lemma integral_Ioo_comp_mul_left {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) t, g x = t * ∫ ξ in Ioo (0 : ℝ) 1, g (t * ξ) := by
  have hcomp := Measure.integral_comp_mul_left ((Ioo (0 : ℝ) t).indicator g) t
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr ht), integral_indicator measurableSet_Ioo] at hcomp
  have hind : (fun ξ : ℝ ↦ (Ioo (0 : ℝ) t).indicator g (t * ξ)) =
      (Ioo (0 : ℝ) 1).indicator fun ξ ↦ g (t * ξ) := by
    ext ξ
    by_cases hξ : ξ ∈ Ioo (0 : ℝ) 1
    · have htξ : t * ξ ∈ Ioo (0 : ℝ) t := ⟨mul_pos ht hξ.1, by nlinarith [hξ.2]⟩
      simp [Set.indicator_of_mem hξ, Set.indicator_of_mem htξ]
    · have htξ : t * ξ ∉ Ioo (0 : ℝ) t := fun ⟨h1, h2⟩ ↦ hξ
        ⟨(mul_pos_iff_of_pos_left ht).mp h1, (mul_lt_iff_lt_one_right ht).mp h2⟩
      simp [Set.indicator_of_notMem hξ, Set.indicator_of_notMem htξ]
  rw [hind, integral_indicator measurableSet_Ioo] at hcomp
  field_simp [ht.ne'] at hcomp ⊢
  linarith

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x : ℝ, (f x : ℂ) ∂μ = ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma integrable_lp_mul_star (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ ↦ f x * star (g x)) volume :=
  (Lp.memLp f).integrable_mul <| (Lp.memLp g).congr_norm
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
    (.of_forall fun x ↦ by simp [RCLike.star_def])

/-- Repaired Appendix B integral `(B.3)` ($1 < \mu = 1 + s < 2$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi^\ast, {}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast) =
+(1 - s)(2\lambda)^s$. -/
theorem integral_temperedDeriv_phiStar_phiStar_super {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (temperedDerivRightInfLp 1 lam (phiStarLp hlam) x) =
      (((1 - s) * (2 * lam) ^ s : ℝ) : ℂ) := by
  have hae : (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (temperedDerivRightInfLp 1 lam (phiStarLp hlam) x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ ((((2 * lam) ^ 2 / Real.Gamma (1 - s)) *
        ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
          Real.exp (-2 * lam * t) * t ^ (-s) : ℝ) : ℂ)) := by
    filter_upwards [temperedDerivLeftInfLp_phiStarLp hs0 hs1 hlam,
      temperedDerivRightInfLp_phiStarLp hlam] with x hL hR
    rw [hL, hR]
    by_cases hx : 0 < x
    · have hnx : ¬ x ≤ 0 := not_le.mpr hx
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnx), ite_eq_left_of_eq_true _ _ (eq_true hx)]
      have hinner : ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s =
          ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
            Real.exp (-2 * lam * t) * t ^ (-s) :=
        setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ by
          simp [div_eq_mul_inv, Real.rpow_neg (hx.trans ht).le]
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hstar : star (2 * (lam : ℂ) * (Real.exp (-lam * x) : ℂ)) =
          ((2 * lam * Real.exp (-lam * x) : ℝ) : ℂ) := by
        rw [show (2 : ℂ) * (lam : ℂ) * (Real.exp (-lam * x) : ℂ) =
            ((2 * lam * Real.exp (-lam * x) : ℝ) : ℂ) by norm_cast,
          RCLike.star_def, Complex.conj_ofReal]
      rw [hstar, ← Complex.ofReal_mul]
      let I : ℝ := ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
        Real.exp (-2 * lam * t) * t ^ (-s)
      congr 1; rw [hinner]
      change (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) * I *
          (2 * lam * Real.exp (-lam * x)) =
        ((2 * lam) ^ 2 / Real.Gamma (1 - s)) * I
      calc (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) * I *
              (2 * lam * Real.exp (-lam * x))
          = ((2 * lam) ^ 2 / Real.Gamma (1 - s)) * (Real.exp (lam * x) * Real.exp (-lam * x)) *
              I := by ring
        _ = _ := by rw [hexp, mul_one]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        ite_eq_right_of_eq_false _ _ (eq_false hx), star_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_ofReal_complex]
  congr 1
  rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam 1 1]
  have houter : (∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-2 * lam * t) *
        ∫ x in Ioo (0 : ℝ) t, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x)) =
      ∫ t in Ioi (0 : ℝ), t ^ ((2 - s) - 1) * Real.exp (-(2 * lam * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp only [Polynomial.eval_one, one_mul, setIntegral_const, Measure.real_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal ht.le, smul_eq_mul]
    rw [show (2 - s : ℝ) - 1 = 1 - s by ring, show -2 * lam * t = -(2 * lam * t) by ring,
      show 1 - s = -s + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    ring
  rw [houter, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : (0 : ℝ) < 2 - s)
      (by positivity : 0 < 2 * lam),
    show (2 - s : ℝ) = (1 - s) + 1 by ring, Real.Gamma_add_one (by linarith : (1 - s : ℝ) ≠ 0)]
  have hG : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2l : 0 < 2 * lam := by positivity
  rw [one_div, Real.inv_rpow h2l.le, Real.rpow_add h2l, Real.rpow_sub h2l]
  simp only [Real.rpow_one]
  field_simp [hG, (Real.rpow_pos_of_pos h2l s).ne', h2l.ne']

/-- Appendix B integral `(B.4)` ($1 < \mu = 1 + s < 2$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi^\ast,
{}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_2}^+)$. -/
theorem integral_temperedDeriv_phiStar_phiPos_super {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (n₂ : ℕ) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂) x) =
      ((-2 * lam * ((n₂ : ℝ) + 1) / (((n₂ : ℝ) + 2) * Real.Gamma (1 - s)) *
        ∫ t in Ioi (0 : ℝ), t ^ (1 - s) *
          (Polynomial.genLaguerre ℝ 1 (n₂ + 1)).eval (2 * lam * t) *
          Real.exp (-2 * lam * t) : ℝ) : ℂ) := by
  let P : ℝ[X] := (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hae : (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂) x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ (((-2 * lam * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
        ∫ t in Ioi x, P.eval x * (1 : ℝ[X]).eval (t - x) *
          Real.exp (-2 * lam * t) * t ^ (-s) : ℝ) : ℂ)) := by
    filter_upwards [temperedDerivLeftInfLp_phiStarLp hs0 hs1 hlam,
      temperedDerivRightInfLp_phiPosLp hlam n₂] with x hL hR
    rw [hL, hR]
    by_cases hx : 0 < x
    · have hnx : ¬ x ≤ 0 := not_le.mpr hx
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnx), ite_eq_left_of_eq_true _ _ (eq_true hx),
        genLaguerreFun_of_nonneg le_rfl]
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      rw [RCLike.star_def, map_mul, map_neg, map_add, map_one, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
            (∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) *
            (-((n₂ : ℝ) + 1) * (Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).eval (2 * lam * x)))
          = (-2 * lam * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
              (Real.exp (lam * x) * Real.exp (-lam * x)) *
              (P.eval x * ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) := by
            simp [P]; ring
        _ = (-2 * lam * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, P.eval x * (Real.exp (-2 * lam * t) / t ^ s) := by
            rw [hexp, mul_one, ← integral_const_mul]
        _ = _ := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
            rw [div_eq_mul_inv, Real.rpow_neg (hx.trans ht).le]
            simp only [Polynomial.eval_one, mul_one]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        ite_eq_right_of_eq_false _ _ (eq_false hx), star_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_ofReal_complex]
  congr 1
  rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam P 1]
  have houter : (∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-2 * lam * t) *
        ∫ x in Ioo (0 : ℝ) t, P.eval x * (1 : ℝ[X]).eval (t - x)) =
      (((n₂ : ℝ) + 2)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (1 - s) *
        (Polynomial.genLaguerre ℝ 1 (n₂ + 1)).eval (2 * lam * t) * Real.exp (-2 * lam * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hinner : ∫ x in Ioo (0 : ℝ) t, P.eval x * (1 : ℝ[X]).eval (t - x) =
        (t / ((n₂ : ℝ) + 2)) * (Polynomial.genLaguerre ℝ 1 (n₂ + 1)).eval (2 * lam * t) := by
      simpa [P, add_assoc, one_add_one_eq_two] using integral_Ioo_genLaguerre_zero hlam ht (n₂ + 1)
    rw [hinner, show (1 - s : ℝ) = 1 + -s by ring, Real.rpow_add ht, Real.rpow_one]
    ring
  rw [houter]
  have hG : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  have hn2 : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hG, hn2]

/-- Appendix B integral `(B.5)` ($1 < \mu = 1 + s < 2$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi_{n_1}^-,
{}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_2}^+)$. -/
theorem integral_temperedDeriv_phiNeg_phiPos_super {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (n₁ n₂ : ℕ) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiNegLp hlam n₁) x *
        star (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂) x) =
      ((((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s) *
        ∫ t in Ioi (0 : ℝ), t ^ (1 - s) * Real.exp (-2 * lam * t) *
          ∫ ξ in Ioo (0 : ℝ) 1,
            (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).eval (2 * lam * t * ξ) *
              (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * t * (1 - ξ)) : ℝ) : ℂ) := by
  let P : ℝ[X] := (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
  let Q : ℝ[X] := (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hae : (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiNegLp hlam n₁) x *
        star (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂) x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
        (((((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, P.eval x * Q.eval (t - x) *
            Real.exp (-2 * lam * t) * t ^ (-s) : ℝ) : ℂ)) := by
    filter_upwards [temperedDerivLeftInfLp_phiNegLp hs0 hs1 hlam n₁,
      temperedDerivRightInfLp_phiPosLp hlam n₂] with x hL hR
    rw [hL, hR]
    by_cases hx : 0 < x
    · have hnx : ¬ x ≤ 0 := not_le.mpr hx
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnx), ite_eq_left_of_eq_true _ _ (eq_true hx),
        genLaguerreFun_of_nonneg le_rfl]
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      rw [RCLike.star_def, map_mul, map_neg, map_add, map_one, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      calc (-Real.exp (lam * x) * (((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (t - x)) *
                Real.exp (-2 * lam * t) / t ^ s) *
            (-((n₂ : ℝ) + 1) * (Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).eval (2 * lam * x)))
          = (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
              (Real.exp (lam * x) * Real.exp (-lam * x)) *
              (P.eval x * ∫ t in Ioi x, Q.eval (t - x) * Real.exp (-2 * lam * t) / t ^ s) := by
            simp [P, Q]; ring
        _ = (((n₁ : ℝ) + 1) * ((n₂ : ℝ) + 1) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s) := by
            rw [hexp, mul_one, ← integral_const_mul]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
            rw [div_eq_mul_inv, Real.rpow_neg (hx.trans ht).le]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        ite_eq_right_of_eq_false _ _ (eq_false hx), star_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_ofReal_complex]
  congr 1
  rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam P Q]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [integral_Ioo_comp_mul_left ht (fun x ↦ P.eval x * Q.eval (t - x))]
  have hinner : ∫ ξ in Ioo (0 : ℝ) 1, P.eval (t * ξ) * Q.eval (t - t * ξ) =
      ∫ ξ in Ioo (0 : ℝ) 1, (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).eval (2 * lam * t * ξ) *
        (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * t * (1 - ξ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
    simp only [P, Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    congr 2 <;> ring
  rw [hinner, show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add ht, Real.rpow_one]
  ring

/-- Appendix B integral `(B.6)` ($0 < \mu = s < 1$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi^\ast, \phi^\ast) =
(2 - s)(2\lambda)^{s - 1}$. -/
theorem integral_temperedDeriv_phiStar_phiStar_sub {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) =
      (((2 - s) * (2 * lam) ^ (s - 1) : ℝ) : ℂ) := by
  have hint : Integrable (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
      star (phiStarLp hlam x)) volume :=
    integrable_lp_mul_star _ _
  have hsplit : ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (phiStarLp hlam x) =
      (∫ x in Iic (0 : ℝ),
        temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x)) +
      ∫ x in Ioi (0 : ℝ),
        temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) := by
    rw [← compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint).symm
  rw [hsplit]
  have h2l : 0 < 2 * lam := by positivity
  have hG : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  have hleft_ae : ∀ᵐ x : ℝ, x ∈ Iic (0 : ℝ) →
      temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) =
        (((2 * lam) ^ s * Real.exp (2 * lam * x) : ℝ) : ℂ) := by
    filter_upwards [temperedDerivLeftInfLp_phiStarLp hs0 hs1 hlam,
      coeFn_phiStarLp hlam] with x hL hR hx
    rw [hL, hR, ite_eq_left_of_eq_true _ _ (eq_true (Set.mem_Iic.mp hx)),
      phiStar_apply, abs_of_nonpos hx, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [show -lam * -x = lam * x by ring, mul_assoc, ← Real.exp_add,
      show lam * x + lam * x = 2 * lam * x by ring]
  have hleft : ∫ x in Iic (0 : ℝ),
        temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) =
      (((2 * lam) ^ (s - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_ae measurableSet_Iic hleft_ae, setIntegral_congr_set Iio_ae_eq_Iic.symm,
      integral_ofReal_complex]
    congr 1
    have hrefl : ∫ x in Iio (0 : ℝ), (2 * lam) ^ s * Real.exp (2 * lam * x) =
        (2 * lam) ^ s * ∫ y in Ioi (0 : ℝ), y ^ ((1 : ℝ) - 1) * Real.exp (-(2 * lam * y)) := by
      rw [integral_const_mul, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi]
      congr 1
      rw [← integral_neg_eq_self
        (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator
          (fun x ↦ x ^ ((1 : ℝ) - 1) * Real.exp (-(2 * lam * x))) y) volume]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : y < 0
      · have hny : 0 < -y := neg_pos.mpr hy
        rw [Set.indicator_of_mem (Set.mem_Iio.mpr hy)]
        dsimp only
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hny)]
        simp [sub_self, Real.rpow_zero]
      · have hny : ¬ 0 < -y := fun h ↦ hy (neg_pos.mp h)
        rw [Set.indicator_of_notMem (show y ∉ Iio (0 : ℝ) from hy)]
        dsimp only
        rw [Set.indicator_of_notMem (show -y ∉ Ioi (0 : ℝ) from hny)]
    rw [hrefl, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one h2l, Real.Gamma_one, mul_one,
      Real.rpow_one, one_div, ← Real.rpow_neg_one, ← Real.rpow_add h2l, ← sub_eq_add_neg]
  have hright_ae : ∀ᵐ x : ℝ, x ∈ Ioi (0 : ℝ) →
      temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) =
        (((2 * lam / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
            Real.exp (-2 * lam * t) * t ^ (-s) : ℝ) : ℂ) := by
    filter_upwards [temperedDerivLeftInfLp_phiStarLp hs0 hs1 hlam,
      coeFn_phiStarLp hlam] with x hL hR hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hnx : ¬ x ≤ 0 := not_le.mpr hx0
    rw [hL, hR, ite_eq_right_of_eq_false _ _ (eq_false hnx), phiStar_apply, abs_of_pos hx0,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hinner : ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s =
        ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
          Real.exp (-2 * lam * t) * t ^ (-s) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ by
        simp [div_eq_mul_inv, Real.rpow_neg (hx0.trans ht).le]
    have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
      rw [← Real.exp_add]; simp
    let I : ℝ := ∫ t in Ioi x, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x) *
      Real.exp (-2 * lam * t) * t ^ (-s)
    congr 1; rw [hinner]
    change (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) * I * Real.exp (-lam * x) =
      (2 * lam / Real.Gamma (1 - s)) * I
    calc (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) * I * Real.exp (-lam * x)
        = (2 * lam / Real.Gamma (1 - s)) * (Real.exp (lam * x) * Real.exp (-lam * x)) * I := by
          ring
      _ = _ := by rw [hexp, mul_one]
  have hright : ∫ x in Ioi (0 : ℝ),
        temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiStarLp hlam x) =
      (((1 - s) * (2 * lam) ^ (s - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_ae measurableSet_Ioi hright_ae, integral_ofReal_complex]
    congr 1
    rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam 1 1]
    have houter : (∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-2 * lam * t) *
          ∫ x in Ioo (0 : ℝ) t, (1 : ℝ[X]).eval x * (1 : ℝ[X]).eval (t - x)) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 - s) - 1) * Real.exp (-(2 * lam * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      simp only [Polynomial.eval_one, one_mul, setIntegral_const, Measure.real_def, Real.volume_Ioo,
        sub_zero, ENNReal.toReal_ofReal ht.le, smul_eq_mul]
      rw [show (2 - s : ℝ) - 1 = 1 - s by ring, show -2 * lam * t = -(2 * lam * t) by ring,
        show 1 - s = -s + 1 by ring, Real.rpow_add ht, Real.rpow_one]
      ring
    rw [houter, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : (0 : ℝ) < 2 - s) h2l,
      show (2 - s : ℝ) = (1 - s) + 1 by ring, Real.Gamma_add_one (by linarith : (1 - s : ℝ) ≠ 0)]
    rw [one_div, Real.inv_rpow h2l.le, Real.rpow_add h2l, Real.rpow_sub h2l, Real.rpow_sub h2l]
    simp only [Real.rpow_one]
    field_simp [hG, (Real.rpow_pos_of_pos h2l s).ne', h2l.ne']
  rw [hleft, hright, ← Complex.ofReal_add]
  congr 1; ring

/-- Appendix B integral `(B.7)` ($0 < \mu = s < 1$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi^\ast, \phi_{n_2}^+)$. -/
theorem integral_temperedDeriv_phiStar_phiPos_sub {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (n₂ : ℕ) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiStarLp hlam) x * star (phiPosLp hlam n₂ x) =
      ((2 * lam / (((n₂ : ℝ) + 2) * Real.Gamma (1 - s)) *
        ∫ t in Ioi (0 : ℝ), t ^ (2 - s) *
          (Polynomial.genLaguerre ℝ 2 n₂).eval (2 * lam * t) *
          Real.exp (-2 * lam * t) : ℝ) : ℂ) := by
  let P : ℝ[X] := Polynomial.X *
    (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hae : (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiStarLp hlam) x *
        star (phiPosLp hlam n₂ x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ (((2 * lam / Real.Gamma (1 - s)) *
        ∫ t in Ioi x, P.eval x * (1 : ℝ[X]).eval (t - x) *
          Real.exp (-2 * lam * t) * t ^ (-s) : ℝ) : ℂ)) := by
    filter_upwards [temperedDerivLeftInfLp_phiStarLp hs0 hs1 hlam,
      coeFn_phiPosLp hlam n₂] with x hL hR
    rw [hL, hR]
    by_cases hx : 0 < x
    · have hnx : ¬ x ≤ 0 := not_le.mpr hx
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnx), phiPos_of_pos hx,
        genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      calc (2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
              (∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) *
              (x * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * x))
          = (2 * lam / Real.Gamma (1 - s)) * (Real.exp (lam * x) * Real.exp (-lam * x)) *
              (P.eval x * ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) := by
            simp [P]; ring
        _ = (2 * lam / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, P.eval x * (1 : ℝ[X]).eval (t - x) *
                Real.exp (-2 * lam * t) * t ^ (-s) := by
            rw [hexp, mul_one, ← integral_const_mul]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
            rw [div_eq_mul_inv, Real.rpow_neg (hx.trans ht).le]
            simp only [Polynomial.eval_one, mul_one]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        phiPos_of_nonpos (not_lt.mp hx), Complex.ofReal_zero, star_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_ofReal_complex]
  congr 1
  rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam P 1]
  have houter : (∫ t in Ioi (0 : ℝ), t ^ (-s) * Real.exp (-2 * lam * t) *
        ∫ x in Ioo (0 : ℝ) t, P.eval x * (1 : ℝ[X]).eval (t - x)) =
      (((n₂ : ℝ) + 2)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (2 - s) *
        (Polynomial.genLaguerre ℝ 2 n₂).eval (2 * lam * t) * Real.exp (-2 * lam * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hinner : ∫ x in Ioo (0 : ℝ) t, P.eval x * (1 : ℝ[X]).eval (t - x) =
        (t ^ 2 / ((n₂ : ℝ) + 2)) * (Polynomial.genLaguerre ℝ 2 n₂).eval (2 * lam * t) := by
      simpa [P] using integral_Ioo_X_mul_genLaguerre_one hlam ht n₂
    rw [hinner, show (2 - s : ℝ) = (2 : ℕ) + -s by ring, Real.rpow_add ht, Real.rpow_natCast]
    ring
  rw [houter]
  have hG : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hs1)).ne'
  have hn2 : (n₂ : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hG, hn2]

/-- Appendix B integral `(B.8)` ($0 < \mu = s < 1$):
$({}_{-\infty}\mathrm{D}_x^{s, \lambda}\phi_{n_1}^-, \phi_{n_2}^+)$. -/
theorem integral_temperedDeriv_phiNeg_phiPos_sub {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (n₁ n₂ : ℕ) :
    ∫ x : ℝ, temperedDerivLeftInfLp s lam (phiNegLp hlam n₁) x * star (phiPosLp hlam n₂ x) =
      ((-((n₁ : ℝ) + 1) / Real.Gamma (1 - s) *
        ∫ t in Ioi (0 : ℝ), t ^ (2 - s) * Real.exp (-2 * lam * t) *
          ∫ ξ in Ioo (0 : ℝ) 1,
            ξ * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * t * ξ) *
              (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * t * (1 - ξ)) : ℝ) : ℂ) := by
  let P : ℝ[X] := Polynomial.X *
    (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  let Q : ℝ[X] := (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hae : (fun x : ℝ ↦ temperedDerivLeftInfLp s lam (phiNegLp hlam n₁) x *
        star (phiPosLp hlam n₂ x)) =ᵐ[volume]
      (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
        ((((-((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, P.eval x * Q.eval (t - x) *
            Real.exp (-2 * lam * t) * t ^ (-s)) : ℝ) : ℂ)) := by
    filter_upwards [temperedDerivLeftInfLp_phiNegLp hs0 hs1 hlam n₁,
      coeFn_phiPosLp hlam n₂] with x hL hR
    rw [hL, hR]
    by_cases hx : 0 < x
    · have hnx : ¬ x ≤ 0 := not_le.mpr hx
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx),
        ite_eq_right_of_eq_false _ _ (eq_false hnx), phiPos_of_pos hx,
        genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      calc (-Real.exp (lam * x) * (((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (t - x)) *
                Real.exp (-2 * lam * t) / t ^ s) *
            (x * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * x))
          = (-((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
              (Real.exp (lam * x) * Real.exp (-lam * x)) *
              (P.eval x * ∫ t in Ioi x, Q.eval (t - x) * Real.exp (-2 * lam * t) / t ^ s) := by
            simp [P, Q]; ring
        _ = (-((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, P.eval x * Q.eval (t - x) * Real.exp (-2 * lam * t) * t ^ (-s) := by
            rw [hexp, mul_one, ← integral_const_mul]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
            rw [div_eq_mul_inv, Real.rpow_neg (hx.trans ht).le]; ring
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
        phiPos_of_nonpos (not_lt.mp hx), Complex.ofReal_zero, star_zero, mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, integral_ofReal_complex]
  congr 1
  rw [integral_const_mul, integral_Ioi_integral_Ioi_poly_swap hs1 hlam P Q]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [integral_Ioo_comp_mul_left ht (fun x ↦ P.eval x * Q.eval (t - x))]
  have hinner : ∫ ξ in Ioo (0 : ℝ) 1, P.eval (t * ξ) * Q.eval (t - t * ξ) =
      t * ∫ ξ in Ioo (0 : ℝ) 1,
        ξ * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * t * ξ) *
          (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * t * (1 - ξ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ξ _ ↦ ?_
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_C]
    rw [show 2 * lam * (t - t * ξ) = 2 * lam * t * (1 - ξ) by ring,
      show 2 * lam * (t * ξ) = 2 * lam * t * ξ by ring]
    ring
  rw [hinner, show (2 - s : ℝ) = (2 : ℕ) + -s by ring, Real.rpow_add ht, Real.rpow_natCast]
  ring


end Papers.arxiv_1703_04942
