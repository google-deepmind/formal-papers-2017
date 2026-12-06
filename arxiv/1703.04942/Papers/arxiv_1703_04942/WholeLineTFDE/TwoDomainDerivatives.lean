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

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Tempered Fractional Derivatives of the Two-Domain Basis Functions

Formalizes the first-order and fractional ($0 < s < 1$) left- and right-sided tempered
fractional derivative identities (`\label{TDphi}` and Appendix B `\label{AppenixC}`,
`L3600–L3621`, `L4043–L4077`) of Chen–Shen–Wang (`arXiv:1703.04942v1`) for the two-domain
generalized Laguerre basis functions $\phi^\ast$, $\phi_{n_1}^-$, and $\phi_{n_2}^+$ on
$\mathbb{R}$.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 5.2 (`L3600–L3621`, `\label{TDphi}`) and Appendix B (`L4043–L4077`, `\label{AppenixC}`):
  `shiftedDerivRight_phiStar`, `shiftedDerivRight_phiNeg`, `shiftedDerivRight_phiPos`,
  `temperedDerivRightInfLp_phiStarLp`, `temperedDerivRightInfLp_phiPosLp`,
  `temperedDerivRightInfLp_phiNegLp`, `temperedDerivLeftInfLp_one_phiStarLp`,
  `temperedDerivLeftInfLp_one_phiNegLp`, `temperedDerivLeftInfLp_one_phiPosLp`,
  `temperedDerivLeftInfLp_phiStarLp`, `temperedDerivLeftInfLp_phiNegLp`,
  `temperedDerivLeftInfLp_phiPosLp`.

## Formalization notes

* In Eq. `(5.10)` (`L3602`), ${}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast(x) =
  (\lambda - \partial_x)(e^{-\lambda |x|})$ equals $+2\lambda e^{-\lambda x}\mathbf{1}_{(0,
  \infty)}(x)$ rather than $-2\lambda e^{-\lambda x}\mathbf{1}_{(0, \infty)}(x)$.
* In Appendix B, Eq. `(B.1)` (`L4055`), $e^{-\lambda x}$ is a display typo for $e^{\lambda x}$ on
  $x \le 0$ (matching Eq. `(5.10)` at `L3614`).
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Polynomial Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_1703_04942

/-! ### 3. All Six Tempered Fractional Derivative Identities -/

/-- Repaired pointwise right-sided first-order shifted derivative of $\phi^\ast$ away from $x = 0$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast(x) =
+2\lambda e^{-\lambda x}\mathbf{1}_{(0, \infty)}(x)$. -/
theorem shiftedDerivRight_phiStar (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    shiftedDerivRight 1 lam (phiStar lam) x =
      if 0 < x then 2 * lam * Real.exp (-lam * x) else 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : phiStar lam =ᶠ[𝓝 x] fun t : ℝ ↦ Real.exp (lam * t) :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦ phiStar_of_nonpos ht.le lam
    have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have hd : HasDerivAt (phiStar lam) (lam * Real.exp (lam * x)) x :=
      (hlin.exp.congr_deriv (by rw [mul_comm])).congr_of_eventuallyEq hev
    rw [shiftedDerivRight_one lam hd.differentiableAt, hd.deriv, phiStar_of_nonpos hlt.le,
      smul_eq_mul, ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hlt.le))]; ring
  · have hev : phiStar lam =ᶠ[𝓝 x] fun t : ℝ ↦ Real.exp (-lam * t) :=
      Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t (ht : 0 < t) ↦ phiStar_of_nonneg ht.le lam
    have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have hd : HasDerivAt (phiStar lam) (-lam * Real.exp (-lam * x)) x :=
      (hlin.exp.congr_deriv (by rw [mul_comm])).congr_of_eventuallyEq hev
    rw [shiftedDerivRight_one lam hd.differentiableAt, hd.deriv, phiStar_of_nonneg hgt.le,
      smul_eq_mul, ite_eq_left_of_eq_true _ _ (eq_true hgt)]; ring

/-- Pointwise right-sided first-order shifted derivative of $\phi_{n_1}^-$ away from $x = 0$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_1}^-(x) =
(n_1 + 1)\mathcal{L}_{n_1}^{(0, \lambda)}(-x)\mathbf{1}_{(-\infty, 0)}(x)$. -/
theorem shiftedDerivRight_phiNeg {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    shiftedDerivRight 1 lam (phiNeg lam n₁) x =
      if x < 0 then ((n₁ : ℝ) + 1) * genLaguerreFun 0 lam n₁ (-x) else 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hy : 0 < -x := neg_pos.mpr hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), shiftedDerivRight_def, pow_one, iteratedDeriv_one]
    have hev : (fun t : ℝ ↦ Real.exp (-(lam * t)) • phiNeg lam n₁ t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (fun s : ℝ ↦ Real.exp (lam * s) * genLaguerreFun (-1) lam n₁ s) (-t) := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 0)
      rw [smul_eq_mul, phiNeg_of_nonpos ht.le, mul_neg]
    rw [hev.deriv_eq,
      deriv_comp_neg (fun s : ℝ ↦ Real.exp (lam * s) * genLaguerreFun (-1) lam n₁ s) x]
    have hglf := temperedDiffLeft_pow_genLaguerreFun 1 zero_lt_one (by norm_num) hlam n₁ hy
    rw [Nat.cast_one, iteratedDeriv_one, sub_self] at hglf
    have hn1 : (0 : ℝ) < (n₁ : ℝ) + 1 := by positivity
    have hG : Real.Gamma ((n₁ : ℝ) + 1 + 1) / Real.Gamma ((n₁ : ℝ) + 1 - 1 + 1) = (n₁ : ℝ) + 1 := by
      rw [show (n₁ : ℝ) + 1 - 1 + 1 = (n₁ : ℝ) + 1 by ring,
        show (n₁ : ℝ) + 1 + 1 = ((n₁ : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hn1.ne',
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hn1).ne']
    rw [hG, show -lam * -x = lam * x by ring] at hglf
    simp only [smul_eq_mul]; linear_combination hglf
  · have hev : (fun t : ℝ ↦ Real.exp (-(lam * t)) • phiNeg lam n₁ t) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t (ht : 0 < t) ↦ by
        dsimp only; rw [Pi.zero_apply, smul_eq_mul, phiNeg_of_pos ht, mul_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hgt.le)), shiftedDerivRight_def,
      iteratedDeriv_one, hev.deriv_eq]
    simp

/-- Pointwise right-sided first-order shifted derivative of $\phi_{n_2}^+$ away from $x = 0$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_2}^+(x) =
-(n_2 + 1)\mathcal{L}_{n_2 + 1}^{(0, \lambda)}(x)\mathbf{1}_{(0, \infty)}(x)$. -/
theorem shiftedDerivRight_phiPos {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) {x : ℝ} (hx : x ≠ 0) :
    shiftedDerivRight 1 lam (phiPos lam n₂) x =
      if 0 < x then -((n₂ : ℝ) + 1) * genLaguerreFun 0 lam (n₂ + 1) x else 0 := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (fun t : ℝ ↦ Real.exp (-(lam * t)) • phiPos lam n₂ t) =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦ by
        dsimp only; rw [Pi.zero_apply, smul_eq_mul, phiPos_of_nonpos ht.le, mul_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hlt.le)), shiftedDerivRight_def,
      iteratedDeriv_one, hev.deriv_eq]
    simp
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), shiftedDerivRight_def, pow_one, iteratedDeriv_one]
    have hev : (fun t : ℝ ↦ Real.exp (-(lam * t)) • phiPos lam n₂ t) =ᶠ[𝓝 x]
        fun t : ℝ ↦ Real.exp (-lam * t) * genLaguerreFun (-1) lam n₂ t := by
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 0 < t)
      rw [smul_eq_mul, phiPos_of_pos ht, neg_mul]
    rw [hev.deriv_eq]
    have hglf := temperedDiffRight_pow_genLaguerreFun 1 zero_lt_one (by norm_num) hlam n₂ hgt
    rw [Nat.cast_one, pow_one, iteratedDeriv_one, sub_self] at hglf
    have hn1 : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
    have hG : Real.Gamma ((n₂ + 1 : ℕ) + 1) / Real.Gamma ((n₂ : ℝ) + 1) = (n₂ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, show (n₂ : ℝ) + 1 + 1 = ((n₂ : ℝ) + 1) + 1 by ring,
        Real.Gamma_add_one hn1.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hn1).ne']
    rw [hG] at hglf
    simp only [smul_eq_mul]; linear_combination hglf

/-! #### 3b. $L^2(\mathbb{R})$ Derivative Identities `\label{TDphi}` for $\phi^\ast$,
$\phi_{n_1}^-$, $\phi_{n_2}^+$ -/

private lemma angularFourier_piecewise_deriv {lam : ℝ} (_ : 0 < lam) {u u' : ℝ → ℝ}
    (hcont : Continuous u)
    (hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt u (u' x) x)
    (hu_L1 : Integrable (fun x : ℝ ↦ (u x : ℂ)) volume)
    (hu'_L1 : Integrable (fun x : ℝ ↦ (u' x : ℂ)) volume)
    (hu_pos_tend : Tendsto u atTop (𝓝 0))
    (hu_neg_tend : Tendsto u atBot (𝓝 0))
    (ω : ℝ) :
    angularFourier (fun x : ℝ ↦ ((lam * u x - u' x : ℝ) : ℂ)) ω =
      ((lam : ℂ) - Complex.I * (ω : ℂ)) * angularFourier (fun x : ℝ ↦ (u x : ℂ)) ω := by
  have hint_u : Integrable (fun x : ℝ ↦
      Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u x : ℂ)) volume :=
    integrable_cexp_neg_I_mul ω hu_L1
  have hint_u' : Integrable (fun x : ℝ ↦
      Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ)) volume :=
    integrable_cexp_neg_I_mul ω hu'_L1
  have hint_pos : IntegrableOn (fun x : ℝ ↦
      Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ)) (Ioi 0) volume :=
    hint_u'.integrableOn
  let G : ℝ → ℂ := fun x ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u x : ℂ)
  have hG_deriv : ∀ x : ℝ, x ≠ 0 → HasDerivAt G
      (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
        Complex.I * (ω : ℂ) * G x) x := fun x hx ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (y : ℂ))))
        (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (-(Complex.I * (ω : ℂ)))) x := by
      have hl : HasDerivAt (fun y : ℝ ↦ -(Complex.I * (ω : ℂ)) * (y : ℂ))
          (-(Complex.I * (ω : ℂ))) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(Complex.I * (ω : ℂ)))
      have hl' : (fun y : ℝ ↦ -(Complex.I * (ω : ℂ)) * (y : ℂ)) =
          fun y : ℝ ↦ -(Complex.I * (ω : ℂ) * (y : ℂ)) := funext fun y ↦ by ring
      rw [hl'] at hl; exact hl.cexp
    have hu_c : HasDerivAt (fun y : ℝ ↦ (u y : ℂ)) ((u' x : ℂ)) x := (hderiv x hx).ofReal_comp
    refine (he.mul hu_c).congr_deriv ?_; dsimp only [G]; ring
  have hG_tend_top : Tendsto G atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun x : ℝ ↦ ‖G x‖) = fun x : ℝ ↦ ‖u x‖ := funext fun x ↦ by
      simp [G, Complex.norm_exp]
    rw [heq]; exact tendsto_zero_iff_norm_tendsto_zero.mp hu_pos_tend
  have hG_tend_bot : Tendsto G atBot (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun x : ℝ ↦ ‖G x‖) = fun x : ℝ ↦ ‖u x‖ := funext fun x ↦ by
      simp [G, Complex.norm_exp]
    rw [heq]; exact tendsto_zero_iff_norm_tendsto_zero.mp hu_neg_tend
  have hG_cont : Continuous G := by
    change Continuous fun x : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u x : ℂ)
    fun_prop
  have hftc_pos : ∫ x in Ioi (0 : ℝ),
      (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
        Complex.I * (ω : ℂ) * G x) = -G 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hG_cont.continuousWithinAt
      (fun x (hx : 0 < x) ↦ hG_deriv x hx.ne')
      (hint_pos.sub (hint_u.integrableOn.const_mul (Complex.I * (ω : ℂ)))) hG_tend_top
    simpa [G] using h
  have hftc_neg : ∫ x in Iio (0 : ℝ),
      (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
        Complex.I * (ω : ℂ) * G x) = G 0 := by
    have hcomp : ∫ x in Iio (0 : ℝ),
        (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
          Complex.I * (ω : ℂ) * G x) =
        ∫ y in Ioi (0 : ℝ),
          (Complex.exp (-(Complex.I * (ω : ℂ) * ((-y : ℝ) : ℂ))) * (u' (-y) : ℂ) -
            Complex.I * (ω : ℂ) * G (-y)) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      by_cases hy : 0 < y
      · simp [hy, neg_lt_zero.mpr hy]
      · simp [hy, show ¬ -y < 0 by linarith]
    rw [hcomp]
    have hneg_deriv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun t ↦ -G (-t))
        (Complex.exp (-(Complex.I * (ω : ℂ) * ((-y : ℝ) : ℂ))) * (u' (-y) : ℂ) -
          Complex.I * (ω : ℂ) * G (-y)) y := fun y (hy : 0 < y) ↦ by
      have hd := ((hG_deriv (-y) (neg_lt_zero.mpr hy).ne).scomp y (hasDerivAt_neg y)).neg
      refine hd.congr_deriv ?_
      simp [Complex.ofReal_neg]
    have hneg_int : IntegrableOn (fun y : ℝ ↦
        Complex.exp (-(Complex.I * (ω : ℂ) * ((-y : ℝ) : ℂ))) * (u' (-y) : ℂ) -
          Complex.I * (ω : ℂ) * G (-y)) (Ioi 0) volume :=
      (hint_u'.sub (hint_u.const_mul (Complex.I * (ω : ℂ)))).comp_neg.integrableOn
    have hneg_tend : Tendsto (fun t : ℝ ↦ -G (-t)) atTop (𝓝 0) := by
      simpa using (hG_tend_bot.comp tendsto_neg_atTop_atBot).neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (hG_cont.comp continuous_neg).neg.continuousWithinAt hneg_deriv hneg_int hneg_tend
    simpa [G] using h
  have hibp : ∫ x : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) =
      Complex.I * (ω : ℂ) * angularFourier (fun x : ℝ ↦ (u x : ℂ)) ω := by
    have hsplit : ∫ x : ℝ, (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
          Complex.I * (ω : ℂ) * G x) =
        (∫ x in Iio (0 : ℝ), (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
          Complex.I * (ω : ℂ) * G x)) +
        ∫ x in Ioi (0 : ℝ), (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
          Complex.I * (ω : ℂ) * G x) := by
      have htot : Integrable (fun x : ℝ ↦
            Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
              Complex.I * (ω : ℂ) * G x) volume :=
        hint_u'.sub (hint_u.const_mul (Complex.I * (ω : ℂ)))
      have hIic : ∫ x in Iic (0 : ℝ),
            (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
              Complex.I * (ω : ℂ) * G x) =
          ∫ x in Iio (0 : ℝ),
            (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) -
              Complex.I * (ω : ℂ) * G x) :=
        integral_Iic_eq_integral_Iio
      rw [← integral_add_compl measurableSet_Iic htot, hIic, compl_Iic]
    rw [hftc_neg, hftc_pos, add_neg_cancel,
      integral_sub hint_u' (hint_u.const_mul (Complex.I * (ω : ℂ))),
      integral_const_mul, sub_eq_zero] at hsplit
    simpa [angularFourier_def, G] using hsplit
  have hlin : angularFourier (fun x : ℝ ↦ ((lam * u x - u' x : ℝ) : ℂ)) ω =
      (lam : ℂ) * angularFourier (fun x : ℝ ↦ (u x : ℂ)) ω -
        ∫ x : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (u' x : ℂ) := by
    rw [angularFourier_def, angularFourier_def, ← integral_const_mul,
      ← integral_sub (hint_u.const_mul (lam : ℂ)) hint_u']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change _ = (lam : ℂ) * (Complex.exp _ * (u x : ℂ)) - _
    push_cast; ring
  rw [hlin, hibp]; ring

private lemma tendsto_phiStar_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (phiStar lam) atTop (𝓝 0) := by
  have hev : (fun x : ℝ ↦ Real.exp (-lam * x)) =ᶠ[atTop] phiStar lam := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (phiStar_of_nonneg hx lam).symm
  exact (Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).congr' hev

private lemma tendsto_phiPos_atTop {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) :
    Tendsto (phiPos lam n₂) atTop (𝓝 0) := by
  let P : ℝ[X] := Polynomial.X *
    (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have hev : (fun x : ℝ ↦ P.eval x * Real.exp (-lam * x)) =ᶠ[atTop] phiPos lam n₂ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [phiPos_of_pos hx, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
    dsimp only [P]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_C]
    ring
  refine Tendsto.congr' hev ?_
  have hsum : (fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k / lam ^ k) * ((lam * x) ^ k * Real.exp (-(lam * x)))) =ᶠ[atTop]
      fun x : ℝ ↦ P.eval x * Real.exp (-lam * x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_ne : lam ^ k ≠ 0 := pow_ne_zero k hlam.ne'
    rw [mul_pow, neg_mul]; field_simp [hk_ne]
  refine Tendsto.congr' hsum ?_
  rw [show (0 : ℝ) = ∑ _ ∈ Finset.range (P.natDegree + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  rw [show (0 : ℝ) = (P.coeff k / lam ^ k) * 0 by simp]
  exact ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (Filter.tendsto_id.const_mul_atTop hlam)).const_mul _

/-- Repaired $L^2(\mathbb{R}, \mathbb{C})$ right-sided first-order tempered derivative of
$\phi^\ast$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi^\ast = +2\lambda e^{-\lambda x}\mathbf{1}_{(0, \infty)}(x)$
a.e. -/
theorem temperedDerivRightInfLp_phiStarLp {lam : ℝ} (hlam : 0 < lam) :
    (⇑(temperedDerivRightInfLp 1 lam (phiStarLp hlam)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then (2 * lam * Real.exp (-lam * x) : ℂ) else 0 := by
  let g : ℝ → ℂ := fun x : ℝ ↦ if 0 < x then (2 * lam * Real.exp (-lam * x) : ℂ) else 0
  have hg1 : Integrable g volume := by
    simpa [g] using memLp_one_iff_integrable.mp
      (memLp_poly_mul_exp_pos hlam (Polynomial.C (2 * lam)) 1 (Or.inl rfl))
  have hg2 : MemLp g 2 volume := by
    simpa [g] using memLp_poly_mul_exp_pos hlam (Polynomial.C (2 * lam)) 2 (Or.inr rfl)
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (phiStar lam)
      (if 0 < x then -lam * Real.exp (-lam * x) else lam * Real.exp (lam * x)) x := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hlt.le))]
      have hev : phiStar lam =ᶠ[𝓝 x] fun t : ℝ ↦ Real.exp (lam * t) :=
        Filter.Eventually.mono (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦ phiStar_of_nonpos ht.le lam
      have hlin : HasDerivAt (fun t : ℝ ↦ lam * t) lam x := by
        simpa using (hasDerivAt_id x).const_mul lam
      exact (hlin.exp.congr_deriv (by rw [mul_comm])).congr_of_eventuallyEq hev
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)]
      have hev : phiStar lam =ᶠ[𝓝 x] fun t : ℝ ↦ Real.exp (-lam * t) :=
        Filter.Eventually.mono (Ioi_mem_nhds hgt) fun t (ht : 0 < t) ↦ phiStar_of_nonneg ht.le lam
      have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
        simpa using (hasDerivAt_id x).const_mul (-lam)
      exact (hlin.exp.congr_deriv (by rw [mul_comm])).congr_of_eventuallyEq hev
  let u' : ℝ → ℝ := fun x ↦ if 0 < x then -lam * Real.exp (-lam * x) else lam * Real.exp (lam * x)
  have hu'_L1 : Integrable (fun x : ℝ ↦ (u' x : ℂ)) volume := by
    have hp := memLp_one_iff_integrable.mp
      (memLp_poly_mul_exp_pos hlam (Polynomial.C (-lam)) 1 (Or.inl rfl))
    have hn := (memLp_one_iff_integrable.mp
      (memLp_poly_mul_exp_pos hlam (Polynomial.C lam) 1 (Or.inl rfl))).comp_neg
    refine (hp.add hn).congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx0 : x ≠ 0)
    dsimp only [Pi.add_apply]
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · have hnx : ¬ 0 < x := not_lt.mpr hlt.le
      simp only [u', hnx, ↓reduceIte, neg_pos.mpr hlt, Polynomial.eval_C, Complex.ofReal_mul,
        show -lam * -x = lam * x by ring]
      ring
    · have hnx : ¬ 0 < -x := not_lt.mpr (neg_nonpos.mpr hgt.le)
      simp only [u', hgt, hnx, ↓reduceIte, Polynomial.eval_C, Complex.ofReal_mul,
        Complex.ofReal_neg]
      ring
  have hneg_tend : Tendsto (phiStar lam) atBot (𝓝 0) := by
    have heq : phiStar lam = fun x ↦ phiStar lam (-x) := funext fun x ↦ (phiStar_neg lam x).symm
    rw [heq]; exact (tendsto_phiStar_atTop hlam).comp tendsto_neg_atBot_atTop
  have hIBP := fun ω ↦ angularFourier_piecewise_deriv hlam (continuous_phiStar lam) hderiv
    (memLp_phiStar hlam).1 hu'_L1 (tendsto_phiStar_atTop hlam) hneg_tend ω
  have hglp : temperedDerivRightInfLp 1 lam (phiStarLp hlam) = hg2.toLp g := by
    apply angularFourierLp.injective; apply Lp.ext
    filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam
        (memTemperedSobolev_phiStarLp (s := 1) (by norm_num) hlam),
      coeFn_angularFourierLp_toLp (memLp_phiStar hlam).1 (memLp_phiStar hlam).2,
      coeFn_angularFourierLp_toLp hg1 hg2] with ω h1 h2 h3
    rw [h1, phiStarLp_def, h2, h3, Complex.ofReal_one, Complex.cpow_one]
    have hmatch : (fun x : ℝ ↦ ((lam * phiStar lam x - u' x : ℝ) : ℂ)) =ᵐ[volume] g := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx0 : x ≠ 0)
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · rw [phiStar_of_nonpos hlt.le]
        simp [g, u', not_lt.mpr hlt.le]
      · rw [phiStar_of_nonneg hgt.le]
        simp only [g, u', hgt, ↓reduceIte]; push_cast; ring
    have hcon : angularFourier (fun x : ℝ ↦ ((lam * phiStar lam x - u' x : ℝ) : ℂ)) ω =
        angularFourier g ω := by
      simp only [angularFourier_def]
      exact integral_congr_ae (hmatch.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [← hcon, hIBP ω]
  rw [hglp]; exact hg2.coeFn_toLp

/-- $L^2(\mathbb{R}, \mathbb{C})$ right-sided first-order tempered derivative of $\phi_{n_2}^+$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_2}^+ =
-(n_2 + 1)\mathcal{L}_{n_2 + 1}^{(0, \lambda)}(x)\mathbf{1}_{(0, \infty)}(x)$ a.e. -/
theorem temperedDerivRightInfLp_phiPosLp {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) :
    (⇑(temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then
        (-((n₂ : ℝ) + 1) * genLaguerreFun 0 lam (n₂ + 1) x : ℂ) else 0 := by
  let P : ℝ[X] := Polynomial.X *
    (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  let Q : ℝ[X] := Polynomial.C (-((n₂ : ℝ) + 1)) *
    (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
  let g : ℝ → ℂ := fun x : ℝ ↦
    if 0 < x then (-((n₂ : ℝ) + 1) * genLaguerreFun 0 lam (n₂ + 1) x : ℂ) else 0
  have hg_eq : g = fun x : ℝ ↦ if 0 < x then (Q.eval x * Real.exp (-lam * x) : ℂ) else 0 := by
    ext x; by_cases hx : 0 < x
    · simp only [g, hx, ↓reduceIte, genLaguerreFun_of_nonneg le_rfl, Q, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]; push_cast; ring
    · simp [g, hx]
  have hg1 : Integrable g volume := by
    rw [hg_eq]; exact memLp_one_iff_integrable.mp (memLp_poly_mul_exp_pos hlam Q 1 (Or.inl rfl))
  have hg2 : MemLp g 2 volume := by
    rw [hg_eq]; exact memLp_poly_mul_exp_pos hlam Q 2 (Or.inr rfl)
  let u' : ℝ → ℝ := fun x ↦ if 0 < x then
    (lam * P.eval x + ((n₂ : ℝ) + 1) *
      (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).eval (2 * lam * x)) * Real.exp (-lam * x) else 0
  have hderiv : ∀ x : ℝ, x ≠ 0 → HasDerivAt (phiPos lam n₂) (u' x) x := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [show u' x = 0 by simp [u', not_lt.mpr hlt.le]]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hlt) fun t (ht : t < 0) ↦
          phiPos_of_nonpos ht.le lam n₂)
    · have hd_p : DifferentiableAt ℝ (phiPos lam n₂) x := by
        have hd1 := P.hasDerivAt x
        have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) x := by
          simpa using (hasDerivAt_id x).const_mul (-lam)
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * x)) x :=
          hlin.exp.congr_deriv (by rw [mul_comm])
        exact ((hd1.mul hd2).congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hgt)
          fun t (ht : 0 < t) ↦ by
            rw [phiPos_of_pos ht, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
            dsimp only [Pi.mul_apply, P]
            simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
              Polynomial.eval_C]; ring)).differentiableAt
      have hsd := shiftedDerivRight_phiPos hlam n₂ hx
      rw [shiftedDerivRight_one lam hd_p, ite_eq_left_of_eq_true _ _ (eq_true hgt)] at hsd
      have hdu : deriv (phiPos lam n₂) x = u' x := by
        have hsd' : lam * phiPos lam n₂ x - deriv (phiPos lam n₂) x =
            -((n₂ : ℝ) + 1) * genLaguerreFun 0 lam (n₂ + 1) x := by simpa [smul_eq_mul] using hsd
        rw [phiPos_of_pos hgt, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one,
          genLaguerreFun_of_nonneg le_rfl] at hsd'
        have hp_ev : P.eval x =
            x * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * x) := by simp [P]
        dsimp only [u']
        rw [ite_eq_left_of_eq_true _ _ (eq_true hgt), hp_ev]
        linear_combination -hsd'
      exact hdu ▸ hd_p.hasDerivAt
  have hu'_L1 : Integrable (fun x : ℝ ↦ (u' x : ℂ)) volume := by
    let R : ℝ[X] := Polynomial.C lam * P + Polynomial.C ((n₂ : ℝ) + 1) *
      (Polynomial.genLaguerre ℝ 0 (n₂ + 1)).comp (Polynomial.C (2 * lam) * Polynomial.X)
    refine (memLp_one_iff_integrable.mp (memLp_poly_mul_exp_pos hlam R 1 (Or.inl rfl))).congr
      (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [u', R, hx, ↓reduceIte, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]; push_cast; ring
    · simp [u', hx]
  have hneg_tend : Tendsto (phiPos lam n₂) atBot (𝓝 0) := by
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atBot] phiPos lam n₂ := by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
      exact (phiPos_of_nonpos hx lam n₂).symm
    exact tendsto_const_nhds.congr' hev
  have hIBP := fun ω ↦ angularFourier_piecewise_deriv hlam (continuous_phiPos lam n₂) hderiv
    (memLp_phiPos hlam n₂).1 hu'_L1 (tendsto_phiPos_atTop hlam n₂) hneg_tend ω
  have hglp : temperedDerivRightInfLp 1 lam (phiPosLp hlam n₂) = hg2.toLp g := by
    apply angularFourierLp.injective; apply Lp.ext
    filter_upwards [coeFn_angularFourierLp_temperedDerivRightInfLp hlam
        (memTemperedSobolev_phiPosLp (s := 1) (by norm_num) hlam n₂),
      coeFn_angularFourierLp_toLp (memLp_phiPos hlam n₂).1 (memLp_phiPos hlam n₂).2,
      coeFn_angularFourierLp_toLp hg1 hg2] with ω h1 h2 h3
    rw [h1, phiPosLp_def, h2, h3, Complex.ofReal_one, Complex.cpow_one]
    have hmatch : (fun x : ℝ ↦ ((lam * phiPos lam n₂ x - u' x : ℝ) : ℂ)) = g := by
      ext x; by_cases hx : 0 < x
      · simp only [g, u', hx, ↓reduceIte, phiPos_of_pos hx, genLaguerreFun_neg_of_pos zero_lt_one,
          Real.rpow_one, genLaguerreFun_of_nonneg le_rfl]
        have hp_ev : P.eval x = x * (Polynomial.genLaguerre ℝ 1 n₂).eval (2 * lam * x) := by
          simp [P]
        rw [hp_ev]; push_cast; ring
      · rw [phiPos_of_nonpos (not_lt.mp hx)]
        simp [g, u', hx]
    rw [← hmatch, hIBP ω]
  rw [hglp]; exact hg2.coeFn_toLp

/-- $L^2(\mathbb{R}, \mathbb{C})$ right-sided first-order tempered derivative of $\phi_{n_1}^-$:
${}_x\mathrm{D}_\infty^{1, \lambda}\phi_{n_1}^- =
(n_1 + 1)\mathcal{L}_{n_1}^{(0, \lambda)}(-x)\mathbf{1}_{(-\infty, 0)}(x)$ a.e. -/
theorem temperedDerivRightInfLp_phiNegLp {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) :
    (⇑(temperedDerivRightInfLp 1 lam (phiNegLp hlam n₁)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if x < 0 then
        (((n₁ : ℝ) + 1) * genLaguerreFun 0 lam n₁ (-x) : ℂ) else 0 := by
  have h1_pos : (⇑(temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then
        (((n₁ : ℝ) + 1) * genLaguerreFun 0 lam n₁ x : ℂ) else 0 := by
    have hd := derivLp_eq_sub_temperedDerivRightInfLp hlam
      (memTemperedSobolev_phiPosLp (s := 1) (by norm_num) hlam n₁)
    rw [derivLp_apply] at hd
    have hsum : temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁) =
        (2 * (lam : ℂ)) • phiPosLp hlam n₁ - temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁) := by
      have h0 : temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁) - (lam : ℂ) • phiPosLp hlam n₁ =
          (lam : ℂ) • phiPosLp hlam n₁ - temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁) := hd
      calc temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁)
          = (temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁) - (lam : ℂ) • phiPosLp hlam n₁) +
              (lam : ℂ) • phiPosLp hlam n₁ := by abel
        _ = ((lam : ℂ) • phiPosLp hlam n₁ - temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁)) +
              (lam : ℂ) • phiPosLp hlam n₁ := by rw [h0]
        _ = ((lam : ℂ) + (lam : ℂ)) • phiPosLp hlam n₁ -
              temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁) := by rw [add_smul]; abel
        _ = (2 * (lam : ℂ)) • phiPosLp hlam n₁ -
              temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁) := by rw [← two_mul]
    rw [hsum]
    filter_upwards [Lp.coeFn_sub ((2 * (lam : ℂ)) • phiPosLp hlam n₁)
        (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁)),
      Lp.coeFn_smul (2 * (lam : ℂ)) (phiPosLp hlam n₁),
      coeFn_phiPosLp hlam n₁, temperedDerivRightInfLp_phiPosLp hlam n₁]
      with x hsub hsm hp hr
    rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hp, hr]
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, phiPos_of_pos hx, genLaguerreFun_neg_of_pos zero_lt_one,
        Real.rpow_one, genLaguerreFun_of_nonneg le_rfl]
      have hstep := congrArg (Polynomial.eval (2 * lam * x))
        (X_mul_genLaguerre_succ_alpha ℝ 0 n₁)
      simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C,
        zero_add] at hstep
      push_cast
      have hreal : 2 * lam * (x * Real.exp (-lam * x) *
            (Polynomial.genLaguerre ℝ 1 n₁).eval (2 * lam * x)) -
          (-((n₁ : ℝ) + 1) * (Real.exp (-lam * x) *
            (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * x))) =
          ((n₁ : ℝ) + 1) * (Real.exp (-lam * x) *
            (Polynomial.genLaguerre ℝ 0 n₁).eval (2 * lam * x)) := by
        linear_combination Real.exp (-lam * x) * hstep
      exact_mod_cast hreal
    · rw [phiPos_of_nonpos (not_lt.mp hx)]; simp [hx]
  rw [← dilateNeg_phiPosLp hlam n₁,
    temperedDerivRightInfLp_dilateNeg hlam
      (memTemperedSobolev_phiPosLp (s := 1) (by norm_num) hlam n₁)]
  filter_upwards [coeFn_dilateNeg (temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₁)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h1_pos] with x h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2]
  by_cases hx : x < 0
  · simp [hx, neg_pos.mpr hx]
  · simp [hx, show ¬ 0 < -x by linarith]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided first-order tempered derivative of $\phi^\ast$
(by spatial reflection duality). -/
theorem temperedDerivLeftInfLp_one_phiStarLp {lam : ℝ} (hlam : 0 < lam) :
    (⇑(temperedDerivLeftInfLp 1 lam (phiStarLp hlam)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if x < 0 then (2 * lam * Real.exp (lam * x) : ℂ) else 0 := by
  have hd := temperedDerivLeftInfLp_dilateNeg hlam
    (memTemperedSobolev_phiStarLp (s := 1) (by norm_num) hlam)
  rw [dilateNeg_phiStarLp] at hd
  rw [hd]
  filter_upwards [coeFn_dilateNeg (temperedDerivRightInfLp 1 lam (phiStarLp hlam)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (temperedDerivRightInfLp_phiStarLp hlam)] with x h1 h2
  dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  by_cases hx : x < 0
  · simp [hx, neg_pos.mpr hx, show -lam * -x = lam * x by ring]
  · simp [hx, show ¬ 0 < -x by linarith]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided first-order tempered derivative of $\phi_{n_1}^-$. -/
theorem temperedDerivLeftInfLp_one_phiNegLp {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) :
    (⇑(temperedDerivLeftInfLp 1 lam (phiNegLp hlam n₁)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if x < 0 then
        (-((n₁ : ℝ) + 1) * genLaguerreFun 0 lam (n₁ + 1) (-x) : ℂ) else 0 := by
  rw [← dilateNeg_phiPosLp hlam n₁,
    temperedDerivLeftInfLp_dilateNeg hlam
      (memTemperedSobolev_phiPosLp (s := 1) (by norm_num) hlam n₁)]
  filter_upwards [coeFn_dilateNeg (temperedDerivRightInfLp 1 lam (phiPosLp hlam n₁)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (temperedDerivRightInfLp_phiPosLp hlam n₁)] with x h1 h2
  dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  by_cases hx : x < 0
  · simp [hx, neg_pos.mpr hx]
  · simp [hx, show ¬ 0 < -x by linarith]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided first-order tempered derivative of $\phi_{n_2}^+$. -/
theorem temperedDerivLeftInfLp_one_phiPosLp {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) :
    (⇑(temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₂)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then
        (((n₂ : ℝ) + 1) * genLaguerreFun 0 lam n₂ x : ℂ) else 0 := by
  rw [← dilateNeg_phiNegLp hlam n₂,
    temperedDerivLeftInfLp_dilateNeg hlam
      (memTemperedSobolev_phiNegLp (s := 1) (by norm_num) hlam n₂)]
  filter_upwards [coeFn_dilateNeg (temperedDerivRightInfLp 1 lam (phiNegLp hlam n₂)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (temperedDerivRightInfLp_phiNegLp hlam n₂)] with x h1 h2
  dsimp only [Function.comp_apply] at h2; rw [h1, h2]
  by_cases hx : 0 < x
  · simp [hx, neg_lt_zero.mpr hx]
  · simp [hx, show ¬ -x < 0 by linarith]

private lemma temperedDerivLeftInfLp_eq_integral_one {s lam : ℝ} (_ : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u) :
    temperedDerivLeftInfLp s lam u =
      temperedIntegralLeftInfLp (1 - s) lam (temperedDerivLeftInfLp 1 lam u) := by
  have hu_s : MemTemperedSobolev s lam u := hu.mono hs1.le hlam
  apply angularFourierLp.injective; apply Lp.ext
  filter_upwards [coeFn_angularFourierLp_temperedDerivLeftInfLp hu_s,
    coeFn_angularFourierLp_temperedIntegralLeftInfLp (by linarith : 0 ≤ 1 - s) hlam
      (temperedDerivLeftInfLp 1 lam u),
    coeFn_angularFourierLp_temperedDerivLeftInfLp hu] with ω h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc]
  have hz : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  rw [← Complex.cpow_add _ _ hz]
  congr 2
  push_cast
  ring

private lemma integral_Ioi_sub_rpow_exp_neg_mul {s lam : ℝ} (_ : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) (α : ℝ) (n : ℕ) (x : ℝ) :
    ∫ t in Ioi x, ((t - x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
        (Real.exp (-2 * lam * t) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * t)) =
      (2 * lam) ^ (s - 1) * Real.exp (-2 * lam * x) *
        (Polynomial.genLaguerre ℝ (α - (1 - s)) n).eval (2 * lam * x) := by
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have h2lam : 0 < 2 * lam := by positivity
  let g : ℝ → ℝ := (Ioi (2 * lam * x)).indicator fun y ↦
    ((y - 2 * lam * x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
      (Real.exp (-y) * (Polynomial.genLaguerre ℝ α n).eval y)
  have hcomp : ∫ t : ℝ, g (2 * lam * t) = |(2 * lam)⁻¹| • ∫ y : ℝ, g y :=
    Measure.integral_comp_mul_left g (2 * lam)
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr h2lam)] at hcomp
  have hfg : (Ioi x).indicator (fun t : ℝ ↦
        ((t - x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
          (Real.exp (-2 * lam * t) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * t))) =
      fun t : ℝ ↦ (2 * lam) ^ s * g (2 * lam * t) := by
    ext t
    by_cases ht : x < t
    · have hyt : 2 * lam * x < 2 * lam * t := mul_lt_mul_of_pos_left ht h2lam
      simp only [g, Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hyt)]
      have hpow : (2 * lam * t - 2 * lam * x) ^ ((1 - s) - 1) =
          (2 * lam) ^ ((1 - s) - 1) * (t - x) ^ ((1 - s) - 1) := by
        rw [← mul_sub, Real.mul_rpow h2lam.le (sub_pos.mpr ht).le]
      have hl : (2 * lam) ^ s * (2 * lam) ^ ((1 - s) - 1) = 1 := by
        rw [← Real.rpow_add h2lam, show s + ((1 - s) - 1) = 0 by ring, Real.rpow_zero]
      rw [show -2 * lam * t = -(2 * lam * t) by ring]
      calc ((t - x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
            (Real.exp (-(2 * lam * t)) * (Polynomial.genLaguerre ℝ α n).eval (2 * lam * t))
          = ((2 * lam) ^ s * (2 * lam) ^ ((1 - s) - 1)) *
              (((t - x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
                (Real.exp (-(2 * lam * t)) *
                  (Polynomial.genLaguerre ℝ α n).eval (2 * lam * t))) := by rw [hl, one_mul]
        _ = (2 * lam) ^ s * ((((2 * lam) ^ ((1 - s) - 1) * (t - x) ^ ((1 - s) - 1)) /
              Real.Gamma (1 - s)) *
                (Real.exp (-(2 * lam * t)) *
                  (Polynomial.genLaguerre ℝ α n).eval (2 * lam * t))) := by ring
        _ = _ := by rw [← hpow]
    · have hyt : ¬ 2 * lam * x < 2 * lam * t := fun h ↦ ht (lt_of_mul_lt_mul_left h h2lam.le)
      simp [g, Set.indicator_of_notMem (show t ∉ Ioi x from ht),
        Set.indicator_of_notMem (show 2 * lam * t ∉ Ioi (2 * lam * x) from hyt)]
  rw [← integral_indicator measurableSet_Ioi, hfg, integral_const_mul, hcomp]
  have hg_int : ∫ y : ℝ, g y = Real.exp (-(2 * lam * x)) *
      (Polynomial.genLaguerre ℝ (α - (1 - s)) n).eval (2 * lam * x) := by
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioi]
    exact Polynomial.integral_Ioi_sub_rpow_mul_exp_neg_genLaguerre hs1' α n (2 * lam * x)
  rw [hg_int, show -(2 * lam * x) = -2 * lam * x by ring, ← mul_assoc,
    ← Real.rpow_neg_one (2 * lam), ← Real.rpow_add h2lam, show s + -1 = s - 1 by ring]
  ring

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x : ℝ, (f x : ℂ) ∂μ = ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma temperedDerivLeftInfLp_eq_left_integral {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlam : 0 < lam) {u : Lp ℂ 2 (volume : Measure ℝ)} (hu : MemTemperedSobolev 1 lam u)
    {d : ℝ → ℝ} (hd : (⇑(temperedDerivLeftInfLp 1 lam u) : ℝ → ℂ) =ᵐ[volume] fun t ↦ (d t : ℂ)) :
    (⇑(temperedDerivLeftInfLp s lam u) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (((Real.exp (-lam * x) / Real.Gamma (1 - s)) *
        ∫ t in Iio x, (x - t) ^ (-s) * (Real.exp (lam * t) * d t) : ℝ) : ℂ) := by
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  rw [temperedDerivLeftInfLp_eq_integral_one hs0 hs1 hlam hu]
  have hconv_ae : temperedIntegralLeftInf (1 - s) lam ⇑(temperedDerivLeftInfLp 1 lam u) =ᵐ[volume]
      temperedIntegralLeftInf (1 - s) lam (fun t : ℝ ↦ (d t : ℂ)) := by
    have hprod : (fun p : ℝ × ℝ ↦ (⇑(temperedDerivLeftInfLp 1 lam u) : ℝ → ℂ) (p.1 - p.2))
        =ᵐ[volume.prod volume] fun p : ℝ × ℝ ↦ (d (p.1 - p.2) : ℂ) :=
      (Measure.quasiMeasurePreserving_fst.comp
        (measurePreserving_sub_prod volume volume).quasiMeasurePreserving).ae_eq_comp hd
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
    rw [temperedIntegralLeftInf_eq_integral_Ioi_zero, temperedIntegralLeftInf_eq_integral_Ioi_zero]
    exact setIntegral_congr_ae measurableSet_Ioi (hx.mono fun t ht _ ↦ by rw [ht])
  filter_upwards [coeFn_temperedIntegralLeftInfLp hs1' hlam (temperedDerivLeftInfLp 1 lam u),
    hconv_ae] with x hx1 hx2
  rw [hx1, hx2, temperedIntegralLeftInf_def]
  have heq : (fun y : ℝ ↦ (((x - y) ^ ((1 - s) - 1) * Real.exp (-(lam * (x - y)))) /
        Real.Gamma (1 - s)) • (d y : ℂ)) =
      fun y : ℝ ↦ (((Real.exp (-lam * x) / Real.Gamma (1 - s)) *
        ((x - y) ^ (-s) * (Real.exp (lam * y) * d y)) : ℝ) : ℂ) := by
    ext y
    rw [Complex.real_smul, show (1 - s) - 1 = -s by ring,
      show -(lam * (x - y)) = -lam * x + lam * y by ring, Real.exp_add]
    push_cast; ring
  rw [heq, integral_ofReal_complex, integral_const_mul]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided tempered fractional derivative of $\phi^\ast$
($0 < s < 1$). -/
theorem temperedDerivLeftInfLp_phiStarLp {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam) :
    (⇑(temperedDerivLeftInfLp s lam (phiStarLp hlam)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if x ≤ 0 then (((2 * lam) ^ s * Real.exp (lam * x) : ℝ) : ℂ)
        else (((2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s : ℝ) : ℂ) := by
  have hu := memTemperedSobolev_phiStarLp (s := 1) (by norm_num) hlam
  have hd_real : (⇑(temperedDerivLeftInfLp 1 lam (phiStarLp hlam)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((if t < 0 then 2 * lam * Real.exp (lam * t) else 0 : ℝ) : ℂ) := by
    filter_upwards [temperedDerivLeftInfLp_one_phiStarLp hlam] with t ht
    rw [ht]; split_ifs <;> simp
  filter_upwards [temperedDerivLeftInfLp_eq_left_integral hs0 hs1 hlam hu hd_real] with x hx
  rw [hx]
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have h2lam : 0 < 2 * lam := by positivity
  have hGne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos hs1').ne'
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
    have hsplit : ∫ t in Iio x, (x - t) ^ (-s) *
          (Real.exp (lam * t) * if t < 0 then 2 * lam * Real.exp (lam * t) else 0) =
        ∫ u in Ioi (0 : ℝ), u ^ (-s) * (2 * lam * Real.exp (2 * lam * (x - u))) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu0 : 0 < u
      · have hlt : x - u < x := by linarith
        have hlt0 : x - u < 0 := by linarith
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu0),
          Set.indicator_of_mem (Set.mem_Iio.mpr hlt), hlt0, ↓reduceIte, sub_sub_cancel]
        have hexp2 : Real.exp (lam * (x - u)) * Real.exp (lam * (x - u)) =
            Real.exp (2 * lam * (x - u)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc u ^ (-s) * (Real.exp (lam * (x - u)) * (2 * lam * Real.exp (lam * (x - u))))
            = u ^ (-s) * (2 * lam * (Real.exp (lam * (x - u)) * Real.exp (lam * (x - u)))) := by
              ring
          _ = u ^ (-s) * (2 * lam * Real.exp (2 * lam * (x - u))) := by rw [hexp2]
      · simp [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu0),
          Set.indicator_of_notMem (show x - u ∉ Iio x from by simp; linarith)]
    have heval : ∫ u in Ioi (0 : ℝ), u ^ (-s) * (2 * lam * Real.exp (2 * lam * (x - u))) =
        (2 * lam) * Real.exp (2 * lam * x) *
          ∫ u in Ioi (0 : ℝ), u ^ ((1 - s) - 1) * Real.exp (-(2 * lam * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show (1 - s) - 1 = -s by ring, show 2 * lam * (x - u) = 2 * lam * x + -(2 * lam * u) by
        ring, Real.exp_add]; ring
    rw [hsplit, heval, Real.integral_rpow_mul_exp_neg_mul_Ioi hs1' h2lam]
    congr 1
    have hpow : (2 * lam) * ((1 / (2 * lam)) ^ (1 - s) * Real.Gamma (1 - s)) =
        Real.Gamma (1 - s) * (2 * lam) ^ s := by
      rw [one_div, Real.inv_rpow h2lam.le, ← Real.rpow_neg h2lam.le, show -(1 - s) = s - 1 by ring]
      calc 2 * lam * ((2 * lam) ^ (s - 1) * Real.Gamma (1 - s))
          = Real.Gamma (1 - s) * ((2 * lam) ^ (s - 1) * (2 * lam) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = Real.Gamma (1 - s) * (2 * lam) ^ s := by
            rw [← Real.rpow_add h2lam, sub_add_cancel]
    have hexp : Real.exp (-lam * x) * Real.exp (2 * lam * x) = Real.exp (lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (-lam * x) / Real.Gamma (1 - s)) *
          ((2 * lam) * Real.exp (2 * lam * x) *
            ((1 / (2 * lam)) ^ (1 - s) * Real.Gamma (1 - s)))
        = (Real.exp (-lam * x) * Real.exp (2 * lam * x)) *
            ((2 * lam) * ((1 / (2 * lam)) ^ (1 - s) * Real.Gamma (1 - s))) /
            Real.Gamma (1 - s) := by ring
      _ = Real.exp (lam * x) * (Real.Gamma (1 - s) * (2 * lam) ^ s) / Real.Gamma (1 - s) := by
          rw [hexp, hpow]
      _ = (2 * lam) ^ s * Real.exp (lam * x) := by field_simp [hGne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0)]
    have hpos : 0 < x := lt_of_not_ge hx0
    have hsplit : ∫ t in Iio x, (x - t) ^ (-s) *
          (Real.exp (lam * t) * if t < 0 then 2 * lam * Real.exp (lam * t) else 0) =
        (2 * lam) * Real.exp (2 * lam * x) * ∫ u in Ioi x, Real.exp (-2 * lam * u) / u ^ s := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu_x : x < u
      · have hlt_x : x - u < x := by linarith
        have hlt_0 : x - u < 0 := by linarith
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu_x),
          Set.indicator_of_mem (Set.mem_Iio.mpr hlt_x), hlt_0, ↓reduceIte, sub_sub_cancel]
        rw [div_eq_mul_inv, ← Real.rpow_neg (hpos.trans hu_x).le]
        have hexp2 : Real.exp (lam * (x - u)) * Real.exp (lam * (x - u)) =
            Real.exp (2 * lam * x) * Real.exp (-2 * lam * u) := by
          rw [← Real.exp_add, show lam * (x - u) + lam * (x - u) = 2 * lam * x + -2 * lam * u by
            ring, Real.exp_add]
        calc u ^ (-s) * (Real.exp (lam * (x - u)) * (2 * lam * Real.exp (lam * (x - u))))
            = 2 * lam * (Real.exp (lam * (x - u)) * Real.exp (lam * (x - u))) * u ^ (-s) := by
              ring
          _ = 2 * lam * Real.exp (2 * lam * x) * (Real.exp (-2 * lam * u) * u ^ (-s)) := by
              rw [hexp2]; ring
      · by_cases h1 : x - u < x
        · have h2 : ¬ x - u < 0 := by linarith
          simp [Set.indicator_of_mem (Set.mem_Iio.mpr h1),
            Set.indicator_of_notMem (show u ∉ Ioi x from hu_x), h2]
        · simp [Set.indicator_of_notMem (show x - u ∉ Iio x from h1),
            Set.indicator_of_notMem (show u ∉ Ioi x from hu_x)]
    rw [hsplit]
    have hexp : Real.exp (-lam * x) * Real.exp (2 * lam * x) = Real.exp (lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    congr 1; calc (Real.exp (-lam * x) / Real.Gamma (1 - s)) *
          ((2 * lam) * Real.exp (2 * lam * x) * ∫ u in Ioi x, Real.exp (-2 * lam * u) / u ^ s)
        = (2 * lam * (Real.exp (-lam * x) * Real.exp (2 * lam * x)) / Real.Gamma (1 - s)) *
            ∫ u in Ioi x, Real.exp (-2 * lam * u) / u ^ s := by ring
      _ = _ := by rw [hexp]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided tempered fractional derivative of $\phi_{n_1}^-$
($0 < s < 1$). -/
theorem temperedDerivLeftInfLp_phiNegLp {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (n₁ : ℕ) :
    (⇑(temperedDerivLeftInfLp s lam (phiNegLp hlam n₁)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if x ≤ 0 then
          ((-(2 * lam) ^ (s - 1) * ((n₁ : ℝ) + 1) *
            (Polynomial.genLaguerre ℝ (s - 1) (n₁ + 1)).eval (-2 * lam * x) *
            Real.exp (lam * x) : ℝ) : ℂ)
        else ((-Real.exp (lam * x) * (((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (t - x)) *
            Real.exp (-2 * lam * t) / t ^ s : ℝ) : ℂ) := by
  have hu := memTemperedSobolev_phiNegLp (s := 1) (by norm_num) hlam n₁
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have hd_real : (⇑(temperedDerivLeftInfLp 1 lam (phiNegLp hlam n₁)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((if t < 0 then
        -((n₁ : ℝ) + 1) * genLaguerreFun 0 lam (n₁ + 1) (-t) else 0 : ℝ) : ℂ) := by
    filter_upwards [temperedDerivLeftInfLp_one_phiNegLp hlam n₁] with t ht
    rw [ht]; split_ifs <;> simp
  filter_upwards [temperedDerivLeftInfLp_eq_left_integral hs0 hs1 hlam hu hd_real] with x hx
  rw [hx]
  by_cases hx0 : x ≤ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
    have hGne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos hs1').ne'
    have hsub : ∫ t in Iio x, (x - t) ^ (-s) * (Real.exp (lam * t) *
          if t < 0 then -((n₁ : ℝ) + 1) * genLaguerreFun 0 lam (n₁ + 1) (-t) else 0) =
        (-((n₁ : ℝ) + 1) * Real.Gamma (1 - s)) * ∫ u in Ioi (-x),
          ((u - (-x)) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
            (Real.exp (-2 * lam * u) *
              (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * u)) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu_gt : -x < u
      · have htu : -u < x := neg_lt.mp hu_gt
        have ht0 : -u < 0 := htu.trans_le hx0
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu_gt),
          Set.indicator_of_mem (Set.mem_Iio.mpr htu), ht0, ↓reduceIte, neg_neg,
          genLaguerreFun_of_nonneg le_rfl]
        have hexp_u : Real.exp (lam * -u) * Real.exp (-lam * u) = Real.exp (-2 * lam * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (x - -u) ^ (-s) * (Real.exp (lam * -u) * (-((n₁ : ℝ) + 1) *
              (Real.exp (-lam * u) * (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * u))))
            = -((n₁ : ℝ) + 1) * (u - -x) ^ (-s) * (Real.exp (lam * -u) * Real.exp (-lam * u)) *
                (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * u) := by
              rw [show x - -u = u - -x by ring]; ring
          _ = -((n₁ : ℝ) + 1) * Real.Gamma (1 - s) *
                (((u - -x) ^ ((1 - s) - 1) / Real.Gamma (1 - s)) *
                  (Real.exp (-2 * lam * u) *
                    (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * u))) := by
              rw [hexp_u, show (1 - s) - 1 = -s by ring]; field_simp [hGne]
      · have htu : ¬ -u < x := fun h ↦ hu_gt (neg_lt.mp h)
        simp [Set.indicator_of_notMem (show u ∉ Ioi (-x) from hu_gt),
          Set.indicator_of_notMem (show -u ∉ Iio x from htu)]
    rw [hsub, integral_Ioi_sub_rpow_exp_neg_mul hs0 hs1 hlam 0 (n₁ + 1) (-x)]
    have hexp : Real.exp (-lam * x) * Real.exp (-2 * lam * -x) = Real.exp (lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    congr 1
    rw [show (0 : ℝ) - (1 - s) = s - 1 by ring, show 2 * lam * -x = -2 * lam * x by ring]
    calc (Real.exp (-lam * x) / Real.Gamma (1 - s)) *
          ((-((n₁ : ℝ) + 1) * Real.Gamma (1 - s)) * ((2 * lam) ^ (s - 1) *
            Real.exp (-2 * lam * -x) *
            (Polynomial.genLaguerre ℝ (s - 1) (n₁ + 1)).eval (-2 * lam * x)))
        = -(2 * lam) ^ (s - 1) * ((n₁ : ℝ) + 1) *
            (Polynomial.genLaguerre ℝ (s - 1) (n₁ + 1)).eval (-2 * lam * x) *
            (Real.exp (-lam * x) * Real.exp (-2 * lam * -x)) *
            (Real.Gamma (1 - s) / Real.Gamma (1 - s)) := by ring
      _ = _ := by rw [hexp, div_self hGne, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0)]
    have hpos : 0 < x := lt_of_not_ge hx0
    have hsplit : ∫ t in Iio x, (x - t) ^ (-s) * (Real.exp (lam * t) *
          if t < 0 then -((n₁ : ℝ) + 1) * genLaguerreFun 0 lam (n₁ + 1) (-t) else 0) =
        -((n₁ : ℝ) + 1) * Real.exp (2 * lam * x) * ∫ u in Ioi x,
          (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)) *
            Real.exp (-2 * lam * u) / u ^ s := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, ← integral_sub_left_eq_self _ volume x]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu_x : x < u
      · have hlt_x : x - u < x := by linarith
        have hlt_0 : x - u < 0 := by linarith
        simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hu_x),
          Set.indicator_of_mem (Set.mem_Iio.mpr hlt_x), hlt_0, ↓reduceIte, sub_sub_cancel,
          genLaguerreFun_of_nonneg le_rfl]
        rw [show -(x - u) = u - x by ring, show -lam * (u - x) = lam * (x - u) by ring,
          div_eq_mul_inv, ← Real.rpow_neg (hpos.trans hu_x).le]
        calc u ^ (-s) * (Real.exp (lam * (x - u)) * (-((n₁ : ℝ) + 1) *
              (Real.exp (lam * (x - u)) *
                (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)))))
            = -((n₁ : ℝ) + 1) * (Real.exp (lam * (x - u)) * Real.exp (lam * (x - u))) *
                ((Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)) * u ^ (-s)) := by
              ring
          _ = -((n₁ : ℝ) + 1) * Real.exp (2 * lam * x) *
                ((Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)) *
                  Real.exp (-2 * lam * u) * u ^ (-s)) := by
              rw [← Real.exp_add, show lam * (x - u) + lam * (x - u) =
                2 * lam * x + -2 * lam * u by ring, Real.exp_add]; ring
      · by_cases h1 : x - u < x
        · have h2 : ¬ x - u < 0 := by linarith
          simp [Set.indicator_of_mem (Set.mem_Iio.mpr h1),
            Set.indicator_of_notMem (show u ∉ Ioi x from hu_x), h2]
        · simp [Set.indicator_of_notMem (show x - u ∉ Iio x from h1),
            Set.indicator_of_notMem (show u ∉ Ioi x from hu_x)]
    rw [hsplit]
    have hexp : Real.exp (-lam * x) * Real.exp (2 * lam * x) = Real.exp (lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    congr 1; calc (Real.exp (-lam * x) / Real.Gamma (1 - s)) *
          (-((n₁ : ℝ) + 1) * Real.exp (2 * lam * x) * ∫ u in Ioi x,
            (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)) *
              Real.exp (-2 * lam * u) / u ^ s)
        = -(Real.exp (-lam * x) * Real.exp (2 * lam * x)) *
            (((n₁ : ℝ) + 1) / Real.Gamma (1 - s)) *
            ∫ u in Ioi x, (Polynomial.genLaguerre ℝ 0 (n₁ + 1)).eval (2 * lam * (u - x)) *
              Real.exp (-2 * lam * u) / u ^ s := by ring
      _ = _ := by rw [hexp]

/-- $L^2(\mathbb{R}, \mathbb{C})$ left-sided tempered fractional derivative of $\phi_{n_2}^+$
($0 < s < 1$). -/
theorem temperedDerivLeftInfLp_phiPosLp {s lam : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam)
    (n₂ : ℕ) :
    (⇑(temperedDerivLeftInfLp s lam (phiPosLp hlam n₂)) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ if 0 < x then
        (((Real.Gamma ((n₂ : ℝ) + 2) / Real.Gamma ((n₂ : ℝ) + 2 - s)) *
          x ^ (1 - s) * genLaguerreFun (1 - s) lam n₂ x : ℝ) : ℂ) else 0 := by
  have hu := memTemperedSobolev_phiPosLp (s := 1) (by norm_num) hlam n₂
  have hs1' : 0 < 1 - s := sub_pos.mpr hs1
  have h2lam : 0 < 2 * lam := by positivity
  have hd_real : (⇑(temperedDerivLeftInfLp 1 lam (phiPosLp hlam n₂)) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((if 0 < t then
        ((n₂ : ℝ) + 1) * genLaguerreFun 0 lam n₂ t else 0 : ℝ) : ℂ) := by
    filter_upwards [temperedDerivLeftInfLp_one_phiPosLp hlam n₂] with t ht
    rw [ht]; split_ifs <;> simp
  filter_upwards [temperedDerivLeftInfLp_eq_left_integral hs0 hs1 hlam hu hd_real] with x hx
  rw [hx]
  by_cases hx0 : 0 < x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx0)]
    have hGne : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos hs1').ne'
    let v : ℝ → ℝ := fun y ↦ y ^ (0 : ℝ) * (Polynomial.genLaguerre ℝ 0 n₂).eval y
    have hrl : ∫ t in Iio x, (x - t) ^ (-s) * (Real.exp (lam * t) *
          if 0 < t then ((n₂ : ℝ) + 1) * genLaguerreFun 0 lam n₂ t else 0) =
        Real.Gamma (1 - s) * ((n₂ : ℝ) + 1) *
          riemannLiouvilleIntegral (1 - s) 0 (fun t ↦ v (2 * lam * t)) x := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul,
        ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioo 0 x
      · have ht_iio : t ∈ Iio x := ht.2
        have ht0 : 0 < t := ht.1
        simp only [v, Set.indicator_of_mem ht, Set.indicator_of_mem ht_iio, ht0, ↓reduceIte,
          genLaguerreFun_of_nonneg le_rfl, Real.rpow_zero, one_mul, smul_eq_mul]
        calc (x - t) ^ (-s) * (Real.exp (lam * t) * (((n₂ : ℝ) + 1) *
              (Real.exp (-lam * t) * (Polynomial.genLaguerre ℝ 0 n₂).eval (2 * lam * t))))
            = (Real.exp (lam * t) * Real.exp (-lam * t)) *
                ((x - t) ^ (-s) * ((n₂ : ℝ) + 1) *
                  (Polynomial.genLaguerre ℝ 0 n₂).eval (2 * lam * t)) := by ring
          _ = Real.Gamma (1 - s) * ((n₂ : ℝ) + 1) *
                ((x - t) ^ ((1 - s) - 1) / Real.Gamma (1 - s) *
                  (Polynomial.genLaguerre ℝ 0 n₂).eval (2 * lam * t)) := by
              rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_mul,
                show (1 - s) - 1 = -s by ring]
              field_simp [hGne]
      · have ht_zero : (Iio x).indicator (fun t ↦ (x - t) ^ (-s) * (Real.exp (lam * t) *
            if 0 < t then ((n₂ : ℝ) + 1) * genLaguerreFun 0 lam n₂ t else 0)) t = 0 := by
          by_cases htx : t < x
          · have hnt0 : ¬ 0 < t := fun h ↦ ht ⟨h, htx⟩
            simp [Set.indicator_of_mem (Set.mem_Iio.mpr htx), hnt0]
          · simp [Set.indicator_of_notMem (show t ∉ Iio x from htx)]
        rw [Set.indicator_of_notMem ht, ht_zero]
    rw [hrl, riemannLiouvilleIntegral_comp_mul h2lam v, mul_zero, smul_eq_mul]
    dsimp only [v]
    rw [Polynomial.riemannLiouvilleIntegral_rpow_mul_genLaguerre hs1' (by norm_num : (-1 : ℝ) < 0)
      n₂ (mul_pos h2lam hx0)]
    have hn2_pos : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
    have hG_num : ((n₂ : ℝ) + 1) * Real.Gamma ((n₂ : ℝ) + 1) =
        Real.Gamma ((n₂ : ℝ) + 2) := by
      rw [← Real.Gamma_add_one hn2_pos.ne', add_assoc]; norm_num
    have hpow : (2 * lam) ^ (-(1 - s)) * (2 * lam * x) ^ (1 - s) = x ^ (1 - s) := by
      rw [Real.mul_rpow h2lam.le hx0.le, ← mul_assoc, ← Real.rpow_add h2lam,
        neg_add_cancel, Real.rpow_zero, one_mul]
    rw [genLaguerreFun_of_nonneg hs1'.le]
    congr 1
    simp only [zero_add]
    rw [show (n₂ : ℝ) + (1 - s) + 1 = (n₂ : ℝ) + 2 - s by ring]
    calc (Real.exp (-lam * x) / Real.Gamma (1 - s)) *
          (Real.Gamma (1 - s) * ((n₂ : ℝ) + 1) *
            ((2 * lam) ^ (-(1 - s)) * (Real.Gamma ((n₂ : ℝ) + 1) /
              Real.Gamma ((n₂ : ℝ) + 2 - s) * (2 * lam * x) ^ (1 - s) *
              (Polynomial.genLaguerre ℝ (1 - s) n₂).eval (2 * lam * x))))
        = (Real.Gamma (1 - s) / Real.Gamma (1 - s)) *
            (((n₂ : ℝ) + 1) * Real.Gamma ((n₂ : ℝ) + 1) / Real.Gamma ((n₂ : ℝ) + 2 - s)) *
            ((2 * lam) ^ (-(1 - s)) * (2 * lam * x) ^ (1 - s)) *
            (Real.exp (-lam * x) *
              (Polynomial.genLaguerre ℝ (1 - s) n₂).eval (2 * lam * x)) := by ring
      _ = _ := by rw [div_self hGne, one_mul, hG_num, hpow]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx0)]
    have hzero : ∫ t in Iio x, (x - t) ^ (-s) * (Real.exp (lam * t) *
          if 0 < t then ((n₂ : ℝ) + 1) * genLaguerreFun 0 lam n₂ t else 0) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t < x) ↦ ?_
      have hnt0 : ¬ 0 < t := fun h ↦ hx0 (h.trans ht)
      simp [hnt0]
    rw [hzero, mul_zero, Complex.ofReal_zero]

end Papers.arxiv_1703_04942
