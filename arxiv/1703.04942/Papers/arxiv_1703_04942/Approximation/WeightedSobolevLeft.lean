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

public import Papers.arxiv_1703_04942.Approximation.WeightedSobolevLeftCoeff

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Left-Sided Generalized Laguerre Approximation Theorems (`arXiv:1703.04942`, §3.2.1)

Formalizes the repaired left-sided approximation theorems (Theorem 3.3, Eqs. `(3.21)–(3.22)`,
Section 3.2.1 `L1322–L1460`) of Chen–Shen–Wang (`arXiv:1703.04942v1`):

* Automatic origin-vanishing of `temperedPrimitiveLeft ν lam u` for $0 < \nu < 1$
  (`tendsto_temperedPrimitiveLeft_of_lt_one`).
* Exact and asymptotic $L^2_{\omega^{-\nu}}$ and weighted derivative $L^2_{\omega^k}$ error
  estimates (`thm_app_I_exact_zero`, `thm_app_I_exact_deriv`, `thm_app_I_asymptotic_zero`,
  `thm_app_I_asymptotic_deriv`, plus the unguarded $0 < \nu < 1$ specializations
  `thm_app_I_exact_zero_of_lt_one` and `thm_app_I_asymptotic_zero_of_lt_one`), and non-polynomial
  infinite-tail witness `witness_thm_app_I`.

## Main declarations

* `tendsto_temperedPrimitiveLeft_of_lt_one`, `thm_app_I_exact_zero`, `thm_app_I_exact_deriv`,
  `thm_app_I_asymptotic_zero`, `thm_app_I_asymptotic_deriv`, `thm_app_I_exact_zero_of_lt_one`,
  `thm_app_I_asymptotic_zero_of_lt_one`, `witness_thm_app_I`.

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 3.2.1 (`L1392–L1460`, Theorem 3.3, Eqs. `(3.21)–(3.22)`):
  `thm_app_I_exact_zero`, `thm_app_I_exact_deriv`, `thm_app_I_asymptotic_zero`,
  `thm_app_I_asymptotic_deriv`.

## Formalization notes

* In Theorem 3.3, Eqs. `(3.21)–(3.22)` (`L1392`), the printed statement omits the origin-vanishing
  hypothesis on `temperedPrimitiveLeft ν lam u` at $x = 0^+$ needed when $\nu \ge 1$ (`Errata.lean`:
  `erratum_thm_3_3_and_gamma_ratio`). We prove automatic vanishing for $0 < \nu < 1$
  (`tendsto_temperedPrimitiveLeft_of_lt_one`) and formalize the repaired theorem for all $\nu > 0$
  under explicit origin-vanishing and local smoothness hypotheses.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ContDiff ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_1703_04942

section LeftApproximationTheorem

/-- **Automatic Origin Vanishing for $0 < \nu < 1$**: whenever $0 < \nu < 1$, $\lambda > 0$,
`u ∈ MemANuLam ν lam m u`, and `hsmooth : LocallyTemperedSmoothLeft ν lam m u`, the tempered
fractional primitive `temperedPrimitiveLeft ν lam u` automatically vanishes at $0^+$. -/
theorem tendsto_temperedPrimitiveLeft_of_lt_one {ν lam : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hlam : 0 < lam) {m : ℕ} {u : ℝ → ℝ} (hu : MemANuLam ν lam m u)
    (hsmooth : LocallyTemperedSmoothLeft ν lam m u) :
    ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0) := by
  have hfl : ⌊ν⌋₊ = 0 := Nat.floor_eq_zero.mpr hν1
  intro r hr
  have hr0 : r = 0 := by omega
  subst hr0
  rw [iteratedDeriv_zero]
  set H : ℝ → ℝ := temperedPrimitiveLeft ν lam u
  have hH_cd : ∀ x > 0, ContDiffAt ℝ 1 H x := fun x hx ↦ by
    simpa only [Nat.cast_zero, add_zero, hfl, zero_add, Nat.cast_one, H,
      temperedPrimitiveLeft_def] using
      (locallyTemperedSmoothLeft_iff.mp hsmooth 0 (Nat.zero_le m) x hx).2
  let g : ℝ → ℝ := fun t ↦ temperedDerivLeft (⌊ν + (0 : ℝ)⌋₊ + 1) (ν + (0 : ℝ)) lam 0 u t
  have hg_mem : MemLp g 2 (laguerreWeight 0) := by
    simpa only [Nat.cast_zero] using hu.memDeriv 0 (Nat.zero_le m)
  have hg_sq : IntegrableOn (fun t : ℝ ↦ g t ^ 2) (Ioi 0) := by
    have hm := (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
    rw [laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity 0).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
    refine IntegrableOn.congr_fun ⟨hm.1, hm.2⟩ (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ t), laguerreWeightDensity_apply,
      ite_eq_left ht, Real.rpow_zero, mul_one, Real.norm_eq_abs, sq_abs]
  have hH_deriv : ∀ x > 0, HasDerivAt H (Real.exp (lam * x) * g x) x := fun x hx ↦ by
    have hd : HasDerivAt H (iteratedDeriv 1 H x) x := by
      rw [iteratedDeriv_one]
      exact ((hH_cd x hx).differentiableAt (by norm_num)).hasDerivAt
    refine hd.congr_deriv ?_
    have h1 : g x = Real.exp (-(lam * x)) * iteratedDeriv 1 H x := by
      simp only [g, temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def,
        add_zero, hfl, zero_add, Nat.cast_one, H, temperedPrimitiveLeft_def]
    rw [h1, ← mul_assoc, ← Real.exp_add, show lam * x + -(lam * x) = 0 by ring,
      Real.exp_zero, one_mul]
  have hH'_int : IntegrableOn (fun t ↦ Real.exp (lam * t) * g t) (Set.Ioo 0 1) := by
    have hm_on : AEStronglyMeasurable (fun t ↦ Real.exp (lam * t) * g t)
        (volume.restrict (Set.Ioo 0 1)) := by
      have hcd_on : ContDiffOn ℝ 1 H (Ioi 0) := fun x hx ↦ (hH_cd x hx).contDiffWithinAt
      have hcont : ContinuousOn (deriv H) (Ioi 0) :=
        (ContDiffOn.continuousOn_derivWithin hcd_on isOpen_Ioi.uniqueDiffOn
          (by norm_num)).congr fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioi hx).symm
      exact (hcont.aestronglyMeasurable measurableSet_Ioi).mono_measure
        (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl) |>.congr
        ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦ (hH_deriv t ht.1).deriv))
    refine (((hg_sq.mono_set Set.Ioo_subset_Ioi_self).div_const 2).add
      (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioo_lt_top.ne))).const_mul
        (Real.exp lam) |>.mono' hm_on ((ae_restrict_iff' measurableSet_Ioo).mpr
        (.of_forall fun t ht ↦ ?_))
    have hsq : |g t| ≤ g t ^ 2 / 2 + 1 / 2 := by nlinarith [sq_nonneg (|g t| - 1), sq_abs (g t)]
    have hexp : Real.exp (lam * t) ≤ Real.exp lam :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hlam.le])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul hexp hsq (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
      rw [Pi.add_apply])
  let L : ℝ := H 1 - ∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (lam * t) * g t
  have hlimL : Tendsto H (𝓝[>] 0) (𝓝 L) := by
    have h_ev : H =ᶠ[𝓝[>] 0] fun x : ℝ ↦ H 1 - ∫ t in x..(1 : ℝ), Real.exp (lam * t) * g t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x (hx : x ∈ Set.Ioo 0 1)
      have hint_x1 : IntervalIntegrable (fun t ↦ Real.exp (lam * t) * g t) volume x 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le).mpr
          (hH'_int.mono_set fun _ ht ↦ ⟨hx.1.trans ht.1, ht.2⟩)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1)
        (fun t ht ↦ hH_deriv t (lt_of_lt_of_le hx.1 (Set.uIcc_of_le hx.2.le ▸ ht).1)) hint_x1
      linarith
    have hint_lim : Tendsto (fun x : ℝ ↦ ∫ t in x..(1 : ℝ), Real.exp (lam * t) * g t) (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (lam * t) * g t)) := by
      have hind_lim : Tendsto (fun x : ℝ ↦ ∫ t in Set.Ioo (0 : ℝ) 1,
            (Set.Ioo x 1).indicator (fun t ↦ Real.exp (lam * t) * g t) t) (𝓝[>] 0)
          (𝓝 (∫ t in Set.Ioo (0 : ℝ) 1, Real.exp (lam * t) * g t)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun t ↦ ‖Real.exp (lam * t) * g t‖)
          (Eventually.mono (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) fun x _ ↦
            hH'_int.aestronglyMeasurable.indicator measurableSet_Ioo)
          (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
          hH'_int.norm ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine .of_forall fun t (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ?_
        have h_ev_t : ∀ᶠ x in 𝓝[>] 0,
            (Set.Ioo x 1).indicator (fun s ↦ Real.exp (lam * s) * g s) t =
              Real.exp (lam * t) * g t := by
          filter_upwards [Ioo_mem_nhdsGT ht.1] with x (hx : x ∈ Set.Ioo 0 t)
          simp [Set.indicator, hx.2, ht.2]
        exact tendsto_const_nhds.congr' (h_ev_t.mono fun _ h ↦ h.symm)
      refine hind_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x (hx : x ∈ Set.Ioo 0 1)
      rw [intervalIntegral.integral_of_le hx.2.le, integral_Ioc_eq_integral_Ioo,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases htx : x < t
      · by_cases ht1 : t < 1
        · simp [Set.indicator_of_mem, hx.1.trans htx, htx, ht1]
        · simp [Set.indicator_of_notMem, ht1]
      · simp [Set.indicator_of_notMem, htx]
    exact (tendsto_const_nhds.sub hint_lim).congr' h_ev.symm
  suffices hL : L = 0 by simpa [hL] using hlimL
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlimL (|L| / 2)
    (half_pos (abs_pos.mpr hne))
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let u_sm : ℝ → ℝ := fun t ↦ if 0 < t then (hu.memBase.aestronglyMeasurable.mk u) t else 0
  have hu_sm : StronglyMeasurable u_sm :=
    StronglyMeasurable.ite measurableSet_Ioi
      hu.memBase.aestronglyMeasurable.stronglyMeasurable_mk stronglyMeasurable_const
  have hu_ae : u =ᵐ[μ₀] u_sm := by
    rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-ν)]
    filter_upwards [hu.memBase.aestronglyMeasurable.ae_eq_mk,
      ae_pos_laguerreWeight (-ν)] with t ht ht0
    rw [ht]; simp [u_sm, ht0]
  have hu_A_sq : IntegrableOn (fun t : ℝ ↦ (u_sm t * t ^ (-ν / 2)) ^ 2) (Ioi 0) := by
    have hm := (memLp_two_iff_integrable_sq_norm hu.memBase.aestronglyMeasurable).mp hu.memBase
    rw [laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity (-ν)).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hm
    refine IntegrableOn.congr_fun_ae ⟨hm.1, hm.2⟩ ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) ↦ ht),
      hu_ae] with t ht htu
    rw [← htu, ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ t),
      laguerreWeightDensity_apply, ite_eq_left ht, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Real.rpow_natCast (t ^ (-ν / 2)) 2, ← Real.rpow_mul ht.le,
      show -ν / 2 * ((2 : ℕ) : ℝ) = -ν by push_cast; ring]
  set M_u : ℝ := ∫ t in Ioi (0 : ℝ), (u_sm t * t ^ (-ν / 2)) ^ 2
  have hMu_nn : 0 ≤ M_u := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have h_id_bound : ∀ x : ℝ, 0 < x → x < min δ 1 →
      (|L| / (2 * Real.Gamma (ν + 1))) * x ^ ν ≤
        (M_u / 2 + Real.exp (2 * lam) / (2 * (ν + 1))) * x ^ ((ν + 1) / 2) := by
    intro x hx hx_lt
    have hx1 : x < 1 := hx_lt.trans_le (min_le_right _ _)
    have hxδ : x < δ := hx_lt.trans_le (min_le_left _ _)
    let μ_x : Measure ℝ := volume.restrict (Set.Ioo 0 x)
    let K₁ : ℝ → ℝ → ℝ := fun t y ↦ if t < y then
      ((x - y) ^ (ν - 1) / Real.Gamma ν) *
        (((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)) * (Real.exp (lam * t) * u_sm t)) else 0
    have hK₁_sm : StronglyMeasurable (Function.uncurry K₁) := by
      refine StronglyMeasurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_
        stronglyMeasurable_const
      have h1 : Measurable (fun p : ℝ × ℝ ↦ (x - p.2) ^ (ν - 1) / Real.Gamma ν) :=
        ((measurable_const.sub measurable_snd).pow_const _).div_const _
      have h2 : Measurable (fun p : ℝ × ℝ ↦
          ((p.2 - p.1) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)) *
            (Real.exp (lam * p.1) * u_sm p.1)) :=
        ((((measurable_snd.sub measurable_fst).pow_const _).div_const _).mul
          (((measurable_const.mul measurable_fst).exp).mul
            (hu_sm.measurable.comp measurable_fst)))
      exact (h1.mul h2).stronglyMeasurable
    have hu_ioc_int : IntegrableOn (fun t : ℝ ↦ Real.exp (lam * t) * |u_sm t|) (Set.Ioo 0 x) := by
      have hm : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (lam * t) * |u_sm t|) μ_x :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          (continuous_abs.measurable.comp hu_sm.measurable)).aestronglyMeasurable
      have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp lam *
          (((u_sm t * t ^ (-ν / 2)) ^ 2 + t ^ ν) / 2)) (Set.Ioo 0 x) := by
        have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ ν) (Set.Ioo 0 x) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact ((hu_A_sq.mono_set Set.Ioo_subset_Ioi_self).add ht_int).div_const 2 |>.const_mul _
      refine hdom.mono' hm ((ae_restrict_iff' measurableSet_Ioo).mpr
        (.of_forall fun t (ht : t ∈ Set.Ioo 0 x) ↦ ?_))
      have hpow : t ^ (-ν / 2) * t ^ (ν / 2) = 1 := by
        rw [← Real.rpow_add ht.1, show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero]
      have hsq2 : (t ^ (ν / 2)) ^ 2 = t ^ ν := by
        rw [← Real.rpow_natCast (t ^ (ν / 2)) 2, ← Real.rpow_mul ht.1.le,
          show ν / 2 * ((2 : ℕ) : ℝ) = ν by push_cast; ring]
      have hle1 : |u_sm t| ≤ ((u_sm t * t ^ (-ν / 2)) ^ 2 + t ^ ν) / 2 := by
        have h1 : |u_sm t| = |u_sm t * t ^ (-ν / 2)| * t ^ (ν / 2) := by
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _), mul_assoc, hpow, mul_one]
        rw [h1, ← hsq2]
        nlinarith [sq_nonneg (|u_sm t * t ^ (-ν / 2)| - t ^ (ν / 2)),
          sq_abs (u_sm t * t ^ (-ν / 2))]
      have hexp : Real.exp (lam * t) ≤ Real.exp lam :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2, hx1, hlam.le])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
      exact mul_le_mul hexp hle1 (abs_nonneg _) (Real.exp_pos _).le
    have hK₁_int : Integrable (Function.uncurry K₁) (μ_x.prod μ_x) := by
      refine ⟨hK₁_sm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hK₁_sm.measurable.eNorm.aemeasurable]
      have h_inner : ∀ t ∈ Set.Ioo (0 : ℝ) x,
          (∫⁻ y in Set.Ioo (0 : ℝ) x, ‖K₁ t y‖ₑ) =
            ENNReal.ofReal (Real.exp (lam * t)) * ‖u_sm t‖ₑ := fun t ht ↦ by
        have h_eq : (∫⁻ y in Set.Ioo (0 : ℝ) x, ‖K₁ t y‖ₑ) =
            (ENNReal.ofReal (Real.exp (lam * t)) * ‖u_sm t‖ₑ) *
              ∫⁻ y in Set.Ioo t x, ENNReal.ofReal (((x - y) ^ (ν - 1) / Real.Gamma ν) *
                ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν))) := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
            ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) measurableSet_Ioo)]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy0 : y ∈ Set.Ioo (0 : ℝ) x
          · by_cases hty : t < y
            · rw [indicator_of_mem hy0, indicator_of_mem (Set.mem_Ioo.mpr ⟨hty, hy0.2⟩)]
              dsimp only [K₁]
              rw [ite_eq_left hty, eNorm_mul, eNorm_mul,
                Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hy0.2).le _)
                  (Real.Gamma_pos_of_pos hν0).le),
                Real.eNorm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hty).le _)
                  (Real.Gamma_pos_of_pos h1ν).le),
                eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos _).le,
                ← mul_assoc (ENNReal.ofReal ((x - y) ^ (ν - 1) / Real.Gamma ν)),
                ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hy0.2).le _)
                  (Real.Gamma_pos_of_pos hν0).le)]; ring
            · rw [indicator_of_mem hy0,
                indicator_of_notMem (show y ∉ Set.Ioo t x from fun h ↦ hty h.1), mul_zero]
              dsimp only [K₁]; rw [ite_eq_right hty, eNorm_zero]
          · rw [indicator_of_notMem hy0,
              indicator_of_notMem (show y ∉ Set.Ioo t x from fun h ↦ hy0 ⟨ht.1.trans h.1, h.2⟩),
              mul_zero]
        have hint_beta : RiemannLiouvilleIntegrable ν t (fun y ↦ (y - t) ^ (-ν)) x :=
          riemannLiouvilleIntegrable_sub_rpow hν0 (by linarith : -1 < -ν) t x
        have heval_beta : (∫⁻ y in Set.Ioo t x, ENNReal.ofReal (((x - y) ^ (ν - 1) / Real.Gamma ν) *
              ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)))) = 1 := by
          have h_sc : (∫⁻ y in Set.Ioo t x, ENNReal.ofReal (((x - y) ^ (ν - 1) / Real.Gamma ν) *
                ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)))) =
              ENNReal.ofReal (Real.Gamma (1 - ν))⁻¹ *
                ∫⁻ y in Set.Ioo t x, ENNReal.ofReal
                  (((x - y) ^ (ν - 1) / Real.Gamma ν) • (y - t) ^ (-ν)) := by
            rw [← lintegral_const_mul _ (by fun_prop)]
            refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
            rw [smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos h1ν).le)]
            congr 1; rw [show (1 - ν) - 1 = -ν by ring]; ring
          rw [h_sc, ← ofReal_integral_eq_lintegral_ofReal
            (riemannLiouvilleIntegrable_iff.mp hint_beta)
            ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun y hy ↦ mul_nonneg
              (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
                (Real.Gamma_pos_of_pos hν0).le)
              (Real.rpow_nonneg (sub_pos.mpr hy.1).le _)))]
          have hrl := riemannLiouvilleIntegral_sub_rpow hν0 (by linarith : -1 < -ν) ht.2
          rw [riemannLiouvilleIntegral_def] at hrl
          rw [hrl, show -ν + 1 = 1 - ν by ring, show ν + -ν + 1 = 1 by ring,
            show ν + -ν = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.Gamma_pos_of_pos h1ν).le),
            inv_mul_cancel₀ (Real.Gamma_pos_of_pos h1ν).ne', ENNReal.ofReal_one]
        rw [h_eq, heval_beta, mul_one]
      refine (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun t ht ↦
        (h_inner t ht).le)).trans_lt ?_
      have heq_f : (∫⁻ t in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (Real.exp (lam * t)) * ‖u_sm t‖ₑ) =
          ∫⁻ t in Set.Ioo (0 : ℝ) x, ‖Real.exp (lam * t) * |u_sm t|‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [eNorm_mul, Real.eNorm_of_nonneg (Real.exp_pos _).le]; congr 1
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
      rw [heq_f]
      exact hu_ioc_int.hasFiniteIntegral
    have hK₁_left : (∫ y in Set.Ioo (0 : ℝ) x, ∫ t in Set.Ioo (0 : ℝ) x, K₁ t y) =
        ∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y (hy : y ∈ Set.Ioo 0 x) ↦ ?_
      have hu_ae_y : (fun t ↦ ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)) *
            (Real.exp (lam * t) * u t)) =ᵐ[volume.restrict (Set.Ioo 0 y)]
          fun t ↦ ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)) *
            (Real.exp (lam * t) * u_sm t) := by
        filter_upwards [ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioi_self le_rfl) hu_ae]
          with t ht
        rw [ht]
      have hHy : H y = ∫ t in Set.Ioo (0 : ℝ) y,
          ((y - t) ^ ((1 - ν) - 1) / Real.Gamma (1 - ν)) * (Real.exp (lam * t) * u_sm t) := by
        rw [show H y = riemannLiouvilleIntegral (1 - ν) 0 (fun t ↦ Real.exp (lam * t) * u t) y by
            simp only [H, temperedPrimitiveLeft_def, hfl, zero_add, Nat.cast_one],
          riemannLiouvilleIntegral_def]
        simp_rw [smul_eq_mul]
        exact integral_congr_ae hu_ae_y
      rw [hHy, ← integral_const_mul, ← integral_indicator measurableSet_Ioo,
        ← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht0 : t ∈ Set.Ioo (0 : ℝ) x
      · by_cases hty : t < y
        · rw [indicator_of_mem ht0, indicator_of_mem (Set.mem_Ioo.mpr ⟨ht0.1, hty⟩)]
          dsimp only [K₁]; rw [ite_eq_left hty]
        · rw [indicator_of_mem ht0,
            indicator_of_notMem (show t ∉ Set.Ioo 0 y from fun h ↦ hty h.2)]
          dsimp only [K₁]; rw [ite_eq_right hty]
      · rw [indicator_of_notMem ht0,
          indicator_of_notMem (show t ∉ Set.Ioo 0 y from fun h ↦ ht0 ⟨h.1, h.2.trans hy.2⟩)]
    have hK₁_right : (∫ t in Set.Ioo (0 : ℝ) x, ∫ y in Set.Ioo (0 : ℝ) x, K₁ t y) =
        ∫ t in Set.Ioo (0 : ℝ) x, Real.exp (lam * t) * u_sm t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t (ht : t ∈ Set.Ioo 0 x) ↦ ?_
      have hcongr_y : (Set.Ioo (0 : ℝ) x).indicator (fun y ↦ K₁ t y) =
          (Set.Ioo t x).indicator (fun y ↦ ((Real.exp (lam * t) * u_sm t) / Real.Gamma (1 - ν)) *
            (((x - y) ^ (ν - 1) / Real.Gamma ν) * (y - t) ^ (-ν))) := by
        ext y
        by_cases hy0 : y ∈ Set.Ioo (0 : ℝ) x
        · by_cases hty : t < y
          · rw [indicator_of_mem hy0, indicator_of_mem (Set.mem_Ioo.mpr ⟨hty, hy0.2⟩)]
            dsimp only [K₁]; rw [ite_eq_left hty, show (1 - ν) - 1 = -ν by ring]; ring
          · rw [indicator_of_mem hy0,
              indicator_of_notMem (show y ∉ Set.Ioo t x from fun h ↦ hty h.1)]
            dsimp only [K₁]; rw [ite_eq_right hty]
        · rw [indicator_of_notMem hy0,
            indicator_of_notMem (show y ∉ Set.Ioo t x from fun h ↦ hy0 ⟨ht.1.trans h.1, h.2⟩)]
      rw [← integral_indicator measurableSet_Ioo, hcongr_y, integral_indicator measurableSet_Ioo,
        integral_const_mul]
      have hrl := riemannLiouvilleIntegral_sub_rpow hν0 (by linarith : -1 < -ν) ht.2
      rw [riemannLiouvilleIntegral_def] at hrl
      simp_rw [smul_eq_mul] at hrl
      rw [hrl, show -ν + 1 = 1 - ν by ring, show ν + -ν + 1 = 1 by ring,
        show ν + -ν = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
        div_mul_cancel₀ _ (Real.Gamma_pos_of_pos h1ν).ne']
    have h_fub : ∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y =
        ∫ t in Set.Ioo (0 : ℝ) x, Real.exp (lam * t) * u_sm t := by
      rw [← hK₁_left, ← integral_integral_swap hK₁_int, hK₁_right]
    have h_rhs : |∫ t in Set.Ioo (0 : ℝ) x, Real.exp (lam * t) * u_sm t| ≤
        (M_u / 2 + Real.exp (2 * lam) / (2 * (ν + 1))) * x ^ ((ν + 1) / 2) := by
      set ε : ℝ := x ^ ((ν + 1) / 2)
      have hε_pos : 0 < ε := Real.rpow_pos_of_pos hx _
      have hε_sq : ε ^ 2 = x ^ (ν + 1) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hx.le,
          show (ν + 1) / 2 * ((2 : ℕ) : ℝ) = ν + 1 by push_cast; ring]
      have hint_dom : IntegrableOn (fun t : ℝ ↦ (ε / 2) * (u_sm t * t ^ (-ν / 2)) ^ 2 +
          (1 / (2 * ε)) * (Real.exp (2 * lam) * t ^ ν)) (Set.Ioo 0 x) := by
        have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ ν) (Set.Ioo 0 x) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact ((hu_A_sq.mono_set Set.Ioo_subset_Ioi_self).const_mul _).add
          ((ht_int.const_mul _).const_mul _)
      have hint_f : IntegrableOn (fun t : ℝ ↦ Real.exp (lam * t) * u_sm t) (Set.Ioo 0 x) :=
        hu_ioc_int.mono' (((Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable.mul
            hu_sm.measurable).aestronglyMeasurable)
          (.of_forall fun t ↦ by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), le_refl])
      have h_le_int : |∫ t in Set.Ioo (0 : ℝ) x, Real.exp (lam * t) * u_sm t| ≤
          ∫ t in Set.Ioo (0 : ℝ) x, (ε / 2) * (u_sm t * t ^ (-ν / 2)) ^ 2 +
            (1 / (2 * ε)) * (Real.exp (2 * lam) * t ^ ν) := by
        refine (abs_integral_le_integral_abs).trans
          (setIntegral_mono_on hint_f.abs hint_dom measurableSet_Ioo fun t ht ↦ ?_)
        have hpow : t ^ (-ν / 2) * t ^ (ν / 2) = 1 := by
          rw [← Real.rpow_add ht.1, show -ν / 2 + ν / 2 = 0 by ring, Real.rpow_zero]
        have h_prod : |Real.exp (lam * t) * u_sm t| =
            |u_sm t * t ^ (-ν / 2)| * (Real.exp (lam * t) * t ^ (ν / 2)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
            abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
          calc Real.exp (lam * t) * |u_sm t|
              = |u_sm t| * (t ^ (-ν / 2) * t ^ (ν / 2)) * Real.exp (lam * t) := by
                  rw [hpow, mul_one, mul_comm]
            _ = |u_sm t| * t ^ (-ν / 2) * (Real.exp (lam * t) * t ^ (ν / 2)) := by ring
        have h_young : |u_sm t * t ^ (-ν / 2)| * (Real.exp (lam * t) * t ^ (ν / 2)) ≤
            (ε / 2) * (u_sm t * t ^ (-ν / 2)) ^ 2 +
              (1 / (2 * ε)) * (Real.exp (lam * t) * t ^ (ν / 2)) ^ 2 := by
          have hsq : 0 ≤ (ε * |u_sm t * t ^ (-ν / 2)| - Real.exp (lam * t) * t ^ (ν / 2)) ^ 2 :=
            sq_nonneg _
          rw [sub_sq, mul_pow, sq_abs] at hsq
          have hpos2 : 0 < 2 * ε := by positivity
          have hdiv := div_le_div_of_nonneg_right (show 2 * ε * (|u_sm t * t ^ (-ν / 2)| *
              (Real.exp (lam * t) * t ^ (ν / 2))) ≤ ε ^ 2 * (u_sm t * t ^ (-ν / 2)) ^ 2 +
              (Real.exp (lam * t) * t ^ (ν / 2)) ^ 2 by linarith) hpos2.le
          field_simp [hε_pos.ne'] at hdiv ⊢
          linarith
        have h_B_le : (Real.exp (lam * t) * t ^ (ν / 2)) ^ 2 ≤ Real.exp (2 * lam) * t ^ ν := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast (t ^ (ν / 2)) 2,
            ← Real.rpow_mul ht.1.le, show ν / 2 * ((2 : ℕ) : ℝ) = ν by push_cast; ring]
          have hexp_le : (2 : ℕ) * (lam * t) ≤ 2 * lam := by
            push_cast; nlinarith [ht.2, hx1, hlam.le]
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le)
            (Real.rpow_nonneg ht.1.le _)
        exact h_prod.le.trans (h_young.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h_B_le (by positivity : 0 ≤ 1 / (2 * ε)))))
      have h_eval : ∫ t in Set.Ioo (0 : ℝ) x, (ε / 2) * (u_sm t * t ^ (-ν / 2)) ^ 2 +
          (1 / (2 * ε)) * (Real.exp (2 * lam) * t ^ ν) ≤
          (M_u / 2 + Real.exp (2 * lam) / (2 * (ν + 1))) * ε := by
        have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ ν) (Set.Ioo 0 x) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rw [integral_add ((hu_A_sq.mono_set Set.Ioo_subset_Ioi_self).const_mul _)
            ((ht_int.const_mul _).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
        have h1 : ∫ t in Set.Ioo (0 : ℝ) x, (u_sm t * t ^ (-ν / 2)) ^ 2 ≤ M_u :=
          setIntegral_mono_set hu_A_sq (.of_forall fun _ ↦ sq_nonneg _)
            Set.Ioo_subset_Ioi_self.eventuallySubset
        have h2 : ∫ t in Set.Ioo (0 : ℝ) x, t ^ ν = x ^ (ν + 1) / (ν + 1) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
            integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
        rw [h2]
        have h2' : (1 / (2 * ε)) * (Real.exp (2 * lam) * (x ^ (ν + 1) / (ν + 1))) =
            (Real.exp (2 * lam) / (2 * (ν + 1))) * ε := by
          rw [← hε_sq, sq]; field_simp [hε_pos.ne']
        rw [h2']
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 2)]
      exact h_le_int.trans h_eval
    have h_lhs : (|L| / (2 * Real.Gamma (ν + 1))) * x ^ ν ≤
        |∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y| := by
      have hint_K : IntegrableOn (fun y : ℝ ↦ (x - y) ^ (ν - 1) / Real.Gamma ν) (Set.Ioo 0 x) := by
        simpa only [mul_one, smul_eq_mul, sub_zero, Real.rpow_zero] using
          riemannLiouvilleIntegrable_iff.mp
            (riemannLiouvilleIntegrable_sub_rpow hν0 (by norm_num : (-1 : ℝ) < 0) 0 x)
      have h_eq_L : ∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * L =
          L * (x ^ ν / Real.Gamma (ν + 1)) := by
        rw [integral_mul_const, mul_comm L]
        congr 1
        have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) (β := (0 : ℝ)) hν0
          (by norm_num : (-1 : ℝ) < 0) hx
        rw [riemannLiouvilleIntegral_def] at hrl
        simp only [smul_eq_mul, sub_zero, Real.rpow_zero, mul_one, Real.Gamma_one,
          zero_add] at hrl
        rw [hrl]; ring
      have hH_ioc : IntegrableOn (fun y : ℝ ↦ ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y)
          (Set.Ioo 0 x) := by
        have hcont_K : ContinuousOn (fun y : ℝ ↦ (x - y) ^ (ν - 1) / Real.Gamma ν)
            (Set.Ioo 0 x) :=
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun y (hy : y ∈ Set.Ioo 0 x) ↦ Or.inl (sub_pos.mpr hy.2).ne').div_const _
        have hcont_H : ContinuousOn H (Set.Ioo 0 x) := fun y hy ↦
          (hH_cd y hy.1).continuousAt.continuousWithinAt
        refine (hint_K.const_mul (|L| + |L| / 2)).mono'
          ((hcont_K.mul hcont_H).aestronglyMeasurable measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun y hy ↦ ?_))
        have hyδ : dist y 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2.trans hxδ
        have hdist := hδ_ball hy.1 hyδ
        rw [Real.dist_eq] at hdist
        have hHy_bd : |H y| ≤ |L| + |L| / 2 := by
          have := abs_sub_abs_le_abs_sub (H y) L; linarith
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
            (Real.Gamma_pos_of_pos hν0).le), mul_comm]
        exact mul_le_mul_of_nonneg_right hHy_bd (div_nonneg
          (Real.rpow_nonneg (sub_pos.mpr hy.2).le _) (Real.Gamma_pos_of_pos hν0).le)
      have hdiff_le : |∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * (H y - L)| ≤
          (|L| / 2) * (x ^ ν / Real.Gamma (ν + 1)) := by
        refine abs_integral_le_integral_abs.trans ?_
        have hdom_L : IntegrableOn (fun y : ℝ ↦ ((x - y) ^ (ν - 1) / Real.Gamma ν) * (|L| / 2))
            (Set.Ioo 0 x) := hint_K.mul_const _
        have hsub_int : IntegrableOn (fun y : ℝ ↦ ((x - y) ^ (ν - 1) / Real.Gamma ν) * (H y - L))
            (Set.Ioo 0 x) :=
          IntegrableOn.congr_fun (hH_ioc.sub (hint_K.mul_const L))
            (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
        refine (setIntegral_mono_on hsub_int.abs hdom_L measurableSet_Ioo fun y hy ↦ ?_).trans_eq ?_
        · have hyδ : dist y 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2.trans hxδ
          have hdist := hδ_ball hy.1 hyδ
          rw [Real.dist_eq] at hdist
          rw [abs_mul, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hy.2).le _)
            (Real.Gamma_pos_of_pos hν0).le)]
          exact mul_le_mul_of_nonneg_left hdist.le (div_nonneg
            (Real.rpow_nonneg (sub_pos.mpr hy.2).le _) (Real.Gamma_pos_of_pos hν0).le)
        · rw [integral_mul_const]
          have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) (β := (0 : ℝ)) hν0
            (by norm_num : (-1 : ℝ) < 0) hx
          simp only [riemannLiouvilleIntegral_def, smul_eq_mul, sub_zero, Real.rpow_zero, mul_one,
            Real.Gamma_one, zero_add] at hrl
          rw [hrl]; ring
      have hsplit : (∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * L) -
          (∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y) =
          -(∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * (H y - L)) := by
        rw [← integral_sub (hint_K.mul_const L) hH_ioc, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by ring
      have htri := abs_sub_abs_le_abs_sub
        (∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * L)
        (∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y)
      rw [hsplit, abs_neg, h_eq_L, abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hx ν)
        (Real.Gamma_pos_of_pos (by linarith)))] at htri
      calc (|L| / (2 * Real.Gamma (ν + 1))) * x ^ ν
          = |L| * (x ^ ν / Real.Gamma (ν + 1)) - (|L| / 2) * (x ^ ν / Real.Gamma (ν + 1)) := by
            ring
        _ ≤ |∫ y in Set.Ioo (0 : ℝ) x, ((x - y) ^ (ν - 1) / Real.Gamma ν) * H y| := by linarith
    exact h_lhs.trans ((h_fub ▸ h_rhs))
  set m_x : ℝ := min δ 1 / 2
  have hm_x_pos : 0 < m_x := by dsimp [m_x]; positivity
  have h_seq : ∀ n : ℕ, |L| / (2 * Real.Gamma (ν + 1)) ≤
      (M_u / 2 + Real.exp (2 * lam) / (2 * (ν + 1))) * (m_x / ((n : ℝ) + 1)) ^ ((1 - ν) / 2) :=
    fun n ↦ by
      set x : ℝ := m_x / ((n : ℝ) + 1)
      have hx_pos : 0 < x := div_pos hm_x_pos (by positivity)
      have hx_lt : x < min δ 1 := by
        calc x ≤ m_x := div_le_self hm_x_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ < min δ 1 := half_lt_self (lt_min hδ_pos zero_lt_one)
      have hb := h_id_bound x hx_pos hx_lt
      have hpow_div : x ^ ((ν + 1) / 2) = x ^ ν * x ^ ((1 - ν) / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [hpow_div] at hb
      have hxp_pos : 0 < x ^ ν := Real.rpow_pos_of_pos hx_pos ν
      nlinarith
  have h_lim_0 : Tendsto (fun n : ℕ ↦ (M_u / 2 + Real.exp (2 * lam) / (2 * (ν + 1))) *
      (m_x / ((n : ℝ) + 1)) ^ ((1 - ν) / 2)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ m_x / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := m_x)).mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    have ht2 := (Real.continuousAt_rpow_const 0 ((1 - ν) / 2)
      (Or.inr (by linarith))).tendsto.comp ht1
    rw [Real.zero_rpow (by linarith : (1 - ν) / 2 ≠ 0)] at ht2
    simpa [mul_zero] using tendsto_const_nhds.mul ht2
  have hL_le0 : |L| / (2 * Real.Gamma (ν + 1)) ≤ 0 := ge_of_tendsto h_lim_0 (.of_forall h_seq)
  have hL_pos : 0 < |L| / (2 * Real.Gamma (ν + 1)) :=
    div_pos (abs_pos.mpr hne) (mul_pos two_pos (Real.Gamma_pos_of_pos (by linarith)))
  linarith

private lemma neg_two_mul_sq_mul (lam a b : ℝ) (k : ℕ) :
    ((-2 * lam) ^ k * a * b) ^ 2 = (b * ((2 * lam) ^ k * a)) ^ 2 := by
  have hsq : ((-2 * lam) ^ k) ^ 2 = ((2 * lam) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, show (-2 * lam : ℝ) ^ 2 = (2 * lam) ^ 2 by ring,
      ← pow_mul, mul_comm 2 k, pow_mul]
  rw [mul_pow, mul_pow, hsq, mul_comm (((2 * lam) ^ k) ^ 2), ← mul_pow]; ring

private lemma sqrt_gamma_asymptotic_le {c a b A B : ℝ} (hc : 1 < c) (hA : 0 < A) (hN : 0 < B)
    (hgam : Real.Gamma (B + a) / Real.Gamma (B + b) ≤ c ^ 2 * B ^ (a - b)) :
    Real.sqrt (A ^ (a - b) * Real.Gamma (B + a) / Real.Gamma (B + b)) ≤
      c * (A * B) ^ ((a - b) / 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _), ?_⟩
  have hsq : (c * (A * B) ^ ((a - b) / 2)) ^ 2 = c ^ 2 * (A ^ (a - b) * B ^ (a - b)) := by
    rw [mul_pow, ← Real.rpow_natCast ((A * B) ^ ((a - b) / 2)) 2, ← Real.rpow_mul (by positivity),
      show (a - b) / 2 * ((2 : ℕ) : ℝ) = a - b by push_cast; ring, Real.mul_rpow hA.le hN.le]
  rw [hsq, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hgam (Real.rpow_nonneg hA.le _)).trans_eq (by ring)

private lemma thm_app_I_tail_sq_le {ν lam : ℝ} (hlam : 0 < lam) {m N : ℕ} (hmN : m ≤ N + 1)
    (u_lp : Lp ℝ 2 (laguerreWeight (-ν))) (dm_u : Lp ℝ 2 (laguerreWeight (m : ℝ)))
    {sn : ℝ} (hsn : ‖dm_u‖ = sn)
    (hcm : ∀ n, m ≤ n → glfCoeff ℝ (m : ℝ) hlam dm_u (n - m) =
      (-2 * lam) ^ m * hnab ν ν n * glfCoeff ℝ (-ν) hlam u_lp n)
    {lhs R : ℝ} (hR_nn : 0 ≤ R) {F : ℕ → ℝ} (htail : HasSum F (lhs ^ 2))
    (hle : ∀ r : ℕ, F r ≤ R * ((glfCoeff ℝ (-ν) hlam u_lp (N + 1 + r) *
      dCoeff ν lam (N + 1 + r) m) ^ 2 * laguerreNormConst (m : ℝ) lam (N + 1 + r - m))) :
    lhs ^ 2 ≤ R * sn ^ 2 := by
  have hdm := hasSum_norm_glfCoeff_sq ℝ (m : ℝ) hlam dm_u
  rw [abs_of_nonneg (Nat.cast_nonneg m), hsn] at hdm
  have hfull : HasSum (fun r : ℕ ↦
      (glfCoeff ℝ (-ν) hlam u_lp (r + m) * dCoeff ν lam (r + m) m) ^ 2 *
        laguerreNormConst (m : ℝ) lam r) (sn ^ 2) := by
    refine hdm.congr_fun fun r ↦ ?_
    have hc := hcm (r + m) (Nat.le_add_left m r); rw [Nat.add_sub_cancel] at hc
    rw [Real.norm_eq_abs, sq_abs, hc, dCoeff_apply, neg_two_mul_sq_mul]
  have htail_rhs : HasSum (fun r : ℕ ↦
      (glfCoeff ℝ (-ν) hlam u_lp (N + 1 + r) * dCoeff ν lam (N + 1 + r) m) ^ 2 *
        laguerreNormConst (m : ℝ) lam (N + 1 + r - m))
      (sn ^ 2 - ∑ j ∈ Finset.range (N + 1 - m),
        (glfCoeff ℝ (-ν) hlam u_lp (j + m) * dCoeff ν lam (j + m) m) ^ 2 *
          laguerreNormConst (m : ℝ) lam j) :=
    ((_root_.hasSum_nat_add_iff' (N + 1 - m)).mpr hfull).congr_fun fun r ↦ by
      rw [show r + (N + 1 - m) + m = N + 1 + r by omega,
        show r + (N + 1 - m) = N + 1 + r - m by omega]
  have hS_nn : 0 ≤ ∑ j ∈ Finset.range (N + 1 - m),
      (glfCoeff ℝ (-ν) hlam u_lp (j + m) * dCoeff ν lam (j + m) m) ^ 2 *
        laguerreNormConst (m : ℝ) lam j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
      (laguerreNormConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hlam j).le
  have h1 := hasSum_le hle htail (htail_rhs.mul_left R); nlinarith

/-- **Theorem 3.3 (Repaired Left-Sided GLF Approximation Theorem — Exact $L^2_{\omega^{-\nu}}$
Estimate, Eq. (3.21), `final_submitted.tex:1392–1403`)**:
for $\lambda, \nu > 0$, $m \le N + 1$, and any `u ∈ MemANuLam ν lam m u` satisfying
`LocallyTemperedSmoothLeft ν lam m u` and origin-vanishing of `iteratedDeriv r
(temperedPrimitiveLeft ν lam u)` ($r < \lfloor \nu \rfloor_+ + 1$),
$\|\pi_N^{-\nu, \lambda} u - u\|_{\omega^{-\nu}} \le
\big(\frac{\Gamma(N + 2 - m)}{(2\lambda)^{\nu + m} \Gamma(N + 2 + \nu)}\big)^{1/2}
\|{}_0\mathrm{D}_x^{\nu + m, \lambda} u\|_{\omega^m}$. -/
theorem thm_app_I_exact_zero {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {m N : ℕ}
    (hmN : m ≤ N + 1) {u : ℝ → ℝ} (hu : MemANuLam ν lam m u)
    (hsmooth : LocallyTemperedSmoothLeft ν lam m u)
    (hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) :
    weightedL2Norm (-ν)
        (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ≤
      Real.sqrt (Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
        ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν))) *
        seminormANuLam ν lam m u := by
  have hu0 := hu.memBase; set u_lp := hu0.toLp u
  have hproj_lp : (memLp_glfProjNegFun ν lam hlam N u_lp).toLp (glfProjNegFun ν lam hlam N u_lp) =
      glfProjNeg ℝ ν hlam N u_lp :=
    Lp.ext ((memLp_glfProjNegFun ν lam hlam N u_lp).coeFn_toLp.trans
      (coeFn_glfProjNegFun ν lam hlam N u_lp))
  have hnorm_lhs : weightedL2Norm (-ν) (fun x ↦ glfProjNegFun ν lam hlam N u_lp x - u x) =
      ‖glfOrthogonalProj ℝ (-ν) hlam N u_lp - u_lp‖ := by
    rw [weightedL2Norm_sub_eq_norm_toLp_sub (memLp_glfProjNegFun ν lam hlam N u_lp) hu0,
      hproj_lp, glfProjNeg_apply]
  set R : ℝ := Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
    ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν))
  have hm' : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmN
  have hR_nn : 0 ≤ R := div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))).le
  have htail := hasSum_norm_glfCoeff_sq_tail ℝ (-ν) hlam N u_lp
  rw [abs_neg, abs_of_pos hν] at htail
  have hsq : ‖glfOrthogonalProj ℝ (-ν) hlam N u_lp - u_lp‖ ^ 2 ≤
      R * (seminormANuLam ν lam m u) ^ 2 :=
    thm_app_I_tail_sq_le hlam hmN u_lp _
      (seminormANuLam_apply ν lam m u ▸ weightedL2Norm_eq_norm_toLp (hu.memDeriv m le_rfl)).symm
      (fun n hmn ↦ glfCoeff_temperedDerivLeft_eq hν hlam le_rfl hmn hu hsmooth hzero)
      hR_nn htail fun r ↦ by
      have hden_pos : 0 < (dCoeff ν lam (N + 1 + r) m) ^ 2 *
          laguerreNormConst (m : ℝ) lam (N + 1 + r - m) :=
        mul_pos (sq_pos_of_pos (dCoeff_pos (by linarith) hlam _ _))
          (laguerreNormConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hlam _)
      have hle :=
        (div_le_iff₀ hden_pos).mp (norm_ratio_neg_le hν hlam hmN (Nat.le_add_right (N + 1) r))
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (glfCoeff ℝ (-ν) hlam u_lp (N + 1 + r))]
  rw [hnorm_lhs]
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul hR_nn, seminormANuLam_apply, Real.sqrt_sq (weightedL2Norm_nonneg _ _)]

/-- **Theorem 3.3 (Left-Sided GLF Approximation Theorem — Unguarded $0 < \nu < 1$ Specialization,
Eq. (3.21), `final_submitted.tex:1392–1403`)**:
when $0 < \nu < 1$, `MemANuLam ν lam m u` and `LocallyTemperedSmoothLeft ν lam m u` alone imply
the exact $L^2_{\omega^{-\nu}}$ estimate without any boundary vanishing assumption. -/
theorem thm_app_I_exact_zero_of_lt_one {ν lam : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) (hlam : 0 < lam)
    {m N : ℕ} (hmN : m ≤ N + 1) {u : ℝ → ℝ} (hu : MemANuLam ν lam m u)
    (hsmooth : LocallyTemperedSmoothLeft ν lam m u) :
    weightedL2Norm (-ν)
        (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ≤
      Real.sqrt (Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
        ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν))) *
        seminormANuLam ν lam m u :=
  thm_app_I_exact_zero hν0 hlam hmN hu hsmooth
    (tendsto_temperedPrimitiveLeft_of_lt_one hν0 hν1 hlam hu hsmooth)

private lemma memLp_temperedDerivLeft_glfProjNegFun {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    (k N : ℕ) (u_lp : Lp ℝ 2 (laguerreWeight (-ν))) :
    MemLp (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
      (glfProjNegFun ν lam hlam N u_lp) x) 2 (laguerreWeight (k : ℝ)) := by
  have hmem : MemLp (fun x ↦ ∑ n ∈ Finset.range (N + 1), if k ≤ n then
        glfCoeff ℝ (-ν) hlam u_lp n * ((-2 * lam) ^ k * hnab ν ν n) *
          genLaguerreFun (k : ℝ) lam (n - k) x else 0) 2 (laguerreWeight (k : ℝ)) :=
    memLp_finset_sum_fun (Finset.range (N + 1)) fun n _ ↦ by
      by_cases hkn : k ≤ n
      · simpa [hkn] using (memLp_genLaguerreFun ℝ (k : ℝ) hlam (n - k)).const_mul _
      · simp [hkn]
  exact hmem.ae_eq (by
    filter_upwards [ae_pos_laguerreWeight (k : ℝ)] with x hx
    rw [glfProjNegFun_def]
    exact (temperedDerivLeft_sum_genLaguerreFun hν hlam k (Finset.range (N + 1)) _ hx).symm)

private lemma glfOrthogonalProj_left_deriv_eq {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam)
    {k m N : ℕ} (hkm : k ≤ m) (hkN : k ≤ N) {u : ℝ → ℝ}
    (hu : MemANuLam ν lam m u) (hsmooth : LocallyTemperedSmoothLeft ν lam m u)
    (hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0))
    (hmem_proj : MemLp
      (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
        (glfProjNegFun ν lam hlam N (hu.memBase.toLp u)) x)
      2 (laguerreWeight (k : ℝ))) :
    glfOrthogonalProj ℝ (k : ℝ) hlam (N - k)
        ((hu.memDeriv k hkm).toLp
          (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)) =
      hmem_proj.toLp
        (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
          (glfProjNegFun ν lam hlam N (hu.memBase.toLp u)) x) := by
  set u_lp := hu.memBase.toLp u
  set dk_u := (hu.memDeriv k hkm).toLp
    (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)
  have hproj0 : MemLp (fun x ↦ ∑ n ∈ Finset.range (N + 1),
      glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n x) 2 (laguerreWeight (-ν)) :=
    memLp_finset_sum_fun _ fun n _ ↦ (memLp_genLaguerreFun ℝ (-ν) hlam n).const_mul _
  have hmem_proj' : MemLp (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
      (fun t ↦ ∑ n ∈ Finset.range (N + 1), glfCoeff ℝ (-ν) hlam u_lp n *
        genLaguerreFun (-ν) lam n t) x) 2 (laguerreWeight (k : ℝ)) := by
    simpa only [glfProjNegFun_def] using hmem_proj
  have hmem_lp_eq : hmem_proj.toLp _ = hmem_proj'.toLp _ :=
    Lp.ext (hmem_proj.coeFn_toLp.trans (by
      simpa only [glfProjNegFun_def] using hmem_proj'.coeFn_toLp.symm))
  refine (eq_glfOrthogonalProj_of_mem_of_inner_eq_zero ℝ (k : ℝ) hlam (N - k) ?_ ?_).symm
  · rw [glfSubspace_def]
    have hsum_lp : hmem_proj.toLp _ = ∑ r ∈ Finset.range (N + 1 - k),
        (glfCoeff ℝ (-ν) hlam u_lp (r + k) * ((-2 * lam) ^ k * hnab ν ν (r + k))) •
          genLaguerreFunLp ℝ (k : ℝ) hlam r := by
      apply Lp.ext
      filter_upwards [hmem_proj.coeFn_toLp, ae_pos_laguerreWeight (k : ℝ),
        coeFn_sum_smul_genLaguerreFunLp (k : ℝ) hlam (Finset.range (N + 1 - k))
          (fun r ↦ glfCoeff ℝ (-ν) hlam u_lp (r + k) * ((-2 * lam) ^ k * hnab ν ν (r + k)))]
        with x h1 hx h2
      rw [h1, glfProjNegFun_def,
        temperedDerivLeft_sum_genLaguerreFun hν hlam k (Finset.range (N + 1)) _ hx, ← h2,
        show N + 1 = k + (N + 1 - k) by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hj))),
        zero_add, show k + (N + 1 - k) - k = N + 1 - k by omega]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [ite_eq_left (Nat.le_add_right k r), Nat.add_sub_cancel_left, add_comm k r]
    rw [hsum_lp]
    exact Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ (by
      rw [← glfSubspace_def]
      exact genLaguerreFunLp_mem_glfSubspace ℝ (k : ℝ) hlam
        (by have := Finset.mem_range.mp hr; omega))
  · intro ϕ hϕ
    rw [glfSubspace_def] at hϕ
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ by
      rw [inner_add_right, hx, hy, add_zero]) (fun _ _ _ hx ↦ by
      rw [inner_smul_right, hx, mul_zero]) hϕ
    rintro v ⟨r, hr, rfl⟩
    have hr_le : r ≤ N - k := Finset.mem_Iic.mp (Finset.mem_coe.mp hr)
    have hγ : 0 < laguerreNormConst |(k : ℝ)| lam r :=
      laguerreNormConst_pos (by linarith [abs_nonneg (k : ℝ)]) hlam r
    have hc1 := glfCoeff_temperedDerivLeft_sum hν hlam k (Finset.range (N + 1))
      (glfCoeff ℝ (-ν) hlam u_lp) hproj0 hmem_proj' (Nat.le_add_left k r)
    have hc2 := glfCoeff_temperedDerivLeft_eq hν hlam hkm (Nat.le_add_left k r) hu hsmooth hzero
    rw [Nat.add_sub_cancel] at hc1 hc2
    have hcu_eq : glfCoeff ℝ (-ν) hlam (hproj0.toLp
          (fun x ↦ ∑ n ∈ Finset.range (N + 1),
            glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n x)) (r + k) =
        glfCoeff ℝ (-ν) hlam u_lp (r + k) := by
      rw [glfCoeff_toLp_sum, ite_eq_left (Finset.mem_range.mpr (by omega))]
    have heq_c : glfCoeff ℝ (k : ℝ) hlam (hmem_proj.toLp _) r =
        glfCoeff ℝ (k : ℝ) hlam dk_u r := by
      rw [hmem_lp_eq, hc1, hcu_eq, hc2]
    rw [glfCoeff_real_eq_inner, glfCoeff_real_eq_inner, div_left_inj₀ hγ.ne'] at heq_c
    rw [inner_sub_left, heq_c, sub_self]

/-- **Theorem 3.3 (Repaired Left-Sided GLF Approximation Theorem — Exact Derivative Estimate,
Eq. (3.22), `final_submitted.tex:1392–1403`)**:
for $\lambda, \nu > 0$, $k \le m \le N + 1$, and `u ∈ MemANuLam ν lam m u` satisfying
`LocallyTemperedSmoothLeft ν lam m u` and origin-vanishing of `iteratedDeriv r
(temperedPrimitiveLeft ν lam u)` ($r < \lfloor \nu \rfloor_+ + 1$),
$\|{}_0\mathrm{D}_x^{\nu + k, \lambda}(\pi_N^{-\nu, \lambda} u - u)\|_{\omega^k} \le
(2\lambda)^{(k - m)/2}
\big(\frac{\Gamma(N + 2 - m)}{\Gamma(N + 2 - k)}\big)^{1/2}
\|{}_0\mathrm{D}_x^{\nu + m, \lambda} u\|_{\omega^m}$. -/
theorem thm_app_I_exact_deriv {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {k m N : ℕ}
    (hkm : k ≤ m) (hmN : m ≤ N + 1) {u : ℝ → ℝ} (hu : MemANuLam ν lam m u)
    (hsmooth : LocallyTemperedSmoothLeft ν lam m u)
    (hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) :
    weightedL2Norm (k : ℝ)
        (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
          (fun t ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ≤
      Real.sqrt ((2 * lam) ^ ((k : ℝ) - (m : ℝ)) *
        Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) / Real.Gamma ((N + 2 : ℝ) - (k : ℝ))) *
        seminormANuLam ν lam m u := by
  have hkN : k ≤ N + 1 := hkm.trans hmN
  set u_lp := hu.memBase.toLp u
  set dk_u_fun : ℝ → ℝ :=
    fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x
  set dk_u := (hu.memDeriv k hkm).toLp dk_u_fun
  set dk_proj_fun : ℝ → ℝ := fun x ↦
    temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 (glfProjNegFun ν lam hlam N u_lp) x
  have hmem_proj := memLp_temperedDerivLeft_glfProjNegFun hν hlam k N u_lp
  have hproj_smooth := locallyTemperedSmoothLeft_of_glfSubspace hν hlam m (Finset.range (N + 1))
    (glfCoeff ℝ (-ν) hlam u_lp)
  have hsub_ae : (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
        (fun t ↦ glfProjNegFun ν lam hlam N u_lp t - u t) x) =ᵐ[laguerreWeight (k : ℝ)]
      fun x ↦ dk_proj_fun x - dk_u_fun x := by
    filter_upwards [ae_pos_laguerreWeight (k : ℝ)] with x hx
    obtain ⟨hp_int, hp_cd⟩ := locallyTemperedSmoothLeft_iff.mp hproj_smooth k hkm x hx
    obtain ⟨hu_int, hu_cd⟩ := locallyTemperedSmoothLeft_iff.mp hsmooth k hkm x hx
    simp only [dk_proj_fun, dk_u_fun, glfProjNegFun_def, temperedDerivLeft_def, smul_eq_mul]
    rw [show (fun t : ℝ ↦ Real.exp (lam * t) * ((∑ n ∈ Finset.range (N + 1),
          glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n t) - u t)) =
        (fun t ↦ Real.exp (lam * t) * ∑ n ∈ Finset.range (N + 1),
          glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n t) -
        (fun t ↦ Real.exp (lam * t) * u t) from _root_.funext fun t ↦ by simp [mul_sub],
      riemannLiouvilleDerivOrder_sub hp_int hu_int hp_cd hu_cd, mul_sub]
  by_cases hk_eq : k = N + 1
  · obtain rfl : m = N + 1 := le_antisymm hmN (hk_eq ▸ hkm); subst hk_eq
    have hG1 : Real.Gamma ((N + 2 : ℝ) - ((N + 1 : ℕ) : ℝ)) = 1 := by
      rw [show (N + 2 : ℝ) - ((N + 1 : ℕ) : ℝ) = 1 by push_cast; ring, Real.Gamma_one]
    rw [sub_self, Real.rpow_zero, one_mul, hG1, div_one, Real.sqrt_one, one_mul,
      seminormANuLam_apply]
    have hdk_zero : dk_proj_fun =ᵐ[laguerreWeight ((N + 1 : ℕ) : ℝ)] 0 := by
      filter_upwards [ae_pos_laguerreWeight ((N + 1 : ℕ) : ℝ)] with x hx
      simp only [dk_proj_fun, glfProjNegFun_def]
      rw [temperedDerivLeft_sum_genLaguerreFun hν hlam (N + 1) (Finset.range (N + 1)) _ hx]
      exact Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))
    have hae : (fun x ↦ dk_proj_fun x - dk_u_fun x) =ᵐ[laguerreWeight ((N + 1 : ℕ) : ℝ)]
        -dk_u_fun := by
      filter_upwards [hdk_zero] with x hx; rw [Pi.neg_apply, hx, Pi.zero_apply, zero_sub]
    rw [weightedL2Norm_congr_ae (hsub_ae.trans hae), weightedL2Norm_apply, weightedL2Norm_apply,
      eLpNorm_neg]
  · have hproj_eq_orth := glfOrthogonalProj_left_deriv_eq hν hlam hkm (by omega) hu hsmooth hzero
      hmem_proj
    have hnorm_lhs : weightedL2Norm (k : ℝ)
        (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
          (fun t ↦ glfProjNegFun ν lam hlam N u_lp t - u t) x) =
        ‖glfOrthogonalProj ℝ (k : ℝ) hlam (N - k) dk_u - dk_u‖ := by
      rw [weightedL2Norm_congr_ae hsub_ae,
        weightedL2Norm_sub_eq_norm_toLp_sub hmem_proj (hu.memDeriv k hkm), hproj_eq_orth]
    set R : ℝ := (2 * lam) ^ ((k : ℝ) - (m : ℝ)) *
      Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) / Real.Gamma ((N + 2 : ℝ) - (k : ℝ))
    have hm' : (m : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hmN
    have hk' : (k : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hkN
    have hR_nn : 0 ≤ R := div_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.Gamma_pos_of_pos (by linarith)).le
    have htail_lhs := hasSum_norm_glfCoeff_sq_tail ℝ (k : ℝ) hlam (N - k) dk_u
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at htail_lhs
    have hsq : ‖glfOrthogonalProj ℝ (k : ℝ) hlam (N - k) dk_u - dk_u‖ ^ 2 ≤
        R * (seminormANuLam ν lam m u) ^ 2 :=
      thm_app_I_tail_sq_le hlam hmN u_lp _
        (seminormANuLam_apply ν lam m u ▸
          weightedL2Norm_eq_norm_toLp (hu.memDeriv m le_rfl)).symm
        (fun n hmn ↦ glfCoeff_temperedDerivLeft_eq hν hlam le_rfl hmn hu hsmooth hzero)
        hR_nn htail_lhs fun r ↦ by
        have hc := glfCoeff_temperedDerivLeft_eq hν hlam hkm (by omega : k ≤ N + 1 + r)
          hu hsmooth hzero
        rw [show N - k + 1 + r = N + 1 + r - k by omega, Real.norm_eq_abs, sq_abs, hc]
        have hd_pos : 0 < dCoeff ν lam (N + 1 + r) m := dCoeff_pos (by linarith) hlam _ _
        have hγ_pos : 0 < laguerreNormConst (m : ℝ) lam (N + 1 + r - m) :=
          laguerreNormConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hlam _
        have hrat := (div_le_iff₀ (mul_pos (sq_pos_of_pos hd_pos) hγ_pos)).mp (by
          have hrew : ((dCoeff ν lam (N + 1 + r) k) ^ 2 *
                laguerreNormConst (k : ℝ) lam (N + 1 + r - k)) /
              ((dCoeff ν lam (N + 1 + r) m) ^ 2 *
                laguerreNormConst (m : ℝ) lam (N + 1 + r - m)) =
              (dCoeff ν lam (N + 1 + r) k / dCoeff ν lam (N + 1 + r) m) ^ 2 *
                (laguerreNormConst (k : ℝ) lam (N + 1 + r - k) /
                  laguerreNormConst (m : ℝ) lam (N + 1 + r - m)) := by
            field_simp [hd_pos.ne', hγ_pos.ne']
          exact hrew ▸ deriv_ratio_neg_le (by linarith : -1 < ν) hlam hkm hmN
            (Nat.le_add_right (N + 1) r))
        rw [neg_two_mul_sq_mul, ← dCoeff_apply ν lam (N + 1 + r) k]
        nlinarith [sq_nonneg (glfCoeff ℝ (-ν) hlam u_lp (N + 1 + r))]
    rw [hnorm_lhs]
    refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
    rw [Real.sqrt_mul hR_nn, seminormANuLam_apply, Real.sqrt_sq (weightedL2Norm_nonneg _ _)]

/-- **Theorem 3.3 (Repaired Left-Sided GLF Approximation Theorem — Asymptotic $L^2_{\omega^{-\nu}}$
Estimate, Eq. (3.21), `final_submitted.tex:1392–1403`)**:
for every $\lambda, \nu > 0$, $m \in \mathbb{N}$, and $c > 1$, there exists $N_0 \in \mathbb{N}$
such that for all $N \ge \max(N_0, 1)$ with $m \le N + 1$ and any `u ∈ MemANuLam ν lam m u`
satisfying `LocallyTemperedSmoothLeft ν lam m u` and origin-vanishing of `iteratedDeriv r
(temperedPrimitiveLeft ν lam u)` ($r < \lfloor \nu \rfloor_+ + 1$),
$\|\pi_N^{-\nu, \lambda} u - u\|_{\omega^{-\nu}} \le
c (2\lambda N)^{-(\nu + m)/2} \|{}_0\mathrm{D}_x^{\nu + m, \lambda} u\|_{\omega^m}$. -/
theorem thm_app_I_asymptotic_zero {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (m : ℕ)
    {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m ≤ N + 1 →
      ∀ {u : ℝ → ℝ} (hu : MemANuLam ν lam m u),
        LocallyTemperedSmoothLeft ν lam m u →
        (∀ r < ⌊ν⌋₊ + 1,
          Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) →
        weightedL2Norm (-ν)
            (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ≤
          c * (2 * lam * (N : ℝ)) ^ (-(ν + (m : ℝ)) / 2) * seminormANuLam ν lam m u := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_gamma_ratio_le_rpow (2 - (m : ℝ)) (2 + ν) (c := c ^ 2) (by nlinarith)
  refine ⟨max N₀ 1, fun N hN hmN {u} hu hsmooth hzero ↦ ?_⟩
  obtain ⟨hN_pos, hgam⟩ := hN₀ N ((le_max_left N₀ 1).trans hN)
  have h2lam : 0 < 2 * lam := by positivity
  refine (thm_app_I_exact_zero hν hlam hmN hu hsmooth hzero).trans
    (mul_le_mul_of_nonneg_right ?_
      (seminormANuLam_apply ν lam m u ▸ weightedL2Norm_nonneg _ _))
  rw [show Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
        ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν)) =
      (2 * lam) ^ (2 - (m : ℝ) - (2 + ν)) *
        Real.Gamma ((N : ℝ) + (2 - (m : ℝ))) / Real.Gamma ((N : ℝ) + (2 + ν)) by
    rw [show (2 : ℝ) - (m : ℝ) - (2 + ν) = -(ν + (m : ℝ)) by ring, Real.rpow_neg h2lam.le,
      show (N + 2 : ℝ) - (m : ℝ) = (N : ℝ) + (2 - (m : ℝ)) by ring,
      show (N + 2 : ℝ) + ν = (N : ℝ) + (2 + ν) by ring]; ring,
    show -(ν + (m : ℝ)) / 2 = (2 - (m : ℝ) - (2 + ν)) / 2 by ring]
  exact sqrt_gamma_asymptotic_le hc h2lam hN_pos hgam

/-- **Left-Sided GLF Asymptotic $L^2_{\omega^{-\nu}}$ Estimate ($0 < \nu < 1$)**: for
$0 < \nu < 1$, `MemANuLam` and `LocallyTemperedSmoothLeft` suffice without extra boundary
vanishing. -/
theorem thm_app_I_asymptotic_zero_of_lt_one {ν lam : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hlam : 0 < lam) (m : ℕ) {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m ≤ N + 1 →
      ∀ {u : ℝ → ℝ} (hu : MemANuLam ν lam m u),
        LocallyTemperedSmoothLeft ν lam m u →
        weightedL2Norm (-ν)
            (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ≤
          c * (2 * lam * (N : ℝ)) ^ (-(ν + (m : ℝ)) / 2) * seminormANuLam ν lam m u := by
  obtain ⟨N₀, hN₀⟩ := thm_app_I_asymptotic_zero hν0 hlam m hc
  exact ⟨N₀, fun N hN hmN {u} hu hsmooth ↦ hN₀ N hN hmN hu hsmooth
    (tendsto_temperedPrimitiveLeft_of_lt_one hν0 hν1 hlam hu hsmooth)⟩

/-- **Theorem 3.3 (Repaired Left-Sided GLF Approximation Theorem — Asymptotic Derivative Estimate,
Eq. (3.22), `final_submitted.tex:1392–1403`)**:
for every $\lambda, \nu > 0$, $k \le m$, and $c > 1$, there exists $N_0 \in \mathbb{N}$ such that
for all $N \ge N_0$ with $m \le N + 1$ and any `u ∈ MemANuLam ν lam m u` satisfying
`LocallyTemperedSmoothLeft ν lam m u` and origin-vanishing of `iteratedDeriv r
(temperedPrimitiveLeft ν lam u)` ($r < \lfloor \nu \rfloor_+ + 1$),
$\|{}_0\mathrm{D}_x^{\nu + k, \lambda}(\pi_N^{-\nu, \lambda} u - u)\|_{\omega^k} \le
c (2\lambda N)^{(k - m)/2} \|{}_0\mathrm{D}_x^{\nu + m, \lambda} u\|_{\omega^m}$. -/
theorem thm_app_I_asymptotic_deriv {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {k m : ℕ}
    (hkm : k ≤ m) {c : ℝ} (hc : 1 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → m ≤ N + 1 →
      ∀ {u : ℝ → ℝ} (hu : MemANuLam ν lam m u),
        LocallyTemperedSmoothLeft ν lam m u →
        (∀ r < ⌊ν⌋₊ + 1,
          Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) →
        weightedL2Norm (k : ℝ)
            (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0
              (fun t ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) t - u t) x) ≤
          c * (2 * lam * (N : ℝ)) ^ (((k : ℝ) - (m : ℝ)) / 2) * seminormANuLam ν lam m u := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_gamma_ratio_le_rpow (2 - (m : ℝ)) (2 - (k : ℝ)) (c := c ^ 2) (by nlinarith)
  refine ⟨max N₀ 1, fun N hN hmN {u} hu hsmooth hzero ↦ ?_⟩
  obtain ⟨hN_pos, hgam⟩ := hN₀ N ((le_max_left N₀ 1).trans hN)
  have h2lam : 0 < 2 * lam := by positivity
  refine (thm_app_I_exact_deriv hν hlam hkm hmN hu hsmooth hzero).trans
    (mul_le_mul_of_nonneg_right ?_
      (seminormANuLam_apply ν lam m u ▸ weightedL2Norm_nonneg _ _))
  rw [show (2 * lam) ^ ((k : ℝ) - (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
        Real.Gamma ((N + 2 : ℝ) - (k : ℝ)) =
      (2 * lam) ^ (2 - (m : ℝ) - (2 - (k : ℝ))) *
        Real.Gamma ((N : ℝ) + (2 - (m : ℝ))) / Real.Gamma ((N : ℝ) + (2 - (k : ℝ))) by
    rw [show (2 : ℝ) - (m : ℝ) - (2 - (k : ℝ)) = (k : ℝ) - (m : ℝ) by ring,
      show (N + 2 : ℝ) - (m : ℝ) = (N : ℝ) + (2 - (m : ℝ)) by ring,
      show (N + 2 : ℝ) - (k : ℝ) = (N : ℝ) + (2 - (k : ℝ)) by ring],
    show ((k : ℝ) - (m : ℝ)) / 2 = (2 - (m : ℝ) - (2 - (k : ℝ))) / 2 by ring]
  exact sqrt_gamma_asymptotic_le hc h2lam hN_pos hgam

/-- Non-vacuity witness for `MemANuLam`, `LocallyTemperedSmoothLeft`, origin-vanishing of
`temperedPrimitiveLeft`, and `thm_app_I_exact_zero`: for any $\nu, \lambda > 0$ and $m \le N + 1$,
the non-polynomial infinite-tail function
$u(x) = {}_0\mathrm{I}_x^{\nu, \lambda}(e^{-2\lambda \cdot})(x)$
lies in $A_{\nu, \lambda}^m(\mathbb{R}^+) \setminus \mathcal{F}_N^{-\nu, \lambda}(\mathbb{R}^+)$,
satisfies all smoothness and origin-vanishing hypotheses, has strictly positive projection error,
and satisfies `thm_app_I_exact_zero`. -/
theorem witness_thm_app_I {ν lam : ℝ} (hν : 0 < ν) (hlam : 0 < lam) {m N : ℕ}
    (hmN : m ≤ N + 1) :
    ∃ (u : ℝ → ℝ) (hu : MemANuLam ν lam m u),
      u ≠ 0 ∧ hu.memBase.toLp u ∉ glfSubspace ℝ (-ν) hlam N ∧
      LocallyTemperedSmoothLeft ν lam m u ∧
      (∀ r < ⌊ν⌋₊ + 1,
        Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0)) ∧
      0 < weightedL2Norm (-ν)
        (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ∧
      weightedL2Norm (-ν)
          (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) ≤
        Real.sqrt (Real.Gamma ((N + 2 : ℝ) - (m : ℝ)) /
          ((2 * lam) ^ (ν + (m : ℝ)) * Real.Gamma ((N + 2 : ℝ) + ν))) *
          seminormANuLam ν lam m u := by
  let u : ℝ → ℝ := fun x ↦ temperedIntegralLeft ν lam 0 (fun t ↦ Real.exp (-2 * lam * t)) x
  set K : ℕ := ⌊ν⌋₊ + 1
  set σ : ℝ := (K : ℝ) - ν
  have hσ_pos : 0 < σ := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one ν)
  have hK_pos : 1 ≤ K := Nat.succ_pos _
  have h_mul_u : (fun t : ℝ ↦ Real.exp (lam * t) * u t) =
      riemannLiouvilleIntegral ν 0 (fun t ↦ Real.exp (-lam * t)) := by
    ext x
    simp only [u, temperedIntegralLeft_def, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
      show lam * x + -(lam * x) = 0 by ring, Real.exp_zero, one_mul]
    congr 1; funext t; congr 1; ring
  have h_H_eq : temperedPrimitiveLeft ν lam u =
      riemannLiouvilleIntegral (K : ℝ) 0 (fun t ↦ Real.exp (-lam * t)) := by
    ext x
    rw [temperedPrimitiveLeft_apply, h_mul_u]
    by_cases hx0 : 0 ≤ x
    · have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ)) (b := x)
        (α := σ) (β := ν) (f := fun t : ℝ ↦ Real.exp (-lam * t)) hσ_pos hν
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        (Set.right_mem_Icc.mpr hx0)
      simpa only [σ, sub_add_cancel] using hsemi
    · rw [riemannLiouvilleIntegral_of_le (not_le.mp hx0).le,
        riemannLiouvilleIntegral_of_le (not_le.mp hx0).le]
  have h_nat_deriv : ∀ (j : ℕ), 1 ≤ j → ∀ x > 0,
      HasDerivAt (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) 0 (fun t ↦ Real.exp (-lam * t)))
        (riemannLiouvilleIntegral (j : ℝ) 0 (fun t ↦ Real.exp (-lam * t)) x) x :=
    fun j hj x hx ↦ by
      have hcont_j : ContinuousOn (riemannLiouvilleIntegral (j : ℝ) 0
          (fun t ↦ Real.exp (-lam * t))) (Icc 0 (x + 1)) :=
        continuousOn_riemannLiouvilleIntegral (by exact_mod_cast hj) (by positivity)
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hcont_j.intervalIntegrable_of_Icc (by positivity) |>.mono_set
          (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ x + 1) ▸
            ⟨hx.le, by linarith⟩)))
        ((hcont_j.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x
          ⟨hx, by linarith⟩)
        (hcont_j.continuousAt (Icc_mem_nhds hx (by linarith)))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx (by linarith : x < x + 1)] with z hz
      have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (a := (0 : ℝ))
        (b := x + 1) (α := 1) (β := (j : ℝ)) (f := fun t : ℝ ↦ Real.exp (-lam * t))
        one_pos (by exact_mod_cast hj)
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        (Ioo_subset_Icc_self hz)
      rw [Nat.cast_add, Nat.cast_one, add_comm (j : ℝ) 1, ← hsemi, riemannLiouvilleIntegral_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.1.le]
  have h_nat_1_eq : ∀ x : ℝ, 0 ≤ x →
      riemannLiouvilleIntegral 1 0 (fun t ↦ Real.exp (-lam * t)) x =
        (1 - Real.exp (-lam * x)) / lam := fun x hx ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
        simpa [mul_comm (-lam)] using ((hasDerivAt_id t).const_mul (-lam)).exp
      exact ((h1.neg).div_const lam).congr_deriv (by field_simp [hlam.ne'])
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t)) volume 0 x :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [mul_zero, Real.exp_zero]; ring
  have h_nat_int : ∀ (j : ℕ), 1 ≤ j →
      ∀ x > 0, iteratedDeriv j (riemannLiouvilleIntegral (j : ℝ) 0 (fun t ↦ Real.exp (-lam * t)))
        =ᶠ[𝓝 x] fun t ↦ Real.exp (-lam * t) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ x hx
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
        have hcont : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have hd := intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 y) hcont.stronglyMeasurable.stronglyMeasurableAtFilter
          hcont.continuousAt
        have hev : riemannLiouvilleIntegral ((0 + 1 : ℕ) : ℝ) 0 (fun t ↦ Real.exp (-lam * t))
            =ᶠ[𝓝 y] fun z ↦ ∫ t in (0 : ℝ)..z, Real.exp (-lam * t) := by
          filter_upwards [Ioi_mem_nhds hy] with z (hz : 0 < z)
          rw [Nat.zero_add, Nat.cast_one, riemannLiouvilleIntegral_one,
            ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le]
        rw [Nat.zero_add, iteratedDeriv_one, (hd.congr_of_eventuallyEq hev).deriv]
      · have hev : deriv (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) 0
            (fun t ↦ Real.exp (-lam * t))) =ᶠ[𝓝 x]
            riemannLiouvilleIntegral (j : ℝ) 0 (fun t ↦ Real.exp (-lam * t)) := by
          filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
          exact (h_nat_deriv j hj_pos y hy).deriv
        have hev2 : iteratedDeriv j (deriv (riemannLiouvilleIntegral ((j + 1 : ℕ) : ℝ) 0
            (fun t ↦ Real.exp (-lam * t)))) =ᶠ[𝓝 x]
            iteratedDeriv j (riemannLiouvilleIntegral (j : ℝ) 0 (fun t ↦ Real.exp (-lam * t))) :=
          by
            filter_upwards [hev.eventually_nhds] with y hy
            exact Filter.EventuallyEq.iteratedDeriv_eq j hy
        rw [iteratedDeriv_succ']
        exact hev2.trans (ih hj_pos x hx)
  have hexp_deriv : ∀ (j : ℕ) (x : ℝ),
      iteratedDeriv j (fun t : ℝ ↦ Real.exp (-lam * t)) x =
        (-lam) ^ j * Real.exp (-lam * x) := by
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv j (fun t : ℝ ↦ Real.exp (-lam * t)) =
          fun y ↦ (-lam) ^ j * Real.exp (-lam * y) from _root_.funext ih]
      have hd : HasDerivAt (fun y : ℝ ↦ (-lam) ^ j * Real.exp (-lam * y))
          ((-lam) ^ j * (-lam * Real.exp (-lam * x))) x := by
        simpa [mul_comm (-lam)] using
          (((hasDerivAt_id x).const_mul (-lam)).exp).const_mul ((-lam) ^ j)
      rw [hd.deriv, pow_succ]; ring
  have hH_iter : ∀ (j : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv (K + j) (temperedPrimitiveLeft ν lam u) x =
        (-lam) ^ j * Real.exp (-lam * x) := fun j x hx ↦ by
    have hev : iteratedDeriv K (temperedPrimitiveLeft ν lam u) =ᶠ[𝓝 x]
        fun t ↦ Real.exp (-lam * t) := by
      rw [h_H_eq]; exact h_nat_int K hK_pos x hx
    rw [add_comm K j, iteratedDeriv_eq_iterate, Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, hev.iteratedDeriv_eq j,
      hexp_deriv j x]
  have h_neg_deriv : ∀ (j : ℕ) (x : ℝ), 0 < x →
      temperedDerivLeft (⌊ν + (j : ℝ)⌋₊ + 1) (ν + (j : ℝ)) lam 0 u x =
        (-lam) ^ j * Real.exp (-2 * lam * x) := fun j x hx ↦ by
    rw [temperedDerivLeft_def, riemannLiouvilleDerivOrder_def,
      floor_add_nat_sub_eq hν.le j, Nat.floor_add_natCast hν.le,
      show ⌊ν⌋₊ + j + 1 = K + j by omega]
    simp_rw [smul_eq_mul]
    rw [show riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
      (fun t ↦ Real.exp (lam * t) * u t) = temperedPrimitiveLeft ν lam u from
      (temperedPrimitiveLeft_def ν lam u).symm, hH_iter j x hx]
    have hexp : Real.exp (-(lam * x)) * Real.exp (-lam * x) = Real.exp (-2 * lam * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_left_comm, hexp]
  have h_nat_cd : ∀ (j : ℕ), 1 ≤ j → ∀ n : ℕ,
      ContDiffOn ℝ n (riemannLiouvilleIntegral (j : ℝ) 0 (fun t ↦ Real.exp (-lam * t)))
        (Ioi 0) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ n
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [Nat.zero_add, Nat.cast_one]
        have hcd1 : ContDiffOn ℝ (n : ℕ∞ω) (fun x : ℝ ↦ (1 - Real.exp (-lam * x)) / lam)
            (Ioi 0) :=
          (((contDiff_const.sub (Real.contDiff_exp.comp
            (contDiff_const.mul contDiff_id))).div_const lam).contDiffOn).of_le le_top
        exact hcd1.congr fun x hx ↦ h_nat_1_eq x (Set.mem_Ioi.mp hx).le
      · cases n with
        | zero =>
          rw [Nat.cast_zero, contDiffOn_zero]
          intro x (hx : 0 < x)
          have hcont := continuousOn_riemannLiouvilleIntegral
            (by positivity : 0 < ((j + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) ≤ x + 1)
            (f := fun t : ℝ ↦ Real.exp (-lam * t))
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
          exact (hcont.continuousAt (Icc_mem_nhds hx (by linarith))).continuousWithinAt
        | succ n =>
          rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
          refine ⟨fun x hx ↦ (h_nat_deriv j hj_pos x hx).differentiableAt.differentiableWithinAt,
            fun h ↦ by simp at h, ?_⟩
          exact (ih hj_pos n).congr fun x hx ↦ (h_nat_deriv j hj_pos x hx).deriv
  have hsmooth : LocallyTemperedSmoothLeft ν lam m u := by
    rw [locallyTemperedSmoothLeft_iff]
    intro k _ x hx
    refine ⟨Filter.Eventually.mono (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦ ?_, ?_⟩
    · rw [floor_add_nat_sub_eq hν.le k, h_mul_u]
      exact (continuousOn_riemannLiouvilleIntegral hν hy.le
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        ).riemannLiouvilleIntegrable hσ_pos
    · rw [floor_add_nat_sub_eq hν.le k,
        show riemannLiouvilleIntegral (((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν) 0
          (fun t ↦ Real.exp (lam * t) * u t) = temperedPrimitiveLeft ν lam u from
          (temperedPrimitiveLeft_def ν lam u).symm,
        h_H_eq, show (⌊ν + (k : ℝ)⌋₊ : ℕ∞ω) + 1 = ((⌊ν + (k : ℝ)⌋₊ + 1 : ℕ) : ℕ∞ω) by norm_cast]
      exact (h_nat_cd K hK_pos (⌊ν + (k : ℝ)⌋₊ + 1)).contDiffAt (Ioi_mem_nhds hx)
  have hrl_exp_le : ∀ {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 0 < x),
      |riemannLiouvilleIntegral q 0 (fun t ↦ Real.exp (-lam * t)) x| ≤
        x ^ q / Real.Gamma (q + 1) := fun {q} hq {x} hx ↦ by
    have hqG : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
    have hint1 : IntegrableOn (fun t : ℝ ↦ (x - t) ^ (q - 1) / Real.Gamma q) (Set.Ioo 0 x) := by
      simpa only [mul_one, smul_eq_mul, sub_zero, Real.rpow_zero] using
        riemannLiouvilleIntegrable_iff.mp
          (riemannLiouvilleIntegrable_sub_rpow hq (by norm_num : (-1 : ℝ) < 0) 0 x)
    have hint_e : IntegrableOn
        (fun t : ℝ ↦ ((x - t) ^ (q - 1) / Real.Gamma q) * Real.exp (-lam * t))
        (Set.Ioo 0 x) := by
      have hcont_exp : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam * t)) (Icc 0 x) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      simpa only [smul_eq_mul] using
        riemannLiouvilleIntegrable_iff.mp (hcont_exp.riemannLiouvilleIntegrable hq)
    rw [riemannLiouvilleIntegral_def]
    simp_rw [smul_eq_mul]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hint_e.abs hint1
      measurableSet_Ioo fun t (ht : t ∈ Set.Ioo 0 x) ↦ ?_).trans_eq ?_)
    · have hk_nn : 0 ≤ (x - t) ^ (q - 1) / Real.Gamma q :=
        div_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _) hqG.le
      have hexp_le : Real.exp (-lam * t) ≤ 1 := by
        simpa [Real.exp_zero] using Real.exp_le_exp.mpr (by nlinarith [ht.1, hlam] : -lam * t ≤ 0)
      rw [abs_mul, abs_of_nonneg hk_nn, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hk_nn hexp_le
    · have hrl := riemannLiouvilleIntegral_sub_rpow (a := (0 : ℝ)) (β := (0 : ℝ)) hq
        (by norm_num : (-1 : ℝ) < 0) hx
      simp only [riemannLiouvilleIntegral_def, smul_eq_mul, sub_zero, Real.rpow_zero, mul_one,
        Real.Gamma_one, zero_add] at hrl
      rw [hrl]; ring
  have hu_base : MemLp u 2 (laguerreWeight (-ν)) := by
    have hu_cont : ContinuousOn u (Ioi 0) := fun x (hx : 0 < x) ↦ by
      have hcont_rl := continuousOn_riemannLiouvilleIntegral hν (by positivity : (0 : ℝ) ≤ x + 1)
        (f := fun t : ℝ ↦ Real.exp (-lam * t))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hcont_u : ContinuousOn (fun y ↦ Real.exp (-lam * y) *
          riemannLiouvilleIntegral ν 0 (fun t ↦ Real.exp (-lam * t)) y) (Icc 0 (x + 1)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont_rl
      have hu_eq : u = fun y ↦ Real.exp (-lam * y) *
          riemannLiouvilleIntegral ν 0 (fun t ↦ Real.exp (-lam * t)) y := _root_.funext fun y ↦ by
        simp only [u, temperedIntegralLeft_def, smul_eq_mul, show -(lam * y) = -lam * y by ring]
        congr 2; ext t; rw [← Real.exp_add]; congr 1; ring
      rw [hu_eq]
      exact (hcont_u.continuousAt (Icc_mem_nhds hx (by linarith))).continuousWithinAt
    have hm_vol : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
      hu_cont.aestronglyMeasurable measurableSet_Ioi
    have hm : AEStronglyMeasurable u (laguerreWeight (-ν)) := by
      rw [laguerreWeight_eq_Ioi_withDensity]
      exact hm_vol.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
    rw [memLp_two_iff_integrable_sq_norm hm, laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity (-ν)).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hdom : IntegrableOn (fun x : ℝ ↦ (Real.Gamma (ν + 1))⁻¹ ^ 2 *
        (x ^ ((ν + 1) - 1) * Real.exp (-(2 * lam * x)))) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ν + 1) (r := 2 * lam)
        (by linarith) (by positivity)).const_mul _
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖u x‖ ^ 2 *
        (ENNReal.ofReal (laguerreWeightDensity (-ν) x)).toReal) (volume.restrict (Ioi 0)) :=
      (hm_vol.norm.pow 2).mul ((measurable_laguerreWeightDensity (-ν)).aestronglyMeasurable.congr
        (.of_forall fun x ↦ (ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x)).symm))
    refine hdom.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun x (hx : 0 < x) ↦ ?_))
    have hu_eq : u x = Real.exp (-lam * x) *
        riemannLiouvilleIntegral ν 0 (fun t ↦ Real.exp (-lam * t)) x := by
      simp only [u, temperedIntegralLeft_def, smul_eq_mul, show -(lam * x) = -lam * x by ring]
      congr 2; ext t; rw [← Real.exp_add]; congr 1; ring
    have hu_bd : |u x| ≤ Real.exp (-lam * x) * (x ^ ν / Real.Gamma (ν + 1)) := by
      rw [hu_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hrl_exp_le hν hx) (Real.exp_pos _).le
    have hsq_bd : u x ^ 2 ≤ (Real.exp (-lam * x) * (x ^ ν / Real.Gamma (ν + 1))) ^ 2 := by
      rw [← sq_abs (u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg),
      ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
      ite_eq_left hx, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_right hsq_bd (Real.rpow_nonneg hx.le (-ν))).trans_eq ?_
    have hexp2 : (Real.exp (-lam * x)) ^ 2 = Real.exp (-(2 * lam * x)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hx_pow : (x ^ ν) ^ 2 * x ^ (-ν) = x ^ ((ν + 1) - 1) := by
      rw [← Real.rpow_natCast (x ^ ν) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
      congr 1; push_cast; ring
    rw [mul_pow, div_pow, hexp2, div_eq_mul_inv, ← inv_pow]
    calc Real.exp (-(2 * lam * x)) * ((x ^ ν) ^ 2 * (Real.Gamma (ν + 1))⁻¹ ^ 2) * x ^ (-ν)
        = (Real.Gamma (ν + 1))⁻¹ ^ 2 *
            (((x ^ ν) ^ 2 * x ^ (-ν)) * Real.exp (-(2 * lam * x))) := by ring
      _ = _ := by rw [hx_pow]
  have hu_deriv : ∀ k ≤ m, MemLp
      (fun x ↦ temperedDerivLeft (⌊ν + (k : ℝ)⌋₊ + 1) (ν + (k : ℝ)) lam 0 u x)
      2 (laguerreWeight (k : ℝ)) := fun k _ ↦ by
    have hm : MemLp (fun x ↦ (-lam) ^ k * Real.exp (-2 * lam * x)) 2 (laguerreWeight (k : ℝ)) := by
      refine MemLp.const_mul ?_ _
      have hm0 : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-2 * lam * x))
          (laguerreWeight (k : ℝ)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm0, laguerreWeight_eq_Ioi_withDensity,
        integrable_withDensity_iff (measurable_laguerreWeightDensity (k : ℝ)).ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine IntegrableOn.congr_fun
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 4 * lam)
          (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
        (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x), laguerreWeightDensity_apply,
        ite_eq_left hx, Real.norm_eq_abs, sq_abs, sq, ← Real.exp_add,
        show (k : ℝ) + 1 - 1 = (k : ℝ) by ring,
        show -2 * lam * x + -2 * lam * x = -(4 * lam * x) by ring, mul_comm]
    refine hm.ae_eq ?_
    filter_upwards [ae_pos_laguerreWeight (k : ℝ)] with x hx
    exact (h_neg_deriv k x hx).symm
  have hu : MemANuLam ν lam m u := ⟨hu_base, hu_deriv⟩
  have hzero : ∀ r < ⌊ν⌋₊ + 1,
      Tendsto (iteratedDeriv r (temperedPrimitiveLeft ν lam u)) (𝓝[>] 0) (𝓝 0) := by
    have h_H_sub : ∀ r < K, ∀ x > 0,
        iteratedDeriv r (temperedPrimitiveLeft ν lam u) x =
          riemannLiouvilleIntegral ((K - r : ℕ) : ℝ) 0 (fun t ↦ Real.exp (-lam * t)) x := by
      intro r
      induction r with
      | zero =>
        intro _ x _
        rw [iteratedDeriv_zero, Nat.sub_zero, h_H_eq]
      | succ r ih =>
        intro hrK x hx
        have hev : iteratedDeriv r (temperedPrimitiveLeft ν lam u) =ᶠ[𝓝 x]
            riemannLiouvilleIntegral ((K - r : ℕ) : ℝ) 0 (fun t ↦ Real.exp (-lam * t)) := by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact ih (Nat.lt_of_succ_lt hrK) y hy
        have hKr : K - r = (K - (r + 1)) + 1 := by omega
        have hKr1 : 1 ≤ K - (r + 1) := by omega
        rw [iteratedDeriv_succ, hev.deriv_eq, hKr]
        exact (h_nat_deriv (K - (r + 1)) hKr1 x hx).deriv
    intro r hr
    set q : ℕ := K - r
    have hq_pos : 1 ≤ q := by omega
    have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hg_lim : Tendsto (fun x : ℝ ↦ x ^ q / Real.Gamma ((q : ℝ) + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x ^ q / Real.Gamma ((q : ℝ) + 1)) := by fun_prop
      have h0 : (0 : ℝ) ^ q / Real.Gamma ((q : ℝ) + 1) = 0 := by
        rw [zero_pow (by omega : q ≠ 0), zero_div]
      exact (h0 ▸ (hc.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hg_lim
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_def]
    rw [h_H_sub r hr x hx, ← Real.rpow_natCast x q]
    exact hrl_exp_le hq_real hx
  have hu_ne : u ≠ 0 := by
    intro h0
    have hd := h_neg_deriv 0 1 one_pos
    have h0_eq :
        temperedDerivLeft (⌊ν + ((0 : ℕ) : ℝ)⌋₊ + 1) (ν + ((0 : ℕ) : ℝ)) lam 0 u 1 = 0 := by
      simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def, h0]
      rw [show (fun t : ℝ ↦ Real.exp (lam * t) * (0 : ℝ → ℝ) t) = 0 from
          _root_.funext fun _ ↦ mul_zero _,
        show riemannLiouvilleIntegral (((⌊ν + ((0 : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ) - (ν + ((0 : ℕ) : ℝ)))
          0 (0 : ℝ → ℝ) = 0 from _root_.funext fun y ↦ riemannLiouvilleIntegral_zero _ 0 y]
      simp
    rw [h0_eq, pow_zero, one_mul] at hd
    exact (Real.exp_pos _).ne hd
  have hu_not_mem : hu.memBase.toLp u ∉ glfSubspace ℝ (-ν) hlam N := by
    intro hmem
    set u_lp := hu.memBase.toLp u
    have hproj_eq : glfOrthogonalProj ℝ (-ν) hlam N u_lp = u_lp :=
      (glfOrthogonalProj_eq_self_iff ℝ (-ν) hlam N).mpr hmem
    have h2' := (coeFn_glfProjNegFun ν lam hlam N u_lp).symm
    simp only [glfProjNegFun_def] at h2'
    have hu_ae_sum : u =ᵐ[volume.restrict (Ioi 0)]
        fun t ↦ ∑ n ∈ Finset.range (N + 1),
          glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n t := by
      rw [ae_restrict_Ioi_iff_ae_laguerreWeight (-ν)]
      have h1 := hu.memBase.coeFn_toLp.symm
      have h2 : (u_lp : ℝ → ℝ) =ᵐ[laguerreWeight (-ν)]
          fun t ↦ ∑ n ∈ Finset.range (N + 1),
            glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n t := by
        simpa only [glfProjNeg_apply, hproj_eq] using h2'
      exact h1.trans h2
    have hcongr_deriv : temperedDerivLeft (⌊ν + ((N + 1 : ℕ) : ℝ)⌋₊ + 1)
          (ν + (N + 1 : ℕ)) lam 0 u 1 =
        temperedDerivLeft (⌊ν + ((N + 1 : ℕ) : ℝ)⌋₊ + 1) (ν + (N + 1 : ℕ)) lam 0
          (fun t ↦ ∑ n ∈ Finset.range (N + 1),
            glfCoeff ℝ (-ν) hlam u_lp n * genLaguerreFun (-ν) lam n t) 1 := by
      simp only [temperedDerivLeft_def, smul_eq_mul, riemannLiouvilleDerivOrder_def]
      congr 1
      refine Filter.EventuallyEq.iteratedDeriv_eq (𝕜 := ℝ) (⌊ν + ((N + 1 : ℕ) : ℝ)⌋₊ + 1) ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y _
      simp only [riemannLiouvilleIntegral_def, smul_eq_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hu_ae_sum] with t ht ht_ioo
      rw [ht ht_ioo.1]
    rw [h_neg_deriv (N + 1) 1 one_pos,
      temperedDerivLeft_sum_genLaguerreFun hν hlam (N + 1) (Finset.range (N + 1)) _ one_pos]
      at hcongr_deriv
    have hsum0 : (∑ n ∈ Finset.range (N + 1), if N + 1 ≤ n then
        glfCoeff ℝ (-ν) hlam u_lp n * ((-2 * lam) ^ (N + 1) * hnab ν ν n) *
          genLaguerreFun ((N + 1 : ℕ) : ℝ) lam (n - (N + 1)) 1 else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))
    rw [hsum0] at hcongr_deriv
    exact mul_ne_zero (pow_ne_zero (N + 1) (neg_ne_zero.mpr hlam.ne'))
      (Real.exp_pos _).ne' hcongr_deriv
  have hres_pos : 0 < weightedL2Norm (-ν)
      (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) := by
    by_contra hle
    have hw0 : weightedL2Norm (-ν)
        (fun x ↦ glfProjNegFun ν lam hlam N (hu.memBase.toLp u) x - u x) = 0 :=
      le_antisymm (not_lt.mp hle) (weightedL2Norm_nonneg _ _)
    set u_lp := hu.memBase.toLp u
    have hproj_lp : (memLp_glfProjNegFun ν lam hlam N u_lp).toLp
          (glfProjNegFun ν lam hlam N u_lp) = glfProjNeg ℝ ν hlam N u_lp :=
      Lp.ext ((memLp_glfProjNegFun ν lam hlam N u_lp).coeFn_toLp.trans
        (coeFn_glfProjNegFun ν lam hlam N u_lp))
    rw [weightedL2Norm_sub_eq_norm_toLp_sub (memLp_glfProjNegFun ν lam hlam N u_lp) hu.memBase,
      hproj_lp, glfProjNeg_apply, norm_eq_zero, sub_eq_zero] at hw0
    have hmem_proj : glfOrthogonalProj ℝ (-ν) hlam N u_lp ∈ glfSubspace ℝ (-ν) hlam N :=
      glfOrthogonalProj_mem ℝ (-ν) hlam N u_lp
    rw [hw0] at hmem_proj
    exact hu_not_mem hmem_proj
  exact ⟨u, hu, hu_ne, hu_not_mem, hsmooth, hzero, hres_pos,
    thm_app_I_exact_zero hν hlam hmN hu hsmooth hzero⟩

end LeftApproximationTheorem

end Papers.arxiv_1703_04942
