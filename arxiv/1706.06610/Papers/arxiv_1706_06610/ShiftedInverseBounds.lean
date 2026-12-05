module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanzhe Xi, Ruipeng Li, Yousef Saad, "Fast
   computation of spectral densities for generalized eigenvalue problems", arXiv:1706.06610 (v1),
   https://arxiv.org/abs/1706.06610. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_06610.ChebyshevApprox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Topology.MetricSpace.EBall

/-!
# Bernstein-Ellipse Tail Bounds and Condition-Number Analysis for $(c+ht)^{-1/2}$ and $(c+ht)^{-1}$

This module formalizes under standard Lean axioms the circle Parseval $\ell^1$ tail bound, the
exact Bernstein-ellipse maximum moduli, uniform and Chebyshev-$L^2$ error bounds, closed-form
reciprocal Chebyshev coefficients, and condition-number parameter analysis from Section 2.2 and
Section 2.3 of `arXiv:1706.06610v1`.

## Main declarations

* `Papers.arxiv_1706_06610.summable_abs_chebyshevCoeff_add`,
  `Papers.arxiv_1706_06610.tsum_abs_chebyshevCoeff_add_le_sqrt`,
  `Papers.arxiv_1706_06610.tsum_abs_chebyshevCoeff_add_le`: sharp $\ell^1$ Chebyshev tail bounds
  via circle Parseval and Cauchy--Schwarz.
* `Papers.arxiv_1706_06610.shiftedInvSqrt`, `Papers.arxiv_1706_06610.shiftedInv`,
  `Papers.arxiv_1706_06610.shiftedInvSqrtComplex`, `Papers.arxiv_1706_06610.shiftedInvComplex`:
  real and holomorphic extensions of $(c + h t)^{-1/2}$ and $(c + h t)^{-1}$.
* `Papers.arxiv_1706_06610.maxModulusInvSqrt`, `Papers.arxiv_1706_06610.maxModulusInv`,
  `Papers.arxiv_1706_06610.sSup_norm_shiftedInvSqrtComplex_bernsteinEllipse`,
  `Papers.arxiv_1706_06610.sSup_norm_shiftedInvComplex_bernsteinEllipse`: exact Bernstein-ellipse
  maximum moduli.
* `Papers.arxiv_1706_06610.sSup_abs_shiftedInvSqrt_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.sSup_abs_shiftedInv_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.chebyshevNorm_shiftedInvSqrt_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.chebyshevNorm_shiftedInv_sub_chebyshevTruncated_le`,
  `Papers.arxiv_1706_06610.chebyshevCoeff_shiftedInv`: uniform and weighted-$L^2$ convergence
  rates and exact closed-form reciprocal Chebyshev coefficients.
* `Papers.arxiv_1706_06610.rhoZero`, `Papers.arxiv_1706_06610.rhoOne`,
  `Papers.arxiv_1706_06610.rhoZero_lt_rhoOne`,
  `Papers.arxiv_1706_06610.zpow_neg_rhoOne_lt_rhoZero`: condition-number Bernstein parameter
  choices $\rho_0 = c / h$ and $\rho_1 = \sqrt{c / h} + \sqrt{c / h - 1}$.

## Source correspondence

`gdos.tex` (`arXiv:1706.06610v1`, Section 2.2--Section 2.3, lines 546--701):
* Lemma 2.2, equations (2.8)--(2.9) and (2.11)--(2.13):
  `shiftedInvSqrt`, `shiftedInv`, `maxModulusInvSqrt`, `maxModulusInv`,
  `sSup_norm_shiftedInvSqrtComplex_bernsteinEllipse`,
  `sSup_norm_shiftedInvComplex_bernsteinEllipse`.
* Theorem 2.3, equations (2.14)--(2.15):
  `sSup_abs_shiftedInvSqrt_sub_chebyshevTruncated_le`,
  `sSup_abs_shiftedInv_sub_chebyshevTruncated_le`.
* Proposition 2.4, equations (2.17)--(2.18):
  `chebyshevNorm_shiftedInvSqrt_sub_chebyshevTruncated_le`,
  `chebyshevNorm_shiftedInv_sub_chebyshevTruncated_le`.
* Section 2.3, equation (2.19) (lines 656--701): `rhoZero`, `rhoOne`, `maxModulusInvSqrt_rhoZero`,
  `maxModulusInv_rhoZero`, `maxModulusInvSqrt_rhoOne`, `maxModulusInv_rhoOne`,
  `rhoZero_eq_cond`, `rhoOne_eq_cond`, `rhoZero_lt_rhoOne`, `zpow_neg_rhoOne_lt_rhoZero`.
-/

public section

open scoped Polynomial ENNReal Topology

namespace Papers.arxiv_1706_06610

/-! ### Circle Parseval and sharp $\ell^1$ Chebyshev tail bounds -/

/-- Integral of $e^{i m \theta}$ over $[0, 2\pi]$ equals $2\pi \delta_{m,0}$. -/
private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    let c : ℂ := ((m : ℤ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) θ :=
        (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
      rw [mul_one] at h1
      have h2 := h1.cexp.div_const c
      have hval : Complex.exp (c * (θ : ℂ)) * c / c =
          Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_div_cancel_right₀ _ hc_ne]; dsimp [c]; ring_nf
      exact hval ▸ h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).intervalIntegrable _ _)]
    have h2pi : c * ((2 * Real.pi : ℝ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; ring
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self]

/-- Circle Bessel inequality for positive-degree Laurent coefficients of $F \circ J$ on
`Complex.bernsteinEllipse ρ`: for any finite $S \subseteq \mathbb{N}$,
$\sum_{k \in S} \|c_k\|^2 \rho^{2k} \le M^2$. -/
private lemma sum_norm_sq_circleLaurentCoeff_le {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (S : Finset ℕ) :
    ∑ k ∈ S, ‖TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (k : ℤ)‖ ^ 2 *
        ρ ^ (2 * k) ≤ M ^ 2 := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hone_lt : ENNReal.ofReal 1 < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  let A : Set ℂ := Metric.eball (0 : ℂ) (ENNReal.ofReal ρ) \ Metric.closedBall (0 : ℂ) ρ⁻¹
  have hA_sub : ∀ z ∈ A, ρ⁻¹ < ‖z‖ ∧ ‖z‖ < ρ := fun z hz ↦ by
    refine ⟨lt_of_not_ge (by simpa [dist_zero_right] using hz.2), ?_⟩
    have hed : edist z 0 < ENNReal.ofReal ρ := hz.1
    rw [edist_zero_right, eNorm_eq_nnNorm] at hed
    exact ENNReal.coe_lt_ofReal.mp hed
  have h0_notMem : (0 : ℂ) ∉ A := fun h0 ↦ by
    have := (hA_sub 0 h0).1; simp only [norm_zero] at this; linarith [inv_pos.mpr hρ0]
  have hmaps : Set.MapsTo Complex.joukowsky A (Complex.bernsteinEllipse ρ) :=
    fun z hz ↦ Complex.joukowsky_mem_bernsteinEllipse (hA_sub z hz).1 (hA_sub z hz).2
  have hG_diff : DifferentiableOn ℂ (F ∘ Complex.joukowsky) A :=
    hF_diff.comp (Complex.differentiableOn_joukowsky h0_notMem) hmaps
  have hser := hG_diff.hasLaurentSeriesOnAnnulus (inv_nonneg.mpr hρ0.le) hinv_lt hone_lt
  set c := TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ ∑ k ∈ S, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k))
      (𝓝[<] ρ) (𝓝 (∑ k ∈ S, ‖c (k : ℤ)‖ ^ 2 * ρ ^ (2 * k))) :=
    (by fun_prop : Continuous fun r : ℝ ↦
      ∑ k ∈ S, ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hinv_r : ρ⁻¹ < r := hinv_lt.trans hr1
  have hr_lt : ENNReal.ofReal r < ENNReal.ofReal ρ := (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hrρ
  let g : ℝ → ℂ := fun θ ↦ F (Complex.joukowsky (circleMap 0 r θ))
  have hcm_mem : ∀ θ : ℝ, circleMap 0 r θ ∈ A := fun θ ↦
    TauCeti.sphere_subset_eball_sdiff_closedBall hinv_r hr_lt (circleMap_mem_sphere 0 hr0.le θ)
  have hg_cont : Continuous g :=
    hG_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) hcm_mem
  have hg_bound : ∀ θ : ℝ, ‖g θ‖ ≤ M := fun θ ↦ hF_bound _ (hmaps (hcm_mem θ))
  let e : ℕ → ℝ → ℂ := fun k θ ↦ Complex.exp (((k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  let d : ℕ → ℂ := fun k ↦ (r : ℂ) ^ k * c (k : ℤ)
  have hd_norm : ∀ k : ℕ, ‖d k‖ ^ 2 = ‖c (k : ℤ)‖ ^ 2 * r ^ (2 * k) := fun k ↦ by
    dsimp only [d]
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow, ← pow_mul, mul_comm (2 : ℕ) k,
      pow_mul, mul_comm]
  have hd_int : ∀ k : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (e k θ) =
        (2 * Real.pi : ℂ) * d k := fun k ↦ by
    have hcr := (hser.circleLaurentCoeff_eq hinv_r hr_lt (k : ℤ)).symm
    dsimp only [d]
    rw [hcr, TauCeti.circleLaurentCoeff_def, circleIntegral]
    simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul]
    have hint_congr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (circleMap 0 r θ * Complex.I) *
              ((circleMap 0 r θ) ^ (-(k : ℤ) - 1) * (F ∘ Complex.joukowsky) (circleMap 0 r θ))) =
          ((r ^ (-(k : ℤ)) : ℝ) : ℂ) * Complex.I *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (e k θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hz_ne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr0.ne'
      have hzpow : circleMap 0 r θ * (circleMap 0 r θ) ^ (-(k : ℤ) - 1) =
          (circleMap 0 r θ) ^ (-(k : ℤ)) := by
        rw [← zpow_one_add₀ hz_ne, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      have hconj_e : starRingEnd ℂ (e k θ) =
          Complex.exp (((-(k : ℤ) : ℝ) : ℂ) * (θ : ℂ) * Complex.I) := by
        dsimp only [e]; rw [← Complex.exp_conj]; congr 1; simp
      have hcm_zpow : (circleMap 0 r θ) ^ (-(k : ℤ)) =
          ((r ^ (-(k : ℤ)) : ℝ) : ℂ) * starRingEnd ℂ (e k θ) := by
        rw [circleMap_zero_zpow, circleMap_zero, hconj_e]; push_cast; ring_nf
      calc (circleMap 0 r θ * Complex.I) * ((circleMap 0 r θ) ^ (-(k : ℤ) - 1) * g θ)
          = (circleMap 0 r θ * (circleMap 0 r θ) ^ (-(k : ℤ) - 1)) * Complex.I * g θ := by ring
        _ = ((r ^ (-(k : ℤ)) : ℝ) : ℂ) * Complex.I * (g θ * starRingEnd ℂ (e k θ)) := by
            rw [hzpow, hcm_zpow]; ring
    rw [hint_congr]
    have hr_cancel : ((r : ℂ) ^ k) * ((r ^ (-(k : ℤ)) : ℝ) : ℂ) = 1 := by
      rw [zpow_neg, zpow_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
        mul_inv_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr hr0.ne'))]
    have h2piI_ne : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
    symm
    calc (2 * ↑Real.pi) *
          ((r : ℂ) ^ k * ((2 * ↑Real.pi * Complex.I)⁻¹ *
            (((r ^ (-(k : ℤ)) : ℝ) : ℂ) * Complex.I *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (e k θ))))
        = (((r : ℂ) ^ k) * ((r ^ (-(k : ℤ)) : ℝ) : ℂ)) *
            ((2 * ↑Real.pi * Complex.I) * (2 * ↑Real.pi * Complex.I)⁻¹) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (e k θ) := by ring
      _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (e k θ) := by
          rw [hr_cancel, mul_inv_cancel₀ h2piI_ne, one_mul, one_mul]
  have he_orth : ∀ j k : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), e j θ * starRingEnd ℂ (e k θ) =
        if j = k then (2 * Real.pi : ℂ) else 0 := fun j k ↦ by
    have hprod : ∀ θ : ℝ, e j θ * starRingEnd ℂ (e k θ) =
        Complex.exp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := fun θ ↦ by
      dsimp only [e]; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]; push_cast; ring
    simp_rw [hprod]; rw [integral_exp_int_mul_I]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hjk)]
  let P : ℝ → ℂ := fun θ ↦ ∑ k ∈ S, d k * e k θ
  have hP_cont : Continuous P := by dsimp only [P, e]; fun_prop
  have hP_conj_cont : Continuous fun θ ↦ starRingEnd ℂ (P θ) :=
    continuous_star.comp hP_cont
  have hg_conj_cont : Continuous fun θ ↦ starRingEnd ℂ (g θ) :=
    continuous_star.comp hg_cont
  have h_ident : ∀ θ : ℝ,
      (‖g θ - P θ‖ ^ 2 : ℝ) =
        ‖g θ‖ ^ 2 -
          (g θ * starRingEnd ℂ (P θ) + P θ * starRingEnd ℂ (g θ) -
            P θ * starRingEnd ℂ (P θ)).re := fun θ ↦ by
    have hnsq : ∀ w : ℂ, (‖w‖ ^ 2 : ℝ) = (w * starRingEnd ℂ w).re := fun w ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
    rw [hnsq (g θ - P θ), hnsq (g θ)]
    simp only [map_sub, sub_mul, mul_sub, Complex.sub_re, Complex.add_re]; ring
  have hint_P_g :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (P θ) =
        (2 * Real.pi : ℂ) * ∑ k ∈ S, (‖d k‖ ^ 2 : ℂ) := by
    have hexp_Pg : ∀ θ : ℝ, g θ * starRingEnd ℂ (P θ) =
        ∑ k ∈ S, g θ * starRingEnd ℂ (d k * e k θ) := fun θ ↦ by
      dsimp only [P]; rw [map_sum, Finset.mul_sum]
    simp_rw [hexp_Pg]
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ by
      refine (hg_cont.mul (continuous_star.comp ?_)).intervalIntegrable _ _
      dsimp only [e]; fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : ∀ θ : ℝ, g θ * starRingEnd ℂ (d k * e k θ) =
        starRingEnd ℂ (d k) * (g θ * starRingEnd ℂ (e k θ)) := fun θ ↦ by rw [map_mul]; ring
    simp_rw [hmul]; rw [intervalIntegral.integral_const_mul, hd_int k]
    have hconj_d : d k * starRingEnd ℂ (d k) = (‖d k‖ ^ 2 : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    calc starRingEnd ℂ (d k) * ((2 * ↑Real.pi) * d k)
        = (2 * ↑Real.pi) * (d k * starRingEnd ℂ (d k)) := by ring
      _ = (2 * ↑Real.pi) * (‖d k‖ ^ 2 : ℂ) := by rw [hconj_d]
  have hint_g_P :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (g θ) =
        (2 * Real.pi : ℂ) * ∑ k ∈ S, (‖d k‖ ^ 2 : ℂ) := by
    have hconj_eq : ∀ θ : ℝ, P θ * starRingEnd ℂ (g θ) =
        starRingEnd ℂ (g θ * starRingEnd ℂ (P θ)) := fun θ ↦ by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    simp_rw [hconj_eq]
    have hint_Pg : IntervalIntegrable (fun θ ↦ g θ * starRingEnd ℂ (P θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hg_cont.mul hP_conj_cont).intervalIntegrable 0 (2 * Real.pi)
    have hmap := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_Pg
    have hmap' : ∫ θ in (0 : ℝ)..(2 * Real.pi), starRingEnd ℂ (g θ * starRingEnd ℂ (P θ)) =
        starRingEnd ℂ (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (P θ)) := hmap
    rw [hmap', hint_P_g, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, map_sum]
    simp [Complex.conj_ofReal]
  have hint_P_P :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (P θ) =
        (2 * Real.pi : ℂ) * ∑ k ∈ S, (‖d k‖ ^ 2 : ℂ) := by
    have hexp_PP : ∀ θ : ℝ, P θ * starRingEnd ℂ (P θ) =
        ∑ j ∈ S, ∑ k ∈ S, (d j * starRingEnd ℂ (d k)) * (e j θ * starRingEnd ℂ (e k θ)) :=
      fun θ ↦ by
        dsimp only [P]; rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
    simp_rw [hexp_PP]
    have he_cont : ∀ k : ℕ, Continuous (e k) := fun k ↦ by dsimp only [e]; fun_prop
    rw [intervalIntegral.integral_finsetSum (fun j _ ↦ by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((he_cont j).mul (continuous_star.comp (he_cont k)))),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ by
      exact (continuous_const.mul
        ((he_cont j).mul (continuous_star.comp (he_cont k)))).intervalIntegrable _ _)]
    have hinner : ∀ k ∈ S,
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (d j * starRingEnd ℂ (d k)) * (e j θ * starRingEnd ℂ (e k θ)) =
          if k = j then (2 * Real.pi : ℂ) * (‖d j‖ ^ 2 : ℂ) else 0 := fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, he_orth j k]
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        ring
      · simp [hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ _ (fun _ ↦ _)]; simp [hj]
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ sq_nonneg _
  have hint_sub :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ - P θ‖ ^ 2 =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2) - 2 * Real.pi * ∑ k ∈ S, ‖d k‖ ^ 2 := by
    simp_rw [h_ident]
    let H : ℝ → ℂ := fun θ ↦
      g θ * starRingEnd ℂ (P θ) + P θ * starRingEnd ℂ (g θ) - P θ * starRingEnd ℂ (P θ)
    have hH_cont : Continuous H := by
      dsimp only [H]
      exact ((hg_cont.mul hP_conj_cont).add (hP_cont.mul hg_conj_cont)).sub
        (hP_cont.mul hP_conj_cont)
    have h1 : IntervalIntegrable (fun θ ↦ ‖g θ‖ ^ 2) MeasureTheory.volume 0 (2 * Real.pi) :=
      (hg_cont.norm.pow 2).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ ↦ (H θ).re) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_re.comp hH_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2]
    congr 1
    have hint_H : IntervalIntegrable H MeasureTheory.volume 0 (2 * Real.pi) :=
      hH_cont.intervalIntegrable 0 (2 * Real.pi)
    have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hint_H
    have hH_val : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ =
        (2 * Real.pi : ℂ) * ∑ k ∈ S, (‖d k‖ ^ 2 : ℂ) := by
      have h12 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (g θ * starRingEnd ℂ (P θ) + P θ * starRingEnd ℂ (g θ)) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ * starRingEnd ℂ (P θ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (g θ) :=
        intervalIntegral.integral_add
          ((hg_cont.mul hP_conj_cont).intervalIntegrable _ _)
          ((hP_cont.mul hg_conj_cont).intervalIntegrable _ _)
      have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ =
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (g θ * starRingEnd ℂ (P θ) + P θ * starRingEnd ℂ (g θ))) -
            ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ * starRingEnd ℂ (P θ) :=
        intervalIntegral.integral_sub
          (((hg_cont.mul hP_conj_cont).add (hP_cont.mul hg_conj_cont)).intervalIntegrable _ _)
          ((hP_cont.mul hP_conj_cont).intervalIntegrable _ _)
      rw [hsub, h12, hint_P_g, hint_g_P, hint_P_P, add_sub_cancel_right]
    change (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.reCLM (H x)) = _
    rw [hre_comm, Complex.reCLM_apply, hH_val]
    have hcast : ((2 * Real.pi : ℂ) * ∑ k ∈ S, (‖d k‖ ^ 2 : ℂ)) =
        (((2 * Real.pi * ∑ k ∈ S, ‖d k‖ ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hint_g_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2 ≤ 2 * Real.pi * M ^ 2 := by
    calc ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), M ^ 2 :=
          intervalIntegral.integral_mono_on (by positivity)
            (hg_cont.norm.pow 2 |>.intervalIntegrable _ _) intervalIntegrable_const
            fun θ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_bound θ) 2
      _ = 2 * Real.pi * M ^ 2 := by simp
  have hsum_le : ∑ k ∈ S, ‖d k‖ ^ 2 ≤ M ^ 2 :=
    le_of_mul_le_mul_left (by linarith : 2 * Real.pi * ∑ k ∈ S, ‖d k‖ ^ 2 ≤ 2 * Real.pi * M ^ 2)
      (by positivity)
  simpa only [hd_norm] using hsum_le

/-- Summability of the absolute Chebyshev tail $\sum_{k=0}^\infty |\gamma_{k + N}(f)|$ for any
function admitting a bounded holomorphic extension on `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem summable_abs_chebyshevCoeff_add {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) (N : ℕ) :
    Summable (fun k : ℕ ↦ |chebyshevCoeff f (k + N)|) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hmaj : Summable (fun k : ℕ ↦ (2 * M * (ρ⁻¹) ^ N) * (ρ⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hmaj
  refine (abs_chebyshevCoeff_le hρ hF_diff hF_ext hF_bound (k + N)).trans_eq ?_
  rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring

/-- **Sharp $\ell^1$ Chebyshev tail bound via circle Parseval and Cauchy--Schwarz**: for
$\rho > 1$, $N \ge 1$, and $f$ admitting a holomorphic extension $F$ bounded by $M$ on
`Complex.bernsteinEllipse ρ`,
$\sum_{k=0}^\infty |\gamma_{k + N}(f)| \le \frac{2 \rho M}{\sqrt{\rho^2 - 1}\,\rho^N}$. -/
theorem tsum_abs_chebyshevCoeff_add_le_sqrt {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, |chebyshevCoeff f (k + N)|) ≤
      2 * ρ * M / (Real.sqrt (ρ ^ 2 - 1) * ρ ^ N) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  have hsumm := summable_abs_chebyshevCoeff_add hρ hF_diff hF_ext hF_bound N
  let r2 : ℝ := (ρ ^ 2)⁻¹
  have hr2_nn : 0 ≤ r2 := by positivity
  have hr2_lt : r2 < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hgeom := (hasSum_geometric_of_lt_one hr2_nn hr2_lt).mul_left (r2 ^ N)
  refine hsumm.tsum_le_of_sum_le fun S ↦ ?_
  let u : ℕ → ℝ := fun k ↦ |chebyshevCoeff f (k + N)| * ρ ^ (k + N)
  let v : ℕ → ℝ := fun k ↦ (ρ⁻¹) ^ (k + N)
  have huv : ∀ k : ℕ, |chebyshevCoeff f (k + N)| = u k * v k := fun k ↦ by
    dsimp [u, v]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow, mul_one]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have hu_le : ∑ k ∈ S, u k ^ 2 ≤ 4 * M ^ 2 := by
    let S_shift : Finset ℕ := S.image (· + N)
    have hu_term : ∀ k ∈ S,
        u k ^ 2 ≤ 4 * (‖TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
          ((k + N : ℕ) : ℤ)‖ ^ 2 * ρ ^ (2 * (k + N))) := fun k _ ↦ by
      dsimp [u]
      rw [chebyshevCoeff_eq_bernsteinChebyshevCoeff hρ hF_diff hF_ext (k + N),
        Polynomial.Chebyshev.bernsteinChebyshevCoeff_def,
        ite_eq_right (by omega : k + N ≠ 0), abs_mul, abs_of_pos two_pos, mul_pow, mul_pow]
      have hre_le : |(TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
          ((k + N : ℕ) : ℤ)).re| ^ 2 ≤
          ‖TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 ((k + N : ℕ) : ℤ)‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      have hp_eq : (ρ ^ (k + N)) ^ 2 = ρ ^ (2 * (k + N)) := by
        rw [← pow_mul, mul_comm]
      rw [hp_eq]
      have hpow_nn : 0 ≤ ρ ^ (2 * (k + N)) := pow_nonneg hρ0.le (2 * (k + N))
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hre_le hpow_nn) (by norm_num)
    calc ∑ k ∈ S, u k ^ 2
        ≤ ∑ k ∈ S, 4 * (‖TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1
            ((k + N : ℕ) : ℤ)‖ ^ 2 * ρ ^ (2 * (k + N))) := Finset.sum_le_sum hu_term
      _ = 4 * ∑ m ∈ S_shift,
            ‖TauCeti.circleLaurentCoeff (F ∘ Complex.joukowsky) 0 1 (m : ℤ)‖ ^ 2 *
              ρ ^ (2 * m) := by
          rw [← Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
      _ ≤ 4 * M ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sq_circleLaurentCoeff_le hρ hF_diff hF_bound S_shift)
            (by norm_num)
  have hv_le : ∑ k ∈ S, v k ^ 2 ≤ ρ ^ 2 / ((ρ ^ 2 - 1) * (ρ ^ N) ^ 2) := by
    have hv_eq : ∀ k : ℕ, v k ^ 2 = r2 ^ N * r2 ^ k := fun k ↦ by
      dsimp [v, r2]
      rw [← pow_mul, mul_comm _ 2, pow_mul, inv_pow, pow_add, mul_comm]
    calc ∑ k ∈ S, v k ^ 2
        = ∑ k ∈ S, r2 ^ N * r2 ^ k := Finset.sum_congr rfl fun k _ ↦ hv_eq k
      _ ≤ r2 ^ N * (1 - r2)⁻¹ :=
          (hgeom.summable.sum_le_tsum S fun _ _ ↦ by positivity).trans_eq hgeom.tsum_eq
      _ = ρ ^ 2 / ((ρ ^ 2 - 1) * (ρ ^ N) ^ 2) := by
          dsimp [r2]
          rw [inv_pow, ← pow_mul, mul_comm 2 N, pow_mul]
          have hρ2_ne : ρ ^ 2 - 1 ≠ 0 := hρ2.ne'
          field_simp
  have hprod_le :
      (∑ k ∈ S, |chebyshevCoeff f (k + N)|) ^ 2 ≤
        (2 * ρ * M / (Real.sqrt (ρ ^ 2 - 1) * ρ ^ N)) ^ 2 := by
    simp_rw [huv]
    calc (∑ k ∈ S, u k * v k) ^ 2
        ≤ (∑ k ∈ S, u k ^ 2) * ∑ k ∈ S, v k ^ 2 := hcs
      _ ≤ (4 * M ^ 2) * (ρ ^ 2 / ((ρ ^ 2 - 1) * (ρ ^ N) ^ 2)) :=
          mul_le_mul hu_le hv_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (2 * ρ * M / (Real.sqrt (ρ ^ 2 - 1) * ρ ^ N)) ^ 2 := by
          rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hρ2.le]; ring
  have hrhs_nn : 0 ≤ 2 * ρ * M / (Real.sqrt (ρ ^ 2 - 1) * ρ ^ N) := by positivity
  exact le_of_sq_le_sq hprod_le hrhs_nn

/-- Rationalized $\ell^1$ Chebyshev tail bound
$\sum_{k=0}^\infty |\gamma_{k + N}(f)| \le \frac{2 \rho^2 M}{(\rho^2 - 1)\,\rho^N}$ (used directly
in the Lanczos quadrature error analysis). -/
theorem tsum_abs_chebyshevCoeff_add_le {ρ M : ℝ} (hρ : 1 < ρ) {f : ℝ → ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-1 : ℝ) 1, F (t : ℂ) = (f t : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, |chebyshevCoeff f (k + N)|) ≤
      2 * ρ ^ 2 * M / ((ρ ^ 2 - 1) * ρ ^ N) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  refine (tsum_abs_chebyshevCoeff_add_le_sqrt hρ hF_diff hF_ext hF_bound hN).trans ?_
  have hsqrt_lt : Real.sqrt (ρ ^ 2 - 1) ≤ ρ := by
    calc Real.sqrt (ρ ^ 2 - 1) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ρ := Real.sqrt_sq hρ0.le
  have hden_pos : 0 < Real.sqrt (ρ ^ 2 - 1) * ρ ^ N := by positivity
  have hden2_pos : 0 < (ρ ^ 2 - 1) * ρ ^ N := by positivity
  rw [div_le_div_iff₀ hden_pos hden2_pos]
  calc 2 * ρ * M * ((ρ ^ 2 - 1) * ρ ^ N)
      = 2 * ρ * M * (Real.sqrt (ρ ^ 2 - 1) * Real.sqrt (ρ ^ 2 - 1)) * ρ ^ N := by
        rw [Real.mul_self_sqrt hρ2.le]; ring
    _ = (2 * ρ * M * Real.sqrt (ρ ^ 2 - 1) * ρ ^ N) * Real.sqrt (ρ ^ 2 - 1) := by ring
    _ ≤ (2 * ρ * M * Real.sqrt (ρ ^ 2 - 1) * ρ ^ N) * ρ :=
        mul_le_mul_of_nonneg_left hsqrt_lt (by positivity)
    _ = 2 * ρ ^ 2 * M * (Real.sqrt (ρ ^ 2 - 1) * ρ ^ N) := by ring

/-! ### Section 2.2: Shifted inverse square root and reciprocal on Bernstein ellipses -/

/-- Shifted inverse square root $g(t) = (c + h t)^{-1/2}$ on $[-1, 1]$. -/
noncomputable def shiftedInvSqrt (a b t : ℝ) : ℝ :=
  1 / Real.sqrt (fromUnitInterval a b t)

/-- Explicit formula for `shiftedInvSqrt`. -/
theorem shiftedInvSqrt_def (a b t : ℝ) :
    shiftedInvSqrt a b t = 1 / Real.sqrt (fromUnitInterval a b t) := by rfl

/-- Real-power characterization `shiftedInvSqrt a b t = (fromUnitInterval a b t) ^ (-1 / 2 : ℝ)`
whenever $c + h t \ge 0$. -/
theorem shiftedInvSqrt_eq_rpow {a b t : ℝ} (ht : 0 ≤ fromUnitInterval a b t) :
    shiftedInvSqrt a b t = (fromUnitInterval a b t) ^ (-1 / 2 : ℝ) := by
  rw [shiftedInvSqrt_def, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg ht, neg_div]

/-- Shifted reciprocal $q(t) = (c + h t)^{-1}$ on $[-1, 1]$. -/
noncomputable def shiftedInv (a b t : ℝ) : ℝ :=
  (fromUnitInterval a b t)⁻¹

/-- Explicit formula for `shiftedInv`. -/
theorem shiftedInv_def (a b t : ℝ) :
    shiftedInv a b t = (fromUnitInterval a b t)⁻¹ := by rfl

/-- Complex holomorphic extension $G(z) = (c + h z)^{-1/2}$ of `shiftedInvSqrt`. -/
noncomputable def shiftedInvSqrtComplex (a b : ℝ) (z : ℂ) : ℂ :=
  ((intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * z) ^ (-1 / 2 : ℂ)

/-- Explicit formula for `shiftedInvSqrtComplex`. -/
theorem shiftedInvSqrtComplex_def (a b : ℝ) (z : ℂ) :
    shiftedInvSqrtComplex a b z =
      ((intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * z) ^ (-1 / 2 : ℂ) := by rfl

/-- Complex holomorphic extension $Q(z) = (c + h z)^{-1}$ of `shiftedInv`. -/
noncomputable def shiftedInvComplex (a b : ℝ) (z : ℂ) : ℂ :=
  ((intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * z)⁻¹

/-- Explicit formula for `shiftedInvComplex`. -/
theorem shiftedInvComplex_def (a b : ℝ) (z : ℂ) :
    shiftedInvComplex a b z =
      ((intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * z)⁻¹ := by rfl

/-- Exact Bernstein-ellipse maximum modulus
$M_g(\rho) = 1 / \sqrt{c - h (\rho + \rho^{-1}) / 2}$ for `shiftedInvSqrtComplex`. -/
noncomputable def maxModulusInvSqrt (a b ρ : ℝ) : ℝ :=
  1 / Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))

/-- Explicit formula for `maxModulusInvSqrt`. -/
theorem maxModulusInvSqrt_def (a b ρ : ℝ) :
    maxModulusInvSqrt a b ρ =
      1 / Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2)) := by rfl

/-- Exact Bernstein-ellipse maximum modulus
$M_q(\rho) = 1 / (c - h (\rho + \rho^{-1}) / 2)$ for `shiftedInvComplex`. -/
noncomputable def maxModulusInv (a b ρ : ℝ) : ℝ :=
  1 / (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))

/-- Explicit formula for `maxModulusInv`. -/
theorem maxModulusInv_def (a b ρ : ℝ) :
    maxModulusInv a b ρ =
      1 / (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2)) := by rfl

/-- Equivalence between the singularity-avoidance bound
$\rho < c / h + \sqrt{(c / h)^2 - 1}$ and $(\rho + \rho^{-1}) / 2 < c / h$ for $\rho > 1$ and
$0 < a < b$. -/
theorem rho_lt_singularity_iff {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ) :
    ρ < intervalCenter a b / intervalHalfWidth a b +
        Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1) ↔
      (ρ + ρ⁻¹) / 2 < intervalCenter a b / intervalHalfWidth a b := by
  let u : ℝ := intervalCenter a b / intervalHalfWidth a b
  have hu1 : 1 < u := one_lt_intervalCenter_div_intervalHalfWidth ha hab
  have hsu_pos : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
  have hsu_sq : Real.sqrt (u ^ 2 - 1) ^ 2 = u ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let ρ_max : ℝ := u + Real.sqrt (u ^ 2 - 1)
  have hρmax_inv : ρ_max⁻¹ = u - Real.sqrt (u ^ 2 - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [ρ_max]; nlinarith
  have hu_eq : u = (ρ_max + ρ_max⁻¹) / 2 := by rw [hρmax_inv]; dsimp [ρ_max]; ring
  change ρ < ρ_max ↔ (ρ + ρ⁻¹) / 2 < u
  rw [hu_eq]
  have hρmax_pos : 0 < ρ_max := by dsimp [ρ_max]; linarith
  have hmul_gt : 1 < ρ * ρ_max := by
    have : 1 < ρ_max := by dsimp [ρ_max]; linarith
    nlinarith
  have hdiff : (ρ_max + ρ_max⁻¹) / 2 - (ρ + ρ⁻¹) / 2 =
      (ρ_max - ρ) * (ρ * ρ_max - 1) / (2 * ρ * ρ_max) := by
    field_simp; ring
  constructor
  · intro hlt
    have hpos : 0 < (ρ_max - ρ) * (ρ * ρ_max - 1) / (2 * ρ * ρ_max) :=
      div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hmul_gt)) (by positivity)
    linarith
  · intro hlt
    have hpos : 0 < (ρ_max - ρ) * (ρ * ρ_max - 1) / (2 * ρ * ρ_max) := by linarith
    have hnum_pos : 0 < (ρ_max - ρ) * (ρ * ρ_max - 1) :=
      (div_pos_iff_of_pos_right (by positivity : 0 < 2 * ρ * ρ_max)).mp hpos
    nlinarith

/-- Under equation (2.11), the minimum real margin $c - h (\rho + \rho^{-1}) / 2$ is strictly
positive. -/
theorem margin_pos_of_rho_bounds {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    0 < intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2) := by
  have hh : 0 < intervalHalfWidth a b := intervalHalfWidth_pos hab
  have hlt := (lt_div_iff₀ hh).mp ((rho_lt_singularity_iff ha hab hρ).mp hρ_ub)
  linarith

/-- For every $w \in \mathcal{E}_\rho$, $\mathrm{Re}(c + h w) > c - h (\rho + \rho^{-1}) / 2 > 0$
whenever $\rho$ satisfies equation (2.11). -/
theorem re_shiftedLinear_pos_on_bernsteinEllipse {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse ρ) :
    0 < ((intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * w).re := by
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hh : 0 < intervalHalfWidth a b := intervalHalfWidth_pos hab
  have ha_pos : 0 < Complex.bernsteinSemiMajor ρ :=
    Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hcart := (Complex.mem_bernsteinEllipse_iff hρ).mp hw
  have hre_sq : (w.re / Complex.bernsteinSemiMajor ρ) ^ 2 < 1 := by
    nlinarith [sq_nonneg (w.im / Complex.bernsteinSemiMinor ρ)]
  have hre_abs : |w.re / Complex.bernsteinSemiMajor ρ| < 1 := by
    rwa [← sq_lt_one_iff_abs_lt_one]
  have hre_gt : -Complex.bernsteinSemiMajor ρ < w.re := by
    have := (abs_lt.mp hre_abs).1
    rw [lt_div_iff₀ ha_pos] at this
    linarith
  rw [Complex.bernsteinSemiMajor_def] at hre_gt
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  nlinarith

/-- Complex differentiability of `shiftedInvSqrtComplex a b` on `Complex.bernsteinEllipse ρ`. -/
theorem differentiableOn_shiftedInvSqrtComplex {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    DifferentiableOn ℂ (shiftedInvSqrtComplex a b) (Complex.bernsteinEllipse ρ) := by
  rw [funext (shiftedInvSqrtComplex_def a b)]
  refine DifferentiableOn.cpow_const (by fun_prop) fun w hw ↦ ?_
  exact Complex.mem_slitPlane_iff.mpr
    (Or.inl (re_shiftedLinear_pos_on_bernsteinEllipse ha hab hρ hρ_ub hw))

/-- Complex differentiability of `shiftedInvComplex a b` on `Complex.bernsteinEllipse ρ`. -/
theorem differentiableOn_shiftedInvComplex {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    DifferentiableOn ℂ (shiftedInvComplex a b) (Complex.bernsteinEllipse ρ) := by
  rw [funext (shiftedInvComplex_def a b)]
  refine DifferentiableOn.inv (by fun_prop) fun w hw h0 ↦ ?_
  have hpos := re_shiftedLinear_pos_on_bernsteinEllipse ha hab hρ hρ_ub hw
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Restriction of `shiftedInvSqrtComplex a b` to $t \in [-1, 1]$ agrees with
`shiftedInvSqrt a b`. -/
theorem shiftedInvSqrtComplex_ofReal {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    shiftedInvSqrtComplex a b (t : ℂ) = (shiftedInvSqrt a b t : ℂ) := by
  have hpos : 0 < fromUnitInterval a b t := fromUnitInterval_pos ha hab ht
  rw [shiftedInvSqrtComplex_def, shiftedInvSqrt_eq_rpow hpos.le]
  have hlin : (intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * (t : ℂ) =
      (fromUnitInterval a b t : ℂ) := by rw [fromUnitInterval_def]; push_cast; ring
  have hexp : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hlin, hexp, ← Complex.ofReal_cpow hpos.le]

/-- Restriction of `shiftedInvComplex a b` to $t \in \mathbb{R}$ agrees with `shiftedInv a b`. -/
theorem shiftedInvComplex_ofReal (a b t : ℝ) :
    shiftedInvComplex a b (t : ℂ) = (shiftedInv a b t : ℂ) := by
  rw [shiftedInvComplex_def, shiftedInv_def, fromUnitInterval_def]
  push_cast; rfl

/-- Squared-modulus formula for $c + h J(r e^{i\theta})$ (Lemma 2.2):
$\|c + h J(r e^{i\theta})\|^2 = (c + h a_r \cos\theta)^2 + h^2 (a_r^2 - 1)\sin^2\theta \ge
(c - h a_r)^2$. -/
private lemma norm_shiftedLinear_ge_on_closure {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    {z : ℂ} (hz1 : ρ⁻¹ ≤ ‖z‖) (hz2 : ‖z‖ ≤ ρ) :
    intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2) ≤
      ‖(intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * Complex.joukowsky z‖ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hm_pos := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hh_pos := intervalHalfWidth_pos hab
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := (inv_pos.mpr hρ0).trans_le hz1
  have har_le : (r + r⁻¹) / 2 ≤ (ρ + ρ⁻¹) / 2 := by
    have hmul : 1 ≤ r * ρ := (inv_le_iff_one_le_mul₀ hρ0).mp hz1
    have hdiff : (ρ + ρ⁻¹) / 2 - (r + r⁻¹) / 2 = (ρ - r) * (r * ρ - 1) / (2 * r * ρ) := by
      field_simp; ring
    have hnn : 0 ≤ (ρ - r) * (r * ρ - 1) / (2 * r * ρ) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hz2) (sub_nonneg.mpr hmul)) (by positivity)
    linarith
  let c := intervalCenter a b
  let h := intervalHalfWidth a b
  let ar := (r + r⁻¹) / 2
  let br := (r - r⁻¹) / 2
  have har_ge_one : 1 ≤ ar := by
    have : ar - 1 = (r - 1) ^ 2 / (2 * r) := by dsimp [ar]; field_simp; ring
    have : 0 ≤ (r - 1) ^ 2 / (2 * r) := by positivity
    linarith
  have hconf : ar ^ 2 - br ^ 2 = 1 := by
    dsimp [ar, br]
    calc ((r + r⁻¹) / 2) ^ 2 - ((r - r⁻¹) / 2) ^ 2 = r * r⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hr_pos.ne'
  let ux : ℝ := z.re / r
  let uy : ℝ := z.im / r
  have hu_sq : ux ^ 2 + uy ^ 2 = 1 := by
    dsimp [ux, uy]
    rw [div_pow, div_pow, ← add_div]
    have : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
      dsimp [r]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [this, div_self (pow_ne_zero 2 hr_pos.ne')]
  have hux_ge : -1 ≤ ux := by
    have habs : |ux| ≤ 1 := by nlinarith [sq_abs ux, sq_nonneg (|ux| - 1)]
    exact (abs_le.mp habs).1
  have hj_re : (Complex.joukowsky z).re = ar * ux := by
    dsimp [ar, ux, r]
    rw [Complex.joukowsky_def]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
    have hr_ne : ‖z‖ ≠ 0 := hr_pos.ne'
    field_simp
  have hj_im : (Complex.joukowsky z).im = br * uy := by
    dsimp [br, uy, r]
    rw [Complex.joukowsky_def]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq]
    have hr_ne : ‖z‖ ≠ 0 := hr_pos.ne'
    field_simp; ring
  let d : ℂ := (c : ℂ) + (h : ℂ) * Complex.joukowsky z
  have hd_sq : ‖d‖ ^ 2 = (c + h * ar * ux) ^ 2 + h ^ 2 * (ar ^ 2 - 1) * uy ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hd_re : d.re = c + h * ar * ux := by dsimp [d]; simp [hj_re]; ring
    have hd_im : d.im = h * br * uy := by dsimp [d]; simp [hj_im]; ring
    rw [hd_re, hd_im]
    linear_combination -h ^ 2 * uy ^ 2 * hconf
  have hmin_r : 0 < c - h * ar := by dsimp [c, h, ar] at *; nlinarith
  have hc_add_ge : c - h * ar ≤ c + h * ar * ux := by
    have har_nn : 0 ≤ h * ar := mul_nonneg hh_pos.le (by linarith)
    nlinarith [hux_ge, mul_le_mul_of_nonneg_left hux_ge har_nn]
  have hd_sq_ge : (c - h * ar) ^ 2 ≤ ‖d‖ ^ 2 := by
    rw [hd_sq]
    have hterm2 : 0 ≤ h ^ 2 * (ar ^ 2 - 1) * uy ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg h) (by nlinarith)) (sq_nonneg uy)
    have hterm1 : (c - h * ar) ^ 2 ≤ (c + h * ar * ux) ^ 2 :=
      pow_le_pow_left₀ hmin_r.le hc_add_ge 2
    linarith
  have hd_ge_r : c - h * ar ≤ ‖d‖ := by
    rw [← Real.sqrt_sq hmin_r.le, ← Real.sqrt_sq (norm_nonneg d)]
    exact Real.sqrt_le_sqrt hd_sq_ge
  dsimp [c, h, ar, d] at *
  nlinarith

/-- Pointwise modulus upper bound $\|G(w)\| \le M_g(\rho)$ on `Complex.bernsteinEllipse ρ`. -/
theorem norm_shiftedInvSqrtComplex_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse ρ) :
    ‖shiftedInvSqrtComplex a b w‖ ≤ maxModulusInvSqrt a b ρ := by
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  rw [Complex.bernsteinEllipse_def] at hw
  rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
  have hge := norm_shiftedLinear_ge_on_closure ha hab hρ hρ_ub hz1.le hz2.le
  rw [shiftedInvSqrtComplex_def, maxModulusInvSqrt_def]
  have hexp : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, Complex.norm_cpow_real, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hge)

/-- Pointwise modulus upper bound $\|Q(w)\| \le M_q(\rho)$ on `Complex.bernsteinEllipse ρ`. -/
theorem norm_shiftedInvComplex_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse ρ) :
    ‖shiftedInvComplex a b w‖ ≤ maxModulusInv a b ρ := by
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  rw [Complex.bernsteinEllipse_def] at hw
  rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
  have hge := norm_shiftedLinear_ge_on_closure ha hab hρ hρ_ub hz1.le hz2.le
  rw [shiftedInvComplex_def, norm_inv, maxModulusInv_def, one_div]
  exact inv_anti₀ hm hge

/-- **Boundary maximum modulus of $G(z) = (c + h z)^{-1/2}$ on $\partial\mathcal{E}_\rho$**: the
supremum of $\|G(w)\|$ over $J(\{|z| = \rho\})$ equals `maxModulusInvSqrt a b ρ`. -/
theorem sSup_norm_shiftedInvSqrtComplex_boundary {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    sSup ((fun x : ℂ ↦ ‖x‖) ''
        (shiftedInvSqrtComplex a b '' (Complex.joukowsky '' Metric.sphere (0 : ℂ) ρ))) =
      maxModulusInvSqrt a b ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hmem_sphere : (-ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_of_nonneg hρ0.le]
  have hj_neg : Complex.joukowsky (-ρ : ℂ) = (-((ρ + ρ⁻¹) / 2) : ℂ) := by
    rw [Complex.joukowsky_def, inv_neg, ← Complex.ofReal_inv]; push_cast; ring
  have hval_neg : ‖shiftedInvSqrtComplex a b (Complex.joukowsky (-ρ : ℂ))‖ =
      maxModulusInvSqrt a b ρ := by
    rw [shiftedInvSqrtComplex_def, hj_neg]
    have hlin : (intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * (-((ρ + ρ⁻¹) / 2) : ℂ) =
        ((intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    have hexp : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hlin, hexp, Complex.norm_cpow_real, Complex.norm_of_nonneg hm.le,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow,
      maxModulusInvSqrt_def, one_div]
  have hle : ∀ x ∈ (fun x : ℂ ↦ ‖x‖) ''
      (shiftedInvSqrtComplex a b '' (Complex.joukowsky '' Metric.sphere (0 : ℂ) ρ)),
      x ≤ maxModulusInvSqrt a b ρ := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz1 : ρ⁻¹ ≤ ‖z‖ := hz ▸ (inv_lt_one_of_one_lt₀ hρ).le.trans hρ.le
    have hge := norm_shiftedLinear_ge_on_closure ha hab hρ hρ_ub hz1 hz.le
    dsimp only
    rw [shiftedInvSqrtComplex_def, maxModulusInvSqrt_def]
    have hexp : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, Complex.norm_cpow_real, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hm) (Real.sqrt_le_sqrt hge)
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨_, ⟨_, ⟨-ρ, hmem_sphere, rfl⟩, rfl⟩, rfl⟩⟩ hle
  · rw [← hval_neg]
    exact le_csSup ⟨maxModulusInvSqrt a b ρ, hle⟩ ⟨_, ⟨_, ⟨-ρ, hmem_sphere, rfl⟩, rfl⟩, rfl⟩

/-- **Boundary maximum modulus of $Q(z) = (c + h z)^{-1}$ on $\partial\mathcal{E}_\rho$**: the
supremum of $\|Q(w)\|$ over $J(\{|z| = \rho\})$ equals `maxModulusInv a b ρ`. -/
theorem sSup_norm_shiftedInvComplex_boundary {a b ρ : ℝ} (ha : 0 < a) (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    sSup ((fun x : ℂ ↦ ‖x‖) ''
        (shiftedInvComplex a b '' (Complex.joukowsky '' Metric.sphere (0 : ℂ) ρ))) =
      maxModulusInv a b ρ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hmem_sphere : (-ρ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
    rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_of_nonneg hρ0.le]
  have hj_neg : Complex.joukowsky (-ρ : ℂ) = (-((ρ + ρ⁻¹) / 2) : ℂ) := by
    rw [Complex.joukowsky_def, inv_neg, ← Complex.ofReal_inv]; push_cast; ring
  have hval_neg : ‖shiftedInvComplex a b (Complex.joukowsky (-ρ : ℂ))‖ =
      maxModulusInv a b ρ := by
    rw [shiftedInvComplex_def, hj_neg, norm_inv, maxModulusInv_def, one_div]
    have hlin : (intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * (-((ρ + ρ⁻¹) / 2) : ℂ) =
        ((intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlin, Complex.norm_of_nonneg hm.le]
  have hle : ∀ x ∈ (fun x : ℂ ↦ ‖x‖) ''
      (shiftedInvComplex a b '' (Complex.joukowsky '' Metric.sphere (0 : ℂ) ρ)),
      x ≤ maxModulusInv a b ρ := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have hz1 : ρ⁻¹ ≤ ‖z‖ := hz ▸ (inv_lt_one_of_one_lt₀ hρ).le.trans hρ.le
    have hge := norm_shiftedLinear_ge_on_closure ha hab hρ hρ_ub hz1 hz.le
    dsimp only
    rw [shiftedInvComplex_def, norm_inv, maxModulusInv_def, one_div]
    exact inv_anti₀ hm hge
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨_, ⟨_, ⟨-ρ, hmem_sphere, rfl⟩, rfl⟩, rfl⟩⟩ hle
  · rw [← hval_neg]
    exact le_csSup ⟨maxModulusInv a b ρ, hle⟩ ⟨_, ⟨_, ⟨-ρ, hmem_sphere, rfl⟩, rfl⟩, rfl⟩

/-- **Exact supremum modulus of $G(z) = (c + h z)^{-1/2}$ on the open Bernstein ellipse**:
$\sup_{w \in \mathcal{E}_\rho} \|G(w)\| = M_g(\rho)$. -/
theorem sSup_norm_shiftedInvSqrtComplex_bernsteinEllipse {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    sSup ((fun x : ℂ ↦ ‖x‖) '' (shiftedInvSqrtComplex a b '' Complex.bernsteinEllipse ρ)) =
      maxModulusInvSqrt a b ρ := by
  let S := (fun x : ℂ ↦ ‖x‖) '' (shiftedInvSqrtComplex a b '' Complex.bernsteinEllipse ρ)
  have hne : S.Nonempty := ⟨_, ⟨_, ⟨0, Complex.zero_mem_bernsteinEllipse hρ, rfl⟩, rfl⟩⟩
  have hle : ∀ x ∈ S, x ≤ maxModulusInvSqrt a b ρ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact norm_shiftedInvSqrtComplex_le ha hab hρ hρ_ub hw
  apply le_antisymm (csSup_le hne hle)
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2)) ^ (-1 / 2 : ℝ))
      (𝓝[<] ρ) (𝓝 (maxModulusInvSqrt a b ρ)) := by
    have hrhs_eq : (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2)) ^ (-1 / 2 : ℝ) =
        maxModulusInvSqrt a b ρ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow,
        maxModulusInvSqrt_def, one_div]
    rw [← hrhs_eq]
    have hcont : ContinuousAt
        (fun r : ℝ ↦ (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2)) ^ (-1 / 2 : ℝ))
        ρ := by
      refine ContinuousAt.rpow ?_ continuousAt_const (Or.inl hm.ne')
      exact continuousAt_const.sub
        (continuousAt_const.mul ((continuousAt_id.add (continuousAt_inv₀ hρ_ne)).div_const 2))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hw_mem : (-((r + r⁻¹) / 2) : ℂ) ∈ Complex.bernsteinEllipse ρ := by
    have hj : Complex.joukowsky (-r : ℂ) = (-((r + r⁻¹) / 2) : ℂ) := by
      rw [Complex.joukowsky_def, inv_neg, ← Complex.ofReal_inv]; push_cast; ring
    rw [← hj]
    refine Complex.joukowsky_mem_bernsteinEllipse ?_ ?_
    · rw [norm_neg, Complex.norm_of_nonneg hr0.le]; exact (inv_lt_one_of_one_lt₀ hρ).trans hr1
    · rw [norm_neg, Complex.norm_of_nonneg hr0.le]; exact hrρ
  have hm_r : 0 < intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2) :=
    margin_pos_of_rho_bounds ha hab hr1 (hrρ.trans hρ_ub)
  have hval : ‖shiftedInvSqrtComplex a b (-((r + r⁻¹) / 2) : ℂ)‖ =
      (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2)) ^ (-1 / 2 : ℝ) := by
    rw [shiftedInvSqrtComplex_def]
    have hlin : (intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * (-((r + r⁻¹) / 2) : ℂ) =
        ((intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    have hexp : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hlin, hexp, Complex.norm_cpow_real, Complex.norm_of_nonneg hm_r.le]
  rw [← hval]
  exact le_csSup ⟨maxModulusInvSqrt a b ρ, hle⟩ ⟨_, ⟨_, hw_mem, rfl⟩, rfl⟩

/-- **Exact supremum modulus of $Q(z) = (c + h z)^{-1}$ on the open Bernstein ellipse**:
$\sup_{w \in \mathcal{E}_\rho} \|Q(w)\| = M_q(\rho)$. -/
theorem sSup_norm_shiftedInvComplex_bernsteinEllipse {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) :
    sSup ((fun x : ℂ ↦ ‖x‖) '' (shiftedInvComplex a b '' Complex.bernsteinEllipse ρ)) =
      maxModulusInv a b ρ := by
  let S := (fun x : ℂ ↦ ‖x‖) '' (shiftedInvComplex a b '' Complex.bernsteinEllipse ρ)
  have hne : S.Nonempty := ⟨_, ⟨_, ⟨0, Complex.zero_mem_bernsteinEllipse hρ, rfl⟩, rfl⟩⟩
  have hle : ∀ x ∈ S, x ≤ maxModulusInv a b ρ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact norm_shiftedInvComplex_le ha hab hρ hρ_ub hw
  apply le_antisymm (csSup_le hne hle)
  have hm := margin_pos_of_rho_bounds ha hab hρ hρ_ub
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans hρ).ne'
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ 1 / (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2)))
      (𝓝[<] ρ) (𝓝 (maxModulusInv a b ρ)) := by
    rw [maxModulusInv_def]
    have hcont : ContinuousAt
        (fun r : ℝ ↦ 1 / (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2))) ρ := by
      refine continuousAt_const.div ?_ hm.ne'
      exact continuousAt_const.sub
        (continuousAt_const.mul ((continuousAt_id.add (continuousAt_inv₀ hρ_ne)).div_const 2))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with r ⟨hr1, hrρ⟩
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hw_mem : (-((r + r⁻¹) / 2) : ℂ) ∈ Complex.bernsteinEllipse ρ := by
    have hj : Complex.joukowsky (-r : ℂ) = (-((r + r⁻¹) / 2) : ℂ) := by
      rw [Complex.joukowsky_def, inv_neg, ← Complex.ofReal_inv]; push_cast; ring
    rw [← hj]
    refine Complex.joukowsky_mem_bernsteinEllipse ?_ ?_
    · rw [norm_neg, Complex.norm_of_nonneg hr0.le]; exact (inv_lt_one_of_one_lt₀ hρ).trans hr1
    · rw [norm_neg, Complex.norm_of_nonneg hr0.le]; exact hrρ
  have hm_r : 0 < intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2) :=
    margin_pos_of_rho_bounds ha hab hr1 (hrρ.trans hρ_ub)
  have hval : ‖shiftedInvComplex a b (-((r + r⁻¹) / 2) : ℂ)‖ =
      1 / (intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2)) := by
    rw [shiftedInvComplex_def, norm_inv, one_div]
    have hlin : (intervalCenter a b : ℂ) + (intervalHalfWidth a b : ℂ) * (-((r + r⁻¹) / 2) : ℂ) =
        ((intervalCenter a b - intervalHalfWidth a b * ((r + r⁻¹) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hlin, Complex.norm_of_nonneg hm_r.le]
  rw [← hval]
  exact le_csSup ⟨maxModulusInv a b ρ, hle⟩ ⟨_, ⟨_, hw_mem, rfl⟩, rfl⟩

/-! ### Section 2.2: Uniform and Chebyshev-$L^2$ error bounds for $g$ and $q$, and exact $q_k$ -/

/-- **Pointwise uniform error bound for $g_{k_1}$ on $[-1, 1]$**: for $0 < a < b$ and $\rho$
satisfying equation (2.11),
$|g(t) - g_{k_1}(t)| \le \frac{2 \rho^{-k_1}}{(\rho - 1)\sqrt{c - h(\rho + \rho^{-1}) / 2}}$. -/
theorem abs_shiftedInvSqrt_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    (k₁ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |shiftedInvSqrt a b t - (chebyshevTruncated (shiftedInvSqrt a b) k₁).eval t| ≤
      2 * ρ ^ (-(k₁ : ℤ)) /
        ((ρ - 1) * Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine (abs_sub_chebyshevTruncated_le hρ
    (differentiableOn_shiftedInvSqrtComplex ha hab hρ hρ_ub)
    (fun s hs ↦ shiftedInvSqrtComplex_ofReal ha hab.le hs)
    (fun w hw ↦ norm_shiftedInvSqrtComplex_le ha hab hρ hρ_ub hw) k₁ ht).trans_eq ?_
  have h2 : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
  rw [maxModulusInvSqrt_def]
  field_simp

/-- **Supremum-norm error bound for $g_{k_1}$ on $[-1, 1]$**:
$\|g - g_{k_1}\|_\infty \le \frac{2 \rho^{-k_1}}{(\rho - 1)\sqrt{c - h(\rho + \rho^{-1}) / 2}}$. -/
theorem sSup_abs_shiftedInvSqrt_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) (k₁ : ℕ) :
    sSup ((fun t ↦ |shiftedInvSqrt a b t - (chebyshevTruncated (shiftedInvSqrt a b) k₁).eval t|) ''
        Set.Icc (-1 : ℝ) 1) ≤
      2 * ρ ^ (-(k₁ : ℤ)) /
        ((ρ - 1) * Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_shiftedInvSqrt_sub_chebyshevTruncated_le ha hab hρ hρ_ub k₁ ht

/-- **Pointwise uniform error bound for $q_{k_2}$ on $[-1, 1]$**: for $0 < a < b$ and $\rho$
satisfying equation (2.11),
$|q(t) - q_{k_2}(t)| \le \frac{2 \rho^{-k_2}}{(\rho - 1)(c - h(\rho + \rho^{-1}) / 2)}$. -/
theorem abs_shiftedInv_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1))
    (k₂ : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₂).eval t| ≤
      2 * ρ ^ (-(k₂ : ℤ)) /
        ((ρ - 1) * (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine (abs_sub_chebyshevTruncated_le hρ
    (differentiableOn_shiftedInvComplex ha hab hρ hρ_ub)
    (fun s _ ↦ shiftedInvComplex_ofReal a b s)
    (fun w hw ↦ norm_shiftedInvComplex_le ha hab hρ hρ_ub hw) k₂ ht).trans_eq ?_
  have h2 : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
  rw [maxModulusInv_def]
  field_simp

/-- **Supremum-norm error bound for $q_{k_2}$ on $[-1, 1]$**:
$\|q - q_{k_2}\|_\infty \le \frac{2 \rho^{-k_2}}{(\rho - 1)(c - h(\rho + \rho^{-1}) / 2)}$. -/
theorem sSup_abs_shiftedInv_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) (k₂ : ℕ) :
    sSup ((fun t ↦ |shiftedInv a b t - (chebyshevTruncated (shiftedInv a b) k₂).eval t|) ''
        Set.Icc (-1 : ℝ) 1) ≤
      2 * ρ ^ (-(k₂ : ℤ)) /
        ((ρ - 1) * (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, by norm_num⟩) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact abs_shiftedInv_sub_chebyshevTruncated_le ha hab hρ hρ_ub k₂ ht

/-- **Chebyshev weighted $L^2$ error bound for $g_{k_1}$**:
$\|g - g_{k_1}\|_C \le \sqrt{\frac{2\pi}{\rho^2 - 1}}\,
\frac{\rho^{-k_1}}{\sqrt{c - h(\rho + \rho^{-1}) / 2}}$. -/
theorem chebyshevNorm_shiftedInvSqrt_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a)
    (hab : a < b) (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) (k₁ : ℕ) :
    chebyshevNorm (fun t ↦ shiftedInvSqrt a b t -
        (chebyshevTruncated (shiftedInvSqrt a b) k₁).eval t) ≤
      Real.sqrt (2 * Real.pi / (ρ ^ 2 - 1)) *
        (ρ ^ (-(k₁ : ℤ)) /
          Real.sqrt (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine (chebyshevNorm_sub_chebyshevTruncated_le hρ
    (differentiableOn_shiftedInvSqrtComplex ha hab hρ hρ_ub)
    (fun s hs ↦ shiftedInvSqrtComplex_ofReal ha hab.le hs)
    (fun w hw ↦ norm_shiftedInvSqrtComplex_le ha hab hρ hρ_ub hw) k₁).trans_eq ?_
  rw [maxModulusInvSqrt_def]; ring

/-- **Chebyshev weighted $L^2$ error bound for $q_{k_2}$**:
$\|q - q_{k_2}\|_C \le \sqrt{\frac{2\pi}{\rho^2 - 1}}\,
\frac{\rho^{-k_2}}{c - h(\rho + \rho^{-1}) / 2}$. -/
theorem chebyshevNorm_shiftedInv_sub_chebyshevTruncated_le {a b ρ : ℝ} (ha : 0 < a) (hab : a < b)
    (hρ : 1 < ρ)
    (hρ_ub : ρ < intervalCenter a b / intervalHalfWidth a b +
      Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1)) (k₂ : ℕ) :
    chebyshevNorm (fun t ↦ shiftedInv a b t -
        (chebyshevTruncated (shiftedInv a b) k₂).eval t) ≤
      Real.sqrt (2 * Real.pi / (ρ ^ 2 - 1)) *
        (ρ ^ (-(k₂ : ℤ)) / (intervalCenter a b - intervalHalfWidth a b * ((ρ + ρ⁻¹) / 2))) := by
  refine (chebyshevNorm_sub_chebyshevTruncated_le hρ
    (differentiableOn_shiftedInvComplex ha hab hρ hρ_ub)
    (fun s _ ↦ shiftedInvComplex_ofReal a b s)
    (fun w hw ↦ norm_shiftedInvComplex_le ha hab hρ hρ_ub hw) k₂).trans_eq ?_
  rw [maxModulusInv_def]; ring

/-- **Closed-form Chebyshev expansion coefficients for the shifted reciprocal
$q(t) = (c + h t)^{-1}$**:
for $0 < a < b$ and $r = (\sqrt{a b} - c) / h$ ($|r| < 1$),
$\gamma_k(q) = \frac{2 - \delta_{k0}}{\sqrt{a b}}\,r^k$ for every $k \in \mathbb{N}$. -/
theorem chebyshevCoeff_shiftedInv {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : ℕ) :
    chebyshevCoeff (shiftedInv a b) k =
      (chebyshevFactor k / Real.sqrt (a * b)) *
        ((Real.sqrt (a * b) - intervalCenter a b) / intervalHalfWidth a b) ^ k := by
  let c := intervalCenter a b
  let h := intervalHalfWidth a b
  have hh_pos : 0 < h := intervalHalfWidth_pos hab
  have hab_pos : 0 < a * b := mul_pos ha (ha.trans hab)
  have hsab_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have hc_sq : c ^ 2 - h ^ 2 = a * b := intervalCenter_sq_sub_intervalHalfWidth_sq a b
  let r : ℝ := (Real.sqrt (a * b) - c) / h
  have hr_quad : h * r ^ 2 + 2 * c * r + h = 0 := by
    dsimp [r]
    have hh_ne : h ≠ 0 := hh_pos.ne'
    field_simp
    nlinarith [Real.sq_sqrt hab_pos.le]
  have hr_abs : |r| < 1 := by
    have hc_gt : Real.sqrt (a * b) < c := by
      have hdiff_sq : c ^ 2 - Real.sqrt (a * b) ^ 2 = h ^ 2 := by
        rw [Real.sq_sqrt hab_pos.le]; linarith
      have hc_pos : 0 < c := intervalCenter_pos ha hab.le
      nlinarith
    have hr_neg : r < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hc_gt) hh_pos
    have hr_gt_neg_one : -1 < r := by
      dsimp [r]
      rw [lt_div_iff₀ hh_pos]
      have : c - h = a := intervalCenter_sub_intervalHalfWidth a b
      have ha_lt_sab : a < Real.sqrt (a * b) := by
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
          _ < Real.sqrt (a * b) := Real.sqrt_lt_sqrt (sq_nonneg a) (by nlinarith)
      linarith
    exact abs_lt.mpr ⟨hr_gt_neg_one, hr_neg.trans zero_lt_one⟩
  let g : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ shiftedInv a b x.1, by
      refine Continuous.inv₀ ?_ fun x ↦ (fromUnitInterval_pos ha hab.le x.2).ne'
      simp_rw [fromUnitInterval_def]; fun_prop⟩
  let coeff : ℕ → ℝ := fun m ↦ (chebyshevFactor m / Real.sqrt (a * b)) * r ^ m
  have hsum : HasSum (fun m : ℕ ↦
      coeff m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) g := by
    have hmaj : Summable (fun m : ℕ ↦ (2 / Real.sqrt (a * b)) * |r| ^ m) :=
      (summable_geometric_of_lt_one (abs_nonneg r) hr_abs).mul_left _
    have hser_summ : Summable (fun m : ℕ ↦
        coeff m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
      refine Summable.of_norm_bounded hmaj fun m ↦ ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hT_le : ‖(Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ ≤ 1 := by
        refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
        rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply]
        exact Polynomial.Chebyshev.abs_eval_T_real_le_one m (abs_le.mpr x.2)
      have hc_le : |coeff m| ≤ (2 / Real.sqrt (a * b)) * |r| ^ m := by
        dsimp [coeff]
        rw [abs_mul, abs_pow, abs_div, abs_of_pos hsab_pos, abs_of_pos (chebyshevFactor_pos m)]
        have hf_le : chebyshevFactor m ≤ 2 := by
          rcases eq_or_ne m 0 with rfl | hm
          · norm_num
          · rw [chebyshevFactor_of_ne_zero hm]
        gcongr
      calc |coeff m| * ‖(Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖
          ≤ |coeff m| * 1 := mul_le_mul_of_nonneg_left hT_le (abs_nonneg _)
        _ ≤ (2 / Real.sqrt (a * b)) * |r| ^ m := by rwa [mul_one]
    have htsum_eq : (∑' m : ℕ,
        coeff m • (Polynomial.Chebyshev.T ℝ m).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = g := by
      ext x
      have heval := hser_summ.hasSum.map (ContinuousMap.evalCLM ℝ x)
        (ContinuousMap.evalCLM ℝ x).continuous
      rw [ContinuousMap.evalCLM_apply] at heval
      rw [← heval.tsum_eq]
      let θ : ℝ := Real.arccos x.1
      have hx_cos : Real.cos θ = x.1 := Real.cos_arccos x.2.1 x.2.2
      let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hw_norm : ‖w‖ < 1 := by
        dsimp [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr_abs
      have hgeom_w := hasSum_geometric_of_norm_lt_one hw_norm
      have hre_w := hgeom_w.map Complex.reCLM Complex.reCLM.continuous
      rw [Complex.reCLM_apply] at hre_w
      have hw_re_term : ∀ m : ℕ, (w ^ m).re = r ^ m * (Polynomial.Chebyshev.T ℝ m).eval x.1 := by
        intro m
        dsimp [w]
        rw [mul_pow, ← Complex.exp_nat_mul, show (m : ℂ) * ((θ : ℂ) * Complex.I) =
          (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, ← hx_cos,
          Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      have hden_pos : 0 < 1 - 2 * r * x.1 + r ^ 2 := by
        have hident_sq : 1 - 2 * r * x.1 + r ^ 2 = (r - Real.cos θ) ^ 2 + Real.sin θ ^ 2 := by
          rw [← hx_cos]
          linear_combination -Real.cos_sq_add_sin_sq θ
        rw [hident_sq]
        rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin_ne
        · have hcos_abs : |Real.cos θ| = 1 := by
            have hcs := Real.cos_sq_add_sin_sq θ
            rw [hsin0] at hcs
            have hcs1 : Real.cos θ ^ 2 = 1 := by linarith
            exact sq_eq_one_iff.mp hcs1 |>.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
          have hne : r ≠ Real.cos θ := fun heq ↦ by rw [heq, hcos_abs] at hr_abs; linarith
          exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hsin_ne)
      have hre_val : ((1 - w)⁻¹).re = (1 - r * x.1) / (1 - 2 * r * x.1 + r ^ 2) := by
        have h1w : 1 - w = ⟨1 - r * Real.cos θ, -(r * Real.sin θ)⟩ := by
          dsimp [w]
          rw [Complex.exp_ofReal_mul_I]
          apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        have hnsq : Complex.normSq (1 - w) = 1 - 2 * r * x.1 + r ^ 2 := by
          rw [h1w, Complex.normSq_mk, ← hx_cos]
          linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
        rw [Complex.inv_re, hnsq, h1w, hx_cos]
      have hident : (1 / Real.sqrt (a * b)) * (2 * ((1 - w)⁻¹).re - 1) = shiftedInv a b x.1 := by
        rw [hre_val, shiftedInv_def, fromUnitInterval_def]
        have hden_ne : 1 - 2 * r * x.1 + r ^ 2 ≠ 0 := hden_pos.ne'
        have hsab_ne : Real.sqrt (a * b) ≠ 0 := hsab_pos.ne'
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have hdef : h * r = Real.sqrt (a * b) - c := mul_div_cancel₀ _ hh_ne
        have hcross : (1 - r ^ 2) * (c + h * x.1) =
            Real.sqrt (a * b) * (1 - 2 * r * x.1 + r ^ 2) := by
          have h1 : Real.sqrt (a * b) = c + h * r := by linarith
          calc (1 - r ^ 2) * (c + h * x.1)
              = (c + h * r) * (1 - 2 * r * x.1 + r ^ 2) +
                  (x.1 - r) * (h * r ^ 2 + 2 * c * r + h) := by ring
            _ = (c + h * r) * (1 - 2 * r * x.1 + r ^ 2) := by rw [hr_quad]; ring
            _ = Real.sqrt (a * b) * (1 - 2 * r * x.1 + r ^ 2) := by rw [← h1]
        have h1_r2_ne : 1 - r ^ 2 ≠ 0 :=
          ne_of_gt (by rw [sub_pos, sq_lt_one_iff_abs_lt_one]; exact hr_abs)
        calc (1 / Real.sqrt (a * b)) * (2 * ((1 - r * x.1) / (1 - 2 * r * x.1 + r ^ 2)) - 1)
            = (1 - r ^ 2) / (Real.sqrt (a * b) * (1 - 2 * r * x.1 + r ^ 2)) := by
              field_simp; ring
          _ = (1 - r ^ 2) / ((1 - r ^ 2) * (c + h * x.1)) := by rw [← hcross]
          _ = (c + h * x.1)⁻¹ := by
              rw [div_mul_cancel_left₀ h1_r2_ne]
      have hcomb : HasSum (fun m : ℕ ↦
          coeff m * (Polynomial.Chebyshev.T ℝ m).eval x.1) (shiftedInv a b x.1) := by
        have h2 := (hre_w.mul_left 2).mul_left (1 / Real.sqrt (a * b))
        have h0 : HasSum (fun m : ℕ ↦ if m = 0 then -(1 / Real.sqrt (a * b)) else 0)
            (-(1 / Real.sqrt (a * b))) := hasSum_ite_eq 0 _
        have hadd := h2.add h0
        have hrhs : 1 / Real.sqrt (a * b) * (2 * (1 - w)⁻¹.re) + -(1 / Real.sqrt (a * b)) =
            shiftedInv a b x.1 := by
          rw [← hident]; ring
        rw [hrhs] at hadd
        refine hadd.congr_fun fun m ↦ ?_
        dsimp [Function.comp_def, coeff]
        rw [hw_re_term m]
        rcases eq_or_ne m 0 with rfl | hm0
        · simp; ring
        · rw [ite_eq_right hm0, chebyshevFactor_of_ne_zero hm0]; ring
      exact hcomb.tsum_eq
    exact htsum_eq ▸ hser_summ.hasSum
  exact chebyshevCoeff_eq_of_hasSum (fun _ _ ↦ rfl) hsum k

/-- Explicit zeroth Chebyshev coefficient $\gamma_0(q) = 1 / \sqrt{a b}$ of the shifted reciprocal
$q(t) = (c + h t)^{-1}$ for $0 < a < b$. -/
@[simp]
theorem chebyshevCoeff_shiftedInv_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    chebyshevCoeff (shiftedInv a b) 0 = 1 / Real.sqrt (a * b) := by
  rw [chebyshevCoeff_shiftedInv ha hab 0, chebyshevFactor_zero, pow_zero, mul_one]

/-- Explicit first Chebyshev coefficient
$\gamma_1(q) = \frac{2}{h}\left(1 - \frac{c}{\sqrt{a b}}\right)$ of the shifted reciprocal
$q(t) = (c + h t)^{-1}$ for $0 < a < b$. -/
theorem chebyshevCoeff_shiftedInv_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    chebyshevCoeff (shiftedInv a b) 1 =
      (2 / intervalHalfWidth a b) * (1 - intervalCenter a b / Real.sqrt (a * b)) := by
  have hsab_ne : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha (ha.trans hab))).ne'
  have hh_ne : intervalHalfWidth a b ≠ 0 := (intervalHalfWidth_pos hab).ne'
  rw [chebyshevCoeff_shiftedInv ha hab 1, chebyshevFactor_succ, pow_one]
  field_simp

/-- Degree-$0$ truncated Chebyshev expansion $q_0 = \frac{1}{\sqrt{a b}}$ of `shiftedInv a b`. -/
theorem chebyshevTruncated_shiftedInv_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    chebyshevTruncated (shiftedInv a b) 0 = Polynomial.C (1 / Real.sqrt (a * b)) := by
  rw [chebyshevTruncated_def, Finset.sum_range_one, chebyshevCoeff_shiftedInv_zero ha hab,
    Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.smul_eq_C_mul, mul_one]

/-- Degree-$1$ truncated Chebyshev expansion of `shiftedInv a b` in monomial form:
$q_1(X) = \frac{1}{\sqrt{a b}} + \frac{2}{h}\left(1 - \frac{c}{\sqrt{a b}}\right) X$. -/
theorem chebyshevTruncated_shiftedInv_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    chebyshevTruncated (shiftedInv a b) 1 =
      Polynomial.C (1 / Real.sqrt (a * b)) +
        Polynomial.C ((2 / intervalHalfWidth a b) *
          (1 - intervalCenter a b / Real.sqrt (a * b))) * Polynomial.X := by
  rw [chebyshevTruncated_def, Finset.sum_range_succ, Finset.sum_range_one,
    chebyshevCoeff_shiftedInv_zero ha hab, chebyshevCoeff_shiftedInv_one ha hab,
    Nat.cast_zero, Polynomial.Chebyshev.T_zero, Nat.cast_one, Polynomial.Chebyshev.T_one,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_one]

/-- Benchmark specialization on $[a, b] = [1, 4]$: the degree-$1$ truncated Chebyshev expansion of
$(fromUnitInterval\,1\,4\,t)^{-1}$ equals $\frac{1}{2} - \frac{1}{3} X$. -/
theorem chebyshevTruncated_shiftedInv_one_four :
    chebyshevTruncated (fun t ↦ (fromUnitInterval 1 4 t)⁻¹) 1 =
      Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 3 : ℝ) * Polynomial.X := by
  change chebyshevTruncated (shiftedInv 1 4) 1 = _
  rw [chebyshevTruncated_shiftedInv_one zero_lt_one (by norm_num : (1 : ℝ) < 4),
    intervalHalfWidth_def, intervalCenter_def,
    show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : (2 / ((4 - 1 : ℝ) / 2)) * (1 - (1 + 4) / 2 / 2) = -(1 / 3 : ℝ) := by norm_num
  rw [hc, Polynomial.C_neg, neg_mul, ← sub_eq_add_neg]

/-! ### Section 2.3: Condition-number parameter choices $\rho_0$ and $\rho_1$ -/

/-- Simple Bernstein parameter choice $\rho_0 = c / h$ for $[a, b]$. -/
noncomputable def rhoZero (a b : ℝ) : ℝ :=
  intervalCenter a b / intervalHalfWidth a b

/-- Explicit formula for `rhoZero`. -/
theorem rhoZero_def (a b : ℝ) : rhoZero a b = intervalCenter a b / intervalHalfWidth a b := by rfl

/-- Improved Bernstein parameter choice $\rho_1 = \sqrt{\rho_0} + \sqrt{\rho_0 - 1}$ satisfying
$(\rho_1 + \rho_1^{-1}) / 2 = \sqrt{c / h}$. -/
noncomputable def rhoOne (a b : ℝ) : ℝ :=
  Real.sqrt (rhoZero a b) + Real.sqrt (rhoZero a b - 1)

/-- Explicit formula for `rhoOne`. -/
theorem rhoOne_def (a b : ℝ) :
    rhoOne a b = Real.sqrt (rhoZero a b) + Real.sqrt (rhoZero a b - 1) := by rfl

/-- Admissibility equation (2.11) of $\rho_0 = c / h$ whenever $0 < a < b$. -/
theorem rhoZero_mem_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 < rhoZero a b ∧
      rhoZero a b < intervalCenter a b / intervalHalfWidth a b +
        Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1) := by
  have h1 : 1 < intervalCenter a b / intervalHalfWidth a b :=
    one_lt_intervalCenter_div_intervalHalfWidth ha hab
  rw [rhoZero_def]
  exact ⟨h1, lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by nlinarith))⟩

/-- Semi-major axis identity $(\rho_1 + \rho_1^{-1}) / 2 = \sqrt{c / h}$ for $0 < a < b$. -/
theorem bernsteinSemiMajor_rhoOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (rhoOne a b + (rhoOne a b)⁻¹) / 2 = Real.sqrt (rhoZero a b) := by
  have h1 : 1 < rhoZero a b := (rhoZero_mem_bounds ha hab).1
  have hinv : (rhoOne a b)⁻¹ = Real.sqrt (rhoZero a b) - Real.sqrt (rhoZero a b - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [rhoOne_def]
    have hs1 := Real.sq_sqrt (zero_lt_one.trans h1).le
    have hs2 := Real.sq_sqrt (sub_pos.mpr h1).le
    nlinarith
  rw [hinv, rhoOne_def]; ring

/-- Admissibility equation (2.11) of $\rho_1 = \sqrt{c / h} + \sqrt{c / h - 1}$ whenever
$0 < a < b$. -/
theorem rhoOne_mem_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    1 < rhoOne a b ∧
      rhoOne a b < intervalCenter a b / intervalHalfWidth a b +
        Real.sqrt ((intervalCenter a b / intervalHalfWidth a b) ^ 2 - 1) := by
  have h1 : 1 < rhoZero a b := (rhoZero_mem_bounds ha hab).1
  have hρ1_gt : 1 < rhoOne a b := by
    rw [rhoOne_def]
    have hs1 : 1 < Real.sqrt (rhoZero a b) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one h1
    have hs2 : 0 < Real.sqrt (rhoZero a b - 1) := Real.sqrt_pos.mpr (sub_pos.mpr h1)
    linarith
  refine ⟨hρ1_gt, (rho_lt_singularity_iff ha hab hρ1_gt).mpr ?_⟩
  rw [bernsteinSemiMajor_rhoOne ha hab, ← rhoZero_def]
  have hpos : 0 < rhoZero a b := zero_lt_one.trans h1
  calc Real.sqrt (rhoZero a b)
      < Real.sqrt (rhoZero a b ^ 2) := Real.sqrt_lt_sqrt hpos.le (by nlinarith)
    _ = rhoZero a b := Real.sqrt_sq hpos.le

/-- Evaluation $M_g(\rho_0) = \sqrt{2} / \sqrt{c - h^2 / c}$ for $0 < a < b$. -/
theorem maxModulusInvSqrt_rhoZero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    maxModulusInvSqrt a b (rhoZero a b) =
      Real.sqrt 2 /
        Real.sqrt (intervalCenter a b - intervalHalfWidth a b ^ 2 / intervalCenter a b) := by
  have hc_pos : 0 < intervalCenter a b := intervalCenter_pos ha hab.le
  have hh_pos : 0 < intervalHalfWidth a b := intervalHalfWidth_pos hab
  have hm_pos : 0 < intervalCenter a b - intervalHalfWidth a b ^ 2 / intervalCenter a b := by
    have h1 := one_lt_intervalCenter_div_intervalHalfWidth ha hab
    rw [one_lt_div hh_pos] at h1
    have : intervalHalfWidth a b ^ 2 / intervalCenter a b < intervalHalfWidth a b := by
      rw [div_lt_iff₀ hc_pos]; nlinarith
    linarith
  have hident : intervalCenter a b - intervalHalfWidth a b * ((rhoZero a b + (rhoZero a b)⁻¹) / 2) =
      (intervalCenter a b - intervalHalfWidth a b ^ 2 / intervalCenter a b) / 2 := by
    rw [rhoZero_def]
    have hc_ne : intervalCenter a b ≠ 0 := hc_pos.ne'
    have hh_ne : intervalHalfWidth a b ≠ 0 := hh_pos.ne'
    field_simp; ring
  rw [maxModulusInvSqrt_def, hident, Real.sqrt_div hm_pos.le, one_div_div]

/-- Relation $M_q(\rho_0) = M_g(\rho_0)^2$ for $0 < a < b$. -/
theorem maxModulusInv_rhoZero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    maxModulusInv a b (rhoZero a b) = (maxModulusInvSqrt a b (rhoZero a b)) ^ 2 := by
  have hm := margin_pos_of_rho_bounds ha hab (rhoZero_mem_bounds ha hab).1
    (rhoZero_mem_bounds ha hab).2
  rw [maxModulusInv_def, maxModulusInvSqrt_def, div_pow, one_pow, Real.sq_sqrt hm.le]

/-- Evaluation $M_g(\rho_1) = 1 / \sqrt{c - \sqrt{h c}}$ for $0 < a < b$. -/
theorem maxModulusInvSqrt_rhoOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    maxModulusInvSqrt a b (rhoOne a b) =
      1 / Real.sqrt (intervalCenter a b -
        Real.sqrt (intervalHalfWidth a b * intervalCenter a b)) := by
  have hc_pos : 0 < intervalCenter a b := intervalCenter_pos ha hab.le
  have hh_pos : 0 < intervalHalfWidth a b := intervalHalfWidth_pos hab
  rw [maxModulusInvSqrt_def, bernsteinSemiMajor_rhoOne ha hab, rhoZero_def]
  congr 3
  calc intervalHalfWidth a b * Real.sqrt (intervalCenter a b / intervalHalfWidth a b)
      = Real.sqrt (intervalHalfWidth a b ^ 2) *
          Real.sqrt (intervalCenter a b / intervalHalfWidth a b) := by
        rw [Real.sqrt_sq hh_pos.le]
    _ = Real.sqrt (intervalHalfWidth a b ^ 2 * (intervalCenter a b / intervalHalfWidth a b)) := by
        rw [Real.sqrt_mul (sq_nonneg _)]
    _ = Real.sqrt (intervalHalfWidth a b * intervalCenter a b) := by
        congr 1; have hh_ne : intervalHalfWidth a b ≠ 0 := hh_pos.ne'; field_simp

/-- Relation $M_q(\rho_1) = M_g(\rho_1)^2$ for $0 < a < b$. -/
theorem maxModulusInv_rhoOne {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    maxModulusInv a b (rhoOne a b) = (maxModulusInvSqrt a b (rhoOne a b)) ^ 2 := by
  have hm := margin_pos_of_rho_bounds ha hab (rhoOne_mem_bounds ha hab).1
    (rhoOne_mem_bounds ha hab).2
  rw [maxModulusInv_def, maxModulusInvSqrt_def, div_pow, one_pow, Real.sq_sqrt hm.le]

/-- Condition-number formula $\rho_0 = (\kappa + 1) / (\kappa - 1)$ for $\kappa = b / a$
($0 < a < b$). -/
theorem rhoZero_eq_cond {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    rhoZero a b = (b / a + 1) / (b / a - 1) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [rhoZero_def, intervalCenter_def, intervalHalfWidth_def]
  field_simp; ring

/-- Condition-number formula $\rho_1 = (\sqrt{\kappa + 1} + \sqrt{2}) / \sqrt{\kappa - 1}$ for
$\kappa = b / a$ ($0 < a < b$). -/
theorem rhoOne_eq_cond {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    rhoOne a b = (Real.sqrt (b / a + 1) + Real.sqrt 2) / Real.sqrt (b / a - 1) := by
  have hκ1 : 0 < b / a - 1 := sub_pos.mpr ((one_lt_div ha).mpr hab)
  have hκ_add : 0 ≤ b / a + 1 := by linarith
  have hsub : rhoZero a b - 1 = 2 / (b / a - 1) := by
    rw [rhoZero_eq_cond ha hab]
    field_simp; ring
  rw [rhoOne_def, hsub, rhoZero_eq_cond ha hab, Real.sqrt_div hκ_add,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), add_div]

/-- Strict rate improvement $\rho_0 < \rho_1$ whenever $0 < a$ and $\kappa = b / a \ge 2$. -/
theorem rhoZero_lt_rhoOne {a b : ℝ} (ha : 0 < a) (hκ : 2 ≤ b / a) :
    rhoZero a b < rhoOne a b := by
  have hab : a < b := by have := (le_div_iff₀ ha).mp hκ; linarith
  have hρ0_gt1 : 1 < rhoZero a b := (rhoZero_mem_bounds ha hab).1
  have hρ0_le3 : rhoZero a b ≤ 3 := by
    rw [rhoZero_eq_cond ha hab]
    have hden : 0 < b / a - 1 := by linarith
    rw [div_le_iff₀ hden]; linarith
  rw [rhoOne_def]
  let t : ℝ := rhoZero a b
  have ht1 : 1 < t := hρ0_gt1
  have ht3 : t ≤ 3 := hρ0_le3
  have hst_gt1 : 1 < Real.sqrt t := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht1
  have hst_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (zero_lt_one.trans ht1).le
  have hsub_pos : 0 < t - Real.sqrt t := by nlinarith
  have hlt_sq : (t - Real.sqrt t) ^ 2 < t - 1 := by
    have hst_lt2 : Real.sqrt t < 2 := by
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h4]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hfac : t - 1 - (t - Real.sqrt t) ^ 2 =
        (Real.sqrt t - 1) * (1 + Real.sqrt t - t * (Real.sqrt t - 1)) := by
      calc t - 1 - (t - Real.sqrt t) ^ 2
          = Real.sqrt t ^ 2 - 1 - (Real.sqrt t ^ 2 - Real.sqrt t) ^ 2 := by rw [hst_sq]
        _ = (Real.sqrt t - 1) * (1 + Real.sqrt t - Real.sqrt t ^ 2 * (Real.sqrt t - 1)) := by
            ring
        _ = (Real.sqrt t - 1) * (1 + Real.sqrt t - t * (Real.sqrt t - 1)) := by rw [hst_sq]
    have hinner_pos : 0 < 1 + Real.sqrt t - t * (Real.sqrt t - 1) := by
      have hle : t * (Real.sqrt t - 1) ≤ 3 * (Real.sqrt t - 1) :=
        mul_le_mul_of_nonneg_right ht3 (by linarith)
      linarith
    have hprod_pos : 0 < (Real.sqrt t - 1) * (1 + Real.sqrt t - t * (Real.sqrt t - 1)) :=
      mul_pos (by linarith) hinner_pos
    linarith
  have hlt_sqrt : t - Real.sqrt t < Real.sqrt (t - 1) := by
    rw [← Real.sqrt_sq hsub_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
  linarith

/-- Faster geometric decay $\rho_1^{-k} < \rho_0^{-k}$ for every degree $k \ge 1$ whenever
$0 < a$ and $2 \le b / a$. -/
theorem zpow_neg_rhoOne_lt_rhoZero {a b : ℝ} (ha : 0 < a) (hκ : 2 ≤ b / a) {k : ℕ}
    (hk : 1 ≤ k) :
    (rhoOne a b) ^ (-(k : ℤ)) < (rhoZero a b) ^ (-(k : ℤ)) := by
  have hab : a < b := by have := (le_div_iff₀ ha).mp hκ; linarith
  have hρ0_pos : 0 < rhoZero a b := zero_lt_one.trans (rhoZero_mem_bounds ha hab).1
  have hlt : rhoZero a b < rhoOne a b := rhoZero_lt_rhoOne ha hκ
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_strictAnti₀ (pow_pos hρ0_pos k) (pow_lt_pow_left₀ hlt hρ0_pos.le hk0)

end Papers.arxiv_1706_06610
