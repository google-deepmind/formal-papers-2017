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
public import Papers.arxiv_1703_04942.GeneralizedLaguerre.HilbertBasis

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Compiled-Source Counterexamples (`arXiv:1703.04942v1`)

Formalizes five genuine counterexamples to compiled formulas in `final_submitted.tex`
(`arXiv:1703.04942v1`), each verified under all standing hypotheses of its respective statement:

* `erratum_eq_2_10_right_scaling`: Section 2.1, Eq. `(2.10)` (`L265`) prints lower endpoint $t$
  instead of $x = \lambda t$ in ${}_t\mathrm{I}_{\lambda b}^\rho v(x)$.
* `erratum_prop_2_1_right_shifted`: Section 2.2, Proposition 2.1, Eq. `(2.25)` (`L396`) omits
  $(-1)^k$ in front of $(D - \lambda)^k$ and omits exponential tempering inside the middle
  expression ${}_x\mathrm{I}_\infty^{k-\mu} u$.
* `erratum_thm_3_3_and_gamma_ratio`: Section 3.2.1, Theorem 3.3, Eqs. `(3.21)–(3.22)`
  (`L1393–L1401`) fails for $u(x) = x^{1/2} e^{-x/2} \in A_{3/2, 1/2}^1(\mathbb{R}^+)$ where
  ${}_0\mathrm{D}_x^{5/2, 1/2} u \equiv 0$, and the Gamma-ratio bound Eqs. `(3.24)–(3.25)`
  (`L1446–L1451`) fails at $n = 2, a = 0, b = 1/2$.
* `erratum_model_petrov_galerkin_3_32_3_33`: Section 3.3, Eqs. `(3.32)–(3.33)` (`L1564–L1573`)
  print $\mathcal{L}_n^{(s,\lambda)}$ instead of $\mathcal{L}_n^{(-s,\lambda)}$ and include an
  extraneous factor $\gamma_n^{0,\lambda}$ in $\hat{u}_n$.
* `erratum_eq_5_10_and_B_3`: Section 5.2, Eq. `(5.10)` (`L3602`) and Appendix B, Eq. `(B.3)`
  (`L4139–L4144`) carry the wrong sign on ${}_x\mathrm{D}_\infty^{1,\lambda}\phi^\ast$ and hence
  on $({}_{-\infty}\mathrm{D}_x^{s,\lambda}\phi^\ast, {}_x\mathrm{D}_\infty^{1,\lambda}\phi^\ast)$,
  which is $+(1 - s)(2\lambda)^s > 0$ rather than $(s - 1)(2\lambda)^s < 0$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped InnerProductSpace Real SchwartzMap Topology

namespace Papers.arxiv_1703_04942

/-! ### 1. Right-Sided Integral Scaling Counterexample -/

/-- Counterexample to the printed right-sided Riemann–Liouville scaling identity with lower
endpoint `t` instead of `lam * t`: for `v ≡ 1`, `ρ = 1`, `lam = 2`, `b = 1`, and `t = 1 / 4`, the
left-hand side equals `3 / 4`, the printed right-hand side equals `7 / 8 ≠ 3 / 4`, and the
repaired formula at `x = lam * t` restores equality. -/
theorem erratum_eq_2_10_right_scaling :
    let v : ℝ → ℝ := fun _ ↦ 1
    let ρ : ℝ := 1
    let lam : ℝ := 2
    let b : ℝ := 1
    let t : ℝ := 1 / 4
    let x : ℝ := lam * t
    0 < ρ ∧ 0 < lam ∧ t < b ∧
      riemannLiouvilleIntegralRight ρ b (fun s ↦ v (lam * s)) t = 3 / 4 ∧
      lam ^ (-ρ) * riemannLiouvilleIntegralRight ρ (lam * b) v t = 7 / 8 ∧
      riemannLiouvilleIntegralRight ρ b (fun s ↦ v (lam * s)) t ≠
        lam ^ (-ρ) * riemannLiouvilleIntegralRight ρ (lam * b) v t ∧
      riemannLiouvilleIntegralRight ρ b (fun s ↦ v (lam * s)) t =
        lam ^ (-ρ) * riemannLiouvilleIntegralRight ρ (lam * b) v x := by
  intro v ρ lam b t x
  have hrl_const : ∀ a c : ℝ, a ≤ c → riemannLiouvilleIntegralRight 1 c v a = c - a := by
    intro a c hac
    rw [riemannLiouvilleIntegralRight_def]
    have hcongr : Set.EqOn (fun y : ℝ ↦ ((y - a) ^ ((1 : ℝ) - 1) / Real.Gamma 1) • v y)
        (fun _ ↦ (1 : ℝ)) (Ioo a c) := fun y hy ↦ by
      simp [v, sub_self, Real.rpow_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hac), smul_eq_mul, mul_one]
  have h1 : riemannLiouvilleIntegralRight ρ b (fun s ↦ v (lam * s)) t = 3 / 4 := by
    change riemannLiouvilleIntegralRight 1 1 v (1 / 4) = 3 / 4
    rw [hrl_const (1 / 4) 1 (by norm_num)]; norm_num
  have h2 : lam ^ (-ρ) * riemannLiouvilleIntegralRight ρ (lam * b) v t = 7 / 8 := by
    change (2 : ℝ) ^ (-(1 : ℝ)) * riemannLiouvilleIntegralRight 1 (2 * 1) v (1 / 4) = 7 / 8
    rw [hrl_const (1 / 4) (2 * 1) (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  have h3 : lam ^ (-ρ) * riemannLiouvilleIntegralRight ρ (lam * b) v x = 3 / 4 := by
    change (2 : ℝ) ^ (-(1 : ℝ)) *
      riemannLiouvilleIntegralRight 1 (2 * 1) v (2 * (1 / 4)) = 3 / 4
    rw [hrl_const (2 * (1 / 4)) (2 * 1) (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_one]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, h1, h2, ?_, h1.trans h3.symm⟩
  rw [h1, h2]; norm_num

/-! ### 2. Right-Sided Shifted-Derivative Representation Counterexample -/

private lemma benchmarkSchwartz_support_subset :
    Function.support (benchmarkSchwartz : ℝ → ℂ) ⊆ Icc (-2 : ℝ) 2 := by
  intro t ht
  rw [Function.mem_support] at ht
  have hmem : t ∈ Function.support (benchmarkBump : ℝ → ℝ) := fun h0 ↦ ht <| by
    rw [benchmarkSchwartz_apply, h0, map_zero]
  have hball := subset_closure hmem
  rw [ContDiffBump.support_eq benchmarkBump,
    closure_ball (0 : ℝ) benchmarkBump.rOut_pos.ne', benchmarkBump_rOut] at hball
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hball
  exact hball

private lemma riemannLiouvilleIntegralRightInf_half_compact {h : ℝ → ℂ}
    (hsupp : ∀ t : ℝ, t ∉ Icc (-2 : ℝ) 2 → h t = 0) {y : ℝ} (hy : y < -2) :
    riemannLiouvilleIntegralRightInf (1 / 2) h y =
      ∫ t in Icc (-2 : ℝ) 2,
        ((((t - y) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * h t := by
  rw [riemannLiouvilleIntegralRightInf_def, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht_icc : t ∈ Icc (-2 : ℝ) 2
  · have ht_ioi : t ∈ Ioi y := lt_of_lt_of_le hy ht_icc.1
    rw [indicator_of_mem ht_ioi, indicator_of_mem ht_icc, Complex.real_smul]
    congr 2; norm_num
  · have hh0 : h t = 0 := hsupp t ht_icc
    by_cases ht_ioi : t ∈ Ioi y
    · simp [indicator_of_mem ht_ioi, indicator_of_notMem ht_icc, hh0]
    · simp [indicator_of_notMem ht_ioi, indicator_of_notMem ht_icc]

private lemma hasDerivAt_integral_Icc_half {h : ℝ → ℂ} (hc : Continuous h)
    (hsupp : ∀ t : ℝ, t ∉ Icc (-2 : ℝ) 2 → h t = 0) {x : ℝ} (hx : x ∈ Ioo (-4 : ℝ) (-3 : ℝ)) :
    HasDerivAt (riemannLiouvilleIntegralRightInf (1 / 2) h)
      (∫ t in Icc (-2 : ℝ) 2,
        ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * h t) x := by
  let s : Set ℝ := Ioo (-4 : ℝ) (-5 / 2 : ℝ)
  have hs : s ∈ 𝓝 x := Ioo_mem_nhds hx.1 (by linarith [hx.2])
  let K : ℝ := 1 / 2 * (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)
  let M : ℝ := sSup ((fun t : ℝ ↦ ‖h t‖) '' Icc (-2 : ℝ) 2)
  let bound : ℝ → ℝ := fun _ ↦ K * M
  let F : ℝ → ℝ → ℂ := fun y t ↦
    ((((t - y) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * h t
  let F' : ℝ → ℝ → ℂ := fun y t ↦
    ((((1 / 2 : ℝ) * (t - y) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * h t
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Icc (-2 : ℝ) 2)) :=
    Filter.Eventually.mono hs fun y hy ↦ ContinuousOn.aestronglyMeasurable (fun t ht ↦ by
      have hpos : 0 < t - y := by linarith [ht.1, hy.2]
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl hpos.ne')).div_const _)).mul
        (hc.continuousAt)).continuousWithinAt) measurableSet_Icc
  have hF_int : Integrable (F x) (volume.restrict (Icc (-2 : ℝ) 2)) := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
    have hpos : 0 < t - x := by linarith [ht.1, hx.2]
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
        (Or.inl hpos.ne')).div_const _)).mul
      (hc.continuousAt)).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Icc (-2 : ℝ) 2)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦ by
      have hpos : 0 < t - x := by linarith [ht.1, hx.2]
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl hpos.ne')).const_mul _).div_const _)).mul
        (hc.continuousAt)).continuousWithinAt) measurableSet_Icc
  have h_bound : ∀ᵐ t ∂(volume.restrict (Icc (-2 : ℝ) 2)), ∀ y ∈ s, ‖F' y t‖ ≤ bound t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine .of_forall fun t ht y hy ↦ ?_
    have hge : (1 / 2 : ℝ) ≤ t - y := by linarith [ht.1, hy.2]
    have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hrle : (t - y) ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hge (by norm_num)
    have hle_M : ‖h t‖ ≤ M :=
      le_csSup ((ConditionallyCompleteLinearOrder.isCompact_Icc (-2 : ℝ) 2).bddAbove_image
        hc.norm.continuousOn) ⟨t, ht, rfl⟩
    have hK_nn : 0 ≤ 1 / 2 * (t - y) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2) := by
      have : 0 ≤ (t - y) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      positivity
    have hK_le : 1 / 2 * (t - y) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2) ≤ K :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrle (by norm_num)) hG.le
    rw [show ‖F' y t‖ = ‖((1 / 2 * (t - y) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2) : ℝ) : ℂ)‖ *
        ‖h t‖ from norm_mul _ _, Complex.norm_real, Real.norm_of_nonneg hK_nn]
    exact mul_le_mul hK_le hle_M (norm_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) hG.le)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Icc (-2 : ℝ) 2)),
      ∀ y ∈ s, HasDerivAt (fun z ↦ F z t) (F' y t) y := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine .of_forall fun t ht y hy ↦ ?_
    have hpos : 0 < t - y := by linarith [ht.1, hy.2]
    have hlin : HasDerivAt (fun z : ℝ ↦ t - z) (-1) y :=
      (hasDerivAt_id y).const_sub t
    have hrpow : HasDerivAt (fun z : ℝ ↦ (t - z) ^ (-(1 / 2 : ℝ)))
        ((-1) * (-(1 / 2 : ℝ)) * (t - y) ^ (-(1 / 2 : ℝ) - 1)) y :=
      (hlin.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
    have hdiv : HasDerivAt (fun z : ℝ ↦ (t - z) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2))
        (1 / 2 * (t - y) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) y := by
      refine (hrpow.div_const (Real.Gamma (1 / 2))).congr_deriv ?_
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    exact (hdiv.ofReal_comp.mul_const (h t)).congr_deriv rfl
  have hbound_int : Integrable bound (volume.restrict (Icc (-2 : ℝ) 2)) :=
    integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  refine hderiv.congr_of_eventuallyEq (Filter.Eventually.mono hs fun y hy ↦ ?_)
  exact riemannLiouvilleIntegralRightInf_half_compact hsupp (by linarith [hy.2])

/-- Counterexample to the printed right-sided shifted-derivative formulas without `(-1)^k` and
without exponential tempering inside ${}_x\mathrm{I}_\infty^{k - \mu}$: for `μ = 1 / 2`, `k = 1`,
`lam = 1`, and the smooth Schwartz witness `benchmarkSchwartz ∈ W_1^{1/2, 2}(ℝ)`, the exact Weyl
derivative (which agrees a.e. with `temperedDerivRightInfLp (1 / 2) 1`) differs everywhere on
`(-4, -3)` from both printed right-hand expressions. -/
theorem erratum_prop_2_1_right_shifted :
    let μ : ℝ := 1 / 2
    let k : ℕ := 1
    let lam : ℝ := 1
    let g : 𝓢(ℝ, ℂ) := benchmarkSchwartz
    let J_untemp : ℝ → ℂ := riemannLiouvilleIntegralRightInf ((k : ℝ) - μ) (g : ℝ → ℂ)
    let J_temp : ℝ → ℂ := fun y ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) *
      riemannLiouvilleIntegralRightInf ((k : ℝ) - μ)
        (fun t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t) y
    let exact_weyl : ℝ → ℂ := fun x ↦ (-1 : ℂ) ^ k * Complex.exp ((lam : ℂ) * (x : ℂ)) *
      iteratedDeriv k (riemannLiouvilleIntegralRightInf ((k : ℝ) - μ)
        (fun t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t)) x
    0 < μ ∧ ((k : ℝ) - 1 ≤ μ ∧ μ < (k : ℝ)) ∧ 0 < lam ∧
      MemTemperedSobolev μ lam (g.toLp 2 volume) ∧
      (⇑(temperedDerivRightInfLp μ lam (g.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] exact_weyl ∧
      ∀ x ∈ Ioo (-4 : ℝ) (-3 : ℝ),
        (iteratedDeriv k J_temp x - (lam : ℂ) * J_temp x) ≠ exact_weyl x ∧
        (iteratedDeriv k J_untemp x - (lam : ℂ) * J_untemp x) ≠ exact_weyl x := by
  intro μ k lam g J_untemp J_temp exact_weyl
  have hmem : MemTemperedSobolev μ lam (g.toLp 2 volume) :=
    (memTemperedSobolev_benchmark μ (by norm_num : (0 : ℝ) < lam)).2
  have hae : (⇑(temperedDerivRightInfLp μ lam (g.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume] exact_weyl :=
    coeFn_temperedDerivRightInfLp_schwartz_eq_weyl (by norm_num : μ < (k : ℝ))
      (by norm_num : (0 : ℝ) < lam) g
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, hmem, hae, fun x hx ↦ ?_⟩
  have hx_lt : x ∈ Ioo (-4 : ℝ) (-3 : ℝ) := hx
  have hsupp_g : ∀ t : ℝ, t ∉ Icc (-2 : ℝ) 2 → (g : ℝ → ℂ) t = 0 := fun t ht ↦ by
    by_contra hne; exact ht (benchmarkSchwartz_support_subset (Function.mem_support.mpr hne))
  have hsupp_eg : ∀ t : ℝ, t ∉ Icc (-2 : ℝ) 2 →
      Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t = 0 := fun t ht ↦ by
    rw [hsupp_g t ht, mul_zero]
  have hc_g : Continuous (g : ℝ → ℂ) := g.continuous
  have hc_eg : Continuous (fun t : ℝ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t) := by
    fun_prop
  have hd_untemp := hasDerivAt_integral_Icc_half hc_g hsupp_g hx_lt
  have hd_I := hasDerivAt_integral_Icc_half hc_eg hsupp_eg hx_lt
  have hkm : ((k : ℝ) - μ) = 1 / 2 := by norm_num [k, μ]
  have heq_I : deriv (riemannLiouvilleIntegralRightInf (1 / 2)
      (fun t ↦ Complex.exp (-(t : ℂ)) * g t)) x =
      ∫ t in Icc (-2 : ℝ) 2,
        ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) *
          (Complex.exp (-(t : ℂ)) * g t) := by
    simpa [lam] using hd_I.deriv
  have hhexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)))
      (Complex.exp ((lam : ℂ) * (x : ℂ)) * (lam : ℂ)) x := by
    have hl : HasDerivAt (fun y : ℝ ↦ (lam : ℂ) * (y : ℂ)) (lam : ℂ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (lam : ℂ)
    simpa using hl.cexp
  have hd_Jtemp : HasDerivAt J_temp
      (Complex.exp ((lam : ℂ) * (x : ℂ)) * (lam : ℂ) *
        riemannLiouvilleIntegralRightInf (1 / 2)
          (fun t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t) x +
        Complex.exp ((lam : ℂ) * (x : ℂ)) *
          ∫ t in Icc (-2 : ℝ) 2,
            ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) *
              (Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t)) x := by
    change HasDerivAt (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) *
      riemannLiouvilleIntegralRightInf ((k : ℝ) - μ)
        (fun t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * g t) y) _ x
    rw [hkm]; exact hhexp.mul hd_I
  have hexact_eq : exact_weyl x = -Complex.exp (x : ℂ) *
      ∫ t in Icc (-2 : ℝ) 2,
        ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) *
          (Complex.exp (-(t : ℂ)) * g t) := by
    simp only [exact_weyl, k, pow_one, iteratedDeriv_one, hkm, lam, Complex.ofReal_one, one_mul,
      neg_one_mul]
    rw [heq_I, neg_mul]
  have hJtemp_diff : iteratedDeriv k J_temp x - (lam : ℂ) * J_temp x = -exact_weyl x := by
    simp only [J_temp, exact_weyl, k, pow_one, iteratedDeriv_one]
    rw [hd_Jtemp.deriv, hkm, hd_I.deriv]
    dsimp only [lam]; push_cast; ring
  have hg_re_nn : ∀ t : ℝ, 0 ≤ (g t).re := fun t ↦ by
    dsimp only [g]; rw [benchmarkSchwartz_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
    exact benchmarkBump.nonneg
  have hg_pos_nhd : ∀ t ∈ Icc (-1 : ℝ) (1 : ℝ), (g t).re = 1 := fun t ht ↦ by
    have ht_ball : t ∈ Metric.closedBall (0 : ℝ) 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]; exact ht
    rw [← benchmarkBump_rIn] at ht_ball
    dsimp only [g]; rw [benchmarkSchwartz_apply, Complex.ofRealCLM_apply, Complex.ofReal_re]
    exact ContDiffBump.one_of_mem_closedBall benchmarkBump ht_ball
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hpos_int : 0 < ∫ t in Icc (-2 : ℝ) 2,
      (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) *
        (Real.exp (-t) * (g t).re) := by
    let φ : ℝ → ℝ := fun t ↦ (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) *
      (Real.exp (-t) * (g t).re)
    have hcont : ContinuousOn φ (Icc (-2 : ℝ) 2) := fun t ht ↦ by
      have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
      exact ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
        (Or.inl hpos.ne')).const_mul _).div_const _ |>.mul
        (Real.continuous_exp.comp continuous_neg |>.continuousAt.mul
          (Complex.reCLM.continuous.comp hc_g).continuousAt)).continuousWithinAt
    have hnn : ∀ t ∈ Icc (-2 : ℝ) 2, 0 ≤ φ t := fun t ht ↦ by
      have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
      have hrp : 0 ≤ (t - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
      have hgn : 0 ≤ (g t).re := hg_re_nn t
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      dsimp only [φ]; positivity
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hnn))
      hcont.integrableOn_Icc).mpr ?_
    have hopen : Ioo (-1 : ℝ) 1 ⊆ Function.support φ ∩ Icc (-2 : ℝ) 2 := fun t ht ↦ by
      refine ⟨Function.mem_support.mpr ?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
      have hgt : (g t).re = 1 := hg_pos_nhd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp only [φ]; rw [hgt, mul_one]
      exact (mul_pos (div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hpos _)) hG_pos)
        (Real.exp_pos _)).ne'
    have hm := measure_mono (μ := volume) hopen
    rw [Real.volume_Ioo] at hm
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hm
  have hex_int_re : (∫ t in Icc (-2 : ℝ) 2,
        ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) *
          (Complex.exp (-(t : ℂ)) * g t)).re =
      ∫ t in Icc (-2 : ℝ) 2,
        (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) *
          (Real.exp (-t) * (g t).re) := by
    have hint_C : IntegrableOn
        (fun t : ℝ ↦ ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) *
          (Complex.exp (-(t : ℂ)) * g t)) (Icc (-2 : ℝ) 2) volume :=
      ContinuousOn.integrableOn_Icc fun t ht ↦ by
        have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
        exact ((Complex.continuous_ofReal.continuousAt.comp
          ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
            (Or.inl hpos.ne')).const_mul _).div_const _)).mul
          ((Complex.continuous_exp.comp
            (continuous_neg.comp Complex.continuous_ofReal)).continuousAt.mul
            hc_g.continuousAt)).continuousWithinAt
    have hcomm := Complex.reCLM.integral_comp_comm hint_C
    rw [← Complex.reCLM_apply, ← hcomm]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  have hex_re_neg : (exact_weyl x).re < 0 := by
    have hre : (exact_weyl x).re = -Real.exp x * ∫ t in Icc (-2 : ℝ) 2,
        (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) *
          (Real.exp (-t) * (g t).re) := by
      rw [hexact_eq, neg_mul, Complex.neg_re, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        hex_int_re, neg_mul]
    rw [hre]; nlinarith [Real.exp_pos x]
  refine ⟨?_, ?_⟩
  · intro heq
    rw [hJtemp_diff] at heq
    have hre := congrArg Complex.re heq
    rw [Complex.neg_re] at hre
    linarith
  · intro heq
    have hre := congrArg Complex.re heq
    have hdiff_re : (iteratedDeriv k J_untemp x - (lam : ℂ) * J_untemp x).re =
        ∫ t in Icc (-2 : ℝ) 2,
          ((1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) - (t - x) ^ (-(1 / 2 : ℝ))) / Real.Gamma (1 / 2)) *
            (g t).re := by
      have hJu : J_untemp x = ∫ t in Icc (-2 : ℝ) 2,
          ((((t - x) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * g t := by
        simpa [J_untemp, hkm] using riemannLiouvilleIntegralRightInf_half_compact hsupp_g
          (by linarith [hx_lt.2])
      have hd_re : (iteratedDeriv k J_untemp x).re = ∫ t in Icc (-2 : ℝ) 2,
          (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) * (g t).re := by
        have hint_1 : IntegrableOn
            (fun t : ℝ ↦
              ((((1 / 2 : ℝ) * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * g t)
            (Icc (-2 : ℝ) 2) volume :=
          ContinuousOn.integrableOn_Icc fun t ht ↦ by
            have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
            exact ((Complex.continuous_ofReal.continuousAt.comp
              ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
                (Or.inl hpos.ne')).const_mul _).div_const _)).mul
              hc_g.continuousAt).continuousWithinAt
        simp only [k, iteratedDeriv_one,
          show J_untemp = riemannLiouvilleIntegralRightInf (1 / 2) g from by simp [J_untemp, hkm],
          hd_untemp.deriv, ← Complex.reCLM_apply]
        rw [← Complex.reCLM.integral_comp_comm hint_1]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_; simp [Complex.reCLM_apply]
      have hJ_re : ((lam : ℂ) * J_untemp x).re = ∫ t in Icc (-2 : ℝ) 2,
          ((t - x) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) * (g t).re := by
        have hint_2 : IntegrableOn
            (fun t : ℝ ↦ ((((t - x) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2)) : ℝ) : ℂ) * g t)
            (Icc (-2 : ℝ) 2) volume :=
          ContinuousOn.integrableOn_Icc fun t ht ↦ by
            have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
            exact ((Complex.continuous_ofReal.continuousAt.comp
              (((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
                (Or.inl hpos.ne')).div_const _)).mul
              hc_g.continuousAt).continuousWithinAt
        rw [hJu, show lam = 1 from rfl, Complex.ofReal_one, one_mul, ← Complex.reCLM_apply,
          ← Complex.reCLM.integral_comp_comm hint_2]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_; simp [Complex.reCLM_apply]
      rw [Complex.sub_re, hd_re, hJ_re, ← integral_sub]
      · refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_; ring
      · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
        have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
        exact ((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl hpos.ne')).const_mul _).div_const _ |>.mul
          (Complex.reCLM.continuous.comp hc_g).continuousAt).continuousWithinAt
      · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
        have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
        exact (((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl hpos.ne')).div_const _ |>.mul
          (Complex.reCLM.continuous.comp hc_g).continuousAt).continuousWithinAt
    have hex_re2 : (exact_weyl x).re = -∫ t in Icc (-2 : ℝ) 2,
        (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) *
          (Real.exp (-(t - x)) * (g t).re) := by
      rw [hexact_eq, neg_mul, Complex.neg_re, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
        hex_int_re, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [show -(t - x) = x + -t by ring, Real.exp_add]; ring
    have hgap : 0 < (exact_weyl x).re -
        (iteratedDeriv k J_untemp x - (lam : ℂ) * J_untemp x).re := by
      rw [hex_re2, hdiff_re, sub_eq_add_neg]
      let ψ : ℝ → ℝ := fun t ↦
        (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2) *
          ((t - x) - 1 / 2 - 1 / 2 * Real.exp (-(t - x))) * (g t).re
      have hcont_ψ : ContinuousOn ψ (Icc (-2 : ℝ) 2) := fun t ht ↦ by
        have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
        exact (((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
          (Or.inl hpos.ne')).div_const _).mul
          (((continuousAt_id.sub continuousAt_const).sub continuousAt_const).sub
            (((Real.continuous_exp.comp (continuous_neg.comp
              (continuous_id.sub continuous_const))).continuousAt).const_mul _))).mul
          (Complex.reCLM.continuous.comp hc_g).continuousAt).continuousWithinAt
      have hnn_ψ : ∀ t ∈ Icc (-2 : ℝ) 2, 0 ≤ ψ t := fun t ht ↦ by
        have hgt1 : 1 < t - x := by linarith [ht.1, hx_lt.2]
        have hexp_lt : Real.exp (-(t - x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hfac : 0 ≤ (t - x) - 1 / 2 - 1 / 2 * Real.exp (-(t - x)) := by linarith
        have hrp : 0 ≤ (t - x) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
        have hgn : 0 ≤ (g t).re := hg_re_nn t
        dsimp only [ψ]; positivity
      have hpos_int_ψ : 0 < ∫ t in Icc (-2 : ℝ) 2, ψ t := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae
          ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hnn_ψ))
          hcont_ψ.integrableOn_Icc).mpr ?_
        have hopen : Ioo (-1 : ℝ) 1 ⊆ Function.support ψ ∩ Icc (-2 : ℝ) 2 := fun t ht ↦ by
          refine ⟨Function.mem_support.mpr ?_, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
          have hgt1 : 1 < t - x := by linarith [ht.1, hx_lt.2]
          have hexp_lt : Real.exp (-(t - x)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have hfac : 0 < (t - x) - 1 / 2 - 1 / 2 * Real.exp (-(t - x)) := by linarith
          have hgt : (g t).re = 1 := hg_pos_nhd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
          dsimp only [ψ]; rw [hgt, mul_one]
          exact (mul_pos (div_pos (Real.rpow_pos_of_pos (by linarith) _) hG_pos) hfac).ne'
        have hm := measure_mono (μ := volume) hopen; rw [Real.volume_Ioo] at hm
        exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hm
      let f₁ : ℝ → ℝ := fun t ↦
        (1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) / Real.Gamma (1 / 2)) * (Real.exp (-(t - x)) * (g t).re)
      let f₂ : ℝ → ℝ := fun t ↦
        ((1 / 2 * (t - x) ^ (-(3 / 2 : ℝ)) - (t - x) ^ (-(1 / 2 : ℝ))) / Real.Gamma (1 / 2)) *
          (g t).re
      have hint₁ : IntegrableOn f₁ (Icc (-2 : ℝ) 2) volume :=
        ContinuousOn.integrableOn_Icc fun t ht ↦ by
          have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
          exact (((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
            (Or.inl hpos.ne')).const_mul _).div_const _).mul
            ((Real.continuous_exp.comp (continuous_neg.comp
              (continuous_id.sub continuous_const))).continuousAt.mul
              (Complex.reCLM.continuous.comp hc_g).continuousAt)).continuousWithinAt
      have hint₂ : IntegrableOn f₂ (Icc (-2 : ℝ) 2) volume :=
        ContinuousOn.integrableOn_Icc fun t ht ↦ by
          have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
          exact (((((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
            (Or.inl hpos.ne')).const_mul _).sub
            ((continuousAt_id.sub continuousAt_const).rpow continuousAt_const
              (Or.inl hpos.ne'))).div_const _ |>.mul
            (Complex.reCLM.continuous.comp hc_g).continuousAt).continuousWithinAt
      have hcombine : (-∫ t in Icc (-2 : ℝ) 2, f₁ t) + (-∫ t in Icc (-2 : ℝ) 2, f₂ t) =
          ∫ t in Icc (-2 : ℝ) 2, ψ t := by
        rw [← neg_add, ← integral_add hint₁ hint₂, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        have hpos : 0 < t - x := by linarith [ht.1, hx_lt.2]
        have hpow : (t - x) ^ (-(1 / 2 : ℝ)) = (t - x) ^ (-(3 / 2 : ℝ)) * (t - x) := by
          calc (t - x) ^ (-(1 / 2 : ℝ))
              = (t - x) ^ (-(3 / 2 : ℝ) + 1) := by congr 1; norm_num
            _ = (t - x) ^ (-(3 / 2 : ℝ)) * (t - x) := by rw [Real.rpow_add hpos, Real.rpow_one]
        dsimp only [f₁, f₂, ψ]; rw [hpow]; ring
      change 0 < (-∫ t in Icc (-2 : ℝ) 2, f₁ t) + (-∫ t in Icc (-2 : ℝ) 2, f₂ t)
      rw [hcombine]; exact hpos_int_ψ
    linarith

/-! ### 3. GLF Approximation Estimate & Gamma Ratio Bound Counterexamples -/

/-- Counterexample to the unguarded negative-index Laguerre approximation bound and the
non-asymptotic Gamma ratio bound: for `ν = 3 / 2`, `lam = 1 / 2`, `m = 1`, `N = 1`, the function
`u(x) = x^(1/2) e^(-x/2) 1_{x > 0}` lies in `L²_{ω^{-ν}}(ℝ⁺)` with vanishing left-sided tempered
derivatives of all orders `ν + k` (`k ∈ ℕ`), yet `‖glfProjNeg ℝ ν hlam N u_lp - u_lp‖ > 0`.
Furthermore, the non-asymptotic Gamma-ratio inequality fails at `n = 2`, `a = 0`, `b = 1 / 2`. -/
theorem erratum_thm_3_3_and_gamma_ratio :
    let ν : ℝ := 3 / 2
    let lam : ℝ := 1 / 2
    let hlam : 0 < lam := by norm_num
    let u : ℝ → ℝ := fun x ↦ if 0 < x then x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) else 0
    (∃ hu : MemLp u 2 (laguerreWeight (-ν)),
      (∀ (k : ℕ) (x : ℝ), 0 < x → temperedDerivLeft (k + 2) (ν + (k : ℝ)) lam 0 u x = 0) ∧
      0 < ‖glfProjNeg ℝ ν hlam 1 (hu.toLp u) - hu.toLp u‖) ∧
    (let n : ℕ := 2
     let a : ℝ := 0
     let b : ℝ := 1 / 2
     Real.exp ((a - b) / (2 * ((n : ℝ) + b - 1)) + 1 / (12 * ((n : ℝ) + a - 1)) +
         (a - b) ^ 2 / (n : ℝ)) * (n : ℝ) ^ (a - b) <
       Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b)) := by
  intro ν lam hlam u
  refine ⟨?_, ?_⟩
  · have hu_int_Ioi : IntegrableOn (fun x : ℝ ↦ ‖u x‖ ^ 2 * laguerreWeightDensity (-ν) x)
        (Ioi (0 : ℝ)) := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ ‖u x‖ ^ 2 * laguerreWeightDensity (-ν) x)
          (fun x : ℝ ↦ x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * x))) (Ioi (0 : ℝ)) := by
        intro x (hx : 0 < x)
        simp only [u, laguerreWeightDensity_apply, ite_eq_left hx, Real.norm_eq_abs, sq_abs]
        have hpow : (x ^ (1 / 2 : ℝ)) ^ 2 * x ^ (-ν) = x ^ ((1 / 2 : ℝ) - 1) := by
          rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1; norm_num [ν]
        have hexp : Real.exp (-(1 / 2 : ℝ) * x) ^ 2 = Real.exp (-(1 * x)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc (x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x)) ^ 2 * x ^ (-ν)
            = ((x ^ (1 / 2 : ℝ)) ^ 2 * x ^ (-ν)) * (Real.exp (-(1 / 2 : ℝ) * x) ^ 2) := by ring
          _ = x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * x)) := by rw [hpow, hexp]
      exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
        one_pos).congr_fun hcongr.symm measurableSet_Ioi
    have hu_mem : MemLp u 2 (laguerreWeight (-ν)) := by
      have hu_meas : AEStronglyMeasurable u (laguerreWeight (-ν)) :=
        (Measurable.ite measurableSet_Ioi
          ((measurable_id.pow_const _).mul (measurable_const.mul measurable_id).exp)
          measurable_const).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hu_meas, laguerreWeight_eq_Ioi_withDensity,
        integrable_withDensity_iff (measurable_laguerreWeightDensity (-ν)).ennreal_ofReal
          (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine hu_int_Ioi.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x)]
    refine ⟨hu_mem, fun k x hx ↦ ?_, ?_⟩
    · rw [temperedDerivLeft_def, smul_eq_mul]
      have heq : Set.EqOn (fun t : ℝ ↦ Real.exp (lam * t) • u t)
          (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Ioo 0 (x + 1)) := fun t ht ↦ by
        simp only [u, ht.1, ↓reduceIte, lam, smul_eq_mul]
        rw [← mul_assoc, mul_comm (Real.exp ((1 / 2 : ℝ) * t)), mul_assoc, ← Real.exp_add]
        simp
      rw [riemannLiouvilleDerivOrder_congr (b := x + 1) ⟨hx, by linarith⟩ heq,
        riemannLiouvilleDerivOrder_def]
      have hord : ((k + 2 : ℕ) : ℝ) - (ν + (k : ℝ)) = 1 / 2 := by
        dsimp only [ν]; push_cast; ring
      rw [hord]
      have hev : riemannLiouvilleIntegral (1 / 2) 0 (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) =ᶠ[𝓝 x]
          fun y : ℝ ↦ Real.Gamma (3 / 2) * y := by
        filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
        have hsub := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (α := 1 / 2) (β := 1 / 2)
          (a := 0) (by norm_num) (by norm_num) hy
        simp only [sub_zero] at hsub
        rw [hsub, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
          show (1 / 2 : ℝ) + 1 / 2 + 1 = 2 by norm_num,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_two, div_one, Real.rpow_one]
      rw [hev.iteratedDeriv_eq (k + 2), iteratedDeriv_const_mul_field]
      have hd_zero : iteratedDeriv (k + 2) (fun y : ℝ ↦ y) x = 0 := by
        induction k with
        | zero => simp [iteratedDeriv_succ']
        | succ m _ =>
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ']
          have h1 : deriv (fun y : ℝ ↦ y) = fun _ : ℝ ↦ (1 : ℝ) := by ext y; simp
          rw [h1, iteratedDeriv_const]
          simp
      rw [hd_zero, mul_zero, mul_zero]
    · set u_lp := hu_mem.toLp u
      have horth_proj : ⟪glfProjNeg ℝ ν hlam 1 u_lp, genLaguerreFunLp ℝ (-ν) hlam 2⟫_ℝ = 0 := by
        rw [glfProjNeg_apply, glfOrthogonalProj_eq_sum, sum_inner]
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hne : n ≠ 2 := by have := Finset.mem_range.mp hn; omega
        rw [inner_smul_left, inner_genLaguerreFunLp, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          mul_zero]
      have hinner_u : ⟪u_lp, genLaguerreFunLp ℝ (-ν) hlam 2⟫_ℝ = Real.Gamma (3 / 2) := by
        rw [real_inner_comm, inner_genLaguerreFunLp_eq_setIntegral]
        have hae : (fun x : ℝ ↦
              (u_lp : ℝ → ℝ) x * (algebraMap ℝ ℝ) (genLaguerreFun (-ν) lam 2 x * x ^ (-ν)))
            =ᵐ[volume.restrict (Ioi (0 : ℝ))]
            fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (3 / 2) 2).eval x *
              (x ^ (1 / 2 : ℝ) * Real.exp (-x)) := by
          have hu_ae : (u_lp : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (0 : ℝ))] u :=
            (ae_restrict_iff' measurableSet_Ioi).mpr
              ((ae_laguerreWeight_iff_pos (-ν)).mp hu_mem.coeFn_toLp)
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_ae] with x (hx : 0 < x) hux
          rw [hux]
          simp only [Algebra.algebraMap_self, RingHom.id_apply, u, hx, ↓reduceIte,
            genLaguerreFun_neg_of_pos (by norm_num : (0 : ℝ) < ν), lam, ν]
          have hpow :
              x ^ (1 / 2 : ℝ) * (x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ))) = x ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hx]; simp
          have hexp :
              Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) = Real.exp (-x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [show 2 * (1 / 2 : ℝ) * x = x by ring]
          calc x ^ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) *
                (x ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x) *
                  (Polynomial.genLaguerre ℝ (3 / 2) 2).eval x * x ^ (-(3 / 2 : ℝ)))
              = (Polynomial.genLaguerre ℝ (3 / 2) 2).eval x *
                  ((x ^ (1 / 2 : ℝ) * (x ^ (3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)))) *
                    (Real.exp (-(1 / 2 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x))) := by ring
            _ = (Polynomial.genLaguerre ℝ (3 / 2) 2).eval x *
                  (x ^ (1 / 2 : ℝ) * Real.exp (-x)) := by rw [hpow, hexp]
        rw [integral_congr_ae hae]
        have hpoly : Set.EqOn
            (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (3 / 2) 2).eval x *
              (x ^ (1 / 2 : ℝ) * Real.exp (-x)))
            (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ ((7 / 2 : ℝ) - 1) * Real.exp (-(1 * x))) +
              (-(7 / 2 : ℝ) * (x ^ ((5 / 2 : ℝ) - 1) * Real.exp (-(1 * x))) +
                (35 / 8 : ℝ) * (x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 * x))))) (Ioi (0 : ℝ)) := by
          intro x (hx : 0 < x)
          dsimp only
          rw [Polynomial.genLaguerre_two]
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
          have h1 : x ^ 2 * x ^ (1 / 2 : ℝ) = x ^ ((7 / 2 : ℝ) - 1) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx]; congr 1; norm_num
          have h2 : x * x ^ (1 / 2 : ℝ) = x ^ ((5 / 2 : ℝ) - 1) := by
            have hx1 : x ^ (1 : ℝ) = x := Real.rpow_one x
            calc x * x ^ (1 / 2 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [hx1]
              _ = x ^ ((5 / 2 : ℝ) - 1) := by rw [← Real.rpow_add hx]; congr 1; norm_num
          have h3 : x ^ (1 / 2 : ℝ) = x ^ ((3 / 2 : ℝ) - 1) := by congr 1; norm_num
          rw [one_mul]; linear_combination
            (1 / 2 : ℝ) * Real.exp (-x) * h1 - (7 / 2 : ℝ) * Real.exp (-x) * h2 +
              (35 / 8 : ℝ) * Real.exp (-x) * h3
        rw [setIntegral_congr_fun measurableSet_Ioi hpoly]
        have hi7 : IntegrableOn
            (fun x : ℝ ↦ (1 / 2 : ℝ) * (x ^ ((7 / 2 : ℝ) - 1) * Real.exp (-(1 * x))))
            (Ioi (0 : ℝ)) volume :=
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 7 / 2)
            one_pos).const_mul (1 / 2 : ℝ)
        have hi5 : IntegrableOn
            (fun x : ℝ ↦ -(7 / 2 : ℝ) * (x ^ ((5 / 2 : ℝ) - 1) * Real.exp (-(1 * x))))
            (Ioi (0 : ℝ)) volume :=
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 2)
            one_pos).const_mul (-(7 / 2 : ℝ))
        have hi3 : IntegrableOn
            (fun x : ℝ ↦ (35 / 8 : ℝ) * (x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 * x))))
            (Ioi (0 : ℝ)) volume :=
          (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2)
            one_pos).const_mul (35 / 8 : ℝ)
        have hi53 : IntegrableOn
            (fun x : ℝ ↦ -(7 / 2 : ℝ) * (x ^ ((5 / 2 : ℝ) - 1) * Real.exp (-(1 * x))) +
              (35 / 8 : ℝ) * (x ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 * x)))) (Ioi (0 : ℝ)) volume :=
          hi5.add hi3
        rw [integral_add hi7 hi53, integral_add hi5 hi3,
          integral_const_mul, integral_const_mul, integral_const_mul,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 7 / 2) one_pos,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 2) one_pos,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) one_pos]
        have hG5 : Real.Gamma (5 / 2) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
          simpa [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] using
            Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
        have hG7 : Real.Gamma (7 / 2) = (5 / 2 : ℝ) * Real.Gamma (5 / 2) := by
          simpa [show (5 / 2 : ℝ) + 1 = 7 / 2 by norm_num] using
            Real.Gamma_add_one (by norm_num : (5 / 2 : ℝ) ≠ 0)
        rw [hG7, hG5]; ring
      have hne0 : glfProjNeg ℝ ν hlam 1 u_lp - u_lp ≠ 0 := fun h0 ↦ by
        have hinn := congrArg (fun v ↦ ⟪v, genLaguerreFunLp ℝ (-ν) hlam 2⟫_ℝ) h0
        rw [inner_sub_left, horth_proj, hinner_u, zero_sub, inner_zero_left] at hinn
        linarith [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      exact norm_pos_iff.mpr hne0
  · intro n a b
    have hexp_eval : ((a - b) / (2 * ((n : ℝ) + b - 1)) + 1 / (12 * ((n : ℝ) + a - 1)) +
        (a - b) ^ 2 / (n : ℝ)) = 1 / 24 := by norm_num [n, a, b]
    have hpow_eval : (n : ℝ) ^ (a - b) = (Real.sqrt 2)⁻¹ := by
      rw [show a - b = -(1 / 2 : ℝ) by norm_num [a, b], Real.rpow_neg (by positivity),
        Real.sqrt_eq_rpow]; norm_num [n]
    have hG2 : Real.Gamma ((n : ℝ) + a) = 1 := by
      rw [show (n : ℝ) + a = 2 by norm_num [n, a],
        show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hG52 : Real.Gamma ((n : ℝ) + b) = 3 / 4 * Real.sqrt Real.pi := by
      rw [show (n : ℝ) + b = 5 / 2 by norm_num [n, b],
        show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hexp_eval, hpow_eval, hG2, hG52]
    have hexp_bound : Real.exp (1 / 24 : ℝ) ^ 2 < 12 / 11 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 24 : ℝ) = 1 / 12 by norm_num]
      have h1 : (11 / 12 : ℝ) < Real.exp (-(1 / 12 : ℝ)) := by
        have hlt := Real.add_one_lt_exp (by norm_num : -(1 / 12 : ℝ) ≠ 0)
        linarith
      have heq : Real.exp (1 / 12 : ℝ) = (Real.exp (-(1 / 12 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [heq]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hL_nn : 0 ≤ Real.exp (1 / 24 : ℝ) * (Real.sqrt 2)⁻¹ := by positivity
    have hR_pos : 0 < 1 / (3 / 4 * Real.sqrt Real.pi) := by positivity
    refine (sq_lt_sq₀ hL_nn hR_pos.le).mp ?_
    have hLsq : (Real.exp (1 / 24 : ℝ) * (Real.sqrt 2)⁻¹) ^ 2 =
        Real.exp (1 / 24 : ℝ) ^ 2 / 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; ring
    have hRsq : (1 / (3 / 4 * Real.sqrt Real.pi)) ^ 2 = 16 / (9 * Real.pi) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hLsq, hRsq]
    have hL_lt : Real.exp (1 / 24 : ℝ) ^ 2 / 2 < 6 / 11 := by linarith
    have hR_gt : (6 / 11 : ℝ) < 16 / (9 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : 0 < 9 * Real.pi)]
      nlinarith
    exact hL_lt.trans hR_gt

/-! ### 4. Model Petrov–Galerkin Expansion Counterexample -/

/-- Counterexample to the printed Petrov–Galerkin expansion basis $\mathcal{L}_n^{(s,\lambda)}$
and extraneous $\gamma_n^{0,\lambda}$ factor: for `s = 1 / 2`, `lam = 1`, `N = 0`, and
`f = genLaguerreFun 0 1 0`, the printed expansion `(1 / √π) • genLaguerreFun (1 / 2) 1 0` does
not belong to `glfSubspace ℝ (-s) hlam N`, and even after replacing `+s` with `-s` the printed
coefficient fails `temperedDerivLeft 1 s lam 0 u_coeff 1 = f 1`. -/
theorem erratum_model_petrov_galerkin_3_32_3_33 :
    let s : ℝ := 1 / 2
    let lam : ℝ := 1
    let hlam : 0 < lam := one_pos
    let f : ℝ → ℝ := genLaguerreFun 0 lam 0
    let f_lp : Lp ℝ 2 (laguerreWeight 0) := genLaguerreFunLp ℝ 0 hlam 0
    let u_coeff_val : ℝ := (laguerreNormConst 0 lam 0 / hnab s s 0) * glfCoeff ℝ 0 hlam f_lp 0
    u_coeff_val = 1 / Real.sqrt Real.pi ∧
    (∃ hu : MemLp (u_coeff_val • genLaguerreFun s lam 0) 2 (laguerreWeight (-s)),
      hu.toLp (u_coeff_val • genLaguerreFun s lam 0) ∉ glfSubspace ℝ (-s) hlam 0) ∧
    temperedDerivLeft 1 s lam 0 (u_coeff_val • genLaguerreFun (-s) lam 0) 1 = (1 / 2 : ℝ) * f 1 ∧
    temperedDerivLeft 1 s lam 0 (u_coeff_val • genLaguerreFun (-s) lam 0) 1 ≠ f 1 := by
  intro s lam hlam f f_lp u_coeff_val
  have hf_coeff : glfCoeff ℝ 0 hlam f_lp 0 = 1 := by
    rw [glfCoeff_apply, show f_lp = genLaguerreFunLp ℝ 0 hlam 0 from rfl,
      inner_genLaguerreFunLp, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, abs_zero]
    exact div_self (laguerreNormConst_pos (by norm_num) hlam 0).ne'
  have hnorm0 : laguerreNormConst 0 lam 0 = 1 / 2 := by
    rw [laguerreNormConst_def]; simp [lam]
  have hh0 : hnab s s 0 = Real.sqrt Real.pi / 2 := by
    rw [hnab_def]
    simp only [Nat.cast_zero, zero_add, add_sub_cancel_right, Real.Gamma_one, div_one]
    rw [show 1 + s = 1 / 2 + 1 by norm_num [s], Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have huc : u_coeff_val = 1 / Real.sqrt Real.pi := by
    dsimp only [u_coeff_val]; rw [hf_coeff, hnorm0, hh0, mul_one]; field_simp
  have hmem_bad : MemLp (u_coeff_val • genLaguerreFun s lam 0) 2 (laguerreWeight (-s)) := by
    have hcont_fn : Continuous (u_coeff_val • genLaguerreFun s lam 0) := by
      have heq_fn : u_coeff_val • genLaguerreFun s lam 0 =
          fun x : ℝ ↦ u_coeff_val * Real.exp (-x) := by
        ext x
        simp [genLaguerreFun_of_nonneg (by norm_num : (0 : ℝ) ≤ s), lam,
          Polynomial.genLaguerre_zero]
      rw [heq_fn]; fun_prop
    have hmeas : AEStronglyMeasurable (u_coeff_val • genLaguerreFun s lam 0)
        (laguerreWeight (-s)) := hcont_fn.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas, laguerreWeight_eq_Ioi_withDensity,
      integrable_withDensity_iff (measurable_laguerreWeightDensity (-s)).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : Set.EqOn
        (fun x : ℝ ↦ ‖(u_coeff_val • genLaguerreFun s lam 0) x‖ ^ 2 *
          ENNReal.toReal (ENNReal.ofReal (laguerreWeightDensity (-s) x)))
        (fun x : ℝ ↦ u_coeff_val ^ 2 * (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(2 * x))))
        (Ioi (0 : ℝ)) := by
      intro x (hx : 0 < x)
      dsimp only
      rw [ENNReal.toReal_ofReal (laguerreWeightDensity_nonneg _ x),
        laguerreWeightDensity_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        Pi.smul_apply, smul_eq_mul,
        genLaguerreFun_of_nonneg (by norm_num : (0 : ℝ) ≤ s),
        Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-lam * x) = -(2 * x) by dsimp [lam]; ring,
        show (1 / 2 : ℝ) - 1 = -s by norm_num [s]]
      ring
    have hint_base : IntegrableOn
        (fun x : ℝ ↦ u_coeff_val ^ 2 * (x ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(2 * x))))
        (Ioi (0 : ℝ)) volume :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 2)).const_mul (u_coeff_val ^ 2)
    exact IntegrableOn.congr_fun hint_base hcongr.symm measurableSet_Ioi
  have hnot_mem : hmem_bad.toLp (u_coeff_val • genLaguerreFun s lam 0) ∉
      glfSubspace ℝ (-s) hlam 0 := by
    intro hmem
    rw [mem_glfSubspace_neg_iff ℝ (by norm_num : (0 : ℝ) ≤ s) hlam 0] at hmem
    obtain ⟨p, hp, hae⟩ := hmem
    have hae' := (ae_laguerreWeight_iff_pos (-s)).mp hae
    have hae2 : ∀ᵐ x ∂volume, 0 < x →
        u_coeff_val * Real.exp (-x) = x ^ (1 / 2 : ℝ) * Real.exp (-x) * p.eval x := by
      filter_upwards [hae', (ae_laguerreWeight_iff_pos (-s)).mp hmem_bad.coeFn_toLp]
        with x hx1 hx2 hx_pos
      have h1 := hx1 hx_pos
      have h2 := hx2 hx_pos
      rw [h2] at h1
      simpa [genLaguerreFun_of_nonneg (by norm_num : (0 : ℝ) ≤ s), lam, s,
        Polynomial.genLaguerre_zero, smul_eq_mul, mul_assoc] using h1
    have hcont : ∀ x : ℝ, 0 < x →
        u_coeff_val * Real.exp (-x) = x ^ (1 / 2 : ℝ) * Real.exp (-x) * p.eval x := by
      have hae_ioi : (fun x : ℝ ↦ u_coeff_val * Real.exp (-x)) =ᵐ[volume.restrict (Ioi 0)]
          fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.exp (-x) * p.eval x :=
        (ae_restrict_iff' measurableSet_Ioi).mpr hae2
      have hc1 : ContinuousOn (fun x : ℝ ↦ u_coeff_val * Real.exp (-x)) (Ioi 0) := by fun_prop
      have hc2 : ContinuousOn (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * Real.exp (-x) * p.eval x) (Ioi 0) :=
        fun x (hx : 0 < x) ↦ (((continuousAt_id.rpow continuousAt_const (Or.inl hx.ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).mul
          p.continuous.continuousAt).continuousWithinAt
      exact Measure.eqOn_open_of_ae_eq hae_ioi isOpen_Ioi hc1 hc2
    have h1 := hcont 1 (by norm_num)
    have h4 := hcont 4 (by norm_num)
    have hp0 : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hp
    rw [hp0, Polynomial.eval_C] at h1
    rw [hp0, Polynomial.eval_C] at h4
    have h1' : u_coeff_val = p.coeff 0 := by
      have hexp : Real.exp (-1) ≠ 0 := Real.exp_ne_zero _
      simpa using mul_right_cancel₀ hexp (by simpa [mul_comm, mul_assoc] using h1)
    have h4' : u_coeff_val = 2 * p.coeff 0 := by
      have hsq : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq] at h4
      have hexp : Real.exp (-4) ≠ 0 := Real.exp_ne_zero _
      have hmul : u_coeff_val * Real.exp (-4) = (2 * p.coeff 0) * Real.exp (-4) := by
        linear_combination h4
      exact mul_right_cancel₀ hexp hmul
    have hu_pos : 0 < u_coeff_val := by rw [huc]; positivity
    linarith
  have hderiv : temperedDerivLeft 1 s lam 0 (u_coeff_val • genLaguerreFun (-s) lam 0) 1 =
      (1 / 2 : ℝ) * f 1 := by
    rw [temperedDerivLeft_smul, smul_eq_mul,
      temperedDerivLeft_genLaguerreFun 1 (by norm_num : (0 : ℝ) < s)
        (by norm_num : s < ((1 : ℕ) : ℝ)) le_rfl hlam 0 (by norm_num : (0 : ℝ) < 1), sub_self]
    rw [huc, hh0, show f 1 = genLaguerreFun 0 lam 0 1 from rfl]
    field_simp [Real.sqrt_pos.mpr Real.pi_pos |>.ne']
  have hne : temperedDerivLeft 1 s lam 0 (u_coeff_val • genLaguerreFun (-s) lam 0) 1 ≠ f 1 := by
    rw [hderiv]
    have hf1 : 0 < f 1 := by simp [f, lam, Real.exp_pos]
    linarith
  exact ⟨huc, ⟨hmem_bad, hnot_mem⟩, hderiv, hne⟩

/-! ### 5. Right-Sided Derivative of $\phi^\ast$ and Inner Product `(B.3)` Counterexample -/

/-- Counterexample to the sign errors on ${}_x\mathrm{D}_\infty^{1,\lambda}\phi^\ast$ and its
paired stiffness integral: for `lam = 1` and `s = 1 / 2`, `shiftedDerivRight 1 1 (e^{-|·|}) 1`
equals `+2 e^{-1} ≠ -2 e^{-1}`, and the stiffness integral equals `+(1 - s) (2λ)^s > 0` rather
than the printed `(s - 1) (2λ)^s < 0`. -/
theorem erratum_eq_5_10_and_B_3 :
    let lam : ℝ := 1
    let s : ℝ := 1 / 2
    shiftedDerivRight 1 lam (fun t : ℝ ↦ Real.exp (-lam * |t|)) 1 = 2 * lam * Real.exp (-lam * 1) ∧
    shiftedDerivRight 1 lam (fun t : ℝ ↦ Real.exp (-lam * |t|)) 1 ≠
      -(2 * lam * Real.exp (-lam * 1)) ∧
    (∫ x in Ioi (0 : ℝ),
        ((2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) *
        (2 * lam * Real.exp (-lam * x))) = (1 - s) * (2 * lam) ^ s ∧
    (s - 1) * (2 * lam) ^ s < 0 ∧
    0 < (1 - s) * (2 * lam) ^ s := by
  intro lam s
  have hd_phi : shiftedDerivRight 1 lam (fun t : ℝ ↦ Real.exp (-lam * |t|)) 1 =
      2 * lam * Real.exp (-lam * 1) := by
    have hev : (fun t : ℝ ↦ Real.exp (-lam * |t|)) =ᶠ[𝓝 (1 : ℝ)]
        fun t : ℝ ↦ Real.exp (-lam * t) :=
      Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)) fun t (ht : 0 < t) ↦ by
        dsimp only; rw [abs_of_pos ht]
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * 1)) 1 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 1 := by
        simpa using (hasDerivAt_id 1).const_mul (-lam)
      simpa [mul_comm] using hlin.exp
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * |t|)) (-lam * Real.exp (-lam * 1)) 1 :=
      hd_exp.congr_of_eventuallyEq hev
    rw [shiftedDerivRight_one lam hd.differentiableAt, hd.deriv, smul_eq_mul, abs_one]; ring
  have hne_phi : shiftedDerivRight 1 lam (fun t : ℝ ↦ Real.exp (-lam * |t|)) 1 ≠
      -(2 * lam * Real.exp (-lam * 1)) := by
    rw [hd_phi]
    have hpos : 0 < 2 * lam * Real.exp (-lam * 1) := by dsimp [lam]; positivity
    linarith
  have hint_eq : (∫ x in Ioi (0 : ℝ),
        ((2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) *
        (2 * lam * Real.exp (-lam * x))) = (1 - s) * (2 * lam) ^ s := by
    have hcongr_outer : Set.EqOn
        (fun x : ℝ ↦ ((2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s) * (2 * lam * Real.exp (-lam * x)))
        (fun x : ℝ ↦ ((2 * lam) ^ 2 / Real.Gamma (1 - s)) *
          ∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s)) (Ioi (0 : ℝ)) := by
      intro x (hx : 0 < x)
      dsimp only
      have hexp : Real.exp (lam * x) * Real.exp (-lam * x) = 1 := by
        rw [← Real.exp_add]; simp
      have hinner : ∫ t in Ioi x, Real.exp (-2 * lam * t) / t ^ s =
          ∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : x < t) ↦ ?_
        exact (div_eq_mul_inv _ _).trans (by rw [Real.rpow_neg (hx.trans ht).le])
      rw [hinner]
      calc ((2 * lam * Real.exp (lam * x) / Real.Gamma (1 - s)) *
              ∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s)) * (2 * lam * Real.exp (-lam * x))
          = ((2 * lam) ^ 2 / Real.Gamma (1 - s)) * (Real.exp (lam * x) * Real.exp (-lam * x)) *
              ∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_outer, integral_const_mul]
    let K : ℝ → ℝ → ℝ := fun x t ↦
      if x < t then Real.exp (-2 * lam * t) * t ^ (-s) else 0
    have hK_swap : ∀ x : ℝ, 0 < x → (∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s)) =
        ∫ t in Ioi (0 : ℝ), K x t := fun x hx ↦ by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases hxt : x < t
      · have ht0 : t ∈ Ioi (0 : ℝ) := hx.trans hxt
        have htx : t ∈ Ioi x := hxt
        rw [indicator_of_mem htx, indicator_of_mem ht0]; simp [K, hxt]
      · have htx : t ∉ Ioi x := hxt
        by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [indicator_of_notMem htx, indicator_of_mem ht0]; simp [K, hxt]
        · rw [indicator_of_notMem htx, indicator_of_notMem ht0]
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry K)
          ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hm : Measurable (Function.uncurry K) :=
          Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
            (((measurable_const.mul measurable_snd).exp).mul (measurable_snd.pow_const _))
            measurable_const
        exact hm.aestronglyMeasurable
      rw [integrable_prod_iff' hmeas]
      refine ⟨?_, ?_⟩
      · rw [ae_restrict_iff' measurableSet_Ioi]
        refine .of_forall fun t (ht : 0 < t) ↦ ?_
        have heq : (fun x : ℝ ↦ Function.uncurry K (x, t)) = (Iio t).indicator
            (fun _ ↦ Real.exp (-2 * lam * t) * t ^ (-s)) := by
          ext x; simp [K, indicator, mem_Iio]
        rw [heq, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
          Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
        exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      · have hnorm_eq : Set.EqOn
            (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), ‖Function.uncurry K (x, t)‖)
            (fun t : ℝ ↦ t ^ ((2 - s) - 1) * Real.exp (-(2 * lam * t))) (Ioi (0 : ℝ)) := by
          intro t (ht : 0 < t)
          dsimp only
          have hI : (fun x : ℝ ↦ ‖Function.uncurry K (x, t)‖) = (Iio t).indicator
              (fun _ ↦ Real.exp (-2 * lam * t) * t ^ (-s)) := by
            ext x
            by_cases hx : x < t
            · simp [K, hx, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
                (Real.rpow_nonneg ht.le _))]
            · simp [K, hx]
          rw [hI, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
            Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.le,
            smul_eq_mul, show (2 - s : ℝ) - 1 = 1 - s by ring, Real.rpow_sub ht, Real.rpow_one,
            div_eq_mul_inv, ← Real.rpow_neg ht.le]
          ring_nf
        exact (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2 - s)
          (by norm_num : (0 : ℝ) < 2 * lam)).congr_fun hnorm_eq.symm measurableSet_Ioi
    have houter : (∫ x in Ioi (0 : ℝ), ∫ t in Ioi x, Real.exp (-2 * lam * t) * t ^ (-s)) =
        ∫ t in Ioi (0 : ℝ), t ^ ((2 - s) - 1) * Real.exp (-(2 * lam * t)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ hK_swap x hx),
        integral_integral_swap hK_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hI : (fun x : ℝ ↦ K x t) = (Iio t).indicator
          (fun _ ↦ Real.exp (-2 * lam * t) * t ^ (-s)) := by
        ext x; simp [K, indicator, mem_Iio]
      rw [hI, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
        Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.le,
        smul_eq_mul, show (2 - s : ℝ) - 1 = 1 - s by ring, Real.rpow_sub ht, Real.rpow_one,
        div_eq_mul_inv, ← Real.rpow_neg ht.le]
      ring_nf
    rw [houter, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2 - s)
      (by norm_num : (0 : ℝ) < 2 * lam),
      show (2 - s : ℝ) = (1 - s) + 1 by ring, Real.Gamma_add_one (by norm_num [s])]
    have hG : Real.Gamma (1 - s) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num [s])).ne'
    have h2l : 0 < 2 * lam := by norm_num [lam]
    rw [one_div, Real.inv_rpow h2l.le, Real.rpow_add h2l, Real.rpow_one, Real.rpow_sub h2l]
    field_simp [hG, (Real.rpow_pos_of_pos h2l 1).ne', (Real.rpow_pos_of_pos h2l s).ne', h2l.ne']
    ring
  refine ⟨hd_phi, hne_phi, hint_eq, ?_, ?_⟩
  · exact mul_neg_of_neg_of_pos (by norm_num [s]) (Real.rpow_pos_of_pos (by norm_num [lam]) s)
  · exact mul_pos (by norm_num [s]) (Real.rpow_pos_of_pos (by norm_num [lam]) s)

end Papers.arxiv_1703_04942
