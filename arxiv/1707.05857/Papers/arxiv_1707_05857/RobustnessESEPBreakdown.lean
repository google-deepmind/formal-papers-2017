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

public import Papers.arxiv_1707_05857.RobustnessESEP

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

/-!
# ESEP Location Loss, Huber–Zhang–Li Conditions, and Breakdown Point

This module formalizes in Lean with standard axioms the second half of Section 3.1 of
`arXiv:1707.05857v1` (`MCOA3.tex`, lines 308–346):

1. **ESEP location loss & Huber–Zhang–Li conditions 1–3**: `esepLocLoss`, coercivity, and tail
   slope classification across `0 < α < 1`, `α = 1`, and `1 < α`, including
   `counterexample_esepLocLoss_div_abs_one_asymmetry` refuting the one-sided `α = 1` limit at
   line 334 when `ε ≠ 0`.
2. **Redescending / monotonicity classification (HZL condition 4)**: `isRedescendingOnPos`
   holds at `α = 1` (`isRedescendingOnPos_esepScoreTheta_one`), fails by monotonicity for
   `0 < α < 1` (`not_isRedescendingOnPos_esepScoreTheta_of_lt_one`) and for `1 < α`
   (`not_isRedescendingOnPos_esepScoreTheta_of_one_lt`), together with
   `counterexample_esepScoreTheta_deriv_at_zero_claim` refuting line 338's `x = 0` root claim.
3. **Finite-sample breakdown point (Corollary 3.3)**: `1 / n` for `1 < α`, `⌊(n + 1) / 2⌋ / n`
   for `ε = 0` (`0 < α ≤ 1`), and `counterexample_esep_asymmetric_bdp` at `ε = 9/10, α = 1`.

## Main declarations

* `esepLocLoss`, `hasHuberZhangLiLoss_esepLocLoss_of_lt_one`,
  `counterexample_esepLocLoss_div_abs_one_asymmetry`.
* `isRedescendingOnPos_esepScoreTheta_one`, `not_isRedescendingOnPos_esepScoreTheta_of_lt_one`,
  `not_isRedescendingOnPos_esepScoreTheta_of_one_lt`,
  `counterexample_esepScoreTheta_deriv_at_zero_claim`.
* `sampleBreakdownPoint_esepLocLoss_of_one_lt`, `sampleBreakdownPoint_esepLocLoss_zero`,
  `counterexample_esep_asymmetric_bdp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Matrix

namespace Papers.arxiv_1707_05857

private lemma mem_Ioo_neg_of_mem_Ioo' {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) : -ε ∈ Ioo (-1) 1 :=
  ⟨by linarith [hε.2], by linarith [hε.1]⟩

private lemma esepScoreTheta_of_pos' {ε α x : ℝ} (hx : 0 < x) :
    esepScoreTheta ε α x = α * x ^ (α - 1) / (√2 * (1 - ε)) ^ α := by
  rw [esepScoreTheta_def, abs_of_pos hx, Real.sign_of_pos hx]; ring_nf

private lemma sqrt_two_mul_skew_ge_abs' (ε x : ℝ) :
    √2 * (1 - |ε|) ≤ √2 * (1 - Real.sign x * ε) := by
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; linarith [neg_abs_le ε]
  · simp [abs_nonneg]
  · rw [Real.sign_of_pos hx, one_mul]; linarith [le_abs_self ε]

private lemma tendsto_atBot_of_neg_atTop' {f g : ℝ → ℝ} {l : Filter ℝ}
    (heq : ∀ x, f x = g (-x)) (hg : Tendsto g atTop l) : Tendsto f atBot l :=
  (hg.comp tendsto_neg_atBot_atTop).congr fun x ↦ (heq x).symm

/-! ### Huber–Zhang–Li conditions and finite-sample breakdown point (Corollary 3.3) -/

/-- Location $M$-estimator loss function $\rho_{\mathrm{ESEP}}(x) = -\log f_{\mathrm{ESEP}}(x) -
\mathrm{const} = \frac{|x|^\alpha}{(\sqrt{2}(1 - \mathrm{sign}(x)\varepsilon))^\alpha}$. -/
def esepLocLoss (ε α x : ℝ) : ℝ :=
  |x| ^ α / (√2 * (1 - Real.sign x * ε)) ^ α

/-- Unfolding identity for `esepLocLoss`. -/
theorem esepLocLoss_def (ε α x : ℝ) :
    esepLocLoss ε α x = |x| ^ α / (√2 * (1 - Real.sign x * ε)) ^ α := by
  unfold esepLocLoss; rfl

/-- Normalization at the origin: $\rho_{\mathrm{ESEP}}(0) = 0$ for $\alpha > 0$. -/
@[simp] theorem esepLocLoss_zero (ε : ℝ) {α : ℝ} (hα : 0 < α) : esepLocLoss ε α 0 = 0 := by
  rw [esepLocLoss_def, abs_zero, Real.zero_rpow hα.ne', zero_div]

/-- Nonnegativity of `esepLocLoss` for $\varepsilon \in (-1, 1)$. -/
theorem esepLocLoss_nonneg {ε : ℝ} (hε : ε ∈ Ioo (-1) 1) (α x : ℝ) : 0 ≤ esepLocLoss ε α x := by
  have hs : 0 < √2 * (1 - Real.sign x * ε) := by
    simpa [skewScaleFactor_def] using mul_pos (Real.sqrt_pos.mpr two_pos) (skewScaleFactor_pos hε x)
  rw [esepLocLoss_def]
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg x) α) (Real.rpow_nonneg hs.le α)

private lemma esepLocLoss_of_pos {ε α x : ℝ} (hx : 0 < x) :
    esepLocLoss ε α x = x ^ α / (√2 * (1 - ε)) ^ α := by
  rw [esepLocLoss_def, abs_of_pos hx, Real.sign_of_pos hx, one_mul]

private lemma esepLocLoss_neg (ε α x : ℝ) : esepLocLoss ε α (-x) = esepLocLoss (-ε) α x := by
  rw [esepLocLoss_def, esepLocLoss_def, abs_neg, Real.sign_neg]; ring_nf

private lemma continuous_esepLocLoss {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Continuous (esepLocLoss ε α) := by
  rw [continuous_iff_continuousAt]; intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : ContinuousAt (fun t : ℝ ↦ (-t) ^ α / (√2 * (1 + ε)) ^ α) x :=
      (continuous_neg.continuousAt.rpow_const (Or.inl (neg_pos.mpr hx).ne')).div_const _
    refine h1.congr ?_; filter_upwards [Iio_mem_nhds hx] with t (ht : t < 0)
    rw [esepLocLoss_def, abs_of_neg ht, Real.sign_of_neg ht]; ring_nf
  · rw [ContinuousAt, esepLocLoss_zero ε hα]
    have hs : 0 < √2 * (1 - |ε|) := mul_pos (Real.sqrt_pos.mpr two_pos)
      (sub_pos.mpr (abs_lt.mpr hε))
    have hupper : Tendsto (fun t : ℝ ↦ |t| ^ α / (√2 * (1 - |ε|)) ^ α) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ |t| ^ α / (√2 * (1 - |ε|)) ^ α) (𝓝 0)
          (𝓝 (|0| ^ α / (√2 * (1 - |ε|)) ^ α)) :=
        ((continuous_abs.continuousAt (x := (0 : ℝ))).rpow_const (Or.inr hα.le)).div_const _
      simpa [Real.zero_rpow hα.ne'] using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun t ↦ esepLocLoss_nonneg hε α t) (fun t ↦ ?_)
    rw [esepLocLoss_def]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg t) α)
      (Real.rpow_pos_of_pos hs α) (Real.rpow_le_rpow hs.le (sqrt_two_mul_skew_ge_abs' ε t) hα.le)
  · have h1 : ContinuousAt (fun t : ℝ ↦ t ^ α / (√2 * (1 - ε)) ^ α) x :=
      (continuousAt_id.rpow_const (Or.inl hx.ne')).div_const _
    refine h1.congr ?_; filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
    exact (esepLocLoss_of_pos ht).symm

private lemma tendsto_atTop_of_cocompact {f : ℝ → ℝ} (hf : Tendsto f (Filter.cocompact ℝ) atTop) :
    Tendsto f atTop atTop := by
  rw [tendsto_atTop] at hf ⊢; intro b
  obtain ⟨s, hs, hsub⟩ := Filter.mem_cocompact.mp (hf b); obtain ⟨M, hM⟩ := hs.bddAbove
  filter_upwards [eventually_gt_atTop M] with x hx
  exact hsub fun hxs ↦ not_lt.mpr (hM hxs) hx

private lemma tendsto_atBot_of_cocompact {f : ℝ → ℝ} (hf : Tendsto f (Filter.cocompact ℝ) atTop) :
    Tendsto f atBot atTop := by
  rw [tendsto_atTop] at hf ⊢; intro b
  obtain ⟨s, hs, hsub⟩ := Filter.mem_cocompact.mp (hf b); obtain ⟨m, hm⟩ := hs.bddBelow
  filter_upwards [eventually_lt_atBot m] with x hx
  exact hsub fun hxs ↦ not_lt.mpr (hm hxs) hx

/-- Huber–Zhang–Li condition 2: $\rho_{\mathrm{ESEP}}(x) \to \infty$ as $|x| \to \infty$ for all
$\varepsilon \in (-1, 1)$ and $\alpha > 0$. -/
theorem tendsto_esepLocLoss_cocompact {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 0 < α) :
    Tendsto (esepLocLoss ε α) (Filter.cocompact ℝ) atTop := by
  have hs : 0 < √2 * (1 + |ε|) := by positivity
  refine tendsto_atTop_mono (fun x ↦ ?_) (((tendsto_rpow_atTop hα).comp
    tendsto_norm_cocompact_atTop).const_mul_atTop (inv_pos.mpr (Real.rpow_pos_of_pos hs α)))
  have hskew : 0 < √2 * (1 - Real.sign x * ε) := by
    simpa [skewScaleFactor_def] using mul_pos (Real.sqrt_pos.mpr two_pos)
      (skewScaleFactor_pos hε x)
  have hsx : √2 * (1 - Real.sign x * ε) ≤ √2 * (1 + |ε|) := mul_le_mul_of_nonneg_left
    (by rcases lt_trichotomy x 0 with h | rfl | h
        · rw [Real.sign_of_neg h]; linarith [le_abs_self ε]
        · simp [abs_nonneg]
        · rw [Real.sign_of_pos h]; linarith [neg_le_abs ε]) (Real.sqrt_nonneg 2)
  rw [Function.comp_apply, Real.norm_eq_abs, esepLocLoss_def, div_eq_mul_one_div, ← one_div,
    mul_comm (|x| ^ α)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hskew α)
    (Real.rpow_le_rpow hskew.le hsx hα.le)) (Real.rpow_nonneg (abs_nonneg x) α)

/-- Huber–Zhang–Li condition 3 (`x → +∞`, $0 < \alpha < 1$): $\rho_{\mathrm{ESEP}}(x)/|x| \to 0$. -/
theorem tendsto_esepLocLoss_div_abs_atTop_of_lt_one (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (fun x ↦ esepLocLoss ε α x / |x|) atTop (𝓝 0) := by
  let c := ((√2 * (1 - ε)) ^ α)⁻¹
  have hlim : Tendsto (fun x : ℝ ↦ c * x ^ (-(1 - α))) atTop (𝓝 (c * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).const_mul c
  rw [mul_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepLocLoss_of_pos hx, abs_of_pos hx, div_div, mul_comm ((√2 * (1 - ε)) ^ α),
    div_mul_eq_div_div, show -(1 - α) = α - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
  dsimp only [c]; ring

/-- Huber–Zhang–Li condition 3 (`x → -∞`, $0 < \alpha < 1$): $\rho_{\mathrm{ESEP}}(x)/|x| \to 0$. -/
theorem tendsto_esepLocLoss_div_abs_atBot_of_lt_one (ε : ℝ) {α : ℝ} (hα : 0 < α ∧ α < 1) :
    Tendsto (fun x ↦ esepLocLoss ε α x / |x|) atBot (𝓝 0) :=
  tendsto_atBot_of_neg_atTop' (fun x ↦ by rw [esepLocLoss_neg (-ε), neg_neg, abs_neg])
    (tendsto_esepLocLoss_div_abs_atTop_of_lt_one (-ε) hα)

/-- Complete Huber–Zhang–Li loss property for `esepLocLoss ε α` when $0 < \alpha < 1$. -/
theorem hasHuberZhangLiLoss_esepLocLoss_of_lt_one {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α ∧ α < 1) : HasHuberZhangLiLoss (esepLocLoss ε α) := by
  have hcoc := tendsto_esepLocLoss_cocompact hε hα.1
  exact hasHuberZhangLiLoss_iff_atTop_atBot.mpr
    ⟨esepLocLoss_zero ε hα.1, tendsto_atTop_of_cocompact hcoc, tendsto_atBot_of_cocompact hcoc,
     tendsto_esepLocLoss_div_abs_atTop_of_lt_one ε hα,
     tendsto_esepLocLoss_div_abs_atBot_of_lt_one ε hα⟩

/-- Slope limit (`x → +∞`, $\alpha = 1$). -/
theorem tendsto_esepLocLoss_div_abs_one_atTop (ε : ℝ) :
    Tendsto (fun x ↦ esepLocLoss ε 1 x / |x|) atTop (𝓝 (1 / (√2 * (1 - ε)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepLocLoss_of_pos hx, abs_of_pos hx, Real.rpow_one, Real.rpow_one]; field_simp

/-- Slope limit (`x → -∞`, $\alpha = 1$). -/
theorem tendsto_esepLocLoss_div_abs_one_atBot (ε : ℝ) :
    Tendsto (fun x ↦ esepLocLoss ε 1 x / |x|) atBot (𝓝 (1 / (√2 * (1 + ε)))) := by
  have h := tendsto_atBot_of_neg_atTop' (fun x ↦ by rw [esepLocLoss_neg (-ε), neg_neg, abs_neg])
    (tendsto_esepLocLoss_div_abs_one_atTop (-ε))
  have hlim : 1 / (√2 * (1 - -ε)) = 1 / (√2 * (1 + ε)) := by ring
  rwa [hlim] at h

/-- Counterexample to line 334 of `MCOA3.tex` (`\lim_{|x|\to\infty} \rho_{\mathrm{ESEP}}(x)/|x| =
1 / (\sqrt{2}(1 - \varepsilon))` at $\alpha = 1$): for every $\varepsilon \in (-1, 1) \setminus
\{0\}$ (and concretely at $\varepsilon = 1/2$), the left-tail slope limit is
$1 / (\sqrt{2}(1 + \varepsilon)) \ne 1 / (\sqrt{2}(1 - \varepsilon))$, so the two-sided
cocompact limit fails. -/
theorem counterexample_esepLocLoss_div_abs_one_asymmetry {ε : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hε0 : ε ≠ 0) :
    Tendsto (fun x ↦ esepLocLoss ε 1 x / |x|) atBot (𝓝 (1 / (√2 * (1 + ε)))) ∧
      1 / (√2 * (1 + ε)) ≠ 1 / (√2 * (1 - ε)) ∧
      ¬ Tendsto (fun x ↦ esepLocLoss ε 1 x / |x|) (Filter.cocompact ℝ)
        (𝓝 (1 / (√2 * (1 - ε)))) := by
  have hbot := tendsto_esepLocLoss_div_abs_one_atBot ε
  have h1 : 0 < √2 * (1 + ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.1])
  have h2 : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hne : 1 / (√2 * (1 + ε)) ≠ 1 / (√2 * (1 - ε)) := by
    intro heq
    have hden : √2 * (1 + ε) = √2 * (1 - ε) := by
      have : (√2 * (1 + ε))⁻¹ = (√2 * (1 - ε))⁻¹ := by simpa [one_div] using heq
      exact inv_injective this
    have hsq : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have : 1 + ε = 1 - ε := mul_left_cancel₀ hsq hden
    exact hε0 (by linarith)
  refine ⟨hbot, hne, fun hcocomp ↦ ?_⟩
  have hbot' : Tendsto (fun x ↦ esepLocLoss ε 1 x / |x|) atBot (𝓝 (1 / (√2 * (1 - ε)))) :=
    hcocomp.mono_left atBot_le_cocompact
  exact hne (tendsto_nhds_unique hbot hbot')

/-- Slope divergence (`x → +∞`, $\alpha > 1$). -/
theorem tendsto_esepLocLoss_div_abs_atTop_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ esepLocLoss ε α x / |x|) atTop atTop := by
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hc : 0 < ((√2 * (1 - ε)) ^ α)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hs α)
  refine ((tendsto_rpow_atTop (by linarith : 0 < α - 1)).const_mul_atTop hc).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [esepLocLoss_of_pos hx, abs_of_pos hx, div_div, Real.rpow_sub hx, Real.rpow_one]; ring

/-- Slope divergence (`x → -∞`, $\alpha > 1$). -/
theorem tendsto_esepLocLoss_div_abs_atBot_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α) :
    Tendsto (fun x ↦ esepLocLoss ε α x / |x|) atBot atTop :=
  tendsto_atBot_of_neg_atTop' (fun x ↦ by rw [esepLocLoss_neg (-ε), neg_neg, abs_neg])
    (tendsto_esepLocLoss_div_abs_atTop_of_one_lt (mem_Ioo_neg_of_mem_Ioo' hε) hα)

/-- Huber–Zhang–Li condition 4 fails for $\alpha > 1$: $\psi_\theta$ is strictly increasing on
$(0, \infty)$ and therefore not redescending (`¬ IsRedescendingOnPos (esepScoreTheta ε α)`). -/
theorem not_isRedescendingOnPos_esepScoreTheta_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hα : 1 < α) : ¬ IsRedescendingOnPos (esepScoreTheta ε α) := by
  rintro ⟨x₀, hx₀, _, hant⟩
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hle : esepScoreTheta ε α (x₀ + 2) ≤ esepScoreTheta ε α (x₀ + 1) :=
    hant (by simp : x₀ + 1 ∈ Set.Ioi x₀) (by simp : x₀ + 2 ∈ Set.Ioi x₀) (by linarith)
  have hpow : (x₀ + 1) ^ (α - 1) < (x₀ + 2) ^ (α - 1) :=
    Real.rpow_lt_rpow (by linarith) (by linarith) (by linarith)
  have hlt : esepScoreTheta ε α (x₀ + 1) < esepScoreTheta ε α (x₀ + 2) := by
    rw [esepScoreTheta_of_pos' (by linarith), esepScoreTheta_of_pos' (by linarith)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow (by linarith))
      (Real.rpow_pos_of_pos hs α)
  linarith

/-- Huber–Zhang–Li condition 4 holds trivially when $\alpha = 1$: on $(0, \infty)$,
`esepScoreTheta ε 1` is constant $(1 / (\sqrt{2}(1 - \varepsilon)))$, hence both nondecreasing on
$(0, 1]$ and nonincreasing on $(1, \infty)$. -/
theorem isRedescendingOnPos_esepScoreTheta_one (ε : ℝ) :
    IsRedescendingOnPos (esepScoreTheta ε 1) := by
  refine ⟨1, one_pos, fun x hx y hy _ ↦ ?_, fun x hx y hy _ ↦ ?_⟩
  · rw [esepScoreTheta_of_pos' hx.1, esepScoreTheta_of_pos' hy.1]; simp
  · rw [esepScoreTheta_of_pos' (one_pos.trans hx), esepScoreTheta_of_pos' (one_pos.trans hy)]; simp

/-- Huber–Zhang–Li condition 4 fails for $0 < \alpha < 1$ because `esepScoreTheta ε α` is strictly
decreasing on $(0, \infty)$ (unlike line 338's `x = 0` root claim). -/
theorem not_isRedescendingOnPos_esepScoreTheta_of_lt_one {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hα : 0 < α ∧ α < 1) : ¬ IsRedescendingOnPos (esepScoreTheta ε α) := by
  rintro ⟨x₀, hx₀, hmon, _⟩
  have hs : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  have hle : esepScoreTheta ε α (x₀ / 2) ≤ esepScoreTheta ε α x₀ :=
    hmon ⟨half_pos hx₀, by linarith⟩ ⟨hx₀, le_rfl⟩ (by linarith)
  have hpow : x₀ ^ (α - 1) < (x₀ / 2) ^ (α - 1) :=
    Real.rpow_lt_rpow_of_neg (half_pos hx₀) (by linarith) (by linarith [hα.2])
  have hlt : esepScoreTheta ε α x₀ < esepScoreTheta ε α (x₀ / 2) := by
    rw [esepScoreTheta_of_pos' hx₀, esepScoreTheta_of_pos' (half_pos hx₀)]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hpow hα.1) (Real.rpow_pos_of_pos hs α)
  linarith

/-- Counterexample to line 338 of `MCOA3.tex` claiming `x = 0` is a root of
`\psi_{\mathrm{ESEP}}'(x) = 0`: at `ε = 0, α = 2`, `esepScoreTheta 0 2 = id` has derivative
`1 ≠ 0` at `x = 0`, whereas at `ε = 0, α = 1/2`, `esepScoreTheta 0 (1/2)` is not even
differentiable at `x = 0`. -/
theorem counterexample_esepScoreTheta_deriv_at_zero_claim :
    deriv (esepScoreTheta 0 2) 0 = 1 ∧ (1 : ℝ) ≠ 0 ∧
      ¬ DifferentiableAt ℝ (esepScoreTheta 0 (1 / 2)) 0 := by
  have heq2 : esepScoreTheta 0 2 = fun x : ℝ ↦ x := by
    funext x
    rw [esepScoreTheta_def, mul_zero, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two, mul_one, Real.sq_sqrt two_pos.le, mul_assoc, abs_mul_sign]
    norm_num
  have hd2 : deriv (esepScoreTheta 0 2) 0 = 1 := by rw [heq2]; simp
  refine ⟨hd2, one_ne_zero, fun hdiff ↦ ?_⟩
  have hslope := hdiff.hasDerivAt.tendsto_slope_zero
  set d := deriv (esepScoreTheta 0 (1 / 2)) 0
  have h0 : esepScoreTheta 0 (1 / 2) 0 = 0 := by simp [esepScoreTheta_def]
  have hpos_map : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ht.ne'
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (esepScoreTheta 0 (1 / 2) (0 + t) - esepScoreTheta 0 (1 / 2) 0) < d + 1 :=
    (hslope.comp hpos_map).eventually (gt_mem_nhds (by linarith))
  let C : ℝ := 1 / (2 * √2 ^ (1 / 2 : ℝ))
  have hC : 0 < C := by positivity
  let δ : ℝ := min 1 ((C / (|d| + 1)) ^ (2 / 3 : ℝ))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hC (by positivity)) _)
  have hIoo : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨t, ⟨ht0, htδ⟩, ht_lt⟩ := (hIoo.and hev_lt).exists
  have hsl : t⁻¹ • (esepScoreTheta 0 (1 / 2) (0 + t) - esepScoreTheta 0 (1 / 2) 0) =
      C * t ^ (-(3 / 2 : ℝ)) := by
    rw [zero_add, h0, sub_zero, smul_eq_mul, esepScoreTheta_of_pos' ht0, sub_zero, mul_one]
    have hpow : t⁻¹ * t ^ ((1 / 2 : ℝ) - 1) = t ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    dsimp only [C]
    calc t⁻¹ * (1 / 2 * t ^ ((1 / 2 : ℝ) - 1) / √2 ^ (1 / 2 : ℝ))
        = 1 / (2 * √2 ^ (1 / 2 : ℝ)) * (t⁻¹ * t ^ ((1 / 2 : ℝ) - 1)) := by ring
      _ = 1 / (2 * √2 ^ (1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by rw [hpow]
  rw [hsl] at ht_lt
  have h1 : t < (C / (|d| + 1)) ^ (2 / 3 : ℝ) := htδ.trans_le (min_le_right _ _)
  have h2 : ((C / (|d| + 1)) ^ (2 / 3 : ℝ)) ^ (-(3 / 2 : ℝ)) < t ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_lt_rpow_of_neg ht0 h1 (by norm_num)
  rw [← Real.rpow_mul (div_pos hC (by positivity)).le, show (2 / 3 : ℝ) * -(3 / 2 : ℝ) = -1 by
    norm_num, Real.rpow_neg_one, inv_div] at h2
  have hmul : |d| + 1 < C * t ^ (-(3 / 2 : ℝ)) := by
    calc |d| + 1 = C * ((|d| + 1) / C) := by field_simp [hC.ne']
      _ < C * t ^ (-(3 / 2 : ℝ)) := mul_lt_mul_of_pos_left h2 hC
  linarith [le_abs_self d]

private lemma locationMBreaksAt_esepLocLoss_one_of_one_lt_nonneg {ε α : ℝ}
    (hε : ε ∈ Ioo (-1) 1) (hε0 : 0 ≤ ε) (hα : 1 < α) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    LocationMBreaksAt (esepLocLoss ε α) x 1 := by
  have hcc := tendsto_esepLocLoss_cocompact hε (by linarith : 0 < α)
  refine locationMBreaksAt_of_witness_lt_inf_Icc hn
    (continuous_esepLocLoss hε (by linarith)) (esepLocLoss_nonneg hε α)
    (tendsto_atTop_of_cocompact hcc) (tendsto_atBot_of_cocompact hcc) fun R hR ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let Bx : ℝ := ∑ i : Fin n, |x i|
  have hBx : ∀ i : Fin n, |x i| ≤ Bx := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  have hs_pos : 0 < √2 * (1 - ε) := mul_pos (Real.sqrt_pos.mpr two_pos) (by linarith [hε.2])
  let c_pos : ℝ := ((√2 * (1 - ε)) ^ α)⁻¹
  have hc_pos : 0 < c_pos := inv_pos.mpr (Real.rpow_pos_of_pos hs_pos α)
  have hloss_le : ∀ u : ℝ, esepLocLoss ε α u ≤ c_pos * |u| ^ α := by
    intro u
    have hsk : √2 * (1 - ε) ≤ √2 * (1 - Real.sign u * ε) := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · rw [Real.sign_of_neg hu]; linarith
      · simp [hε0]
      · rw [Real.sign_of_pos hu, one_mul]
    have hp1 : 0 < (√2 * (1 - ε)) ^ α := Real.rpow_pos_of_pos hs_pos α
    have hpow := Real.rpow_le_rpow hs_pos.le hsk (by linarith : 0 ≤ α)
    dsimp only [c_pos]
    rw [esepLocLoss_def, div_eq_mul_one_div, mul_comm _ (|u| ^ α), ← one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hp1 hpow)
      (Real.rpow_nonneg (abs_nonneg u) α)
  let K : ℝ := (n : ℝ) * (2 : ℝ) ^ α
  have hK : 0 < K := by positivity
  let c : ℝ := min (1 / 2) ((1 / (2 * K)) ^ (1 / (α - 1)))
  have hc0 : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc1 : c < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hc_pow : c ^ (α - 1) ≤ 1 / (2 * K) :=
    (Real.rpow_le_rpow hc0.le (min_le_right _ _) (by linarith)).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : α - 1 ≠ 0),
        Real.rpow_one])
  let η : ℝ := (1 - c) ^ α + K * c ^ α
  have hη_lt : η < 1 := by
    have h1 : (1 - c) ^ α ≤ 1 - c := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hα.le
    have hsplit : c ^ α = c ^ (α - 1) * c := by
      rw [← Real.rpow_add_one hc0.ne', show α - 1 + 1 = α by ring]
    have h2 : K * c ^ α ≤ c / 2 := by
      rw [hsplit]
      calc K * (c ^ (α - 1) * c) = (K * c ^ (α - 1)) * c := by ring
        _ ≤ (K * (1 / (2 * K))) * c := by gcongr
        _ = c / 2 := by field_simp
    dsimp only [η]; linarith
  have hη_pos : 0 < η := by positivity
  let q : ℝ := η ^ (1 / α)
  have hq_lt : q < 1 := by
    simpa [q] using Real.rpow_lt_one hη_pos.le hη_lt (by positivity : 0 < 1 / α)
  let M : ℝ := max (max (R + 1) (Bx / c)) (R / (1 - q) + 1)
  have hM_R1 : R + 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM_Bx : Bx / c ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM_q : R / (1 - q) + 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  refine ⟨Function.update x i₀ M, ?_, c * M, fun θ hθ ↦ ?_⟩
  · rw [corruptAtMost_iff]
    refine (Finset.card_le_card (s := Finset.univ.filter fun i ↦ Function.update x i₀ M i ≠ x i)
      (t := {i₀}) fun i hi ↦ ?_).trans (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
    by_contra hne; exact hi (Function.update_of_ne hne M x)
  · have hθ_star : sampleLocationLoss (esepLocLoss ε α) (Function.update x i₀ M) (c * M) ≤
        c_pos * η * M ^ α := by
      rw [sampleLocationLoss_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 : esepLocLoss ε α (Function.update x i₀ M i₀ - c * M) ≤
          c_pos * (1 - c) ^ α * M ^ α := by
        rw [Function.update_self, show M - c * M = (1 - c) * M by ring]
        refine (hloss_le _).trans_eq ?_
        rw [abs_of_pos (mul_pos (by linarith) hM_pos), Real.mul_rpow (by linarith) hM_pos.le]; ring
      have hterm_other : ∀ i ∈ Finset.univ.erase i₀,
          esepLocLoss ε α (Function.update x i₀ M i - c * M) ≤
            c_pos * ((2 : ℝ) ^ α * c ^ α) * M ^ α := by
        intro i hi
        rw [Finset.mem_erase] at hi; rw [Function.update_of_ne hi.1]
        have habs_le : |x i - c * M| ≤ 2 * c * M := by
          have h1 : Bx ≤ c * M := (div_le_iff₀' hc0).mp hM_Bx
          have h2 : |x i - c * M| ≤ |x i| + c * M := by
            simpa [abs_of_pos (mul_pos hc0 hM_pos)] using abs_sub (x i) (c * M)
          linarith [hBx i]
        exact (hloss_le _).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith)) hc_pos.le).trans_eq (by
            rw [Real.mul_rpow (by positivity) hM_pos.le, Real.mul_rpow zero_le_two hc0.le]; ring))
      have hsum_le := Finset.sum_le_sum hterm_other
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_le
      have hcard : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
      calc esepLocLoss ε α (Function.update x i₀ M i₀ - c * M) +
            ∑ i ∈ Finset.univ.erase i₀, esepLocLoss ε α (Function.update x i₀ M i - c * M)
          ≤ c_pos * (1 - c) ^ α * M ^ α +
              ((n - 1 : ℕ) : ℝ) * (c_pos * ((2 : ℝ) ^ α * c ^ α) * M ^ α) :=
            add_le_add hterm0 hsum_le
        _ ≤ c_pos * (1 - c) ^ α * M ^ α +
              (n : ℝ) * (c_pos * ((2 : ℝ) ^ α * c ^ α) * M ^ α) := by gcongr
        _ = c_pos * η * M ^ α := by dsimp only [η, K]; ring
    have hθ_ge : c_pos * η * M ^ α <
        sampleLocationLoss (esepLocLoss ε α) (Function.update x i₀ M) θ := by
      have hsingle : esepLocLoss ε α (Function.update x i₀ M i₀ - θ) ≤
          sampleLocationLoss (esepLocLoss ε α) (Function.update x i₀ M) θ :=
        Finset.single_le_sum (f := fun i ↦ esepLocLoss ε α (Function.update x i₀ M i - θ))
          (fun i _ ↦ esepLocLoss_nonneg hε α _) (Finset.mem_univ i₀)
      rw [Function.update_self] at hsingle
      have hMR : q * M < M - R := by
        have h1 : R < M * (1 - q) := (div_lt_iff₀ (by linarith)).mp (by linarith); linarith
      have hqpow : q ^ α = η := by
        dsimp only [q]
        rw [← Real.rpow_mul hη_pos.le, one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_one]
      calc c_pos * η * M ^ α = c_pos * (q * M) ^ α := by
            rw [Real.mul_rpow (by positivity) hM_pos.le, hqpow]; ring
        _ < c_pos * (M - R) ^ α :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hMR (by linarith)) hc_pos
        _ ≤ c_pos * (M - θ) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by linarith) (by linarith [hθ.2]) (by linarith)) hc_pos.le
        _ = esepLocLoss ε α (M - θ) := by
            rw [esepLocLoss_of_pos (by linarith [hθ.2]), div_eq_inv_mul]
        _ ≤ sampleLocationLoss (esepLocLoss ε α) (Function.update x i₀ M) θ := hsingle
    exact hθ_star.trans_lt hθ_ge

/-- **Corollary 3.3(a) (breakdown at $m = 1$ for $\alpha > 1$)**: for $\alpha > 1$,
$\varepsilon \in (-1, 1)$, and $n \ge 1$, replacing $1$ observation causes breakdown. -/
theorem locationMBreaksAt_esepLocLoss_one_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    LocationMBreaksAt (esepLocLoss ε α) x 1 := by
  by_cases hε0 : 0 ≤ ε
  · exact locationMBreaksAt_esepLocLoss_one_of_one_lt_nonneg hε hε0 hα hn x
  · push Not at hε0
    have hneg := locationMBreaksAt_esepLocLoss_one_of_one_lt_nonneg
      (mem_Ioo_neg_of_mem_Ioo' hε) (by linarith) hα hn (fun i ↦ -x i)
    intro R hR; obtain ⟨y', hy', θ_hat, hmin, hgt⟩ := hneg R hR
    refine ⟨fun i ↦ -y' i, ?_, -θ_hat, fun θ _ ↦ ?_, by simpa using hgt⟩
    · rw [corruptAtMost_iff] at hy' ⊢
      have heq : (Finset.univ.filter fun i ↦ -y' i ≠ x i) =
          Finset.univ.filter fun i ↦ y' i ≠ -x i := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        constructor <;> intro h h' <;> apply h <;> linarith
      rwa [heq]
    · have h1 := hmin (Set.mem_univ (-θ))
      change ∑ i : Fin n, esepLocLoss ε α (-y' i - -θ_hat) ≤
        ∑ i : Fin n, esepLocLoss ε α (-y' i - θ)
      have heq1 : (∑ i : Fin n, esepLocLoss ε α (-y' i - -θ_hat)) =
          ∑ i : Fin n, esepLocLoss (-ε) α (y' i - θ_hat) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show -y' i - -θ_hat = -(y' i - θ_hat) by ring, esepLocLoss_neg]
      have heq2 : (∑ i : Fin n, esepLocLoss ε α (-y' i - θ)) =
          ∑ i : Fin n, esepLocLoss (-ε) α (y' i - -θ) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show -y' i - θ = -(y' i - -θ) by ring, esepLocLoss_neg]
      rw [heq1, heq2]; exact h1

/-- **Corollary 3.3(a) (exact breakdown count for $\alpha > 1$)**: $m^*(x) = 1$. -/
theorem sampleBreakdownCount_esepLocLoss_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    sampleBreakdownCount (esepLocLoss ε α) x = 1 := by
  refine sampleBreakdownCount_eq_of_not_breaks_of_breaks
    (fun m hm ↦ ?_) (locationMBreaksAt_esepLocLoss_one_of_one_lt hε hα hn x)
  have hm0 : m = 0 := Nat.lt_one_iff.mp hm; subst hm0
  have hcc := tendsto_esepLocLoss_cocompact hε (by linarith : 0 < α)
  refine not_locationMBreaksAt_of_uniform_coercive ?_
  let M₀ := sampleLocationLoss (esepLocLoss ε α) x 0
  let i₀ : Fin n := ⟨0, hn⟩
  obtain ⟨A, hA⟩ :=
    (tendsto_atTop.mp (tendsto_atTop_of_cocompact hcc) (M₀ + 1)).exists_forall_of_atTop
  obtain ⟨B, hB⟩ :=
    (tendsto_atTop.mp (tendsto_atBot_of_cocompact hcc) (M₀ + 1)).exists_forall_of_atBot
  let R := |x i₀| + max (max A (-B)) 0
  refine ⟨R, add_nonneg (abs_nonneg _) (le_max_right _ 0), fun x' hx' θ hθ ↦ ?_⟩
  have hxeq : x' = x := by
    ext i; by_contra hne
    have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦ x' j ≠ x j).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
    rw [corruptAtMost_iff] at hx'; omega
  rw [hxeq]
  have hsingle : esepLocLoss ε α (x i₀ - θ) ≤ sampleLocationLoss (esepLocLoss ε α) x θ :=
    Finset.single_le_sum (f := fun i ↦ esepLocLoss ε α (x i - θ))
      (fun i _ ↦ esepLocLoss_nonneg hε α _) (Finset.mem_univ i₀)
  have hbig : M₀ + 1 ≤ esepLocLoss ε α (x i₀ - θ) := by
    have hθ_ne : θ ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hθ
      linarith [add_nonneg (abs_nonneg (x i₀)) (le_max_right (max A (-B)) 0)]
    rcases lt_or_gt_of_ne hθ_ne with hneg | hpos
    · rw [abs_of_neg hneg] at hθ
      have h1 := le_max_left (max A (-B)) 0; have h2 := le_max_left A (-B)
      have h3 := neg_abs_le (x i₀); dsimp only [R] at hθ; exact hA _ (by linarith)
    · rw [abs_of_pos hpos] at hθ
      have h1 := le_max_left (max A (-B)) 0; have h2 := le_max_right A (-B)
      have h3 := le_abs_self (x i₀); dsimp only [R] at hθ; exact hB _ (by linarith)
  linarith

/-- Breakdown point $\varepsilon^*(x) = 1 / n$ for $\alpha > 1$. -/
theorem sampleBreakdownPoint_esepLocLoss_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1) (hα : 1 < α)
    {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    sampleBreakdownPoint (esepLocLoss ε α) x = 1 / (n : ℝ) := by
  rw [sampleBreakdownPoint_def, sampleBreakdownCount_esepLocLoss_of_one_lt hε hα hn x,
    Nat.cast_one]

/-- For $\alpha > 1$ and $n \ge 3$, the breakdown point $1 / n$ is strictly less than $1 / 2$. -/
theorem sampleBreakdownPoint_esepLocLoss_lt_half_of_one_lt {ε α : ℝ} (hε : ε ∈ Ioo (-1) 1)
    (hα : 1 < α) {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    sampleBreakdownPoint (esepLocLoss ε α) x < 1 / 2 := by
  rw [sampleBreakdownPoint_esepLocLoss_of_one_lt hε hα (by omega) x]
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith

private lemma rpow_add_le_of_le_one {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 < α ∧ α ≤ 1) : (a + b) ^ α ≤ a ^ α + b ^ α := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [Real.zero_rpow hα.1.ne']
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [Real.zero_rpow hα.1.ne']
    · have hab : 0 < a + b := add_pos ha' hb'
      have h1 : a / (a + b) ≤ (a / (a + b)) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hab)
          ((div_le_one hab).mpr (by linarith)) hα.2
      have h2 : b / (a + b) ≤ (b / (a + b)) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hab)
          ((div_le_one hab).mpr (by linarith)) hα.2
      rw [Real.div_rpow ha'.le hab.le] at h1; rw [Real.div_rpow hb'.le hab.le] at h2
      have hsum : 1 ≤ (a ^ α + b ^ α) / (a + b) ^ α := by
        calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp
          _ ≤ a ^ α / (a + b) ^ α + b ^ α / (a + b) ^ α := add_le_add h1 h2
          _ = (a ^ α + b ^ α) / (a + b) ^ α := by ring
      exact (one_le_div (Real.rpow_pos_of_pos hab α)).mp hsum

private lemma abs_rpow_sub_le_abs_sub_rpow {u v α : ℝ} (hα : 0 < α ∧ α ≤ 1) :
    |u| ^ α - |v| ^ α ≤ |u - v| ^ α := by
  have htri : |u| ≤ |v| + |u - v| := by
    calc |u| = |v + (u - v)| := by ring_nf
      _ ≤ |v| + |u - v| := abs_add_le _ _
  have h1 := Real.rpow_le_rpow (abs_nonneg u) htri hα.1.le
  have h2 := rpow_add_le_of_le_one (abs_nonneg v) (abs_nonneg (u - v)) hα
  linarith

private lemma esepLocLoss_zero_eq {α u : ℝ} :
    esepLocLoss 0 α u = ((√2) ^ α)⁻¹ * |u| ^ α := by
  rw [esepLocLoss_def, mul_zero, sub_zero, mul_one, div_eq_inv_mul]

private lemma card_filter_fin_val_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
  · have ha' := Finset.mem_range.mp ha
    exact ⟨⟨a, lt_of_lt_of_le ha' hk⟩, by simp [ha'], rfl⟩

/-- **Corollary 3.3(b) (non-breakdown below $\lfloor (n+1)/2 \rfloor$)**: for $\varepsilon = 0$ and
$0 < \alpha \le 1$, any replacement count $m < (n + 1) / 2$ cannot break the estimator. -/
theorem not_locationMBreaksAt_esepLocLoss_zero_of_lt {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {n m : ℕ}
    (hm : m < (n + 1) / 2) (x : Fin n → ℝ) :
    ¬ LocationMBreaksAt (esepLocLoss 0 α) x m := by
  refine not_locationMBreaksAt_of_uniform_coercive ?_
  let Bx : ℝ := ∑ i : Fin n, |x i|
  have hBx : ∀ i : Fin n, |x i| ≤ Bx := fun i ↦
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  have hBx_nn : 0 ≤ Bx ^ α := Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)) α
  let R : ℝ := ((2 * (n : ℝ) + 1) * Bx ^ α + 1) ^ (1 / α)
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  refine ⟨R, hR_nonneg, fun x' hx' θ hθ ↦ ?_⟩
  let c0 : ℝ := ((√2) ^ α)⁻¹
  have hc0 : 0 < c0 := inv_pos.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) α)
  let C : Finset (Fin n) := Finset.univ.filter fun i ↦ x' i ≠ x i
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ ¬ (x' i ≠ x i)
  have hC_le : C.card ≤ m := hx'
  have hCU : C.card + U.card = n := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ x' i ≠ x i) (fun _ ↦ (1 : ℕ))
    simpa [C, U] using hsum
  have hdiff_ge : (1 : ℝ) ≤ (U.card : ℝ) - (C.card : ℝ) := by
    have hcast : ((1 + C.card : ℕ) : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast; linarith
  have hθ_pow : (2 * (n : ℝ) + 1) * Bx ^ α + 1 < |θ| ^ α := by
    have h1 : R ^ α < |θ| ^ α := Real.rpow_lt_rpow hR_nonneg hθ hα.1; dsimp only [R] at h1
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.1.ne', Real.rpow_one] at h1
  have hloss0 : sampleLocationLoss (esepLocLoss 0 α) x' 0 ≤
      c0 * ((U.card : ℝ) * Bx ^ α + ∑ i ∈ C, |x' i| ^ α) := by
    rw [sampleLocationLoss_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x' i ≠ x i)]
    simp_rw [esepLocLoss_zero_eq, sub_zero, ← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hU_le : ∑ i ∈ U, |x' i| ^ α ≤ ∑ _i ∈ U, Bx ^ α := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      simp only [U, Finset.mem_filter, not_not] at hi
      rw [hi.2]; exact Real.rpow_le_rpow (abs_nonneg _) (hBx i) hα.1.le
    rw [Finset.sum_const, nsmul_eq_mul] at hU_le
    change (∑ i ∈ C, |x' i| ^ α) + ∑ i ∈ U, |x' i| ^ α ≤ _; linarith
  have hlossθ : c0 * (((U.card : ℝ) - (C.card : ℝ)) * |θ| ^ α - (U.card : ℝ) * Bx ^ α +
      ∑ i ∈ C, |x' i| ^ α) ≤ sampleLocationLoss (esepLocLoss 0 α) x' θ := by
    rw [sampleLocationLoss_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x' i ≠ x i)]
    simp_rw [esepLocLoss_zero_eq, ← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hC_sum : (∑ i ∈ C, |x' i| ^ α) - (C.card : ℝ) * |θ| ^ α ≤ ∑ i ∈ C, |x' i - θ| ^ α := by
      have h := Finset.sum_le_sum (s := C) fun i _ ↦
        abs_rpow_sub_le_abs_sub_rpow (u := x' i) (v := θ) hα
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h; exact h
    have hU_sum : (U.card : ℝ) * |θ| ^ α - (U.card : ℝ) * Bx ^ α ≤ ∑ i ∈ U, |x' i - θ| ^ α := by
      have h : ∑ _i ∈ U, (|θ| ^ α - Bx ^ α) ≤ ∑ i ∈ U, |x' i - θ| ^ α := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [U, Finset.mem_filter, not_not] at hi; rw [hi.2]
        have h1 := abs_rpow_sub_le_abs_sub_rpow (u := θ) (v := x i) hα; rw [abs_sub_comm] at h1
        have h2 := Real.rpow_le_rpow (abs_nonneg _) (hBx i) hα.1.le; linarith
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at h; exact h
    change _ ≤ (∑ i ∈ C, |x' i - θ| ^ α) + ∑ i ∈ U, |x' i - θ| ^ α; linarith
  have hU_le_n : (U.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
  have h1 : |θ| ^ α ≤ ((U.card : ℝ) - (C.card : ℝ)) * |θ| ^ α :=
    le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg θ) α) hdiff_ge
  have h2 : (U.card : ℝ) * Bx ^ α ≤ (n : ℝ) * Bx ^ α := mul_le_mul_of_nonneg_right hU_le_n hBx_nn
  have hstrict : c0 * ((U.card : ℝ) * Bx ^ α + ∑ i ∈ C, |x' i| ^ α) <
      c0 * (((U.card : ℝ) - (C.card : ℝ)) * |θ| ^ α - (U.card : ℝ) * Bx ^ α +
        ∑ i ∈ C, |x' i| ^ α) :=
    mul_lt_mul_of_pos_left (by linarith) hc0
  linarith

/-- **Corollary 3.3(b) (breakdown at $m = \lfloor (n+1)/2 \rfloor$)**: for $\varepsilon = 0$,
$0 < \alpha \le 1$, and $n \ge 1$, replacing $k = (n + 1) / 2$ observations breaks the estimator. -/
theorem locationMBreaksAt_esepLocLoss_zero {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) :
    LocationMBreaksAt (esepLocLoss 0 α) x ((n + 1) / 2) := by
  intro R hR
  let k := (n + 1) / 2
  have hk_le : k ≤ n := by omega
  have hnk_le : n - k ≤ k := by omega
  let M : ℝ := R + 1
  let x' : Fin n → ℝ := fun i ↦ if i.1 < k then M else x i
  refine ⟨x', ?_, M, fun θ _ ↦ ?_, by rw [abs_of_pos (by linarith : 0 < M)]; linarith⟩
  · rw [corruptAtMost_iff]
    refine (Finset.card_le_card (s := Finset.univ.filter fun i : Fin n ↦ x' i ≠ x i)
      (t := Finset.univ.filter fun i : Fin n ↦ i.1 < k) fun i hi ↦ ?_).trans
      (card_filter_fin_val_lt n k hk_le).le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x'] at hi ⊢
    by_contra hge; rw [ite_eq_right hge] at hi; exact hi rfl
  · let c0 : ℝ := ((√2) ^ α)⁻¹
    have hc0 : 0 < c0 := inv_pos.mpr (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr two_pos) α)
    simp_rw [sampleLocationLoss_apply, esepLocLoss_zero_eq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
    let S₁ := Finset.univ.filter fun i : Fin n ↦ i.1 < k
    let S₂ := Finset.univ.filter fun i : Fin n ↦ ¬ (i.1 < k)
    have hS₁_card : S₁.card = k := card_filter_fin_val_lt n k hk_le
    have hS₂_card : S₂.card = n - k := by
      have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun i : Fin n ↦ i.1 < k) (fun _ ↦ (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      change S₁.card + S₂.card = n at hsum; omega
    have hsum1_M : ∑ i ∈ S₁, |x' i - M| ^ α = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [x', hi, Real.zero_rpow hα.1.ne']
    have hsum2_M : ∑ i ∈ S₂, |x' i - M| ^ α = ∑ i ∈ S₂, |x i - M| ^ α :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [x', hi]
    have hsum1_θ : ∑ i ∈ S₁, |x' i - θ| ^ α = (k : ℝ) * |M - θ| ^ α := by
      have heq : ∑ i ∈ S₁, |x' i - θ| ^ α = ∑ _i ∈ S₁, |M - θ| ^ α :=
        Finset.sum_congr rfl fun i hi ↦ by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [x', hi]
      rw [heq, Finset.sum_const, hS₁_card, nsmul_eq_mul]
    have hsum2_θ : ∑ i ∈ S₂, |x' i - θ| ^ α = ∑ i ∈ S₂, |x i - θ| ^ α :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [x', hi]
    change (∑ i ∈ S₁, |x' i - M| ^ α) + ∑ i ∈ S₂, |x' i - M| ^ α ≤
      (∑ i ∈ S₁, |x' i - θ| ^ α) + ∑ i ∈ S₂, |x' i - θ| ^ α
    rw [hsum1_M, hsum2_M, zero_add, hsum1_θ, hsum2_θ]
    have hk_split : (k : ℝ) * |M - θ| ^ α =
        (∑ _i ∈ S₂, |M - θ| ^ α) + ((k - (n - k) : ℕ) : ℝ) * |M - θ| ^ α := by
      have hcast : (((n - k) + (k - (n - k)) : ℕ) : ℝ) = (k : ℝ) :=
        congrArg Nat.cast (Nat.add_sub_of_le hnk_le)
      push_cast at hcast; rw [Finset.sum_const, hS₂_card, nsmul_eq_mul, ← hcast]; ring
    rw [hk_split]
    have hpair : ∑ i ∈ S₂, |x i - M| ^ α ≤
        (∑ _i ∈ S₂, |M - θ| ^ α) + ∑ i ∈ S₂, |x i - θ| ^ α := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have htri : |x i - M| ≤ |M - θ| + |x i - θ| := by
        calc |x i - M| = |(x i - θ) - (M - θ)| := by ring_nf
          _ ≤ |x i - θ| + |M - θ| := abs_sub _ _
          _ = |M - θ| + |x i - θ| := add_comm _ _
      exact (Real.rpow_le_rpow (abs_nonneg _) htri hα.1.le).trans
        (rpow_add_le_of_le_one (abs_nonneg _) (abs_nonneg _) hα)
    have hrem : 0 ≤ ((k - (n - k) : ℕ) : ℝ) * |M - θ| ^ α := by positivity
    linarith

/-- **Corollary 3.3(b) (exact symmetric breakdown count)**: $m^*(x) = \lfloor (n + 1) / 2 \rfloor$.
-/
theorem sampleBreakdownCount_esepLocLoss_zero {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) : sampleBreakdownCount (esepLocLoss 0 α) x = (n + 1) / 2 :=
  sampleBreakdownCount_eq_of_not_breaks_of_breaks
    (fun _ hm ↦ not_locationMBreaksAt_esepLocLoss_zero_of_lt hα hm x)
    (locationMBreaksAt_esepLocLoss_zero hα hn x)

/-- **Corollary 3.3(b) (exact symmetric breakdown point)**:
$\varepsilon^*(x) = \lfloor (n + 1) / 2 \rfloor / n$. -/
theorem sampleBreakdownPoint_esepLocLoss_zero {α : ℝ} (hα : 0 < α ∧ α ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → ℝ) :
    sampleBreakdownPoint (esepLocLoss 0 α) x = (((n + 1) / 2 : ℕ) : ℝ) / (n : ℝ) := by
  rw [sampleBreakdownPoint_def, sampleBreakdownCount_esepLocLoss_zero hα hn x]

/-- Concrete counterexample to Corollary 3.3 for asymmetric skewness: at $\varepsilon = 9/10$,
$\alpha = 1$, and $n = 3$ with $x = (0, 0, 0)$, replacing $1$ observation breaks the estimator. -/
theorem counterexample_esep_asymmetric_bdp :
    LocationMBreaksAt (esepLocLoss (9 / 10) 1) ![0, 0, 0] 1 := by
  intro R hR; let M : ℝ := R + 1; have hM : 0 < M := by linarith
  refine ⟨![M, 0, 0], ?_, M, fun θ _ ↦ ?_, by rw [abs_of_pos hM]; linarith⟩
  · rw [corruptAtMost_iff]
    refine (Finset.card_le_card (s := Finset.univ.filter fun i : Fin 3 ↦
      (![M, 0, 0] : Fin 3 → ℝ) i ≠ (![0, 0, 0] : Fin 3 → ℝ) i) (t := {0}) fun i hi ↦ ?_).trans
      (by simp)
    fin_cases i <;> simp at hi ⊢
  · change sampleLocationLoss (esepLocLoss (9 / 10) 1) ![M, 0, 0] M ≤
      sampleLocationLoss (esepLocLoss (9 / 10) 1) ![M, 0, 0] θ
    rw [sampleLocationLoss_apply, Fin.sum_univ_three, sampleLocationLoss_apply, Fin.sum_univ_three]
    have h0 : (![M, 0, 0] : Fin 3 → ℝ) 0 = M := rfl
    have h1 : (![M, 0, 0] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (![M, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    rw [h0, h1, h2, sub_self, zero_sub, zero_sub, esepLocLoss_zero _ zero_lt_one, zero_add]
    have hneg_loss : ∀ u : ℝ, 0 < u → esepLocLoss (9 / 10) 1 (-u) = 10 * u / (19 * √2) := by
      intro u hu
      rw [esepLocLoss_def, abs_of_neg (neg_lt_zero.mpr hu), Real.sign_of_neg (neg_lt_zero.mpr hu),
        neg_neg, Real.rpow_one, Real.rpow_one]; ring
    have hpos_loss : ∀ u : ℝ, 0 < u → esepLocLoss (9 / 10) 1 u = 10 * u / √2 := by
      intro u hu; rw [esepLocLoss_of_pos hu, Real.rpow_one, Real.rpow_one]; ring
    rw [hneg_loss M hM]; have hs : 0 < √2 := Real.sqrt_pos.mpr two_pos
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 19 * √2)
    have hLHS : (10 * M / (19 * √2) + 10 * M / (19 * √2)) * (19 * √2) = 20 * M := by
      field_simp; ring
    rw [hLHS]
    rcases lt_trichotomy θ 0 with hθ | hθ | hθ
    · rw [hpos_loss (M - θ) (by linarith), hpos_loss (-θ) (neg_pos.mpr hθ)]
      calc 20 * M ≤ 190 * M - 570 * θ := by linarith
        _ = (10 * (M - θ) / √2 + 10 * -θ / √2 + 10 * -θ / √2) * (19 * √2) := by field_simp; ring
    · rw [hθ, sub_zero, hpos_loss M hM, neg_zero, esepLocLoss_zero _ zero_lt_one]
      calc 20 * M ≤ 190 * M := by linarith
        _ = (10 * M / √2 + 0 + 0) * (19 * √2) := by field_simp; ring
    · rcases lt_trichotomy θ M with hθM | hθM | hθM
      · rw [hpos_loss (M - θ) (sub_pos.mpr hθM), hneg_loss θ hθ]
        calc 20 * M ≤ 190 * M - 170 * θ := by linarith
          _ = (10 * (M - θ) / √2 + 10 * θ / (19 * √2) + 10 * θ / (19 * √2)) * (19 * √2) := by
              field_simp; ring
      · rw [hθM, sub_self, esepLocLoss_zero _ zero_lt_one, zero_add, hneg_loss M hM, hLHS]
      · rw [show M - θ = -(θ - M) by ring, hneg_loss (θ - M) (sub_pos.mpr hθM), hneg_loss θ hθ]
        calc 20 * M ≤ 30 * θ - 10 * M := by linarith
          _ = (10 * (θ - M) / (19 * √2) + 10 * θ / (19 * √2) + 10 * θ / (19 * √2)) * (19 * √2) := by
              field_simp; ring

end Papers.arxiv_1707_05857
