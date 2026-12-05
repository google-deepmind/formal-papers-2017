module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1706_00706.Defs

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts

/-!
# Clamped and Smoothed Power Integration by Parts on $H^1(\mathbb{R}^N)$

This module establishes the power integration-by-parts identity on $H^1(\mathbb{R}^N)$ for all
positive exponents $r > 0$ used in the Section 4 Pohozaev virial computation of Wanwan Wang,
*"Existence and nonexistence of solutions to Choquard equations"* (`arXiv:1706.00706v1`,
Lemma 4.1).

## Main declarations

* `Papers.arxiv_1706_00706.aesm_val`, `Papers.arxiv_1706_00706.memLp_grad`,
  `Papers.arxiv_1706_00706.aesm_grad`, `Papers.arxiv_1706_00706.measurable_rieszKernel_sub`,
  `Papers.arxiv_1706_00706.lineDeriv_eq_inner_grad`,
  `Papers.arxiv_1706_00706.abs_rpow_sub_two_mul_abs`,
  `Papers.arxiv_1706_00706.abs_rpow_sub_two_mul_abs_le`: shared measurability, line-derivative,
  and real-power helpers on `ChoquardH1`.
* `Papers.arxiv_1706_00706.integral_mul_abs_rpow_mul_inner_gradient_eq`: for $r > 0$,
  $u \in H^1(\mathbb{R}^N)$, and smooth compactly supported $\eta \in C_c^\infty(\mathbb{R}^N)$
  such that $|u|^r$ and $|u|^{r-1}\|\nabla u\|$ are integrable on $\mathrm{tsupport}\,\eta$,
  $$
    \int_{\mathbb{R}^N} \eta(x) |u(x)|^{r - 2} u(x) \langle \nabla u(x), \xi \rangle\,dx =
      -\frac{1}{r} \int_{\mathbb{R}^N} (\partial_\xi \eta)(x) |u(x)|^r\,dx,
  $$
  proved via smoothed power antiderivatives $((t^2 + \delta^2)^{r/2} - \delta^r) / r$ when
  $0 < r \le 1$ and clamped $C^1$ antiderivatives when $r > 1$.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Lemma 4.1
  (lines 454–460): `integral_mul_abs_rpow_mul_inner_gradient_eq`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter InnerProductSpace _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Shared measurability, directional-derivative, and power helpers -/

section Helpers

/-- Almost-everywhere strong measurability of `W1p.value u` on $\mathbb{R}^N$ with respect to
`volume`. -/
lemma aesm_val {N : ℕ} (u : ChoquardH1 N) :
    AEStronglyMeasurable (W1p.value u : ℝ^[N] → ℝ) volume :=
  (W1p.memLp_value u).aestronglyMeasurable

/-- Whole-space $L^2(\mathbb{R}^N)$ membership of `W1p.gradient u`. -/
lemma memLp_grad {N : ℕ} (u : ChoquardH1 N) :
    MemLp (W1p.gradient u : ℝ^[N] → ℝ^[N]) 2 volume := by
  simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient u)

/-- Almost-everywhere strong measurability of `W1p.gradient u` on $\mathbb{R}^N$ with respect to
`volume`. -/
lemma aesm_grad {N : ℕ} (u : ChoquardH1 N) :
    AEStronglyMeasurable (W1p.gradient u : ℝ^[N] → ℝ^[N]) volume :=
  (memLp_grad u).aestronglyMeasurable

/-- Joint measurability of $(x, y) \mapsto I_\alpha(x - y)$ on $\mathbb{R}^N \times \mathbb{R}^N$.
-/
lemma measurable_rieszKernel_sub (N : ℕ) (α : ℝ) :
    Measurable (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) := by
  rw [show (fun z : ℝ^[N] × ℝ^[N] ↦ choquardRieszKernel N α (z.1 - z.2)) =
      fun z ↦ rieszNormConst N α * ‖z.1 - z.2‖ ^ (α - (N : ℝ)) from
    funext fun z ↦ choquardRieszKernel_def N α _]
  exact measurable_const.mul (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)

/-- Identification of the directional derivative `lineDeriv ℝ η x ξ` with `⟪∇ η x, ξ⟫_ℝ` for
$C^\infty$ scalar functions $\eta : \mathbb{R}^N \to \mathbb{R}$. -/
lemma lineDeriv_eq_inner_grad {N : ℕ} {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (x ξ : ℝ^[N]) :
    lineDeriv ℝ η x ξ = ⟪∇ η x, ξ⟫_ℝ := by
  rw [(hη.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]

/-- Power identity $|t|^{s - 2} |t| = |t|^{s - 1}$ for $s \neq 1$ and all $t \in \mathbb{R}$. -/
lemma abs_rpow_sub_two_mul_abs (t s : ℝ) (hs : s ≠ 1) :
    |t| ^ (s - 2) * |t| = |t| ^ (s - 1) := by
  by_cases ht : |t| = 0
  · rw [abs_eq_zero] at ht; simp [ht, Real.zero_rpow (sub_ne_zero.mpr hs)]
  · have hpos : 0 < |t| := lt_of_le_of_ne (abs_nonneg t) (Ne.symm ht)
    conv_lhs => rhs; rw [← Real.rpow_one |t|]
    rw [← Real.rpow_add hpos]; ring_nf

/-- Power inequality $|t|^{s - 2} |t| \le |t|^{s - 1}$ for all $t, s \in \mathbb{R}$
(handling $s = 1$ at $t = 0$ where $0 \le 1$). -/
lemma abs_rpow_sub_two_mul_abs_le (t s : ℝ) :
    |t| ^ (s - 2) * |t| ≤ |t| ^ (s - 1) := by
  by_cases hs : s = 1
  · subst hs
    by_cases ht : t = 0
    · simp [ht]
    · have hpos : 0 < |t| := abs_pos.mpr ht
      rw [show (1 : ℝ) - 2 = -1 by ring, sub_self, Real.rpow_zero, Real.rpow_neg_one,
        inv_mul_cancel₀ hpos.ne']
  · exact (abs_rpow_sub_two_mul_abs t s hs).le

end Helpers

/-! ### 2. Clamped $C^1$ antiderivatives, smoothed powers, and power IBP ($r > 0$) -/

section ClampedPowerIBP

private def clampedPow (r M s : ℝ) : ℝ :=
  |max (-M) (min s M)| ^ (r - 2) * max (-M) (min s M)

private def clampedPrim (r M t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, clampedPow r M s

private lemma continuous_clampedPow {r M : ℝ} (hr : 1 < r) : Continuous (clampedPow r M) := by
  have hclamp : Continuous (fun s : ℝ ↦ max (-M) (min s M)) :=
    continuous_const.max (continuous_id.min continuous_const)
  rw [continuous_iff_continuousAt]; intro s
  by_cases h0 : max (-M) (min s M) = 0
  · simp only [ContinuousAt, clampedPow, h0, mul_zero, Metric.tendsto_nhds, Real.dist_eq, sub_zero]
    intro ε hε
    have hexp : 0 < r - 1 := by linarith
    have hlim : Tendsto (fun y : ℝ ↦ |max (-M) (min y M)| ^ (r - 1)) (𝓝 s) (𝓝 0) := by
      simpa [h0, Real.zero_rpow hexp.ne'] using (hclamp.abs.tendsto s).rpow_const (Or.inr hexp.le)
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with y hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hy
    rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_rpow_sub_two_mul_abs _ r hr.ne']
  · exact (hclamp.continuousAt.abs.rpow_const (Or.inl (abs_ne_zero.mpr h0))).mul
      hclamp.continuousAt

private lemma abs_clampedPow_le_min {r M s : ℝ} (hr : 1 < r) (hM : 0 ≤ M) :
    |clampedPow r M s| ≤ (min M |s|) ^ (r - 1) := by
  have hc_abs : |max (-M) (min s M)| ≤ min M |s| := by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg (le_max_of_le_right (le_min hs hM)), abs_of_nonneg hs, max_le_iff]
      exact ⟨le_min (by linarith) (by linarith), le_min (min_le_right s M) (min_le_left s M)⟩
    · have hmin : min s M = s := min_eq_left (hs.trans hM)
      rw [abs_of_nonpos (by rw [hmin]; exact max_le (by linarith) hs), abs_of_nonpos hs, hmin,
        le_min_iff]
      exact ⟨by linarith [le_max_left (-M) s], by linarith [le_max_right (-M) s]⟩
  rw [clampedPow, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    abs_rpow_sub_two_mul_abs _ r hr.ne']
  exact Real.rpow_le_rpow (abs_nonneg _) hc_abs (by linarith)

private lemma hasDerivAt_clampedPrim {r M : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (clampedPrim r M) (clampedPow r M t) t :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_clampedPow hr).intervalIntegrable 0 t)
    ((continuous_clampedPow hr).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_clampedPow hr).continuousAt

private lemma contDiff_clampedPrim {r M : ℝ} (hr : 1 < r) : ContDiff ℝ 1 (clampedPrim r M) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_clampedPrim hr t).differentiableAt, by
    rw [show deriv (clampedPrim r M) = clampedPow r M from
      funext fun t ↦ (hasDerivAt_clampedPrim hr t).deriv]
    exact continuous_clampedPow hr⟩

private lemma nnnorm_deriv_clampedPrim_le {r M : ℝ} (hr : 1 < r) (hM : 0 ≤ M) (t : ℝ) :
    ‖deriv (clampedPrim r M) t‖₊ ≤ (M ^ (r - 1)).toNNReal := by
  rw [(hasDerivAt_clampedPrim hr t).deriv]
  change |clampedPow r M t| ≤ ((M ^ (r - 1)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hM _)]
  exact (abs_clampedPow_le_min hr hM).trans
    (Real.rpow_le_rpow (le_min hM (abs_nonneg t)) (min_le_left M |t|) (by linarith))

private lemma clampedPow_of_abs_le {r M t : ℝ} (ht : |t| ≤ M) :
    clampedPow r M t = |t| ^ (r - 2) * t := by
  have h1 := abs_le.mp ht; simp [clampedPow, min_eq_left h1.2, max_eq_right h1.1]

private lemma clampedPow_neg {r M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    clampedPow r M (-s) = -clampedPow r M s := by
  have hclamp' : max (-M) (min (-s) M) = -max (-M) (min s M) := by
    rcases le_or_gt s M with h1 | h1 <;> rcases le_or_gt (-M) s with h2 | h2
    · simp [min_eq_left h1, max_eq_right h2, min_eq_left (by linarith : -s ≤ M),
        max_eq_right (by linarith : -M ≤ -s)]
    · simp [min_eq_left (by linarith : s ≤ M), max_eq_left h2.le,
        min_eq_right (by linarith : M ≤ -s), max_eq_right (by linarith : -M ≤ M)]
    · simp [min_eq_right h1.le, max_eq_right (by linarith : -M ≤ M),
        min_eq_left (by linarith : -s ≤ M), max_eq_left (by linarith : -s ≤ -M)]
    · exfalso; linarith
  rw [clampedPow, clampedPow, hclamp', abs_neg]; ring

private lemma clampedPrim_neg {r M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    clampedPrim r M (-t) = clampedPrim r M t := by
  rw [clampedPrim, clampedPrim]
  have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -t) (clampedPow r M)
  simp only [neg_zero, neg_neg, clampedPow_neg hM, intervalIntegral.integral_neg] at h1
  rw [intervalIntegral.integral_symm (a := t) (b := 0), ← h1, neg_neg]

private lemma clampedPrim_of_abs_le {r M t : ℝ} (hr : 1 < r) (ht : |t| ≤ M) :
    clampedPrim r M t = |t| ^ r / r := by
  have hM : 0 ≤ M := (abs_nonneg t).trans ht
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ M → clampedPrim r M u = u ^ r / r := by
    intro u hu huM
    have hcongr : Set.EqOn (clampedPow r M) (fun s ↦ s ^ (r - 1)) (Set.uIcc 0 u) := by
      intro s hs; rw [Set.uIcc_of_le hu] at hs
      have hs_abs : |s| ≤ M := by rw [abs_of_nonneg hs.1]; exact hs.2.trans huM
      rw [clampedPow_of_abs_le hs_abs, abs_of_nonneg hs.1,
        ← abs_of_nonneg hs.1, abs_rpow_sub_two_mul_abs _ r hr.ne']
    rw [clampedPrim, intervalIntegral.integral_congr hcongr,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < r - 1)),
      show r - 1 + 1 = r by ring, Real.zero_rpow (by linarith : r ≠ 0), sub_zero]
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos t h0 ht
  · calc clampedPrim r M t = clampedPrim r M (-t) := (clampedPrim_neg hM t).symm
      _ = (-t) ^ r / r := hpos (-t) (by linarith) (by rwa [abs_of_neg h0] at ht)
      _ = |t| ^ r / r := by rw [abs_of_neg h0]

private lemma abs_clampedPrim_le {r M t : ℝ} (hr : 1 < r) (hM : 0 ≤ M) :
    |clampedPrim r M t| ≤ |t| ^ r / r := by
  rcases le_total |t| M with ht | ht
  · rw [clampedPrim_of_abs_le hr ht]
    exact (abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg t) r) (by positivity))).le
  · have hpos : ∀ u : ℝ, 0 ≤ u → 0 ≤ clampedPrim r M u ∧ clampedPrim r M u ≤ u ^ r / r := by
      intro u hu
      refine ⟨intervalIntegral.integral_nonneg hu fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (le_max_of_le_right (le_min hs.1 hM)), ?_⟩
      calc clampedPrim r M u ≤ ∫ s in (0 : ℝ)..u, s ^ (r - 1) :=
            intervalIntegral.integral_mono_on hu
              ((continuous_clampedPow hr).intervalIntegrable 0 u)
              (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun s hs ↦
              (le_abs_self _).trans ((abs_clampedPow_le_min hr hM).trans (by
                have hle := Real.rpow_le_rpow (le_min hM (abs_nonneg s)) (min_le_right M |s|)
                  (by linarith : 0 ≤ r - 1)
                have habs : |s| ^ (r - 1) = s ^ (r - 1) := by rw [abs_of_nonneg hs.1]
                exact hle.trans_eq habs))
        _ = u ^ r / r := by
            rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < r - 1)),
              show r - 1 + 1 = r by ring, Real.zero_rpow (by linarith : r ≠ 0), sub_zero]
    rcases le_or_gt 0 t with h0 | h0
    · obtain ⟨h1, h2⟩ := hpos t h0; rw [abs_of_nonneg h1, abs_of_nonneg h0]; exact h2
    · obtain ⟨h1, h2⟩ := hpos (-t) (by linarith)
      calc |clampedPrim r M t| = |clampedPrim r M (-t)| := by rw [clampedPrim_neg hM]
        _ = clampedPrim r M (-t) := abs_of_nonneg h1
        _ ≤ (-t) ^ r / r := h2
        _ = |t| ^ r / r := by rw [abs_of_neg h0]

private def smoothPow (r δ t : ℝ) : ℝ :=
  ((t ^ 2 + δ ^ 2) ^ (r / 2) - δ ^ r) / r

private def smoothPowDeriv (r δ t : ℝ) : ℝ :=
  (t ^ 2 + δ ^ 2) ^ ((r - 2) / 2) * t

private lemma hasDerivAt_smoothPow {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (smoothPow r δ) (smoothPowDeriv r δ t) t := by
  have hpos : 0 < t ^ 2 + δ ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + δ ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (δ ^ 2)
  have h2 := ((h1.rpow_const (p := r / 2) (Or.inl hpos.ne')).sub_const (δ ^ r)).div_const r
  refine h2.congr_deriv ?_
  dsimp only [smoothPowDeriv]
  rw [show r / 2 - 1 = (r - 2) / 2 by ring]
  field_simp [hr.ne']

private lemma contDiff_smoothPow {r δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (smoothPow r δ) :=
  ((ContDiff.rpow_const_of_ne ((contDiff_id.pow 2).add contDiff_const) fun t ↦
    (by positivity : 0 < t ^ 2 + δ ^ 2).ne').sub contDiff_const).div_const r

private lemma continuous_smoothPowDeriv {r δ : ℝ} (hδ : 0 < δ) :
    Continuous (smoothPowDeriv r δ) :=
  (((continuous_id.pow 2).add continuous_const).rpow_const fun t ↦
    Or.inl (by positivity : 0 < t ^ 2 + δ ^ 2).ne').mul continuous_id

private lemma smoothPow_zero {r δ : ℝ} (hδ : 0 < δ) : smoothPow r δ 0 = 0 := by
  dsimp only [smoothPow]
  have hsq : ((0 : ℝ) ^ 2 + δ ^ 2) ^ (r / 2) = δ ^ r := by
    rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
    congr 1; push_cast; ring
  rw [hsq, sub_self, zero_div]

private lemma abs_smoothPowDeriv_le_sq_add {r δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |smoothPowDeriv r δ t| ≤ (t ^ 2 + δ ^ 2) ^ ((r - 1) / 2) := by
  have hpos : 0 < t ^ 2 + δ ^ 2 := by positivity
  have ht_le : |t| ≤ (t ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) := by
    have hsq : (|t| ^ (2 : ℕ)) ^ ((1 : ℝ) / 2) = |t| := by
      rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
      norm_num
    rw [← hsq, sq_abs]
    exact Real.rpow_le_rpow (sq_nonneg t) (by linarith [sq_nonneg δ]) (by norm_num)
  rw [smoothPowDeriv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
  calc (t ^ 2 + δ ^ 2) ^ ((r - 2) / 2) * |t|
      ≤ (t ^ 2 + δ ^ 2) ^ ((r - 2) / 2) * (t ^ 2 + δ ^ 2) ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left ht_le (Real.rpow_nonneg hpos.le _)
    _ = (t ^ 2 + δ ^ 2) ^ ((r - 1) / 2) := by
        rw [← Real.rpow_add hpos]; congr 1; ring

private lemma nnnorm_deriv_smoothPow_le {r δ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ)
    (t : ℝ) :
    ‖deriv (smoothPow r δ) t‖₊ ≤ (δ ^ (r - 1)).toNNReal := by
  rw [(hasDerivAt_smoothPow hr0 hδ t).deriv]
  change |smoothPowDeriv r δ t| ≤ ((δ ^ (r - 1)).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg hδ.le _)]
  calc |smoothPowDeriv r δ t|
      ≤ (t ^ 2 + δ ^ 2) ^ ((r - 1) / 2) := abs_smoothPowDeriv_le_sq_add hδ t
    _ ≤ (δ ^ 2) ^ ((r - 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hδ) (by linarith [sq_nonneg t]) (by linarith)
    _ = δ ^ (r - 1) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring

private lemma abs_smoothPowDeriv_le_rpow {r δ : ℝ} (hr1 : r ≤ 1) (hδ : 0 < δ) (t : ℝ) :
    |smoothPowDeriv r δ t| ≤ |t| ^ (r - 1) := by
  by_cases ht : t = 0
  · simp [smoothPowDeriv, ht, Real.rpow_nonneg]
  · calc |smoothPowDeriv r δ t|
        ≤ (t ^ 2 + δ ^ 2) ^ ((r - 1) / 2) := abs_smoothPowDeriv_le_sq_add hδ t
      _ ≤ (t ^ 2) ^ ((r - 1) / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg δ])
            (by linarith)
      _ = |t| ^ (r - 1) := by
          rw [← sq_abs, ← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
          congr 1; push_cast; ring

private lemma abs_smoothPow_le {r δ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (t : ℝ) :
    |smoothPow r δ t| ≤ |t| ^ r / r := by
  have heven : smoothPow r δ t = smoothPow r δ |t| := by simp [smoothPow, sq_abs]
  rw [heven]
  have hnn : 0 ≤ smoothPow r δ |t| := by
    dsimp only [smoothPow]
    have hle : δ ^ r ≤ (|t| ^ 2 + δ ^ 2) ^ (r / 2) := by
      have hsq : (δ ^ 2) ^ (r / 2) = δ ^ r := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
      rw [← hsq]
      exact Real.rpow_le_rpow (sq_nonneg δ) (by linarith [sq_nonneg |t|]) (by positivity)
    exact div_nonneg (sub_nonneg.mpr hle) hr0.le
  rw [abs_of_nonneg hnn]
  have hftc : ∫ s in (0 : ℝ)..|t|, smoothPowDeriv r δ s = smoothPow r δ |t| := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_smoothPow hr0 hδ s)
      ((continuous_smoothPowDeriv hδ).intervalIntegrable 0 |t|),
      smoothPow_zero hδ, sub_zero]
  rw [← hftc]
  calc ∫ s in (0 : ℝ)..|t|, smoothPowDeriv r δ s
      ≤ ∫ s in (0 : ℝ)..|t|, s ^ (r - 1) :=
        intervalIntegral.integral_mono_on (abs_nonneg t)
          ((continuous_smoothPowDeriv hδ).intervalIntegrable 0 |t|)
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun s hs ↦
          (le_abs_self _).trans ((abs_smoothPowDeriv_le_rpow hr1 hδ s).trans_eq
            (by rw [abs_of_nonneg hs.1]))
    _ = |t| ^ r / r := by
        rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < r - 1)),
          show r - 1 + 1 = r by ring, Real.zero_rpow hr0.ne', sub_zero]

private lemma integral_mul_abs_rpow_mul_inner_gradient_of_approx {N : ℕ} {r : ℝ}
    (u : ChoquardH1 N) {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (h_r : IntegrableOn (fun x ↦ |W1p.value u x| ^ r) (tsupport η) volume)
    (h_rm1 : IntegrableOn (fun x ↦ |W1p.value u x| ^ (r - 1) * ‖W1p.gradient u x‖)
      (tsupport η) volume)
    {φ φ' : ℕ → ℝ → ℝ} {C : ℕ → ℝ≥0}
    (hφ : ∀ k, ContDiff ℝ 1 (φ k)) (hC : ∀ k t, ‖deriv (φ k) t‖₊ ≤ C k)
    (h0 : ∀ k, φ k 0 = 0) (hderiv : ∀ k t, deriv (φ k) t = φ' k t)
    (hφ_bound : ∀ k t, |φ k t| ≤ |t| ^ r / r) (hφ'_bound : ∀ k t, |φ' k t| ≤ |t| ^ (r - 1))
    (hφ_lim : ∀ t, Tendsto (fun k ↦ φ k t) atTop (𝓝 (|t| ^ r / r)))
    (hφ'_lim : ∀ t, Tendsto (fun k ↦ φ' k t) atTop (𝓝 (|t| ^ (r - 2) * t))) (ξ : ℝ^[N]) :
    ∫ x : ℝ^[N], η x * (|W1p.value u x| ^ (r - 2) * W1p.value u x) * ⟪W1p.gradient u x, ξ⟫_ℝ =
      -(1 / r) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value u x| ^ r := by
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  obtain ⟨K, _, hK_val, hK_grad⟩ := ContDiff.exists_abs_le_and_norm_gradient_le hη1 hηc
  obtain ⟨_, hη_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη1 one_ne_zero
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ η x ξ) := by
    rw [funext fun x ↦ lineDeriv_eq_inner_grad hη x ξ]
    exact (ContDiff.continuous_gradient hη (by simp)).inner continuous_const
  have hld_le : ∀ x, |lineDeriv ℝ η x ξ| ≤ K * ‖ξ‖ := fun x ↦ by
    rw [lineDeriv_eq_inner_grad hη x ξ]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hK_grad x) (norm_nonneg _))
  have hlim1 : Tendsto
      (fun k : ℕ ↦ ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * φ k (W1p.value u x))
      atTop (𝓝 (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (|W1p.value u x| ^ r / r))) := by
    refine tendsto_integral_of_dominated_convergence
      ((tsupport η).indicator (fun x ↦ (K * ‖ξ‖ / r) * |W1p.value u x| ^ r))
      (fun k ↦ hld_cont.aestronglyMeasurable.mul
        ((hφ k).continuous.comp_aestronglyMeasurable (aesm_val u)))
      ((integrable_indicator_iff hηc.isClosed.measurableSet).mpr (h_r.const_mul _))
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ tendsto_const_nhds.mul (hφ_lim _))
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul]
      calc _ ≤ (K * ‖ξ‖) * (|W1p.value u x| ^ r / r) :=
            mul_le_mul (hld_le x) (hφ_bound k _) (abs_nonneg _) (by positivity)
        _ = (K * ‖ξ‖ / r) * |W1p.value u x| ^ r := by ring
    · rw [indicator_of_notMem hx, lineDeriv_of_notMem_tsupport hx, zero_mul, norm_zero]
  have hlim2 : Tendsto
      (fun k : ℕ ↦ -∫ x : ℝ^[N], η x * φ' k (W1p.value u x) * ⟪W1p.gradient u x, ξ⟫_ℝ)
      atTop (𝓝 (-∫ x : ℝ^[N],
        η x * (|W1p.value u x| ^ (r - 2) * W1p.value u x) * ⟪W1p.gradient u x, ξ⟫_ℝ)) := by
    refine Tendsto.neg (tendsto_integral_of_dominated_convergence
      ((tsupport η).indicator
        (fun x ↦ (K * ‖ξ‖) * (|W1p.value u x| ^ (r - 1) * ‖W1p.gradient u x‖)))
      (fun k ↦ ((hη.continuous.aestronglyMeasurable.mul
        (((hφ k).continuous_deriv (by simp)).comp_aestronglyMeasurable (aesm_val u) |>.congr
          (.of_forall fun x ↦ hderiv k _))).mul
        ((aesm_grad u).inner aestronglyMeasurable_const)))
      ((integrable_indicator_iff hηc.isClosed.measurableSet).mpr (h_rm1.const_mul _))
      (fun k ↦ .of_forall fun x ↦ ?_)
      (.of_forall fun x ↦ (tendsto_const_nhds.mul (hφ'_lim _)).mul tendsto_const_nhds))
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ K * |W1p.value u x| ^ (r - 1) * (‖W1p.gradient u x‖ * ‖ξ‖) :=
            mul_le_mul (mul_le_mul (hK_val x) (hφ'_bound k _) (abs_nonneg _) (by positivity))
              (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
        _ = (K * ‖ξ‖) * (|W1p.value u x| ^ (r - 1) * ‖W1p.gradient u x‖) := by ring
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx,
        zero_mul, zero_mul, norm_zero]
  have heq := tendsto_nhds_unique hlim1 (hlim2.congr fun k ↦ by
    let uk : ChoquardH1 N := W1p.contDiffComp (by simp : (2 : ℝ≥0∞) ≠ ⊤) (hφ k) (hC k) (h0 k) u
    have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (by simp : (2 : ℝ≥0∞) ≠ ⊤)
      uk hη_lip hηc (subset_univ _) ξ
    simp only [Opens.coe_top, setIntegral_univ] at hibp
    have hv := W1p.value_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤) (hφ k) (hC k) (h0 k) u
    have hg := W1p.gradient_contDiffComp_ae (by simp : (2 : ℝ≥0∞) ≠ ⊤) (hφ k) (hC k) (h0 k) u
    simp only [Opens.coe_top, Measure.restrict_univ] at hv hg
    have e1 : (∫ x, lineDeriv ℝ η x ξ * W1p.value uk x) =
        ∫ x, lineDeriv ℝ η x ξ * φ k (W1p.value u x) :=
      integral_congr_ae (hv.mono fun x hx ↦ by dsimp only; rw [hx])
    have e2 : (∫ x, η x * ⟪W1p.gradient uk x, ξ⟫_ℝ) =
        ∫ x, η x * φ' k (W1p.value u x) * ⟪W1p.gradient u x, ξ⟫_ℝ :=
      integral_congr_ae (hg.mono fun x hx ↦ by
        dsimp only; rw [hx]; dsimp only; rw [hderiv k, real_inner_smul_left]; ring)
    rw [e1, e2] at hibp; exact hibp.symm)
  have hdiv : (∫ x : ℝ^[N], lineDeriv ℝ η x ξ * (|W1p.value u x| ^ r / r)) =
      (1 / r) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value u x| ^ r := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [hdiv] at heq; linarith

/-- **Power integration by parts on $H^1(\mathbb{R}^N)$ for $r > 0$.**
Given $r > 0$, $u \in H^1(\mathbb{R}^N)$, a smooth compactly supported weight $\eta$, and a
direction $\xi \in \mathbb{R}^N$, if $|u|^r$ and $|u|^{r-1} \|\nabla u\|$ are integrable on
$\mathrm{tsupport}\,\eta$, then
$$
  \int_{\mathbb{R}^N} \eta(x) |u(x)|^{r - 2} u(x) \langle \nabla u(x), \xi \rangle\,dx =
    -\frac{1}{r} \int_{\mathbb{R}^N} (\partial_\xi \eta)(x) |u(x)|^r\,dx.
$$ -/
theorem integral_mul_abs_rpow_mul_inner_gradient_eq {N : ℕ} {r : ℝ}
    (hr : 0 < r) (u : ChoquardH1 N) {η : ℝ^[N] → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η)
    (h_r : IntegrableOn (fun x ↦ |W1p.value u x| ^ r) (tsupport η) volume)
    (h_rm1 : IntegrableOn (fun x ↦ |W1p.value u x| ^ (r - 1) * ‖W1p.gradient u x‖)
      (tsupport η) volume)
    (ξ : ℝ^[N]) :
    ∫ x : ℝ^[N], η x * (|W1p.value u x| ^ (r - 2) * W1p.value u x) * ⟪W1p.gradient u x, ξ⟫_ℝ =
      -(1 / r) * ∫ x : ℝ^[N], lineDeriv ℝ η x ξ * |W1p.value u x| ^ r := by
  rcases le_or_gt r 1 with hr_le | hr_lt
  · let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hδ : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
    have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsq_lim : ∀ t : ℝ, Tendsto (fun k : ℕ ↦ t ^ 2 + (δ k) ^ 2) atTop (𝓝 (|t| ^ 2)) := by
      intro t; rw [sq_abs]
      simpa using (tendsto_const_nhds (x := t ^ 2)).add (hδ_lim.pow 2)
    refine integral_mul_abs_rpow_mul_inner_gradient_of_approx u hη hηc h_r h_rm1
      (fun k ↦ contDiff_smoothPow (hδ k))
      (fun k t ↦ nnnorm_deriv_smoothPow_le hr hr_le (hδ k) t)
      (fun k ↦ smoothPow_zero (hδ k))
      (fun k t ↦ (hasDerivAt_smoothPow hr (hδ k) t).deriv)
      (fun k t ↦ abs_smoothPow_le hr hr_le (hδ k) t)
      (fun k t ↦ abs_smoothPowDeriv_le_rpow hr_le (hδ k) t)
      (fun t ↦ by
        have hrpow_lim : Tendsto (fun k : ℕ ↦ (t ^ 2 + (δ k) ^ 2) ^ (r / 2))
            atTop (𝓝 (|t| ^ r)) := by
          have h0 := (hsq_lim t).rpow_const (p := r / 2) (Or.inr (by positivity))
          have heq : (|t| ^ 2) ^ (r / 2) = |t| ^ r := by
            rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
            congr 1; push_cast; ring
          rwa [heq] at h0
        have hδr_lim : Tendsto (fun k : ℕ ↦ (δ k) ^ r) atTop (𝓝 0) := by
          simpa [Real.zero_rpow hr.ne'] using hδ_lim.rpow_const (p := r) (Or.inr hr.le)
        simpa [smoothPow] using (hrpow_lim.sub hδr_lim).div_const r)
      (fun t ↦ by
        by_cases ht0 : t = 0
        · simp [smoothPowDeriv, ht0]
        · have hrpow_lim : Tendsto (fun k : ℕ ↦ (t ^ 2 + (δ k) ^ 2) ^ ((r - 2) / 2))
              atTop (𝓝 (|t| ^ (r - 2))) := by
            have h0 := (hsq_lim t).rpow_const (p := (r - 2) / 2)
              (Or.inl (sq_pos_of_pos (abs_pos.mpr ht0)).ne')
            have heq : (|t| ^ 2) ^ ((r - 2) / 2) = |t| ^ (r - 2) := by
              rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]
              congr 1; push_cast; ring
            rwa [heq] at h0
          exact hrpow_lim.mul tendsto_const_nhds) ξ
  · refine integral_mul_abs_rpow_mul_inner_gradient_of_approx u hη hηc
      h_r h_rm1 (fun k : ℕ ↦ contDiff_clampedPrim (M := (k : ℝ)) hr_lt)
      (fun k t ↦ nnnorm_deriv_clampedPrim_le hr_lt (by positivity) t)
      (fun _ ↦ intervalIntegral.integral_same)
      (fun (k : ℕ) (t : ℝ) ↦ (hasDerivAt_clampedPrim (M := (k : ℝ)) hr_lt t).deriv)
      (fun k t ↦ abs_clampedPrim_le hr_lt (by positivity))
      (fun k t ↦ (abs_clampedPow_le_min hr_lt (by positivity)).trans
        (Real.rpow_le_rpow (le_min (by positivity) (abs_nonneg _)) (min_le_right _ _)
          (by linarith)))
      (fun t ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        exact (clampedPrim_of_abs_le hr_lt (M := (k : ℝ))
          (hk₀.le.trans (Nat.cast_le.mpr hk))).symm)
      (fun t ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt |t|
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        exact (clampedPow_of_abs_le (M := (k : ℝ)) (hk₀.le.trans (Nat.cast_le.mpr hk))).symm) ξ

end ClampedPowerIBP

end Papers.arxiv_1706_00706
