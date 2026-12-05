module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanwan Wang, "Existence and nonexistence of
solutions to Choquard equations", arXiv:1706.00706v1, https://arxiv.org/abs/1706.00706v1.
Original paper copyright (c) 2017 Wanwan Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Function.BrezisLieb
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Power-Remainder Convergence and Weak-`L^b` Pairing Helpers (`arXiv:1706.00706`, Section 2)

This module formalizes the power-remainder Brezis–Lieb convergence lemma from Section 2 of
Wanwan Wang, *"Existence and nonexistence of solutions to Choquard equations"*
(`arXiv:1706.00706v1`, lines 271–275), together with a counterexample to the unconstrained
`t > 1` exponent formulation and an elementary weak-`L^b` integral convergence lemma for sequences
bounded in `L^b(ℝ^N)` that converge to `0` almost everywhere.

## Main declarations

- `Papers.arxiv_1706_00706.tendsto_setIntegral_abs_rpow_sub_rpow`: for a measurable set `Ω ⊆ ℝ^N`,
  exponents `0 < r ≤ s`, and an `L^s(Ω)`-bounded sequence `wseq` converging almost everywhere on
  `Ω` to `w`, the limit `w` lies in `L^s(Ω)`, every remainder power
  `||wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r| ^ (s / r)` is integrable on `Ω`, and its
  set integral over `Ω` tends to `0`.
- `Papers.arxiv_1706_00706.lemma2_1_brezis_lieb_power_domain`: direct specialization of
  `tendsto_setIntegral_abs_rpow_sub_rpow` to open subsets `Ω ⊆ ℝ^N` with `1 < s` and
  `r ∈ Set.Icc 1 s`.
- `Papers.arxiv_1706_00706.exists_counterexample_lemma2_1`: for every dimension `N ≥ 3`, explicit
  witness
  on `Ω = Metric.ball 0 1` with `t = 4`, `s = 2`, `r = 2` showing that an `L^s(Ω)`-bounded
  sequence converging almost everywhere on `Ω` can have a positive constant `t / r`-power
  remainder integral when `t > s`.
- `Papers.arxiv_1706_00706.tendsto_integral_mul_zero_of_bdd_Lp_ae_zero`: for conjugate exponents
  `1 < b, b'` (`1 / b + 1 / b' = 1`), `h ∈ L^{b'}(ℝ^N)`, and an `L^b(ℝ^N)`-bounded sequence `f`
  converging to `0` almost everywhere, each product `h * f m` is integrable on `ℝ^N` and
  `∫ x, h x * f m x → 0`.

## Source correspondence

- `main.tex` (Lemma 2.1, lines 271–275):
  `Papers.arxiv_1706_00706.tendsto_setIntegral_abs_rpow_sub_rpow`,
  `Papers.arxiv_1706_00706.lemma2_1_brezis_lieb_power_domain`,
  `Papers.arxiv_1706_00706.exists_counterexample_lemma2_1`.
- `main.tex` (weak-`L^b` pairing step in Lemma 2.2,
  lines 311–320): `Papers.arxiv_1706_00706.tendsto_integral_mul_zero_of_bdd_Lp_ae_zero`.

## Formalization Notes

In `main.tex` (Lemma 2.1, lines 271–275, citing M. Willem,
*Minimax Theorems*, Lemma 1.32), the exponent `t > 1` in the conclusion
`∫_Ω ||w_m| ^ r - |w_m - w| ^ r - |w| ^ r| ^ (t / r) dx → 0` is stated independently of the
ambient `L^s(Ω)` bound on `{w_m}`. When `t > s`, this convergence need not hold: as established in
`Papers.arxiv_1706_00706.exists_counterexample_lemma2_1`, for `N ≥ 3`, `Ω = B(0, 1)`, `t = 4`, `s
= 2`,
`r = 2`, and `w_m(x) = 1 + (m + 1) ^ (N / 2) 1_{B(0, (m + 1)⁻¹)}(x)`, the sequence `{w_m}` is
uniformly bounded in `L^2(Ω)` and converges almost everywhere on `Ω` to `w = 1`, yet the `t / r`
remainder integral equals `4 * volume.real (B(0, 1)) > 0` for every `m`. Setting `t = s` matches
Willem's Lemma 1.32 as well as the paper's sole application in Lemma 2.2 (lines 309–321,
where `t = s = N(p + q) / (N + α)`), and is formalized in
`Papers.arxiv_1706_00706.tendsto_setIntegral_abs_rpow_sub_rpow` and
`Papers.arxiv_1706_00706.lemma2_1_brezis_lieb_power_domain`.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Repaired power-remainder Brezis–Lieb convergence -/

private lemma add_rpow_le_two_rpow_mul {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  calc (a + b) ^ k
      ≤ (2 * max a b) ^ k := Real.rpow_le_rpow (add_nonneg ha hb) hmax hk
    _ = (2 : ℝ) ^ k * max a b ^ k :=
        Real.mul_rpow zero_le_two (ha.trans (le_max_left a b))
    _ ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
        rcases max_choice a b with h | h <;> rw [h] <;>
          nlinarith [Real.rpow_nonneg ha k, Real.rpow_nonneg hb k,
            Real.rpow_nonneg zero_le_two k]

private lemma power_remainder_rpow_le {r s δ : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hδ : 0 < δ)
    (u v : ℝ) :
    |(|u| ^ r - |u - v| ^ r - |v| ^ r)| ^ (s / r) ≤
      (2 * δ) ^ (s / r) * |u - v| ^ s +
        (2 * (MeasureTheory.powerRemainderConst r δ + 1)) ^ (s / r) * |v| ^ s := by
  set k : ℝ := s / r
  have hk0 : 0 ≤ k := div_nonneg (hr.le.trans hrs) hr.le
  set C : ℝ := MeasureTheory.powerRemainderConst r δ
  have hC0 : 0 ≤ C := MeasureTheory.powerRemainderConst_nonneg r δ
  have hrem := MeasureTheory.abs_norm_add_rpow_sub_le hr hδ (u - v) v
  simp only [sub_add_cancel, Real.norm_eq_abs] at hrem
  have htri : |(|u| ^ r - |u - v| ^ r - |v| ^ r)| ≤
      |(|u| ^ r - |u - v| ^ r)| + |v| ^ r :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  have hbase : |(|u| ^ r - |u - v| ^ r - |v| ^ r)| ≤
      δ * |u - v| ^ r + (C + 1) * |v| ^ r := by linarith
  have ha_nn : 0 ≤ δ * |u - v| ^ r := by positivity
  have hb_nn : 0 ≤ (C + 1) * |v| ^ r := by positivity
  have hrk : r * k = s := mul_div_cancel₀ s hr.ne'
  have hterm1 : (2 : ℝ) ^ k * (δ * |u - v| ^ r) ^ k = (2 * δ) ^ k * |u - v| ^ s := by
    rw [Real.mul_rpow hδ.le (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hrk, ← mul_assoc, ← Real.mul_rpow zero_le_two hδ.le]
  have hterm2 : (2 : ℝ) ^ k * ((C + 1) * |v| ^ r) ^ k = (2 * (C + 1)) ^ k * |v| ^ s := by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hrk, ← mul_assoc,
      ← Real.mul_rpow zero_le_two (by linarith)]
  calc |(|u| ^ r - |u - v| ^ r - |v| ^ r)| ^ k
      ≤ (δ * |u - v| ^ r + (C + 1) * |v| ^ r) ^ k :=
        Real.rpow_le_rpow (abs_nonneg _) hbase hk0
    _ ≤ (2 : ℝ) ^ k * ((δ * |u - v| ^ r) ^ k + ((C + 1) * |v| ^ r) ^ k) :=
        add_rpow_le_two_rpow_mul ha_nn hb_nn hk0
    _ = (2 * δ) ^ k * |u - v| ^ s + (2 * (C + 1)) ^ k * |v| ^ s := by
        rw [mul_add, hterm1, hterm2]

private lemma integral_abs_rpow_eq_eLpNorm_toReal_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {s : ℝ} (hs : 0 < s) (hg : MemLp g (ENNReal.ofReal s) μ) :
    ∫ x, |g x| ^ s ∂μ = (eLpNorm g (ENNReal.ofReal s) μ).toReal ^ s := by
  set p : ℝ≥0∞ := ENNReal.ofReal s
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hlp := lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hg.aestronglyMeasurable
  simp only [p, ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs, ← toReal_eLpNorm] at hlp
  have hint_nn : 0 ≤ ∫ x, |g x| ^ s ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [hlp, ← Real.rpow_mul hint_nn, inv_mul_cancel₀ hs.ne', Real.rpow_one]

/-- For a measurable set `Ω ⊆ ℝ^N`, real exponents `0 < r ≤ s`, and a sequence `wseq` uniformly
bounded in `L^s(Ω)` that converges almost everywhere on `Ω` to `w`, the limit `w` belongs to
`L^s(Ω)`, each remainder power `||wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r| ^ (s / r)` is
Bochner integrable on `Ω`, and its integral over `Ω` converges to `0` as `m → ∞`. -/
theorem tendsto_setIntegral_abs_rpow_sub_rpow {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : MeasurableSet Ω)
    {s r : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {wseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal s) (volume.restrict Ω) ∧
      (eLpNorm (wseq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤ M)
    (hw_ae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    MemLp w (ENNReal.ofReal s) (volume.restrict Ω) ∧
      (∀ m : ℕ, IntegrableOn
        (fun x ↦ |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (s / r)) Ω volume) ∧
      Tendsto
        (fun m ↦ ∫ x in Ω, |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (s / r))
        atTop (𝓝 0) := by
  have hs : 0 < s := hr.trans_le hrs
  have hk_pos : 0 < s / r := div_pos hs hr
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  set p : ℝ≥0∞ := ENNReal.ofReal s
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  rcases hw_bdd with ⟨M, hM⟩
  have heLp_le : ∀ m : ℕ, eLpNorm (wseq m) p μ ≤ ENNReal.ofReal M := fun m ↦ by
    rw [← ENNReal.ofReal_toReal (hM m).1.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hM m).2
  have hw_meas : AEStronglyMeasurable w μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hM m).1.aestronglyMeasurable) hw_ae
  have hw_eLp : eLpNorm w p μ ≤ ENNReal.ofReal M :=
    Lp.eLpNorm_le_of_ae_tendsto (.of_forall heLp_le)
      (fun m ↦ (hM m).1.aestronglyMeasurable) hw_meas hw_ae
  have hw_lp : MemLp w p μ := hw_eLp.trans_lt ENNReal.ofReal_lt_top
  have hw_int : Integrable (fun x ↦ |w x| ^ s) μ := by
    simpa only [p, ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs] using
      hw_lp.integrable_norm_rpow hp0 hp_top
  have hsub_int : ∀ m : ℕ, Integrable (fun x ↦ |wseq m x - w x| ^ s) μ := fun m ↦ by
    simpa only [p, ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs, Pi.sub_apply] using
      ((hM m).1.sub hw_lp).integrable_norm_rpow hp0 hp_top
  let rem : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (s / r)
  have hrem_meas : ∀ m : ℕ, AEStronglyMeasurable (rem m) μ := fun m ↦ by
    have hm1 := ((hM m).1.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
    have hm2 := (((hM m).1.sub hw_lp).aestronglyMeasurable.norm.aemeasurable.pow_const
      r).aestronglyMeasurable
    have hm3 := (hw_meas.norm.aemeasurable.pow_const r).aestronglyMeasurable
    exact ((((hm1.sub hm2).sub hm3).norm).aemeasurable.pow_const (s / r)).aestronglyMeasurable
  have hrem_int : ∀ m : ℕ, IntegrableOn (rem m) Ω volume := fun m ↦ by
    set C1 : ℝ := (2 * (MeasureTheory.powerRemainderConst r 1 + 1)) ^ (s / r)
    refine ((hsub_int m).const_mul ((2 * (1 : ℝ)) ^ (s / r)) |>.add
      (hw_int.const_mul C1)).mono' (hrem_meas m) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact power_remainder_rpow_le hr hrs zero_lt_one (wseq m x) (w x)
  refine ⟨hw_lp, hrem_int, ?_⟩
  set K : ℝ≥0∞ := p.LpAddConst * (ENNReal.ofReal M + eLpNorm w p μ)
  have hK_lt : K < ∞ :=
    ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top p)
      (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hw_lp.eLpNorm_lt_top⟩)
  set B : ℝ := K.toReal ^ s + 1
  have hB_pos : 0 < B := by
    have hK_nn : 0 ≤ K.toReal ^ s := Real.rpow_nonneg ENNReal.toReal_nonneg _
    linarith
  have hsub_int_le : ∀ m : ℕ, ∫ x in Ω, |wseq m x - w x| ^ s ≤ B := fun m ↦ by
    have heq := integral_abs_rpow_eq_eLpNorm_toReal_rpow hs ((hM m).1.sub hw_lp)
    simp only [Pi.sub_apply] at heq
    rw [heq]
    have hle_K : eLpNorm (wseq m - w) p μ ≤ K := by
      have htri : eLpNorm (wseq m - w) p μ ≤
          p.LpAddConst * (eLpNorm (wseq m) p μ + eLpNorm w p μ) := by
        simpa only [sub_eq_add_neg, eLpNorm_neg] using eLpNorm_add_le' (f := wseq m) (g := -w) p
      exact htri.trans (mul_le_mul_of_nonneg_left (add_le_add (heLp_le m) le_rfl) zero_le)
    have hrpow : (eLpNorm (wseq m - w) p μ).toReal ^ s ≤ K.toReal ^ s :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hK_lt.ne hle_K) hs.le
    dsimp [B]; linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  have hηB_pos : 0 < η / (2 * B) := div_pos hη (mul_pos zero_lt_two hB_pos)
  set δ : ℝ := (η / (2 * B)) ^ (r / s) / 2
  have hδ : 0 < δ := half_pos (Real.rpow_pos_of_pos hηB_pos _)
  have h2δ_pow : (2 * δ) ^ (s / r) = η / (2 * B) := by
    have h2δ : 2 * δ = (η / (2 * B)) ^ (r / s) := by dsimp [δ]; ring
    have hexp : r / s * (s / r) = 1 := by field_simp [hr.ne', hs.ne']
    rw [h2δ, ← Real.rpow_mul hηB_pos.le, hexp, Real.rpow_one]
  set Cδ : ℝ := (2 * (MeasureTheory.powerRemainderConst r δ + 1)) ^ (s / r)
  have hCδ_nn : 0 ≤ Cδ := by
    have hC0 : 0 ≤ MeasureTheory.powerRemainderConst r δ :=
      MeasureTheory.powerRemainderConst_nonneg r δ
    positivity
  let W : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    max (rem m x - (2 * δ) ^ (s / r) * |wseq m x - w x| ^ s) 0
  have hW_meas : ∀ m : ℕ, AEStronglyMeasurable (Ω.indicator (W m)) volume := fun m ↦ by
    have hsub_m := (((hM m).1.sub hw_lp).aestronglyMeasurable.norm.aemeasurable.pow_const
      s).aestronglyMeasurable
    have hWm : AEStronglyMeasurable (W m) μ :=
      ((hrem_meas m).sub (hsub_m.const_mul _)).sup aestronglyMeasurable_const
    exact (aestronglyMeasurable_indicator_iff hΩ).2 hWm
  have hW_le : ∀ m x, ‖Ω.indicator (W m) x‖ ≤
      Ω.indicator (fun x ↦ Cδ * |w x| ^ s) x := fun m x ↦ by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx, Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (mul_nonneg hCδ_nn (Real.rpow_nonneg (abs_nonneg _) _))
      linarith [power_remainder_rpow_le hr hrs hδ (wseq m x) (w x)]
    · simp [indicator_of_notMem hx]
  have hdom_int : Integrable (Ω.indicator (fun x ↦ Cδ * |w x| ^ s)) volume :=
    (integrable_indicator_iff hΩ).2 (hw_int.const_mul Cδ)
  have hW_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ Ω.indicator (W m) x) atTop (𝓝 0) := by
    filter_upwards [(ae_restrict_iff' hΩ).1 hw_ae] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [indicator_of_mem hxΩ]
      have hlim := hx hxΩ
      have hsub0 : Tendsto (fun m ↦ |wseq m x - w x|) atTop (𝓝 0) := by
        simpa using (hlim.sub_const (w x)).abs
      have hsub_r : Tendsto (fun m ↦ |wseq m x - w x| ^ r) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hr.ne'] using
          (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto.comp hsub0
      have hsub_s : Tendsto (fun m ↦ |wseq m x - w x| ^ s) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hs.ne'] using
          (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp hsub0
      have hw_r : Tendsto (fun m ↦ |wseq m x| ^ r) atTop (𝓝 (|w x| ^ r)) := by
        simpa [Function.comp_def] using
          (Real.continuousAt_rpow_const |w x| r (Or.inr hr.le)).tendsto.comp hlim.abs
      have hbase0 : Tendsto
          (fun m ↦ |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)|) atTop (𝓝 0) := by
        simpa using ((hw_r.sub hsub_r).sub_const (|w x| ^ r)).abs
      have hrem0 : Tendsto (fun m ↦ rem m x) atTop (𝓝 0) := by
        simpa [rem, Function.comp_def, Real.zero_rpow hk_pos.ne'] using
          (Real.continuousAt_rpow_const 0 (s / r) (Or.inr hk_pos.le)).tendsto.comp hbase0
      simpa [W] using
        (hrem0.sub (hsub_s.const_mul ((2 * δ) ^ (s / r)))).max
          (tendsto_const_nhds (x := (0 : ℝ)))
    · simp [indicator_of_notMem hxΩ]
  have hW_int_lim : Tendsto (fun m ↦ ∫ x in Ω, W m x) atTop (𝓝 0) := by
    have hind := tendsto_integral_of_dominated_convergence
      (Ω.indicator (fun x ↦ Cδ * |w x| ^ s)) hW_meas hdom_int
      (fun m ↦ .of_forall (hW_le m)) hW_ae
    simpa [integral_indicator hΩ] using hind
  filter_upwards [hW_int_lim.eventually (gt_mem_nhds (half_pos hη))] with m hWm_lt
  have hWm_int : Integrable (W m) μ :=
    (integrable_indicator_iff hΩ).1 (hdom_int.mono' (hW_meas m) (.of_forall (hW_le m)))
  have htail_int : Integrable (fun x ↦ (2 * δ) ^ (s / r) * |wseq m x - w x| ^ s) μ :=
    (hsub_int m).const_mul _
  have hint_le : (∫ x in Ω, rem m x) ≤
      (∫ x in Ω, W m x) + (2 * δ) ^ (s / r) * ∫ x in Ω, |wseq m x - w x| ^ s := by
    rw [← integral_const_mul, ← integral_add hWm_int htail_int]
    exact integral_mono (hrem_int m) (hWm_int.add htail_int) fun x ↦ by
      linarith [le_max_left (rem m x - (2 * δ) ^ (s / r) * |wseq m x - w x| ^ s) 0]
  have htail_le : (2 * δ) ^ (s / r) * (∫ x in Ω, |wseq m x - w x| ^ s) ≤ η / 2 := by
    rw [h2δ_pow]
    exact (mul_le_mul_of_nonneg_left (hsub_int_le m) hηB_pos.le).trans_eq
      (by field_simp [hB_pos.ne'])
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  linarith

/-- For an open subset `Ω ⊆ ℝ^N`, real exponents `1 < s` and `r ∈ [1, s]`, and a sequence `wseq`
uniformly bounded in `L^s(Ω)` that converges almost everywhere on `Ω` to `w`, every power
remainder `||wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r| ^ (s / r)` is integrable on `Ω`
and its integral over `Ω` converges to `0` as `m → ∞`. -/
theorem lemma2_1_brezis_lieb_power_domain {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {s r : ℝ} (hs : 1 < s) (hr : r ∈ Set.Icc 1 s)
    {wseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_bdd : ∃ M : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal s) (volume.restrict Ω) ∧
      (eLpNorm (wseq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤ M)
    (hw_ae : ∀ᵐ x ∂volume.restrict Ω, Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) :
    (∀ m : ℕ, IntegrableOn
      (fun x ↦ |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (s / r)) Ω volume) ∧
    Tendsto
      (fun m ↦ ∫ x in Ω, |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (s / r))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr.2 with rfl | hrs_lt
  · exact (tendsto_setIntegral_abs_rpow_sub_rpow hΩ.measurableSet
      (zero_lt_one.trans hs) le_rfl hw_bdd hw_ae).2
  · exact (tendsto_setIntegral_abs_rpow_sub_rpow hΩ.measurableSet
      (zero_lt_one.trans_le hr.1) hrs_lt.le hw_bdd hw_ae).2

/-! ### 2. Counterexample when `t > s` -/

private def spikeScale (N m : ℕ) : ℝ :=
  ((m : ℝ) + 1) ^ ((N : ℝ) / 2)

private def spikeBall (N m : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 (((m : ℝ) + 1)⁻¹)

private def spikeSeq (N m : ℕ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 + spikeScale N m * (spikeBall N m).indicator 1 x

private lemma spikeScale_pos (N m : ℕ) : 0 < spikeScale N m :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma spikeBall_subset_unitBall (N m : ℕ) :
    spikeBall N m ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
  refine Metric.ball_subset_ball ?_
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma spikeScale_sq_mul_inv_pow (N m : ℕ) :
    spikeScale N m ^ 2 * (((m : ℝ) + 1)⁻¹) ^ N = 1 := by
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hsq : spikeScale N m ^ 2 = ((m : ℝ) + 1) ^ N := by
    rw [spikeScale, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]
    have hexp : (N : ℝ) / 2 * ((2 : ℕ) : ℝ) = (N : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [hsq, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hm_pos.ne')]

private lemma volume_spikeBall_eq (N m : ℕ) :
    volume (spikeBall N m) =
      ENNReal.ofReal ((((m : ℝ) + 1)⁻¹) ^ N) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
  have hr_pos : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
  have hhaar := Measure.addHaar_ball_of_pos (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (0 : EuclideanSpace ℝ (Fin N)) hr_pos
  simpa [spikeBall, finrank_euclideanSpace, Fintype.card_fin] using hhaar

private lemma spikeSeq_memLp_and_bound (N m : ℕ) :
    MemLp (spikeSeq N m) (ENNReal.ofReal 2)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1)) ∧
    (eLpNorm (spikeSeq N m) (ENNReal.ofReal 2)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))).toReal ≤
      (2 * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ^ (1 / (2 : ℝ))).toReal := by
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict Ω
  set p : ℝ≥0∞ := ENNReal.ofReal 2
  have hp0 : p ≠ 0 := by simp [p]
  have hp_top : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p := by simp [p]
  have hΩ_lt : volume Ω < ∞ := measure_ball_lt_top
  have hmeas_ball : MeasurableSet (spikeBall N m) := measurableSet_ball
  have hμ_univ : μ Set.univ = volume Ω := Measure.restrict_apply_univ Ω
  have hμ_ball : μ (spikeBall N m) = volume (spikeBall N m) := by
    rw [Measure.restrict_apply hmeas_ball,
      Set.inter_eq_left.2 (spikeBall_subset_unitBall N m)]
  have hc_lp : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) p μ := by
    have hfin : Fact (volume Ω < ∞) := ⟨hΩ_lt⟩
    exact memLp_const (1 : ℝ)
  have hc_norm : eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) p μ =
      volume Ω ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_const' (1 : ℝ) hp0 hp_top, hμ_univ]
    simp [p]
  let g : EuclideanSpace ℝ (Fin N) → ℝ :=
    (spikeBall N m).indicator (fun _ ↦ spikeScale N m)
  have hg_eq : (fun x ↦ spikeScale N m * (spikeBall N m).indicator 1 x) = g := by
    ext x
    by_cases hx : x ∈ spikeBall N m <;> simp [g, hx]
  have hg_norm : eLpNorm g p μ = volume Ω ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_indicator_const (s := spikeBall N m) hmeas_ball.nullMeasurableSet hp0 hp_top,
      hμ_ball, volume_spikeBall_eq N m]
    have hp_toReal : p.toReal = 2 := by simp [p]
    rw [hp_toReal, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← mul_assoc]
    have hprod_one : ‖spikeScale N m‖ₑ *
        ENNReal.ofReal ((((m : ℝ) + 1)⁻¹) ^ N) ^ (1 / (2 : ℝ)) = 1 := by
      have hc_nn : 0 ≤ spikeScale N m := (spikeScale_pos N m).le
      have hr_nn : 0 ≤ (((m : ℝ) + 1)⁻¹) ^ N := by positivity
      rw [Real.eNorm_of_nonneg hc_nn,
        ENNReal.ofReal_rpow_of_nonneg hr_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← ENNReal.ofReal_mul hc_nn]
      have hmul_sq : (spikeScale N m * ((((m : ℝ) + 1)⁻¹) ^ N) ^ (1 / (2 : ℝ))) ^ 2 = 1 := by
        rw [mul_pow, ← Real.rpow_natCast (((((m : ℝ) + 1)⁻¹) ^ N) ^ (1 / (2 : ℝ))) 2,
          ← Real.rpow_mul hr_nn]
        have hexp : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]
        exact spikeScale_sq_mul_inv_pow N m
      have hprod_nn : 0 ≤ spikeScale N m * ((((m : ℝ) + 1)⁻¹) ^ N) ^ (1 / (2 : ℝ)) := by
        positivity
      have hprod_eq : spikeScale N m * ((((m : ℝ) + 1)⁻¹) ^ N) ^ (1 / (2 : ℝ)) = 1 := by
        nlinarith
      rw [hprod_eq, ENNReal.ofReal_one]
    rw [hprod_one, one_mul]
  have hB_lt : volume Ω ^ (1 / (2 : ℝ)) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) hΩ_lt.ne
  have hg_lp : MemLp g p μ := hg_norm.trans_lt hB_lt
  have hseq_eq : spikeSeq N m = (fun _ ↦ (1 : ℝ)) + g := by
    ext x; simp [spikeSeq, g, ← hg_eq]
  have hw_lp : MemLp (spikeSeq N m) p μ := hseq_eq ▸ hc_lp.add hg_lp
  have hw_le : eLpNorm (spikeSeq N m) p μ ≤ 2 * volume Ω ^ (1 / (2 : ℝ)) := by
    rw [hseq_eq]
    calc eLpNorm ((fun _ ↦ (1 : ℝ)) + g) p μ
        ≤ eLpNorm (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) p μ + eLpNorm g p μ :=
          eLpNorm_add_le hp1
      _ = 2 * volume Ω ^ (1 / (2 : ℝ)) := by rw [hc_norm, hg_norm, two_mul]
  have htop : 2 * volume Ω ^ (1 / (2 : ℝ)) < ∞ :=
    ENNReal.mul_lt_top (by simp) hB_lt
  exact ⟨hw_lp, ENNReal.toReal_mono htop.ne hw_le⟩

private lemma spikeSeq_remainder_eq_indicator (N m : ℕ) (x : EuclideanSpace ℝ (Fin N)) :
    |(|spikeSeq N m x| ^ (2 : ℝ) - |spikeSeq N m x - 1| ^ (2 : ℝ) - |(1 : ℝ)| ^ (2 : ℝ))| ^
        ((4 : ℝ) / (2 : ℝ)) =
      (spikeBall N m).indicator (fun _ ↦ 4 * spikeScale N m ^ 2) x := by
  have h42 : (4 : ℝ) / (2 : ℝ) = (2 : ℝ) := by norm_num
  rw [h42]
  by_cases hx : x ∈ spikeBall N m
  · have hc_pos : 0 < spikeScale N m := spikeScale_pos N m
    have hval : spikeSeq N m x = 1 + spikeScale N m := by simp [spikeSeq, hx]
    rw [hval, indicator_of_mem hx, add_sub_cancel_left]
    simp only [Real.rpow_two, sq_abs]
    have hinner : (1 + spikeScale N m) ^ 2 - spikeScale N m ^ 2 - 1 ^ 2 =
        2 * spikeScale N m := by ring
    rw [hinner]
    ring
  · have hval : spikeSeq N m x = 1 := by simp [spikeSeq, hx]
    rw [hval, indicator_of_notMem hx]
    norm_num

/-- For every dimension `N ≥ 3`, there exist a nonempty open connected domain `Ω ⊆ ℝ^N`
(`Ω = Metric.ball 0 1`), real exponents `t = 4`, `s = 2`, `r = 2` (`1 < t`, `1 < s`,
`r ∈ [1, s]`), a sequence `wseq` uniformly bounded in `L^s(Ω)`, and a limit `w` to which `wseq`
converges almost everywhere on `Ω`, such that every `t / r`-power remainder is integrable on `Ω`
yet its set integral over `Ω` does not converge to `0`. -/
theorem exists_counterexample_lemma2_1 {N : ℕ} (hN : 3 ≤ N) :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin N))) (t s r : ℝ)
      (wseq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ) (w : EuclideanSpace ℝ (Fin N) → ℝ),
      (IsOpen Ω ∧ IsConnected Ω ∧ Ω.Nonempty) ∧
      1 < t ∧ 1 < s ∧ r ∈ Set.Icc 1 s ∧
      (∃ M : ℝ, ∀ m : ℕ, MemLp (wseq m) (ENNReal.ofReal s) (volume.restrict Ω) ∧
        (eLpNorm (wseq m) (ENNReal.ofReal s) (volume.restrict Ω)).toReal ≤ M) ∧
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun m ↦ wseq m x) atTop (𝓝 (w x))) ∧
      (∀ m : ℕ, IntegrableOn
        (fun x ↦ |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (t / r)) Ω volume) ∧
      ¬ Tendsto
        (fun m ↦ ∫ x in Ω, |(|wseq m x| ^ r - |wseq m x - w x| ^ r - |w x| ^ r)| ^ (t / r))
        atTop (𝓝 0) := by
  have hFin : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin N)) := inferInstance
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball 0 1
  have hΩ_ne : Ω.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  refine ⟨Ω, 4, 2, 2, spikeSeq N, fun _ ↦ 1,
    ⟨Metric.isOpen_ball, (convex_ball 0 1).isConnected hΩ_ne, hΩ_ne⟩,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    ⟨(2 * volume Ω ^ (1 / (2 : ℝ))).toReal, spikeSeq_memLp_and_bound N⟩, ?_, ?_, ?_⟩
  · have h0_null : (volume.restrict Ω) ({0} : Set (EuclideanSpace ℝ (Fin N))) = 0 :=
      le_antisymm
        ((Measure.restrict_apply_le Ω _).trans_eq (measure_singleton 0))
        zero_le
    filter_upwards [compl_mem_ae_iff.2 h0_null] with x hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt ‖x‖⁻¹
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hm_gt : ‖x‖⁻¹ < (m : ℝ) + 1 := by
      linarith [hm₀, (Nat.cast_le (α := ℝ)).2 hm]
    have hinv_lt : ((m : ℝ) + 1)⁻¹ < ‖x‖ :=
      (inv_lt_comm₀ hx_pos (by positivity)).1 hm_gt
    have hx_notMem : x ∉ spikeBall N m := by
      simp [spikeBall, Metric.mem_ball, dist_zero_right, not_lt.2 hinv_lt.le]
    simp [spikeSeq, hx_notMem]
  · intro m
    have hmeas_ball : MeasurableSet (spikeBall N m) := measurableSet_ball
    have hlt_ball : volume (spikeBall N m) < ∞ := by
      dsimp [spikeBall]; exact measure_ball_lt_top
    have heq : (fun x ↦ |(|spikeSeq N m x| ^ (2 : ℝ) - |spikeSeq N m x - 1| ^ (2 : ℝ) -
        |(1 : ℝ)| ^ (2 : ℝ))| ^ ((4 : ℝ) / (2 : ℝ))) =
        (spikeBall N m).indicator (fun _ ↦ 4 * spikeScale N m ^ 2) :=
      funext (spikeSeq_remainder_eq_indicator N m)
    rw [heq]
    exact ((integrable_indicator_iff hmeas_ball).2
      (integrableOn_const (C := 4 * spikeScale N m ^ 2) (hs := hlt_ball.ne))).integrableOn
  · have hint_eq : ∀ m : ℕ,
        (∫ x in Ω, |(|spikeSeq N m x| ^ (2 : ℝ) - |spikeSeq N m x - 1| ^ (2 : ℝ) -
          |(1 : ℝ)| ^ (2 : ℝ))| ^ ((4 : ℝ) / (2 : ℝ))) = 4 * volume.real Ω := fun m ↦ by
      have hmeas_ball : MeasurableSet (spikeBall N m) := measurableSet_ball
      simp_rw [spikeSeq_remainder_eq_indicator N m]
      rw [setIntegral_indicator hmeas_ball,
        Set.inter_eq_right.2 (spikeBall_subset_unitBall N m), setIntegral_const, smul_eq_mul]
      have hvol_real : volume.real (spikeBall N m) =
          (((m : ℝ) + 1)⁻¹) ^ N * volume.real Ω := by
        rw [measureReal_def, measureReal_def, volume_spikeBall_eq N m,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      rw [hvol_real]
      calc ((((m : ℝ) + 1)⁻¹) ^ N * volume.real Ω) * (4 * spikeScale N m ^ 2)
          = 4 * (spikeScale N m ^ 2 * (((m : ℝ) + 1)⁻¹) ^ N) * volume.real Ω := by ring
        _ = 4 * volume.real Ω := by rw [spikeScale_sq_mul_inv_pow N m, mul_one]
    have hΩ_pos : 0 < volume.real Ω :=
      ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos volume hΩ_ne).ne'
        measure_ball_lt_top.ne
    intro hlim
    simp_rw [hint_eq] at hlim
    have heq0 : 0 = 4 * volume.real Ω :=
      tendsto_nhds_unique hlim (tendsto_const_nhds (x := 4 * volume.real Ω))
    linarith

/-! ### 3. Weak-`L^b` integral convergence helper -/

private lemma holderTriple_ofReal_of_inv_add {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hbb' : 1 / b + 1 / b' = 1) :
    ENNReal.HolderTriple (ENNReal.ofReal b') (ENNReal.ofReal b) 1 where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.ofReal_inv_of_pos hb', ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_add (inv_nonneg.2 hb'.le) (inv_nonneg.2 hb.le)]
    have hsum : b'⁻¹ + b⁻¹ = 1 := by simpa [one_div, add_comm] using hbb'
    rw [hsum, ENNReal.ofReal_one, inv_one]

private lemma integral_abs_mul_le_eLpNorm_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b b' : ℝ} (hb : 0 < b) (hb' : 0 < b') (hbb' : 1 / b + 1 / b' = 1)
    {g u : α → ℝ} (hg : MemLp g (ENNReal.ofReal b') μ) (hu : MemLp u (ENNReal.ofReal b) μ) :
    ∫ x, |g x * u x| ∂μ ≤
      (eLpNorm g (ENNReal.ofReal b') μ).toReal *
        (eLpNorm u (ENNReal.ofReal b) μ).toReal := by
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal b') (ENNReal.ofReal b) 1 :=
    holderTriple_ofReal_of_inv_add hb hb' hbb'
  have hmul_lp : MemLp (g * u) 1 μ := hg.mul hu
  have hle : eLpNorm (g * u) 1 μ ≤
      eLpNorm g (ENNReal.ofReal b') μ * eLpNorm u (ENNReal.ofReal b) μ :=
    eLpNorm_smul_le_mul_eLpNorm hg.aestronglyMeasurable hu.aestronglyMeasurable
  have htop : eLpNorm g (ENNReal.ofReal b') μ * eLpNorm u (ENNReal.ofReal b) μ ≠ ∞ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top hu.eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul] at htoReal
  have heq : (eLpNorm (g * u) 1 μ).toReal = ∫ x, |g x * u x| ∂μ := by
    have hint_norm := integral_norm_eq_lintegral_eNorm hmul_lp.aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm, ← hint_norm]
    · simp [Real.norm_eq_abs]
    · exact hmul_lp.aestronglyMeasurable
  linarith

private lemma le_min_add_rpow_mul_rpow {y L b : ℝ} (hy : 0 ≤ y) (hL : 0 < L) (hb : 1 < b) :
    y ≤ min y L + L ^ (1 - b) * y ^ b := by
  rcases le_or_gt y L with hle | hgt
  · rw [min_eq_left hle]
    linarith [mul_nonneg (Real.rpow_nonneg hL.le (1 - b)) (Real.rpow_nonneg hy b)]
  · have hy_pos : 0 < y := hL.trans hgt
    have hpow_le : L ^ (b - 1) ≤ y ^ (b - 1) :=
      Real.rpow_le_rpow hL.le hgt.le (sub_nonneg.2 hb.le)
    have hmul1 : 1 ≤ L ^ (1 - b) * y ^ (b - 1) := by
      have hcancel : L ^ (1 - b) * L ^ (b - 1) = 1 := by
        rw [← Real.rpow_add hL, sub_add_sub_cancel, sub_self, Real.rpow_zero]
      calc (1 : ℝ) = L ^ (1 - b) * L ^ (b - 1) := hcancel.symm
        _ ≤ L ^ (1 - b) * y ^ (b - 1) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hL.le _)
    have hmul_y : y ≤ L ^ (1 - b) * y ^ b := by
      have hy_pow : y ^ (b - 1) * y = y ^ b := by
        rw [← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
      calc y = 1 * y := (one_mul y).symm
        _ ≤ (L ^ (1 - b) * y ^ (b - 1)) * y := mul_le_mul_of_nonneg_right hmul1 hy
        _ = L ^ (1 - b) * y ^ b := by rw [mul_assoc, hy_pow]
    linarith [min_eq_right hgt.le]

private lemma exists_truncation_set_eLpNorm_compl_lt {N : ℕ} {b' : ℝ} (hb' : 0 < b')
    {h₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hh₀_meas : Measurable h₀)
    (hh₀ : MemLp h₀ (ENNReal.ofReal b') volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin N))) (K : ℝ),
      MeasurableSet S ∧ volume S < ∞ ∧ 0 < K ∧ (∀ x ∈ S, |h₀ x| ≤ K) ∧
      (eLpNorm (Sᶜ.indicator h₀) (ENNReal.ofReal b') volume).toReal < ε := by
  let Sseq : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦
    Metric.ball 0 (n : ℝ) ∩ {x | |h₀ x| ≤ (n : ℝ)}
  have hS_meas : ∀ n : ℕ, MeasurableSet (Sseq n) := fun n ↦
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le hh₀_meas.norm measurable_const)
  have hdom : Integrable (fun x ↦ |h₀ x| ^ b') volume := by
    simpa only [ENNReal.toReal_ofReal hb'.le, Real.norm_eq_abs] using
      hh₀.integrable_norm_rpow (ENNReal.ofReal_pos.2 hb').ne' ENNReal.ofReal_ne_top
  let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦ |(Sseq n)ᶜ.indicator h₀ x| ^ b'
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    ((hh₀.aestronglyMeasurable.indicator (hS_meas n).compl).norm.aemeasurable.pow_const
      b').aestronglyMeasurable
  have hF_le : ∀ n x, ‖F n x‖ ≤ |h₀ x| ^ b' := fun n x ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (norm_indicator_le_norm_self h₀ x) hb'.le
  have hF_lim : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := fun x ↦ by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (max ‖x‖ |h₀ x|)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hlt_n : max ‖x‖ |h₀ x| < (n : ℝ) := hn₀.trans_le (Nat.cast_le.2 hn)
    have hxS : x ∈ Sseq n :=
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using (le_max_left _ _).trans_lt hlt_n,
        ((le_max_right _ _).trans_lt hlt_n).le⟩
    simp [F, hxS, Real.zero_rpow hb'.ne']
  have hint_lim : Tendsto (fun n ↦ ∫ x, F n x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ |h₀ x| ^ b')
      hF_meas hdom (fun n ↦ .of_forall (hF_le n)) (.of_forall hF_lim)
  have heLp_lim : Tendsto
      (fun n ↦ (eLpNorm ((Sseq n)ᶜ.indicator h₀) (ENNReal.ofReal b') volume).toReal)
      atTop (𝓝 0) := by
    have hrpow :=
      (Real.continuousAt_rpow_const 0 b'⁻¹ (Or.inr (inv_pos.2 hb').le)).tendsto.comp hint_lim
    rw [Real.zero_rpow (inv_pos.2 hb').ne'] at hrpow
    refine hrpow.congr fun n ↦ ?_
    have hlp_ind : MemLp ((Sseq n)ᶜ.indicator h₀) (ENNReal.ofReal b') volume :=
      hh₀.indicator (hS_meas n).compl.nullMeasurableSet
    simp only [Function.comp_apply, F,
      integral_abs_rpow_eq_eLpNorm_toReal_rpow hb' hlp_ind,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hb'.ne', Real.rpow_one]
  obtain ⟨n, hn⟩ := (heLp_lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨Sseq n, (n : ℝ) + 1, hS_meas n,
    (measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top,
    by positivity, fun x hx ↦ hx.2.trans (by linarith), hn⟩

/-- For conjugate exponents `1 < b` and `1 < b'` (`1 / b + 1 / b' = 1`), any `h ∈ L^{b'}(ℝ^N)`,
and any sequence `f` uniformly bounded in `L^b(ℝ^N)` that converges to `0` almost everywhere on
`ℝ^N`, every product `x ↦ h x * f m x` is Bochner integrable on `ℝ^N` and `∫ x, h x * f m x → 0`
as `m → ∞`. -/
theorem tendsto_integral_mul_zero_of_bdd_Lp_ae_zero {N : ℕ}
    {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b') (hbb' : 1 / b + 1 / b' = 1)
    {h : EuclideanSpace ℝ (Fin N) → ℝ} (hh : MemLp h (ENNReal.ofReal b') volume)
    {f : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ m : ℕ, MemLp (f m) (ENNReal.ofReal b) volume ∧
      (eLpNorm (f m) (ENNReal.ofReal b) volume).toReal ≤ M)
    (hf_ae : ∀ᵐ x : EuclideanSpace ℝ (Fin N), Tendsto (fun m ↦ f m x) atTop (𝓝 0)) :
    (∀ m : ℕ, Integrable (fun x ↦ h x * f m x) volume) ∧
    Tendsto (fun m ↦ ∫ x, h x * f m x) atTop (𝓝 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hb'0 : 0 < b' := zero_lt_one.trans hb'
  have hHT : ENNReal.HolderTriple (ENNReal.ofReal b') (ENNReal.ofReal b) 1 :=
    holderTriple_ofReal_of_inv_add hb0 hb'0 hbb'
  rcases hf_bdd with ⟨M, hM⟩
  have hint_all : ∀ m : ℕ, Integrable (fun x ↦ h x * f m x) volume := fun m ↦
    hh.integrable_mul (hM m).1
  refine ⟨hint_all, ?_⟩
  let h₀ : EuclideanSpace ℝ (Fin N) → ℝ := hh.aestronglyMeasurable.mk h
  have hh₀_ae : h =ᵐ[volume] h₀ := hh.aestronglyMeasurable.ae_eq_mk
  have hh₀_meas : Measurable h₀ := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh₀_lp : MemLp h₀ (ENNReal.ofReal b') volume := hh.ae_eq hh₀_ae
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_right M 1)
  have hf_norm_le : ∀ m : ℕ, (eLpNorm (f m) (ENNReal.ofReal b) volume).toReal ≤ M₀ := fun m ↦
    (hM m).2.trans (le_max_left M 1)
  have hf_pow_le : ∀ m : ℕ, ∫ x, |f m x| ^ b ≤ M₀ ^ b := fun m ↦ by
    rw [integral_abs_rpow_eq_eLpNorm_toReal_rpow hb0 (hM m).1]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (hf_norm_le m) hb0.le
  rw [Metric.tendsto_nhds]
  intro η hη
  have hε_pos : 0 < η / (3 * M₀) := div_pos hη (mul_pos (by norm_num) hM₀_pos)
  obtain ⟨S, K, hS_meas, hS_vol, hK_pos, hK_le, hS_compl⟩ :=
    exists_truncation_set_eLpNorm_compl_lt hb'0 hh₀_meas hh₀_lp hε_pos
  have hb1_pos : 0 < b - 1 := sub_pos.2 hb
  have hbase_L_pos : 0 < 3 * K * M₀ ^ b / η := by positivity
  set L : ℝ := (3 * K * M₀ ^ b / η) ^ (1 / (b - 1)) + 1
  have hL_gt : (3 * K * M₀ ^ b / η) ^ (1 / (b - 1)) < L := by dsimp [L]; linarith
  have hL_pos : 0 < L := (Real.rpow_pos_of_pos hbase_L_pos _).trans hL_gt
  have hL_tail : K * L ^ (1 - b) * M₀ ^ b < η / 3 := by
    have hpow_gt : 3 * K * M₀ ^ b / η < L ^ (b - 1) := by
      calc 3 * K * M₀ ^ b / η
          = ((3 * K * M₀ ^ b / η) ^ (1 / (b - 1))) ^ (b - 1) := by
            rw [← Real.rpow_mul hbase_L_pos.le, one_div_mul_cancel hb1_pos.ne', Real.rpow_one]
        _ < L ^ (b - 1) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg hbase_L_pos.le _) hL_gt hb1_pos
    have hinv_lt : L ^ (1 - b) < η / (3 * K * M₀ ^ b) := by
      have heq_neg : L ^ (1 - b) = (L ^ (b - 1))⁻¹ := by
        rw [show 1 - b = -(b - 1) by ring, Real.rpow_neg hL_pos.le]
      rw [heq_neg, ← inv_div]
      exact inv_strictAnti₀ hbase_L_pos hpow_gt
    calc K * L ^ (1 - b) * M₀ ^ b
        < K * (η / (3 * K * M₀ ^ b)) * M₀ ^ b := by
          have hKM_pos : 0 < K * M₀ ^ b := by positivity
          nlinarith
      _ = η / 3 := by
          have hM_pow_ne : M₀ ^ b ≠ 0 := (Real.rpow_pos_of_pos hM₀_pos b).ne'
          field_simp [hK_pos.ne', hM_pow_ne]
  let trunc : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦
    S.indicator (fun x ↦ min |f m x| L) x
  have htrunc_meas : ∀ m : ℕ, AEStronglyMeasurable (trunc m) volume := fun m ↦
    (((hM m).1.aestronglyMeasurable.norm).inf aestronglyMeasurable_const).indicator hS_meas
  have htrunc_dom : Integrable (S.indicator (fun _ : EuclideanSpace ℝ (Fin N) ↦ L)) volume :=
    (integrable_indicator_iff hS_meas).2 (integrableOn_const (C := L) (hs := hS_vol.ne))
  have htrunc_le : ∀ m x, ‖trunc m x‖ ≤ S.indicator (fun _ ↦ L) x := fun m x ↦ by
    by_cases hx : x ∈ S
    · simp only [trunc, indicator_of_mem hx]
      rw [Real.norm_of_nonneg (le_min (abs_nonneg _) hL_pos.le)]
      exact min_le_right _ _
    · simp [trunc, indicator_of_notMem hx]
  have htrunc_ae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ trunc m x) atTop (𝓝 0) := by
    filter_upwards [hf_ae] with x hx
    by_cases hxS : x ∈ S
    · simp only [trunc, indicator_of_mem hxS]
      have hmin := hx.abs.min (tendsto_const_nhds (x := L))
      simpa [min_eq_left hL_pos.le] using hmin
    · simp [trunc, indicator_of_notMem hxS]
  have htrunc_lim : Tendsto (fun m ↦ K * ∫ x, trunc m x) atTop (𝓝 0) := by
    simpa using (tendsto_integral_of_dominated_convergence _ htrunc_meas htrunc_dom
      (fun m ↦ .of_forall (htrunc_le m)) htrunc_ae).const_mul K
  filter_upwards [htrunc_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 3))] with m hm_trunc
  have hint_congr : (∫ x, h x * f m x) = ∫ x, h₀ x * f m x :=
    integral_congr_ae (hh₀_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hh₀_int : Integrable (fun x ↦ |h₀ x * f m x|) volume :=
    (hh₀_lp.integrable_mul (hM m).1).norm
  have hcompl_lp : MemLp (Sᶜ.indicator h₀) (ENNReal.ofReal b') volume :=
    hh₀_lp.indicator hS_meas.compl.nullMeasurableSet
  have hcompl_int : Integrable (fun x ↦ |Sᶜ.indicator h₀ x * f m x|) volume :=
    (hcompl_lp.integrable_mul (hM m).1).norm
  have htrunc_int : Integrable (fun x ↦ K * trunc m x) volume :=
    (htrunc_dom.mono' (htrunc_meas m) (.of_forall (htrunc_le m))).const_mul K
  have hpow_int : Integrable (fun x ↦ K * L ^ (1 - b) * |f m x| ^ b) volume := by
    have hfb : Integrable (fun x ↦ |f m x| ^ b) volume := by
      simpa only [ENNReal.toReal_ofReal hb0.le, Real.norm_eq_abs] using
        (hM m).1.integrable_norm_rpow (ENNReal.ofReal_pos.2 hb0).ne' ENNReal.ofReal_ne_top
    exact hfb.const_mul _
  have hpt : ∀ x, |h₀ x * f m x| ≤
      |Sᶜ.indicator h₀ x * f m x| + K * trunc m x + K * L ^ (1 - b) * |f m x| ^ b := fun x ↦ by
    by_cases hx : x ∈ S
    · have hx_not : x ∉ Sᶜ := by simp [hx]
      simp only [trunc, indicator_of_notMem hx_not, indicator_of_mem hx, zero_mul, abs_zero,
        zero_add, abs_mul]
      have hstep1 : |h₀ x| * |f m x| ≤ K * |f m x| :=
        mul_le_mul_of_nonneg_right (hK_le x hx) (abs_nonneg _)
      have hstep2 := le_min_add_rpow_mul_rpow (abs_nonneg (f m x)) hL_pos hb
      calc |h₀ x| * |f m x|
          ≤ K * |f m x| := hstep1
        _ ≤ K * (min |f m x| L + L ^ (1 - b) * |f m x| ^ b) :=
            mul_le_mul_of_nonneg_left hstep2 hK_pos.le
        _ = K * min |f m x| L + K * L ^ (1 - b) * |f m x| ^ b := by ring
    · have hx_compl : x ∈ Sᶜ := hx
      simp only [trunc, indicator_of_mem hx_compl, indicator_of_notMem hx, mul_zero, add_zero]
      have hnonneg : 0 ≤ K * L ^ (1 - b) * |f m x| ^ b := by positivity
      linarith
  have hcompl_bound : ∫ x, |Sᶜ.indicator h₀ x * f m x| ≤ η / 3 := by
    have hholder := integral_abs_mul_le_eLpNorm_toReal hb0 hb'0 hbb' hcompl_lp (hM m).1
    have hprod_le :
        (eLpNorm (Sᶜ.indicator h₀) (ENNReal.ofReal b') volume).toReal *
          (eLpNorm (f m) (ENNReal.ofReal b) volume).toReal ≤
        (η / (3 * M₀)) * M₀ :=
      mul_le_mul hS_compl.le (hf_norm_le m) ENNReal.toReal_nonneg hε_pos.le
    exact hholder.trans (hprod_le.trans_eq (by field_simp [hM₀_pos.ne']))
  have hpow_bound : ∫ x, (K * L ^ (1 - b) * |f m x| ^ b) ≤ η / 3 := by
    rw [integral_const_mul]
    have hKL_nn : 0 ≤ K * L ^ (1 - b) := by positivity
    exact (mul_le_mul_of_nonneg_left (hf_pow_le m) hKL_nn).trans hL_tail.le
  have h12_int : Integrable (fun x ↦ |Sᶜ.indicator h₀ x * f m x| + K * trunc m x) volume :=
    hcompl_int.add htrunc_int
  have htotal : |∫ x, h₀ x * f m x| ≤
      (∫ x, |Sᶜ.indicator h₀ x * f m x|) + (K * ∫ x, trunc m x) +
        ∫ x, (K * L ^ (1 - b) * |f m x| ^ b) := by
    calc |∫ x, h₀ x * f m x|
        ≤ ∫ x, |h₀ x * f m x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, (|Sᶜ.indicator h₀ x * f m x| + K * trunc m x +
            K * L ^ (1 - b) * |f m x| ^ b) :=
          integral_mono hh₀_int (h12_int.add hpow_int) hpt
      _ = (∫ x, |Sᶜ.indicator h₀ x * f m x|) + (K * ∫ x, trunc m x) +
            ∫ x, (K * L ^ (1 - b) * |f m x| ^ b) := by
          rw [integral_add h12_int hpow_int,
            integral_add hcompl_int htrunc_int, integral_const_mul]
  rw [hint_congr, Real.dist_eq, sub_zero]
  linarith

end Papers.arxiv_1706_00706
