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

import PaperLib.Analysis.SemilinearEllipticSplitting.BrezisLieb
import PaperLib.Analysis.SemilinearEllipticSplitting.LionsVanishing
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Strict Positivity of Nonnegative Choquard Minimizers (`arXiv:1706.00706`, Section 3)

Formalization of strict positivity (`0 < w(x)` a.e. and uniform essential lower bounds on every
ball $B_R(0)$) for nonnegative minimizers $w \in H^1(\mathbb{R}^N)$ of `choquardMinValue N α p q`
in Wanwan Wang, *"Existence and nonexistence of solutions to Choquard equations"*
(`arXiv:1706.00706v1`).

## Main declarations

* `Papers.arxiv_1706_00706.exists_ball_essential_lower_bound_of_nonneg_minimizer`: for any
  nonnegative minimizer $w$ of $M_p$ and radius $R > 0$, there exists $c > 0$ such that
  $c \le w(x)$ almost everywhere on $B_R(0)$, proved via one-sided first variation
  $-\Delta w + w \ge 0$, the exponential gauge $\tilde{w} = e^{x_0} w$, and Moser's weak Harnack
  inequality (`TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value`).
* `Papers.arxiv_1706_00706.ae_pos_of_nonneg_minimizer`: strict a.e. positivity $0 < w(x)$ on
  $\mathbb{R}^N$ for every nonnegative minimizer of $M_p$.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Theorem 1.1 /
  Proposition 3.1 positivity step (lines 218–224, 339–342).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti ContinuousLinearMap Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private def toW1p0Top {N : ℕ} (u : ChoquardH1 N) : W1p0 volume ⊤Ω[N] 2 :=
  ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩

private lemma norm_toW1p0Top_sq {N : ℕ} (u : ChoquardH1 N) :
    ‖toW1p0Top u‖ ^ 2 = choquardH1NormSq u := by
  rw [choquardH1NormSq_eq_norm_sq]
  rfl

private lemma h1Inner_eq_l2_grad_add_val {N : ℕ} (w z : ChoquardH1 N) :
    ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      ⟪W1p.value w, W1p.value z⟫_ℝ + ⟪W1p.gradient w, W1p.gradient z⟫_ℝ := by
  have hadd_sq := norm_add_sq_real (toW1p0Top w) (toW1p0Top z)
  have hwv_sq : ‖toW1p0Top (w + z)‖ ^ 2 =
      ‖W1p.value w + W1p.value z‖ ^ 2 + ‖W1p.gradient w + W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top, W1p.value_add, W1p.gradient_add] using
      W1p0.norm_sq_eq (toW1p0Top (w + z))
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top w)
  have hz_sq : ‖toW1p0Top z‖ ^ 2 = ‖W1p.value z‖ ^ 2 + ‖W1p.gradient z‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top z)
  have hv1 := norm_add_sq_real (W1p.value w) (W1p.value z)
  have hg1 := norm_add_sq_real (W1p.gradient w) (W1p.gradient z)
  have hsum : toW1p0Top (w + z) = toW1p0Top w + toW1p0Top z := rfl
  rw [hsum, hadd_sq, hw_sq, hz_sq] at hwv_sq
  linarith

private lemma norm_toW1p0Top_add_smul_sq {N : ℕ} (w v : ChoquardH1 N) (t : ℝ) :
    ‖toW1p0Top (w + t • v)‖ ^ 2 =
      ‖toW1p0Top w‖ ^ 2 + 2 * t * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t ^ 2 * ‖toW1p0Top v‖ ^ 2 := by
  have h1 : ‖toW1p0Top (w + t • v)‖ ^ 2 =
      ‖W1p.value w + t • W1p.value v‖ ^ 2 + ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 := by
    simpa only [toW1p0Top, W1p.value_add, W1p.value_smul, W1p.gradient_add, W1p.gradient_smul]
      using W1p0.norm_sq_eq (toW1p0Top (w + t • v))
  have hv_sq : ‖W1p.value w + t • W1p.value v‖ ^ 2 =
      ‖W1p.value w‖ ^ 2 + 2 * t * ⟪W1p.value w, W1p.value v⟫_ℝ + t ^ 2 * ‖W1p.value v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hg_sq : ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 =
      ‖W1p.gradient w‖ ^ 2 + 2 * t * ⟪W1p.gradient w, W1p.gradient v⟫_ℝ +
        t ^ 2 * ‖W1p.gradient v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top w)
  have hvv_sq : ‖toW1p0Top v‖ ^ 2 = ‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2 :=
    W1p0.norm_sq_eq (toW1p0Top v)
  calc ‖toW1p0Top (w + t • v)‖ ^ 2
      = ‖W1p.value w + t • W1p.value v‖ ^ 2 + ‖W1p.gradient w + t • W1p.gradient v‖ ^ 2 := h1
    _ = (‖W1p.value w‖ ^ 2 + 2 * t * ⟪W1p.value w, W1p.value v⟫_ℝ + t ^ 2 * ‖W1p.value v‖ ^ 2) +
          (‖W1p.gradient w‖ ^ 2 + 2 * t * ⟪W1p.gradient w, W1p.gradient v⟫_ℝ +
            t ^ 2 * ‖W1p.gradient v‖ ^ 2) := by rw [hv_sq, hg_sq]
    _ = (‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2) +
          2 * t * (⟪W1p.value w, W1p.value v⟫_ℝ + ⟪W1p.gradient w, W1p.gradient v⟫_ℝ) +
          t ^ 2 * (‖W1p.value v‖ ^ 2 + ‖W1p.gradient v‖ ^ 2) := by ring
    _ = ‖toW1p0Top w‖ ^ 2 + 2 * t * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t ^ 2 * ‖toW1p0Top v‖ ^ 2 := by
        linear_combination -hw_sq - t ^ 2 * hvv_sq - 2 * t * h1Inner_eq_l2_grad_add_val w v

private lemma ae_volume_of_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma ae_prod_fst {N : ℕ} {P : ℝ^[N] → Prop} (h : ∀ᵐ x : ℝ^[N], P x) :
    ∀ᵐ z : ℝ^[N] × ℝ^[N] ∂(volume.prod volume), P z.1 :=
  ae_iff.mpr ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).preimage_null
    (ae_iff.mp h))

private lemma ae_prod_snd {N : ℕ} {P : ℝ^[N] → Prop} (h : ∀ᵐ x : ℝ^[N], P x) :
    ∀ᵐ z : ℝ^[N] × ℝ^[N] ∂(volume.prod volume), P z.2 :=
  ae_iff.mpr ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).preimage_null
    (ae_iff.mp h))

private lemma memLp_abs_rpow_of_mul {N : ℕ} {r a : ℝ} (hr0 : 0 < r) (ha0 : 0 < a)
    {g : ℝ^[N] → ℝ} (hg : MemLp g (ENNReal.ofReal (r * a)) volume) :
    MemLp (fun x : ℝ^[N] ↦ |g x| ^ r) (ENNReal.ofReal a) volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |g x| ^ r) volume :=
    (hg.aestronglyMeasurable.norm.aemeasurable.pow_const r).aestronglyMeasurable
  have heq : eLpNorm (fun x : ℝ^[N] ↦ |g x| ^ r) (ENNReal.ofReal a) volume =
      eLpNorm g (ENNReal.ofReal (r * a)) volume ^ r := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr ha0).ne'
        ENNReal.ofReal_ne_top hm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (mul_pos hr0 ha0)).ne'
        ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal (mul_pos hr0 ha0).le,
      ← ENNReal.rpow_mul, show 1 / (r * a) * r = 1 / a by field_simp [hr0.ne', ha0.ne']]
    congr 1; refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_rpow_of_nonneg (abs_nonneg _) hr0.le, ← Real.norm_eq_abs, eNorm_norm,
      ← ENNReal.rpow_mul]
  exact memLp_iff.mpr (heq ▸ ENNReal.rpow_lt_top_of_nonneg hr0.le hg.ne)

private lemma h1Inner_eq_grad_add_val {N : ℕ} (w z : ChoquardH1 N) :
    ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      (∫ x : ℝ^[N], ⟪W1p.gradient w x, W1p.gradient z x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * W1p.value z x) := by
  have h1 := norm_add_sq_real (toW1p0Top w) (toW1p0Top z)
  have hz_sum : ‖toW1p0Top w + toW1p0Top z‖ ^ 2 =
      ‖W1p.value w + W1p.value z‖ ^ 2 + ‖W1p.gradient w + W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top, Submodule.coe_add, W1p.value_add, W1p.gradient_add] using
      W1p0.norm_sq_eq (toW1p0Top w + toW1p0Top z)
  have h2 := norm_add_sq_real (W1p.value w) (W1p.value z)
  have h3 := norm_add_sq_real (W1p.gradient w) (W1p.gradient z)
  have hw_sq : ‖toW1p0Top w‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 := by
    simpa only [toW1p0Top] using W1p0.norm_sq_eq (toW1p0Top w)
  have hz_sq : ‖toW1p0Top z‖ ^ 2 = ‖W1p.value z‖ ^ 2 + ‖W1p.gradient z‖ ^ 2 := by
    simpa only [toW1p0Top] using W1p0.norm_sq_eq (toW1p0Top z)
  have hsp : ⟪toW1p0Top w, toW1p0Top z⟫_ℝ =
      ⟪W1p.gradient w, W1p.gradient z⟫_ℝ + ⟪W1p.value w, W1p.value z⟫_ℝ := by linarith
  rw [hsp, L2.inner_def, W1p.inner_value_eq_setIntegral]
  simp only [Opens.coe_top, setIntegral_univ]

private lemma nonlocal_ge_one_of_add_nonneg {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x)
    {v : ChoquardH1 N} (hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value v x) {t : ℝ} (ht : 0 < t) :
    1 ≤ choquardNonlocalTerm α p q (W1p.value (w + t • v)) := by
  rw [← mem_choquardMinSet_iff.mp hw_mem, choquardNonlocalTerm_eq_bilinearPairing,
    choquardNonlocalTerm_eq_bilinearPairing]
  obtain ⟨a, b, ha, hb, hsum, hpa1, _, hqb1, _⟩ := exists_hls_sobolev_exponents h
  obtain ⟨_, _, hglob_pa⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hpa1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  obtain ⟨_, _, hglob_qb⟩ := exists_global_sobolev_rpow_le
    (isEnergySubcritical_iff.mpr ⟨h.one_le_dim, hqb1, fun _ ↦ by rwa [sobolevCriticalExp_def]⟩)
  obtain ⟨_, _, hls⟩ :=
    exists_choquardBilinearPairing_hls_bound h.alpha_pos h.alpha_lt_dim ha hb hsum
  have hprod : ∀ u : ChoquardH1 N,
      Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
        choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q)
        (volume.prod volume) ∧
      choquardBilinearPairing α (fun y ↦ |W1p.value u y| ^ p) (fun x ↦ |W1p.value u x| ^ q) =
        ∫ z : ℝ^[N] × ℝ^[N], choquardRieszKernel N α (z.1 - z.2) *
          |W1p.value u z.2| ^ p * |W1p.value u z.1| ^ q ∂(volume.prod volume) := fun u ↦ by
    have h1 := hls _ _
      (memLp_abs_rpow_of_mul h.p_pos (zero_lt_one.trans ha) (hglob_pa (toW1p0Top u)).1)
      (memLp_abs_rpow_of_mul h.q_pos (zero_lt_one.trans hb) (hglob_qb (toW1p0Top u)).1)
    exact ⟨h1.1, h1.2.2.1⟩
  rw [(hprod w).2, (hprod (w + t • v)).2]
  have hval_add : (W1p.value (w + t • v) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value w x + t * W1p.value v x := by
    filter_upwards [ae_volume_of_top (W1p.value_add_ae w (t • v)),
      ae_volume_of_top (W1p.value_smul_ae t v)] with x ha hs
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul]
  have hle_pt : ∀ᵐ x : ℝ^[N], |W1p.value w x| ^ p ≤ |W1p.value (w + t • v) x| ^ p ∧
      |W1p.value w x| ^ q ≤ |W1p.value (w + t • v) x| ^ q := by
    filter_upwards [hw_nn, hv_nn, hval_add] with x hwx hvx hadd
    have hnn2 : 0 ≤ W1p.value (w + t • v) x := by rw [hadd]; exact add_nonneg hwx (by positivity)
    have habs : |W1p.value w x| ≤ |W1p.value (w + t • v) x| := by
      rw [abs_of_nonneg hwx, abs_of_nonneg hnn2, hadd]; exact le_add_of_nonneg_right (by positivity)
    exact ⟨Real.rpow_le_rpow (abs_nonneg _) habs h.p_pos.le,
      Real.rpow_le_rpow (abs_nonneg _) habs h.q_pos.le⟩
  refine integral_mono_ae (hprod w).1 (hprod (w + t • v)).1 ?_
  filter_upwards [ae_prod_fst hle_pt, ae_prod_snd hle_pt] with z hz1 hz2
  have := choquardRieszKernel_nonneg h.alpha_pos h.alpha_lt_dim (z.1 - z.2)
  have := hz1.2; have := hz2.1; gcongr

private lemma h1Inner_ofTestFunction_top {N : ℕ} (w : ChoquardH1 N) (ψ : 𝓓(⊤Ω[N], ℝ)) :
    ⟪toW1p0Top w, toW1p0Top (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) ψ)⟫_ℝ =
      (∫ x : ℝ^[N], ⟪W1p.gradient w x, ∇ (ψ : ℝ^[N] → ℝ) x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * (ψ : ℝ^[N] → ℝ) x) := by
  rw [h1Inner_eq_grad_add_val]; congr 1
  · exact integral_congr_ae ((W1p.gradient_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ).mono
      fun _ hx ↦ by dsimp only; rw [hx])
  · exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ).mono
      fun _ hx ↦ by dsimp only; rw [hx])

private lemma h1Pairing_nonneg_of_nonneg_test {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_min : choquardH1NormSq w = choquardMinValue N α p q)
    (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x) (ψ : 𝓓(⊤Ω[N], ℝ))
    (hψ_nn : ∀ x : ℝ^[N], 0 ≤ (ψ : ℝ^[N] → ℝ) x) :
    0 ≤ (∫ x : ℝ^[N], ⟪W1p.gradient w x, ∇ (ψ : ℝ^[N] → ℝ) x⟫_ℝ) +
      (∫ x : ℝ^[N], W1p.value w x * (ψ : ℝ^[N] → ℝ) x) := by
  let v : ChoquardH1 N := W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) ψ
  have hv_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value v x :=
    (W1p.value_ofTestFunctionₗ_top_ae (p := (2 : ℝ≥0∞)) ψ).mono fun x hx ↦ hx ▸ hψ_nn x
  have hnorm_ge : ∀ t : ℝ, 0 < t →
      0 ≤ 2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t * ‖toW1p0Top v‖ ^ 2 := by
    intro t ht; have h1 := choquardMinValue_mul_rpow_le h (w + t • v)
    have hpow1 : (1 : ℝ) ≤ choquardNonlocalTerm α p q (W1p.value (w + t • v)) ^ (2 / (p + q)) := by
      have hexp : 0 ≤ 2 / (p + q) := by have := h.two_lt_add; positivity
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow zero_le_one (nonlocal_ge_one_of_add_nonneg h hw_mem hw_nn hv_nn ht) hexp
    have hMp_le : choquardMinValue N α p q ≤ choquardH1NormSq (w + t • v) := by
      have := mul_le_mul_of_nonneg_left hpow1 (choquardMinValue_pos h).le; linarith
    rw [← hw_min, ← norm_toW1p0Top_sq, ← norm_toW1p0Top_sq, norm_toW1p0Top_add_smul_sq] at hMp_le
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * _) ht
  have hlim : Tendsto (fun t : ℝ ↦ 2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t * ‖toW1p0Top v‖ ^ 2)
      (𝓝[>] 0) (𝓝 (2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ)) := by
    have hc : Continuous fun t : ℝ ↦ 2 * ⟪toW1p0Top w, toW1p0Top v⟫_ℝ + t * ‖toW1p0Top v‖ ^ 2 := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinner_nn : 0 ≤ ⟪toW1p0Top w, toW1p0Top v⟫_ℝ := by
    linarith [ge_of_tendsto hlim
      (eventually_mem_nhdsWithin.mono fun t ht ↦ hnorm_ge t (Set.mem_Ioi.mp ht))]
  rwa [h1Inner_ofTestFunction_top] at hinner_nn

private lemma h1Inner_nonneg_of_posPart_test {N : ℕ} {w : ChoquardH1 N}
    (htest : ∀ ψ : 𝓓(⊤Ω[N], ℝ), (∀ x : ℝ^[N], 0 ≤ (ψ : ℝ^[N] → ℝ) x) →
      0 ≤ (∫ x : ℝ^[N], ⟪W1p.gradient w x, ∇ (ψ : ℝ^[N] → ℝ) x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * (ψ : ℝ^[N] → ℝ) x))
    (φ : 𝓓(⊤Ω[N], ℝ)) :
    0 ≤ ⟪toW1p0Top w, toW1p0Top (W1p.posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
      (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) φ))⟫_ℝ := by
  let uφ := W1p.posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) φ)
  let sb : ℕ → ContDiffBump (0 : ℝ^[N]) := fun j ↦
    ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
      rw [one_div_lt_one_div (by positivity) (by positivity)]; linarith⟩
  have hmoll_lim := W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top
    (phi := sb) tendsto_one_div_add_atTop_nhds_zero_nat uφ
  have hinner_lim : Tendsto (fun j ↦
      ⟪toW1p0Top w, toW1p0Top (W1p.normedBumpL ENNReal.ofNat_ne_top (sb j) uφ)⟫_ℝ)
      atTop (𝓝 ⟪toW1p0Top w, toW1p0Top uφ⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto (toW1p0Top uφ)).comp
      (tendsto_subtype_rng.mpr hmoll_lim)
  refine ge_of_tendsto' hinner_lim fun j ↦ ?_
  let nu : Measure ℝ^[N] := volume.restrict (⊤Ω[N] : Set ℝ^[N])
  let g : ℝ^[N] → ℝ := fun x ↦ max ((φ : ℝ^[N] → ℝ) x) 0
  have hg_cont : Continuous g := φ.contDiff.continuous.max continuous_const
  have hg_cs : HasCompactSupport g := φ.hasCompactSupport.mono fun _ hx h0 ↦ hx (by simp [g, h0])
  have huφ_ae : (W1p.value uφ : ℝ^[N] → ℝ) =ᵐ[nu] g := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) φ)),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤Ω[N]) (p := (2 : ℝ≥0∞)) φ] with x h1 h2
    rw [h1, h2]
  have hg_mem : MemLp g 2 nu := (Lp.memLp (W1p.value uφ)).ae_eq huφ_ae
  have htoLp : hg_mem.toLp g = W1p.value uφ := Lp.ext (hg_mem.coeFn_toLp.trans huφ_ae.symm)
  let ψj : 𝓓(⊤Ω[N], ℝ) := ⟨(sb j).normed nu ⋆[lsmul ℝ ℝ, nu] g,
    (sb j).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((sb j).contDiff_normed (n := (⊤ : ℕ∞))) hg_cont.locallyIntegrable,
    (sb j).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hg_cs, by simp⟩
  have hψj_nn : ∀ x : ℝ^[N], 0 ≤ (ψj : ℝ^[N] → ℝ) x := fun x ↦ by
    change 0 ≤ ((sb j).normed nu ⋆[lsmul ℝ ℝ, nu] g) x; rw [convolution_def]
    exact integral_nonneg fun t ↦ mul_nonneg ((sb j).nonneg_normed t) (le_max_right _ _)
  have hconv_ae : (W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (sb j) uφ) : ℝ^[N] → ℝ) =ᵐ[nu]
      W1p.value (W1p.ofTestFunctionₗ volume ⊤Ω[N] (2 : ℝ≥0∞) ψj) := by
    rw [W1p.value_normedBumpL, ← htoLp]
    exact (normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (sb j) hg_mem).trans
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤Ω[N]) (p := (2 : ℝ≥0∞)) ψj).symm
  rw [W1p.ext_value (Lp.ext hconv_ae), h1Inner_ofTestFunction_top]; exact htest ψj hψj_nn

private lemma h1Inner_nonneg_of_ae_nonneg {N : ℕ} {w : ChoquardH1 N}
    (htest : ∀ ψ : 𝓓(⊤Ω[N], ℝ), (∀ x : ℝ^[N], 0 ≤ (ψ : ℝ^[N] → ℝ) x) →
      0 ≤ (∫ x : ℝ^[N], ⟪W1p.gradient w x, ∇ (ψ : ℝ^[N] → ℝ) x⟫_ℝ) +
        (∫ x : ℝ^[N], W1p.value w x * (ψ : ℝ^[N] → ℝ) x))
    {u : ChoquardH1 N} (hu_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x) :
    0 ≤ ⟪toW1p0Top w, toW1p0Top u⟫_ℝ := by
  let S : Set (ChoquardH1 N) :=
    {z | 0 ≤ ⟪toW1p0Top w, toW1p0Top (W1p.posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top z)⟫_ℝ}
  have hS_closed : IsClosed S := by
    change IsClosed ((fun z : ChoquardH1 N ↦
      ⟪toW1p0Top w, toW1p0Top (W1p.posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top z)⟫_ℝ) ⁻¹' Ici 0)
    exact isClosed_Ici.preimage ((continuous_const (y := toW1p0Top w)).inner
      ((W1p.continuous_posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top).subtype_mk _))
  have hu_in : u ∈ S := closure_minimal
    (by rintro _ ⟨φ, rfl⟩; exact h1Inner_nonneg_of_posPart_test htest φ) hS_closed
    (W1p.denseRange_ofTestFunctionₗ_top (E := ℝ^[N]) (mu := volume) (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top u)
  have hpos_eq : W1p.posPart (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top u = u := by
    refine W1p.ext_value (Lp.ext ?_); rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value u),
      (ae_restrict_iff' isOpen_univ.measurableSet).mpr
        (by filter_upwards [hu_nn] with x hx _; exact hx)] with x hx hnn
    rw [hx, max_eq_left hnn]
  exact hpos_eq ▸ hu_in

private def ballOpen (N : ℕ) (R : ℝ) : Opens ℝ^[N] := ⟨ball (0 : ℝ^[N]) R, isOpen_ball⟩
private def singleZero {N : ℕ} (hN : 3 ≤ N) : ℝ^[N] := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
private def expSigned {N : ℕ} (hN : 3 ≤ N) (s : ℝ) (x : ℝ^[N]) : ℝ :=
  Real.exp (s * ⟪singleZero hN, x⟫_ℝ)
private def expPosSingle {N : ℕ} (hN : 3 ≤ N) : ℝ^[N] → ℝ := expSigned hN 1
private def expNegSingle {N : ℕ} (hN : 3 ≤ N) : ℝ^[N] → ℝ := expSigned hN (-1)

private lemma norm_singleZero {N : ℕ} (hN : 3 ≤ N) : ‖singleZero hN‖ = 1 := by simp [singleZero]

private lemma abs_inner_singleZero_le {N : ℕ} (hN : 3 ≤ N) {R : ℝ} {x : ℝ^[N]}
    (hx : x ∈ (ballOpen N R : Set ℝ^[N])) : |⟪singleZero hN, x⟫_ℝ| ≤ R := by
  have h1 := abs_real_inner_le_norm (singleZero hN) x
  rw [norm_singleZero, one_mul] at h1; exact h1.trans (mem_ball_zero_iff.mp hx).le

private lemma grad_expSigned {N : ℕ} (hN : 3 ≤ N) (s : ℝ) (x : ℝ^[N]) :
    ∇ (expSigned hN s) x = (s * expSigned hN s x) • singleZero hN := by
  have hlin : HasGradientAt (fun y : ℝ^[N] ↦ s * ⟪singleZero hN, y⟫_ℝ) (s • singleZero hN) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (s • innerSL ℝ (singleZero hN)).hasFDerivAt.congr_fderiv ?_
    ext y; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hd := ((Real.hasDerivAt_exp (s * ⟪singleZero hN, x⟫_ℝ)).comp_hasGradientAt
    (g := fun y : ℝ^[N] ↦ s * ⟪singleZero hN, y⟫_ℝ) hlin).gradient
  change ∇ (Real.exp ∘ fun y : ℝ^[N] ↦ s * ⟪singleZero hN, y⟫_ℝ) x =
    (s * Real.exp (s * ⟪singleZero hN, x⟫_ℝ)) • singleZero hN
  simpa only [smul_smul, mul_comm] using hd

private lemma grad_expNegSingle {N : ℕ} (hN : 3 ≤ N) (x : ℝ^[N]) :
    ∇ (expNegSingle hN) x = -(expNegSingle hN x • singleZero hN) := by
  change ∇ (expSigned hN (-1)) x = -(expSigned hN (-1) x • singleZero hN)
  rw [grad_expSigned, neg_one_mul, neg_smul]

private def w1pExpSigned {N : ℕ} (hN : 3 ≤ N) (s : ℝ) (w : ChoquardH1 N) {R : ℝ} :
    W1p volume (ballOpen N R) 2 :=
  have hbound : ∀ x ∈ (ballOpen N R : Set ℝ^[N]),
      Real.exp (s * ⟪singleZero hN, x⟫_ℝ) ≤ Real.exp (|s| * R) := fun x hx ↦ by
    rw [Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_inner_singleZero_le hN hx) (abs_nonneg _))
  W1p.contDiffSMul (expSigned hN s)
    (Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ (singleZero hN)).contDiff))
    (M := max 1 |s| * Real.exp (|s| * R)) (by positivity)
    (fun x hx ↦ by
      rw [expSigned, abs_of_pos (Real.exp_pos _)]
      nlinarith [hbound x hx, le_max_left (1 : ℝ) |s|, Real.exp_pos (|s| * R)])
    (fun x hx ↦ by
      rw [grad_expSigned, expSigned, norm_smul, norm_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_singleZero, mul_one, Real.norm_eq_abs]
      nlinarith [hbound x hx, le_max_right (1 : ℝ) |s|, abs_nonneg s, Real.exp_pos (|s| * R)])
    (W1p.restrictL le_top w)

private def w1pExpPos {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    W1p volume (ballOpen N R) 2 := w1pExpSigned hN 1 w (R := R)

private def w1pExpNeg {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    W1p volume (ballOpen N R) 2 := w1pExpSigned hN (-1) w (R := R)

private lemma w1pExpSigned_val_ae {N : ℕ} (hN : 3 ≤ N) (s : ℝ) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.value (w1pExpSigned hN s w (R := R)) x = expSigned hN s x * W1p.value w x := by
  filter_upwards [W1p.value_contDiffSMul_ae
      (Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ (singleZero hN)).contDiff))
      (M := max 1 |s| * Real.exp (|s| * R)) (by positivity) _ _ (W1p.restrictL le_top w),
    W1p.value_restrictL_ae (le_top : ballOpen N R ≤ ⊤Ω[N]) w] with x h1 h2
  exact h1.trans (by rw [smul_eq_mul, h2]; rfl)

private lemma w1pExpSigned_grad_ae {N : ℕ} (hN : 3 ≤ N) (s : ℝ) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.gradient (w1pExpSigned hN s w (R := R)) x = expSigned hN s x • W1p.gradient w x +
        W1p.value w x • ((s * expSigned hN s x) • singleZero hN) := by
  filter_upwards [W1p.gradient_contDiffSMul_ae
      (Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ (singleZero hN)).contDiff))
      (M := max 1 |s| * Real.exp (|s| * R)) (by positivity) _ _ (W1p.restrictL le_top w),
    W1p.value_restrictL_ae (le_top : ballOpen N R ≤ ⊤Ω[N]) w,
    W1p.gradient_restrictL_ae (le_top : ballOpen N R ≤ ⊤Ω[N]) w] with x h1 h2 h3
  change W1p.gradient (w1pExpSigned hN s w (R := R)) x =
    expSigned hN s x • W1p.gradient (W1p.restrictL le_top w) x +
      W1p.value (W1p.restrictL le_top w) x • ∇ (expSigned hN s) x at h1
  exact h1.trans (by rw [grad_expSigned, h2, h3])

private lemma w1pExpPos_val_ae {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.value (w1pExpPos hN w (R := R)) x = expPosSingle hN x * W1p.value w x :=
  w1pExpSigned_val_ae hN 1 w

private lemma w1pExpPos_grad_ae {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.gradient (w1pExpPos hN w (R := R)) x = expPosSingle hN x • W1p.gradient w x +
        W1p.value w x • (expPosSingle hN x • singleZero hN) := by
  simpa only [w1pExpPos, expPosSingle, one_mul] using w1pExpSigned_grad_ae hN 1 w (R := R)

private lemma w1pExpNeg_val_ae {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.value (w1pExpNeg hN w (R := R)) x = expNegSingle hN x * W1p.value w x :=
  w1pExpSigned_val_ae hN (-1) w

private lemma w1pExpNeg_grad_ae {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N) {R : ℝ} :
    ∀ᵐ x ∂volume.restrict (ballOpen N R),
      W1p.gradient (w1pExpNeg hN w (R := R)) x = expNegSingle hN x • W1p.gradient w x -
        W1p.value w x • (expNegSingle hN x • singleZero hN) :=
  (w1pExpSigned_grad_ae hN (-1) w (R := R)).mono fun x hx ↦ by
    dsimp only [w1pExpNeg, expNegSingle]; rw [sub_eq_add_neg, hx, neg_one_mul, neg_smul, smul_neg]

private lemma w1p_ibp_dir_on_ball {N : ℕ} (e₀ : ℝ^[N]) (Omega : Opens ℝ^[N])
    (w_loc : W1p volume Omega 2) (v : W1p0 volume Omega 2) :
    ∫ x in (Omega : Set ℝ^[N]),
      (W1p.value w_loc x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ +
        ⟪W1p.gradient w_loc x, e₀⟫_ℝ * W1p.value (v : W1p volume Omega 2) x) = 0 := by
  let g_inner : Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N])) :=
    (innerSL ℝ e₀).compLpL (2 : ℝ≥0∞) (volume.restrict (Omega : Set ℝ^[N])) (W1p.gradient w_loc)
  have hg_inner_ae : (g_inner : ℝ^[N] → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ ⟪W1p.gradient w_loc x, e₀⟫_ℝ :=
    ((innerSL ℝ e₀).coeFn_compLpL (W1p.gradient w_loc)).mono fun x hx ↦
      hx.trans ((innerSL_apply_apply ℝ e₀ _).trans (real_inner_comm _ _))
  let G_e0 : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set ℝ^[N])) :=
    ((innerSL ℝ e₀).compLpL (2 : ℝ≥0∞) (volume.restrict (Omega : Set ℝ^[N]))).comp W1p.gradientL
  have hGe0_ae : ∀ z : W1p volume Omega 2, (G_e0 z : ℝ^[N] → ℝ) =ᵐ[volume.restrict Omega]
      fun x ↦ ⟪W1p.gradient z x, e₀⟫_ℝ := fun z ↦ by
    have h1 := (innerSL ℝ e₀).coeFn_compLpL (W1p.gradientL z)
    refine h1.mono fun x hx ↦ ?_
    dsimp only [G_e0, ContinuousLinearMap.comp_apply] at hx ⊢
    rw [hx, innerSL_apply_apply ℝ e₀ _, W1p.gradientL_apply, real_inner_comm]
  let Φ : W1p volume Omega 2 → ℝ := fun z ↦
    ⟪W1p.value w_loc, G_e0 z⟫_ℝ + ⟪g_inner, W1p.valueL z⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    (continuous_const.inner G_e0.continuous).add (continuous_const.inner W1p.valueL.continuous)
  have hΦ_eq : ∀ z : W1p volume Omega 2, Φ z =
      (∫ x in (Omega : Set ℝ^[N]), W1p.value w_loc x * ⟪W1p.gradient z x, e₀⟫_ℝ) +
      (∫ x in (Omega : Set ℝ^[N]), ⟪W1p.gradient w_loc x, e₀⟫_ℝ * W1p.value z x) := fun z ↦ by
    dsimp only [Φ]
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    congr 1
    · refine integral_congr_ae ((hGe0_ae z).mono fun x hx ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hx]
      ring
    · refine integral_congr_ae (hg_inner_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hx, W1p.valueL_apply]
      ring
  have hΦ_zero : (w1p0Submodule volume Omega 2 : Set (W1p volume Omega 2)) ⊆ Φ ⁻¹' {0} := by
    refine w1p0Submodule_subset_of_isClosed (isClosed_singleton.preimage hΦ_cont) fun ψ ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff, hΦ_eq]
    have hA : (∫ x in (Omega : Set ℝ^[N]),
        W1p.value w_loc x * ⟪W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) x, e₀⟫_ℝ) =
        ∫ x in (Omega : Set ℝ^[N]), lineDeriv ℝ (ψ : ℝ^[N] → ℝ) x e₀ * W1p.value w_loc x :=
      integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ).mono fun x hx ↦ by
        dsimp only
        rw [W1p.gradient_ofTestFunctionₗ, hx,
          (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, inner_gradient_left]; ring)
    have hB : (∫ x in (Omega : Set ℝ^[N]),
        ⟪W1p.gradient w_loc x, e₀⟫_ℝ * W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ) x) =
        ∫ x in (Omega : Set ℝ^[N]), (ψ : ℝ^[N] → ℝ) x * ⟪W1p.gradient w_loc x, e₀⟫_ℝ :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega)
        (p := 2) ψ).mono fun _ hx ↦ by dsimp only; rw [hx]; ring)
    obtain ⟨Lψ, hLψ⟩ := ψ.contDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport (by simp)
    have hIBP := W1p.setIntegral_lineDeriv_mul_value_eq_neg (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top w_loc hLψ ψ.hasCompactSupport ψ.tsupport_subset e₀
    rw [hA, hB, hIBP, neg_add_cancel]
  have hv0 : Φ (v : W1p volume Omega 2) = 0 := Set.mem_singleton_iff.mp (hΦ_zero v.2)
  rw [hΦ_eq] at hv0
  have hint1 : Integrable (fun x : ℝ^[N] ↦
      W1p.value w_loc x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ)
      (volume.restrict Omega) :=
    ((Lp.memLp (W1p.value w_loc)).integrable_mul
      (Lp.memLp (G_e0 (v : W1p volume Omega 2)))).congr
      ((hGe0_ae (v : W1p volume Omega 2)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [Pi.mul_apply, hx])
  have hint2 : Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient w_loc x, e₀⟫_ℝ * W1p.value (v : W1p volume Omega 2) x)
      (volume.restrict Omega) :=
    ((Lp.memLp g_inner).integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume Omega 2)))).congr
      (hg_inner_ae.mono fun x hgi ↦ by dsimp only at hgi ⊢; rw [Pi.mul_apply, hgi])
  rw [← integral_add hint1 hint2] at hv0; exact hv0

private lemma expGauge_ibp_on_ball {N : ℕ} (hN : 3 ≤ N) (w : ChoquardH1 N)
    {R : ℝ} (v : W1p0 volume (ballOpen N R) 2) :
    ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
      (W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ +
        W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ -
        W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) = 0 :=
  (integral_congr_ae (((w1pExpNeg_val_ae hN w).and (w1pExpNeg_grad_ae hN w)).mono
    fun _ ⟨hv, hg⟩ ↦ by
      simp only [hv, hg, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, norm_singleZero, one_pow, mul_one]; ring)).trans
    (w1p_ibp_dir_on_ball (singleZero hN) (ballOpen N R) (w1pExpNeg hN w (R := R)) v)

private lemma matrixBilinearForm_smul_one_eq {N : ℕ} (c : ℝ) (u v : ℝ^[N]) :
    TauCeti.PDE.matrixBilinearForm (c • (1 : Matrix (Fin N) (Fin N) ℝ)) u v = c * ⟪u, v⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

private lemma gauge_rhs_integrand_pt {N : ℕ} (hN : 3 ≤ N)
    (w_val u_val v_val exp_val : ℝ) (w_grad u_grad v_grad φ_grad : ℝ^[N])
    (h1 : u_val = exp_val * v_val)
    (hφ2 : φ_grad = -(exp_val • singleZero hN))
    (h2 : u_grad = exp_val • v_grad + v_val • φ_grad) :
    ⟪w_grad, u_grad⟫_ℝ + w_val * u_val =
      exp_val * (⟪w_grad, v_grad⟫_ℝ - v_val * ⟪w_grad, singleZero hN⟫_ℝ + w_val * v_val) := by
  rw [h1, h2, hφ2, smul_neg, inner_add_right, inner_neg_right,
    inner_smul_right, inner_smul_right, inner_smul_right]
  ring

private lemma gauge_rhs_inner_eq {N : ℕ} (hN : 3 ≤ N) {R : ℝ}
    (w u_test : ChoquardH1 N) (v_ext : W1p0 volume ⊤Ω[N] 2)
    (v : W1p0 volume (ballOpen N R) 2) (φ_neg : ℝ^[N] → ℝ)
    (hφ_on_Omega : ∀ x ∈ (ballOpen N R : Set ℝ^[N]),
      φ_neg x = expNegSingle hN x ∧ ∇ φ_neg x = -(expNegSingle hN x • singleZero hN))
    (hvu : (W1p.value u_test : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ φ_neg x * W1p.value (v_ext : ChoquardH1 N) x)
    (hgu : (W1p.gradient u_test : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ φ_neg x • W1p.gradient (v_ext : ChoquardH1 N) x +
        W1p.value (v_ext : ChoquardH1 N) x • ∇ φ_neg x)
    (hv_ext_eq : (W1p.value (v_ext : ChoquardH1 N) : ℝ^[N] → ℝ) =ᵐ[volume]
      (ballOpen N R : Set ℝ^[N]).indicator (W1p.value (v : W1p volume (ballOpen N R) 2)))
    (hg_ext_eq : (W1p.gradient (v_ext : ChoquardH1 N) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      (ballOpen N R : Set ℝ^[N]).indicator (W1p.gradient (v : W1p volume (ballOpen N R) 2))) :
    (∀ᵐ x ∂volume.restrict (ballOpen N R),
      ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x =
        expNegSingle hN x *
          (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
            W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
            W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x)) ∧
    Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x)
      (volume.restrict (ballOpen N R)) ∧
    ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ =
      ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
        (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
          W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
          W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) := by
  have hrhs_in_ae : ∀ᵐ x ∂volume.restrict (ballOpen N R),
      ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x =
        expNegSingle hN x *
          (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
            W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
            W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) := by
    filter_upwards [ae_restrict_of_ae hvu, ae_restrict_of_ae hgu,
      ae_restrict_of_ae hv_ext_eq, ae_restrict_of_ae hg_ext_eq,
      ae_restrict_mem (μ := volume) (ballOpen N R).isOpen.measurableSet] with x h1 h2 hvv hgv hxΩ
    obtain ⟨hφ1, hφ2⟩ := hφ_on_Omega x hxΩ
    have h1' : W1p.value u_test x =
        expNegSingle hN x * W1p.value (v : W1p volume (ballOpen N R) 2) x := by
      rw [h1, hvv, indicator_of_mem hxΩ, hφ1]
    have h2' : W1p.gradient u_test x =
        expNegSingle hN x • W1p.gradient (v : W1p volume (ballOpen N R) 2) x +
          W1p.value (v : W1p volume (ballOpen N R) 2) x • ∇ φ_neg x := by
      rw [h2, hvv, hgv, indicator_of_mem hxΩ, indicator_of_mem hxΩ, hφ1]
    exact gauge_rhs_integrand_pt hN (W1p.value w x) (W1p.value u_test x)
      (W1p.value (v : W1p volume (ballOpen N R) 2) x) (expNegSingle hN x)
      (W1p.gradient w x) (W1p.gradient u_test x) (W1p.gradient (v : W1p volume (ballOpen N R) 2) x)
      (∇ φ_neg x) h1' hφ2 h2'
  have hint_g : Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ) volume := by
    convert MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (W1p.gradient w) (W1p.gradient u_test)
      using 1
    rw [Opens.coe_top, Measure.restrict_univ]
  have hint_v := (W1p.memLp_value w).integrable_mul (W1p.memLp_value u_test)
  have hint_gv : Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x) volume :=
    hint_g.add hint_v
  have hcompl0 : (∫ x in ((ballOpen N R : Set ℝ^[N])ᶜ),
      (⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    have hmemC : ∀ᵐ x ∂volume.restrict ((ballOpen N R : Set ℝ^[N])ᶜ),
        x ∈ (ballOpen N R : Set ℝ^[N])ᶜ :=
      ae_restrict_mem (ballOpen N R).isOpen.measurableSet.compl
    filter_upwards [ae_restrict_of_ae hv_ext_eq, ae_restrict_of_ae hg_ext_eq,
      ae_restrict_of_ae hvu, ae_restrict_of_ae hgu, hmemC] with x hv0 hg0 h1 h2 hxC
    have hvv0 : W1p.value (v_ext : ChoquardH1 N) x = 0 := by
      rw [hv0, indicator_of_notMem hxC]
    have hgv0 : W1p.gradient (v_ext : ChoquardH1 N) x = 0 := by
      rw [hg0, indicator_of_notMem hxC]
    have h10 : W1p.value u_test x = 0 := by
      rw [h1, hvv0, mul_zero]
    have h20 : W1p.gradient u_test x = 0 := by
      rw [h2, hgv0, hvv0, smul_zero, zero_smul, add_zero]
    rw [h10, h20, inner_zero_right, mul_zero, add_zero]; rfl
  refine ⟨hrhs_in_ae, hint_gv.integrableOn, ?_⟩
  calc ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ
      = (∫ x : ℝ^[N], ⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ) +
          (∫ x : ℝ^[N], W1p.value w x * W1p.value u_test x) := h1Inner_eq_grad_add_val w u_test
    _ = ∫ x : ℝ^[N],
          (⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x) :=
        (integral_add hint_g hint_v).symm
    _ = (∫ x in (ballOpen N R : Set ℝ^[N]),
          (⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x)) +
        (∫ x in ((ballOpen N R : Set ℝ^[N])ᶜ),
          (⟪W1p.gradient w x, W1p.gradient u_test x⟫_ℝ + W1p.value w x * W1p.value u_test x)) := by
        rw [← setIntegral_union disjoint_compl_right (ballOpen N R).isOpen.measurableSet.compl
          hint_gv.integrableOn hint_gv.integrableOn, union_compl_self, setIntegral_univ]
    _ = ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
          (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
            W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
            W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) :=
        (congrArg _ hcompl0).trans ((add_zero _).trans (integral_congr_ae hrhs_in_ae))

private lemma gauge_lhs_integrable {N : ℕ} (hN : 3 ≤ N) {R : ℝ}
    (w : ChoquardH1 N) (v : W1p0 volume (ballOpen N R) 2) :
    Integrable (fun x : ℝ^[N] ↦ expNegSingle hN x *
      (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
        W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ))
      (volume.restrict (ballOpen N R)) := by
  let Omega := ballOpen N R; let e₀ := singleZero hN
  have heNeg_cd : ContDiff ℝ (⊤ : ℕ∞) (expNegSingle hN) :=
    Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ e₀).contDiff)
  have hbd : ∀ᵐ x ∂volume.restrict Omega,
      ‖expNegSingle hN x * (⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ +
        W1p.value w x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ)‖ ≤
        Real.exp R * (‖⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ‖ +
          ‖W1p.value w x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ‖) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    have hpos_e : 0 < expNegSingle hN x := Real.exp_pos _
    have hnorm_e : ‖expNegSingle hN x‖ = expNegSingle hN x := Real.norm_of_nonneg hpos_e.le
    have hle : expNegSingle hN x ≤ Real.exp R := by
      dsimp [expNegSingle, expSigned]; rw [Real.exp_le_exp]
      exact (neg_one_mul ⟪singleZero hN, x⟫_ℝ).trans_le
        (neg_le.mp (abs_le.mp (abs_inner_singleZero_le hN hx)).1)
    exact (norm_mul _ _).trans_le ((congrArg (· * _) hnorm_e).trans_le
      (mul_le_mul hle (norm_add_le _ _) (norm_nonneg _) (Real.exp_pos R).le))
  have hgrad_e0 : Integrable (fun x : ℝ^[N] ↦
      W1p.value w x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ)
      (volume.restrict Omega) := by
    let vw_res := W1p.value (W1p.restrictL (le_top : Omega ≤ ⊤Ω[N]) w)
    let gv_e0 := ((innerSL ℝ e₀).compLpL 2 (volume.restrict (Omega : Set ℝ^[N])))
      (W1p.gradient (v : W1p volume Omega 2))
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) vw_res gv_e0).congr ?_
    filter_upwards [W1p.value_restrictL_ae (le_top : Omega ≤ ⊤Ω[N]) w,
      (innerSL ℝ e₀).coeFn_compLpL (W1p.gradient (v : W1p volume Omega 2))] with x h1 h2
    rw [RCLike.inner_apply, conj_trivial, h1, h2, innerSL_apply_apply, real_inner_comm]
    ring
  have hgrad_w : Integrable (fun x : ℝ^[N] ↦
      ⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ)
      (volume.restrict Omega) := by
    let gw_res := W1p.gradient (W1p.restrictL (le_top : Omega ≤ ⊤Ω[N]) w)
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (W1p.gradient (v : W1p volume Omega 2)) gw_res).congr ?_
    filter_upwards [W1p.gradient_restrictL_ae (le_top : Omega ≤ ⊤Ω[N]) w] with x hx
    rw [hx]
  refine ((hgrad_w.norm.add hgrad_e0.norm).const_mul (Real.exp R)).mono' ?_ hbd
  exact ((heNeg_cd.continuous.aestronglyMeasurable).mul
    ((hgrad_w.aestronglyMeasurable).add (hgrad_e0.aestronglyMeasurable)))

private lemma energyFormH1_nonneg_of_gauge_eqs {N : ℕ} (hN : 3 ≤ N) {R : ℝ}
    (a : ℝ^[N] → Matrix (Fin N) (Fin N) ℝ) (w u_test : ChoquardH1 N)
    (v : W1p0 volume (ballOpen N R) 2)
    (hinner_nn : ∀ u : ChoquardH1 N,
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x) → 0 ≤ ⟪toW1p0Top w, toW1p0Top u⟫_ℝ)
    (hu_test_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u_test x)
    (hlhs : TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R))
      (v : W1p volume (ballOpen N R) 2) =
      ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
        (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
          W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ))
    (hrhs : ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ =
      ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
        (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
          W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
          W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x))
    (hint_lhs : Integrable (fun x : ℝ^[N] ↦ expNegSingle hN x *
      (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
        W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ))
      (volume.restrict (ballOpen N R)))
    (hint_rhs : Integrable (fun x : ℝ^[N] ↦ expNegSingle hN x *
      (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
        W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
        W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x))
      (volume.restrict (ballOpen N R))) :
    0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R))
      (v : W1p volume (ballOpen N R) 2) := by
  have hibp := expGauge_ibp_on_ball hN w v
  have hsub_ae : (fun x : ℝ^[N] ↦ expNegSingle hN x *
      (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
        W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ) -
      expNegSingle hN x *
      (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
        W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
        W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x))
      =ᵐ[volume.restrict (ballOpen N R)]
      fun x : ℝ^[N] ↦ expNegSingle hN x *
        (W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ +
          W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ -
          W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) :=
    .of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]
      linear_combination expNegSingle hN x *
        real_inner_comm (W1p.gradient w x) (W1p.gradient (v : W1p volume (ballOpen N R) 2) x)
  have hdiff_eq :
      TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R)) (v : W1p volume (ballOpen N R) 2) -
        ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ = 0 := by
    calc TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R))
          (v : W1p volume (ballOpen N R) 2) - ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ
        = (∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
            (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
              W1p.value w x *
                ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ)) -
          (∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
            (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
              W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
              W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x)) :=
          congrArg₂ (· - ·) hlhs hrhs
      _ = ∫ x in (ballOpen N R : Set ℝ^[N]), (expNegSingle hN x *
            (⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, W1p.gradient w x⟫_ℝ +
              W1p.value w x *
                ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ) -
            expNegSingle hN x *
            (⟪W1p.gradient w x, W1p.gradient (v : W1p volume (ballOpen N R) 2) x⟫_ℝ -
              W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ +
              W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x)) :=
          (integral_sub hint_lhs hint_rhs).symm
      _ = ∫ x in (ballOpen N R : Set ℝ^[N]), expNegSingle hN x *
            (W1p.value w x * ⟪W1p.gradient (v : W1p volume (ballOpen N R) 2) x, singleZero hN⟫_ℝ +
              W1p.value (v : W1p volume (ballOpen N R) 2) x * ⟪W1p.gradient w x, singleZero hN⟫_ℝ -
              W1p.value w x * W1p.value (v : W1p volume (ballOpen N R) 2) x) :=
          integral_congr_ae hsub_ae
      _ = 0 := hibp
  have heq : TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R))
      (v : W1p volume (ballOpen N R) 2) = ⟪toW1p0Top w, toW1p0Top u_test⟫_ℝ :=
    sub_eq_zero.mp hdiff_eq
  rw [heq]
  exact hinner_nn u_test hu_test_nn

private lemma gauge_supersolution_on_ball {N : ℕ} (hN : 3 ≤ N) {w : ChoquardH1 N}
    (hinner_nn : ∀ u : ChoquardH1 N,
      (∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u x) → 0 ≤ ⟪toW1p0Top w, toW1p0Top u⟫_ℝ)
    {R : ℝ} (_hR : 0 < R) :
    let a : ℝ^[N] → Matrix (Fin N) (Fin N) ℝ := fun x ↦ (expNegSingle hN x ^ 2) • 1
    TauCeti.PDE.UniformlyEllipticOn (ballOpen N R : Set ℝ^[N]) a
      (Real.exp (-2 * R)) (Real.exp (2 * R)) ∧
    AEStronglyMeasurable a (volume.restrict (ballOpen N R)) ∧
    (∀ v : W1p0 volume (ballOpen N R) 2,
      (∀ᵐ x ∂volume.restrict (ballOpen N R), 0 ≤ W1p.value (v : W1p volume (ballOpen N R) 2) x) →
        0 ≤ TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R))
          (v : W1p volume (ballOpen N R) 2)) := by
  intro a; let Omega := ballOpen N R; let e₀ := singleZero hN
  have heNeg_cd : ContDiff ℝ (⊤ : ℕ∞) (expNegSingle hN) :=
    Real.contDiff_exp.comp (contDiff_const.mul (innerSL ℝ e₀).contDiff)
  have hell : TauCeti.PDE.UniformlyEllipticOn (Omega : Set ℝ^[N]) a
      (Real.exp (-2 * R)) (Real.exp (2 * R)) := by
    refine TauCeti.PDE.uniformlyEllipticOn_smul_one _ (fun x ↦ expNegSingle hN x ^ 2)
      (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) fun x hx ↦ ?_
    have hb := abs_le.mp (abs_inner_singleZero_le hN hx)
    dsimp [expNegSingle, expSigned]; rw [sq, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    exact ⟨by linarith, by linarith⟩
  have ha_meas : AEStronglyMeasurable a (volume.restrict Omega) :=
    (heNeg_cd.continuous.pow 2).aestronglyMeasurable.smul_const (1 : Matrix (Fin N) (Fin N) ℝ)
  refine ⟨hell, ha_meas, fun v hv_nn ↦ ?_⟩
  let χ : ContDiffBump (0 : ℝ^[N]) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let φ_neg : ℝ^[N] → ℝ := fun x ↦ χ x * expNegSingle hN x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ_neg := χ.contDiff.mul heNeg_cd
  have hφ_cs : HasCompactSupport φ_neg := χ.hasCompactSupport.mul_right
  obtain ⟨M₁, hM₁⟩ := hφ_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hφ_cs.norm
  obtain ⟨M₂, hM₂⟩ := (ContDiff.continuous_gradient hφ_cd
    (by simp)).norm.bddAbove_range_of_hasCompactSupport (hφ_cs.gradient).norm
  let M_neg : ℝ := max (max M₁ M₂) 1
  have hM_neg_nn : 0 ≤ M_neg := zero_le_one.trans (le_max_right _ _)
  have hφ_le : ∀ x ∈ ⊤Ω[N], |φ_neg x| ≤ M_neg := fun x _ ↦
    (hM₁ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hgrad_φ_le : ∀ x ∈ ⊤Ω[N], ‖∇ φ_neg x‖ ≤ M_neg := fun x _ ↦
    (hM₂ ⟨x, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hφ_on_Omega : ∀ x ∈ (Omega : Set ℝ^[N]),
      φ_neg x = expNegSingle hN x ∧ ∇ φ_neg x = -(expNegSingle hN x • e₀) := fun x hx ↦ by
    have hev : φ_neg =ᶠ[𝓝 x] expNegSingle hN := Filter.Eventually.mono
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith : R ≤ R + 1) hx)) fun y hy ↦ by
        dsimp [φ_neg]; rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    exact ⟨hev.self_of_nhds, hev.gradient_eq.trans (grad_expNegSingle hN x)⟩
  let v_ext : W1p0 volume ⊤Ω[N] 2 := W1p0.extendByZeroL (le_top : Omega ≤ ⊤Ω[N]) v
  have hv_ext_eq : (W1p.value (v_ext : ChoquardH1 N) : ℝ^[N] → ℝ) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (W1p.value (v : W1p volume Omega 2)) := by
    rw [W1p0.value_extendByZeroL]; exact ae_volume_of_top
      (coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr le_top) _)
  have hg_ext_eq : (W1p.gradient (v_ext : ChoquardH1 N) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      (Omega : Set ℝ^[N]).indicator (W1p.gradient (v : W1p volume Omega 2)) := by
    rw [W1p0.gradient_extendByZeroL]; exact ae_volume_of_top
      (coeFn_extendByZeroLpₗᵢ ℝ Omega.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr le_top) _)
  let u_test : ChoquardH1 N :=
    W1p.contDiffSMul φ_neg hφ_cd (M := M_neg) hM_neg_nn hφ_le hgrad_φ_le (v_ext : ChoquardH1 N)
  have hu_test_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value u_test x := by
    have hv_ext_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (v_ext : ChoquardH1 N) x := by
      filter_upwards [hv_ext_eq,
        (ae_restrict_iff' Omega.isOpen.measurableSet).mp hv_nn] with x h1 h2
      rw [h1]; by_cases hxΩ : x ∈ (Omega : Set ℝ^[N])
      · rw [indicator_of_mem hxΩ]; exact h2 hxΩ
      · rw [indicator_of_notMem hxΩ]
    filter_upwards [ae_volume_of_top (W1p.value_contDiffSMul_ae hφ_cd hM_neg_nn
      hφ_le hgrad_φ_le (v_ext : ChoquardH1 N)), hv_ext_nn] with x h1 h2
    rw [h1, smul_eq_mul]; exact mul_nonneg (mul_nonneg χ.nonneg (Real.exp_pos _).le) h2
  have hexp1 : ∀ x : ℝ^[N], expNegSingle hN x * expPosSingle hN x = 1 := fun x ↦ by
    dsimp [expNegSingle, expPosSingle, expSigned]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hlhs_ae : ∀ᵐ x ∂volume.restrict Omega, TauCeti.PDE.matrixBilinearForm (a x)
      (W1p.gradient (v : W1p volume Omega 2) x) (W1p.gradient (w1pExpPos hN w (R := R)) x) =
      expNegSingle hN x * (⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ +
        W1p.value w x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ) := by
    refine (w1pExpPos_grad_ae hN w).mono fun x hx ↦ ?_
    dsimp only [a]
    rw [matrixBilinearForm_smul_one_eq, hx, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    change expNegSingle hN x ^ 2 * (expPosSingle hN x *
      ⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ +
      W1p.value w x * (expPosSingle hN x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ)) = _
    generalize ⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ = g1
    generalize ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ = g2
    calc expNegSingle hN x ^ 2 * (expPosSingle hN x * g1 + W1p.value w x * (expPosSingle hN x * g2))
        = (expNegSingle hN x * expPosSingle hN x) * expNegSingle hN x *
            (g1 + W1p.value w x * g2) := by ring
      _ = expNegSingle hN x * (g1 + W1p.value w x * g2) := by rw [hexp1, one_mul]
  have hlhs : TauCeti.PDE.energyFormH1 a 0 0 (w1pExpPos hN w (R := R)) (v : W1p volume Omega 2) =
      ∫ x in (Omega : Set ℝ^[N]), expNegSingle hN x *
        (⟪W1p.gradient (v : W1p volume Omega 2) x, W1p.gradient w x⟫_ℝ +
          W1p.value w x * ⟪W1p.gradient (v : W1p volume Omega 2) x, e₀⟫_ℝ) := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]; exact integral_congr_ae hlhs_ae
  have hvu : (W1p.value u_test : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ φ_neg x * W1p.value (v_ext : ChoquardH1 N) x :=
    (ae_volume_of_top (W1p.value_contDiffSMul_ae hφ_cd hM_neg_nn hφ_le hgrad_φ_le
      (v_ext : ChoquardH1 N))).mono fun _ hx ↦ hx.trans (smul_eq_mul _ _)
  have hgu : (W1p.gradient u_test : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ φ_neg x • W1p.gradient (v_ext : ChoquardH1 N) x +
        W1p.value (v_ext : ChoquardH1 N) x • ∇ φ_neg x :=
    ae_volume_of_top (W1p.gradient_contDiffSMul_ae hφ_cd hM_neg_nn hφ_le hgrad_φ_le
      (v_ext : ChoquardH1 N))
  clear_value a u_test v_ext χ φ_neg M_neg
  obtain ⟨hrhs_in_ae, hint_gv, hrhs⟩ :=
    gauge_rhs_inner_eq hN w u_test v_ext v φ_neg hφ_on_Omega hvu hgu hv_ext_eq hg_ext_eq
  exact energyFormH1_nonneg_of_gauge_eqs hN a w u_test v hinner_nn hu_test_nn
    hlhs hrhs (gauge_lhs_integrable hN w v) (hint_gv.congr hrhs_in_ae)

/-- **Uniform essential lower bound on every ball for nonnegative minimizers.**
Under `IsAdmissibleChoquardExponents N α p q`, for every nonnegative minimizer
$w \in \text{choquardMinSet } N\, \alpha\, p\, q$ with
`choquardH1NormSq w = choquardMinValue N α p q` and every radius $R > 0$, there exists $c > 0$
such that $c \le w(x)$ almost everywhere on $B_R(0)$. -/
theorem exists_ball_essential_lower_bound_of_nonneg_minimizer {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_min : choquardH1NormSq w = choquardMinValue N α p q)
    (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x) (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂volume.restrict (ball (0 : ℝ^[N]) R), c ≤ W1p.value w x := by
  have hN3 := h.three_le_dim; have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have h0 : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
      rw [hw0, W1p.value_zero]; exact ae_volume_of_top (Lp.coeFn_zero ℝ 2 _)
    have h1 := mem_choquardMinSet_iff.mp hw_mem
    rw [choquardNonlocalTerm_congr_ae α p q h0, choquardNonlocalTerm_zero] at h1
    exact zero_ne_one h1
  have hnot_ae0 : ¬ ((W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] 0) := fun hae ↦ hw_ne (by
    refine W1p.ext_value (Lp.ext ?_); rw [W1p.value_zero]
    exact ae_restrict_of_ae (hae.trans (ae_volume_of_top (Lp.coeFn_zero ℝ 2 _)).symm))
  have hex_ball : ∃ R₀ : ℝ, 0 < R₀ ∧
      ¬ ((W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume.restrict (ball (0 : ℝ^[N]) R₀)] 0) := by
    by_contra hall; push Not at hall; refine hnot_ae0 ?_
    filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (ae_restrict_iff' isOpen_ball.measurableSet).mp
      (hall ((k : ℝ) + 1) (by positivity))] with x hx
    obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖; exact hx k (by rw [mem_ball_zero_iff]; linarith)
  obtain ⟨R₀, _, hR₀_ne⟩ := hex_ball
  set R₁ : ℝ := max R R₀; have hR₁ : 0 < R₁ := lt_of_lt_of_le hR (le_max_left R R₀)
  set R_big : ℝ := 8 * √(Fintype.card (Fin N) : ℝ) * R₁ + 1
  have hR_big : 0 < R_big := by positivity
  obtain ⟨hell, ha_meas, hsup⟩ := gauge_supersolution_on_ball hN3 (fun u hu ↦
    h1Inner_nonneg_of_ae_nonneg (h1Pairing_nonneg_of_nonneg_test h hw_mem hw_min hw_nn) hu) hR_big
  obtain ⟨C, hC, hweak⟩ := TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value
    (ι := Fin N) (mu := volume) (lam := Real.exp (-2 * R_big)) (Lam := Real.exp (2 * R_big))
    one_pos (by simp)
  have hball_sub : ball (0 : ℝ^[N]) (8 * √(Fintype.card (Fin N) : ℝ) * R₁) ⊆
      ball (0 : ℝ^[N]) R_big := ball_subset_ball (by dsimp [R_big]; linarith)
  have hw_val := w1pExpPos_val_ae hN3 w (R := R_big)
  have hw_nn_Omega : ∀ᵐ x ∂volume.restrict (ballOpen N R_big),
      0 ≤ W1p.value (w1pExpPos hN3 w (R := R_big)) x :=
    (hw_val.and (ae_restrict_of_ae hw_nn)).mono fun _ ⟨h1, h2⟩ ↦
      h1 ▸ mul_nonneg (Real.exp_pos _).le h2
  obtain ⟨hint_avg, hae_harnack⟩ := hweak hell ha_meas hsup hw_nn_Omega hball_sub
  set w_tilde := w1pExpPos hN3 w (R := R_big)
  have hcard : (1 : ℝ) ≤ √(Fintype.card (Fin N) : ℝ) := Real.one_le_sqrt.2 (by simp; omega)
  have hR₁_sub : ball (0 : ℝ^[N]) R₁ ⊆ ball (0 : ℝ^[N]) R_big :=
    (ball_subset_ball (by nlinarith)).trans hball_sub
  have havg_pos : 0 < ⨍ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y := by
    have hnn_B := ae_restrict_of_ae_restrict_of_subset hR₁_sub hw_nn_Omega
    have hnot0_B :
        ¬ ((W1p.value w_tilde : ℝ^[N] → ℝ) =ᵐ[volume.restrict (ball (0 : ℝ^[N]) R₁)] 0) := by
      intro hae0; refine hR₀_ne ?_
      have hsub0 : ball (0 : ℝ^[N]) R₀ ⊆ ball (0 : ℝ^[N]) R₁ := ball_subset_ball (le_max_right R R₀)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub0 hae0,
        ae_restrict_of_ae_restrict_of_subset (hsub0.trans hR₁_sub) hw_val] with x h1 h2
      rw [h2] at h1; exact (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
    have hint_pos : 0 < ∫ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y := by
      rw [integral_pos_iff_support_of_nonneg_ae hnn_B
        (by simpa only [Real.rpow_one] using hint_avg.integrable), pos_iff_ne_zero]
      intro hsupp; refine hnot0_B ?_; rw [EventuallyEq, ae_iff]
      exact measure_mono_null (fun x hx ↦ Function.mem_support.mpr hx) hsupp
    rw [setAverage_eq, smul_eq_mul]; exact mul_pos (inv_pos.mpr (ENNReal.toReal_pos
      (measure_ball_pos volume (0 : ℝ^[N]) hR₁).ne' measure_ball_lt_top.ne)) hint_pos
  set c : ℝ := ((⨍ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y) / C) * Real.exp (-R₁)
  refine ⟨c, by positivity, ?_⟩
  have hsubR : ball (0 : ℝ^[N]) R ⊆ ball (0 : ℝ^[N]) R₁ := ball_subset_ball (le_max_left R R₀)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubR hae_harnack,
    ae_restrict_of_ae_restrict_of_subset (hsubR.trans hR₁_sub) hw_val,
    ae_restrict_mem isOpen_ball.measurableSet] with x hx1 hx2 hxB
  simp only [Real.rpow_one, inv_one] at hx1; rw [hx2] at hx1
  have hexp_le : expPosSingle hN3 x ≤ Real.exp R₁ := Real.exp_le_exp.mpr
    (by simpa only [one_mul] using (abs_le.mp (abs_inner_singleZero_le hN3 (hsubR hxB))).2)
  have hprod : ((⨍ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y) / C) ≤
      Real.exp R₁ * W1p.value w x := by
    have h1 : (⨍ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y) / C ≤
        expPosSingle hN3 x * W1p.value w x := (div_le_iff₀' hC).mpr hx1
    have hwnn : 0 ≤ W1p.value w x :=
      ((mul_pos_iff.mp (lt_of_lt_of_le (div_pos havg_pos hC) h1)).resolve_right
        fun hneg ↦ not_lt_of_ge (Real.exp_pos _).le hneg.1).2.le
    exact h1.trans (mul_le_mul_of_nonneg_right hexp_le hwnn)
  calc c = (Real.exp (-R₁) * Real.exp R₁) * W1p.value w x -
        Real.exp (-R₁) * (Real.exp R₁ * W1p.value w x -
          (⨍ y in ball (0 : ℝ^[N]) R₁, W1p.value w_tilde y) / C) := by dsimp [c]; ring
    _ ≤ W1p.value w x := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]; nlinarith [Real.exp_pos (-R₁)]

/-- **Strict almost-everywhere positivity of nonnegative minimizers (Proposition 3.1).**
Under `IsAdmissibleChoquardExponents N α p q`, every nonnegative minimizer
$w \in \text{choquardMinSet } N\, \alpha\, p\, q$ with
`choquardH1NormSq w = choquardMinValue N α p q` satisfies
$\forall^{\mathrm{a.e.}}\, x \in \mathbb{R}^N,\; 0 < w(x)$. -/
theorem ae_pos_of_nonneg_minimizer {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) {w : ChoquardH1 N}
    (hw_mem : w ∈ choquardMinSet N α p q) (hw_min : choquardH1NormSq w = choquardMinValue N α p q)
    (hw_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x) :
    ∀ᵐ x : ℝ^[N], 0 < W1p.value w x := by
  choose c hc_pos hc_lb using fun k : ℕ ↦
    exists_ball_essential_lower_bound_of_nonneg_minimizer h hw_mem hw_min hw_nn
      ((k : ℝ) + 1) (by positivity)
  have hall : ∀ᵐ x : ℝ^[N], ∀ k : ℕ, x ∈ ball (0 : ℝ^[N]) ((k : ℝ) + 1) → c k ≤ W1p.value w x :=
    ae_all_iff.mpr fun k ↦ (ae_restrict_iff' isOpen_ball.measurableSet).mp (hc_lb k)
  filter_upwards [hall] with x hx
  obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
  exact (hc_pos k).trans_le (hx k (by rw [mem_ball_zero_iff]; linarith))

end Papers.arxiv_1706_00706
