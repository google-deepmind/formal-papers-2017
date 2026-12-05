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
public import Papers.arxiv_1706_00706.LocalVirial

import Papers.arxiv_1706_00706.NehariIdentity
import Papers.arxiv_1706_00706.PohozaevPowerIBP
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Local Ball Riesz-Power Integrability for Choquard Weak Solutions

This module proves local ball integrability of $|u|^r$, Riesz slices $I_\alpha(x - \cdot) |u|^r$,
lower convolution bounds $I_\alpha * |u|^r \ge \delta_0 > 0$, $L^2_{\mathrm{loc}}$ estimates for
$|u|^{r - 1}$, and joint product-measure integrability of
$I_\alpha(x - y) |u(y)|^r |u(x)|^{s - 1} \|\nabla u(x)\|$ on balls $B_R(0) \times \mathbb{R}^N$
for weak solutions `IsChoquardWeakSol α r s u` satisfying `IsChoquardLocH2 u`.

## Main declarations

* `Papers.arxiv_1706_00706.exists_pos_slice_of_not_ae_zero`: positive-measure bounded slice
  where $|f| \ge c > 0$ for any measurable function not a.e. zero.
* `Papers.arxiv_1706_00706.integrableOn_abs_rpow_ball_of_weakSol`: $|u|^r \in L^1(B_R(0))$ for
  all $R \in \mathbb{R}$.
* `Papers.arxiv_1706_00706.integrable_riesz_slice_on_ball_of_weakSol`: for a.e.
  $x \in B_R(0)$, $y \mapsto I_\alpha(x - y) |u(y)|^r$ is integrable on $\mathbb{R}^N$.
* `Papers.arxiv_1706_00706.integrableOn_abs_rpow_sub_one_mul_norm_gradient_ball_of_weakSol`:
  $|u|^{r - 1} \|\nabla u\| \in L^1(B_R(0))$ for $r > 0, s > 0$.
* `Papers.arxiv_1706_00706.integrable_prod_riesz_ball_gradient_of_weakSol`: product-measure
  integrability of $I_\alpha(x - y) |u(y)|^r |u(x)|^{s - 1} \|\nabla u(x)\| \mathbf{1}_{B_R(0)}(x)$
  used to justify Fubini and dominated convergence in the regularized virial calculation.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Lemma 4.1
  (lines 454–460): local integrability prerequisites for the Pohozaev nonlocal virial Fubini step.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Gradient NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### 1. Positive-measure lower slices, ball power integrability, and Riesz slice integrability -/

section LocalRieszPower

/-- Every a.e. strongly measurable function $f : \mathbb{R}^N \to \mathbb{R}$ that does not vanish
almost everywhere admits a bounded measurable positive-measure set $S \subseteq B_{R_0}(0)$ on
which $|f(x)| \ge c > 0$ almost everywhere. -/
lemma exists_pos_slice_of_not_ae_zero {N : ℕ} {f : ℝ^[N] → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_ne : ¬ (f =ᵐ[volume] 0)) :
    ∃ (R₀ c : ℝ) (S : Set ℝ^[N]), 0 < R₀ ∧ 0 < c ∧ MeasurableSet S ∧
      S ⊆ ball 0 R₀ ∧ 0 < volume S ∧ volume S < (∞ : ℝ≥0∞) ∧
      ∀ᵐ x ∂volume, x ∈ S → c ≤ |f x| := by
  let g : ℝ^[N] → ℝ := hf_meas.aemeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf_meas.aemeasurable.ae_eq_mk
  have hg_meas : Measurable g := hf_meas.aemeasurable.measurable_mk
  have hg_ne : ¬ (g =ᵐ[volume] 0) := fun hg0 ↦ hf_ne (hfg.trans hg0)
  let Sseq : ℕ → Set ℝ^[N] :=
    fun k ↦ ball (0 : ℝ^[N]) ((k : ℝ) + 1) ∩ {x | ((k : ℝ) + 1)⁻¹ ≤ |g x|}
  have hsub : {x : ℝ^[N] | g x ≠ 0} ⊆ ⋃ k : ℕ, Sseq k := by
    intro x hx; obtain ⟨m, hm⟩ := exists_nat_gt |g x|⁻¹
    let k : ℕ := max ⌊‖x‖⌋₊ m
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      have h1 : ‖x‖ < (⌊‖x‖⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
      have h2 : (⌊‖x‖⌋₊ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left ⌊‖x‖⌋₊ m
      linarith
    · change ((k : ℝ) + 1)⁻¹ ≤ |g x|
      have hmk : (m : ℝ) < (k : ℝ) + 1 := by
        have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right ⌊‖x‖⌋₊ m
        linarith
      exact (inv_le_comm₀ (abs_pos.mpr hx) (by positivity)).mp (hm.trans hmk).le
  have hne_zero : volume {x : ℝ^[N] | g x ≠ 0} ≠ 0 := fun hnull ↦
    hg_ne (ae_iff.mpr (by simpa only [Pi.zero_apply, not_not] using hnull))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, volume (Sseq k) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_zero (measure_mono_null hsub (measure_iUnion_null_iff.mpr hall))
  refine ⟨(k : ℝ) + 1, ((k : ℝ) + 1)⁻¹, Sseq k, by positivity, by positivity,
    measurableSet_ball.inter (measurableSet_Ici.preimage (continuous_abs.measurable.comp hg_meas)),
    inter_subset_left, pos_iff_ne_zero.mpr hk,
    (measure_mono inter_subset_left).trans_lt measure_ball_lt_top, ?_⟩
  filter_upwards [hfg] with x hx hxs; rw [hx]; exact hxs.2

private lemma exists_anchor_riesz_integrable {N : ℕ} {α r s : ℝ}
    (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0)) :
    ∃ (R₀ : ℝ) (x₀ : ℝ^[N]), 0 < R₀ ∧ x₀ ∈ ball 0 R₀ ∧
      Integrable (fun y : ℝ^[N] ↦
        choquardRieszKernel N α (x₀ - y) * |W1p.value u y| ^ r) volume := by
  obtain ⟨R₀, c, S, hR₀, hc, _, hS_ball, hS_pos, _, hS_lb⟩ :=
    exists_pos_slice_of_not_ae_zero (aesm_val u) hne
  have hgood : ∀ᵐ x : ℝ^[N], x ∈ S →
      (c ≤ |W1p.value u x| ∧
        Integrable (fun y : ℝ^[N] ↦
          choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r * |W1p.value u x| ^ s) volume) := by
    filter_upwards [hS_lb, (integrable_prod_of_isChoquardWeakSol hα₀ hαN hr hs hu).prod_right_ae]
      with x hlb hsl hxs; exact ⟨hlb hxs, hsl⟩
  obtain ⟨x₀, hx₀S, hcx₀, hint₀⟩ : ∃ x₀ ∈ S,
      c ≤ |W1p.value u x₀| ∧
      Integrable (fun y : ℝ^[N] ↦
        choquardRieszKernel N α (x₀ - y) * |W1p.value u y| ^ r * |W1p.value u x₀| ^ s) volume := by
    by_contra hall; push Not at hall
    exact hS_pos.ne' (measure_mono_null (fun x (hxmem : x ∈ S) ↦ by
      change ¬(x ∈ S → c ≤ |W1p.value u x| ∧
        Integrable (fun y : ℝ^[N] ↦
          choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r * |W1p.value u x| ^ s) volume)
      push Not
      exact ⟨hxmem, hall x hxmem⟩) (ae_iff.mp hgood))
  have hcs_pos : 0 < |W1p.value u x₀| ^ s := Real.rpow_pos_of_pos (hc.trans_le hcx₀) s
  refine ⟨R₀, x₀, hR₀, hS_ball hx₀S,
    (hint₀.div_const (|W1p.value u x₀| ^ s)).congr (.of_forall fun y ↦ ?_)⟩
  dsimp only; rw [mul_div_cancel_right₀ _ hcs_pos.ne']

/-- Local integrability of $|u|^r$ on every open ball $B_R(0)$ for weak solutions
`IsChoquardWeakSol α r s u` with $N \ge 3$, $0 < \alpha < N$, $r > 0$, $s > 0$. -/
lemma integrableOn_abs_rpow_ball_of_weakSol {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u) (R : ℝ) :
    IntegrableOn (fun x : ℝ^[N] ↦ |W1p.value u x| ^ r) (ball 0 R) volume := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.mpr hR]; exact integrableOn_empty
  by_cases hzero : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0
  · refine (integrableOn_zero (μ := volume) (s := ball 0 R)).congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hzero] with x hx; simp [hx, Real.zero_rpow hr.ne']
  obtain ⟨R₀, x₀, hR₀, hx₀, hint₀⟩ := exists_anchor_riesz_integrable hα₀ hαN hr hs hu hzero
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  set B : Set ℝ^[N] := ball (0 : ℝ^[N]) R \ {x₀}
  have hB_ae : ball (0 : ℝ^[N]) R =ᵐ[volume] B := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun x hx ↦ Classical.byContradiction fun hx0 ↦ hx.2 ⟨hx.1, hx0⟩)
      (measure_singleton x₀), ?_⟩
    have hem : B \ ball (0 : ℝ^[N]) R = ∅ := by ext x; simp [B]
    rw [hem, measure_empty]
  set c₀ : ℝ := rieszNormConst N α * (R + R₀) ^ (α - (N : ℝ))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (rieszNormConst_pos hα₀ hαN) (Real.rpow_pos_of_pos (by positivity) _)
  have hf_meas : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ r)
      (volume.restrict B) := by
    simpa only [Real.norm_eq_abs] using
      ((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable.restrict (s := B)
  refine (IntegrableOn.congr_set_ae ?_ hB_ae)
  refine (hint₀.integrableOn.const_mul c₀⁻¹).mono' hf_meas ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.diff (measurableSet_singleton x₀))] with
    y ⟨hyR, hyx₀⟩
  have hdist_pos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx₀))
  have hdist_le : ‖x₀ - y‖ ≤ R + R₀ := by
    rw [mem_ball_zero_iff] at hx₀ hyR
    calc ‖x₀ - y‖ ≤ ‖x₀‖ + ‖y‖ := norm_sub_le x₀ y
      _ ≤ R + R₀ := by linarith
  have hker_lb : c₀ ≤ choquardRieszKernel N α (x₀ - y) := by
    rw [choquardRieszKernel_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hdist_pos hdist_le (by linarith))
      (rieszNormConst_nonneg hα₀ hαN)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    inv_mul_eq_div, le_div_iff₀' hc₀_pos]
  exact mul_le_mul_of_nonneg_right hker_lb (Real.rpow_nonneg (abs_nonneg _) _)

/-- For a nontrivial weak solution `IsChoquardWeakSol α r s u` ($N \ge 3$, $0 < \alpha < N$,
$r, s > 0$) and every $R \in \mathbb{R}$, the Riesz slice
$y \mapsto I_\alpha(x - y) |u(y)|^r$ is integrable on $\mathbb{R}^N$ for almost every
$x \in B_R(0)$. -/
lemma integrable_riesz_slice_on_ball_of_weakSol {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0)) (R : ℝ) :
    ∀ᵐ x : ℝ^[N], x ∈ ball 0 R →
      Integrable (fun y : ℝ^[N] ↦ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r)
        volume := by
  rcases le_or_gt R 0 with hR | hR
  · exact .of_forall fun x hx ↦ by simp [ball_eq_empty.mpr hR] at hx
  obtain ⟨R₀', x₀, hR₀', hx₀, hint₀⟩ := exists_anchor_riesz_integrable hα₀ hαN hr hs hu hne
  have hNpos : 0 < N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  let R₁ : ℝ := 2 * R + R₀' + 1
  have hint_ball1 : IntegrableOn (fun y : ℝ^[N] ↦ |W1p.value u y| ^ r) (ball 0 R₁) volume :=
    integrableOn_abs_rpow_ball_of_weakSol hN hα₀ hαN hr hs hu R₁
  let F : ℝ^[N] × ℝ^[N] → ℝ := fun z ↦
    (ball (0 : ℝ^[N]) R).indicator
      (fun x ↦ choquardRieszKernel N α (x - z.2) * |W1p.value u z.2| ^ r) z.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((measurable_rieszKernel_sub N α).aestronglyMeasurable.mul
      ((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable.comp_snd).indicator
      (measurableSet_ball.preimage measurable_fst))
  have hF_int : Integrable F (volume.prod volume) := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let G₁ : ℝ^[N] × ℝ^[N] → ℝ≥0∞ := fun z ↦
      (ball (0 : ℝ^[N]) R ×ˢ ball (0 : ℝ^[N]) R₁).indicator (fun w ↦
        ENNReal.ofReal (rieszNormConst N α) * ‖w.1 - w.2‖ₑ ^ (α - (N : ℝ)) *
          ENNReal.ofReal (|W1p.value u w.2| ^ r)) z
    let G₂ : ℝ^[N] × ℝ^[N] → ℝ≥0∞ := fun z ↦
      (ball (0 : ℝ^[N]) R).indicator (fun _ ↦ ENNReal.ofReal (2 ^ ((N : ℝ) - α))) z.1 *
        ‖choquardRieszKernel N α (x₀ - z.2) * |W1p.value u z.2| ^ r‖ₑ
    have hG1_meas : AEMeasurable G₁ (volume.prod volume) :=
      ((measurable_const.mul
        (((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _)).aemeasurable.mul
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((aesm_val u).norm.aemeasurable.pow_const r).comp_snd)).indicator
        (measurableSet_ball.prod measurableSet_ball)
    have hle_sum : ∀ z : ℝ^[N] × ℝ^[N], ‖F z‖ₑ ≤ G₁ z + G₂ z := by
      intro z; dsimp only [F, G₁, G₂]
      by_cases hxB : z.1 ∈ ball (0 : ℝ^[N]) R
      · rw [indicator_of_mem hxB]
        by_cases hy : z.2 ∈ ball (0 : ℝ^[N]) R₁
        · rw [indicator_of_mem (mk_mem_prod hxB hy)]
          refine le_add_of_le_of_nonneg ?_ bot_le
          have hnn : 0 ≤ choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r :=
            mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) (Real.rpow_nonneg (abs_nonneg _) _)
          rw [Real.eNorm_of_nonneg hnn, choquardRieszKernel_def,
            ENNReal.ofReal_mul (mul_nonneg (rieszNormConst_nonneg hα₀ hαN)
              (Real.rpow_nonneg (norm_nonneg _) _)),
            ENNReal.ofReal_mul (rieszNormConst_nonneg hα₀ hαN)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ bot_le) bot_le
          by_cases hzz : z.1 = z.2
          · simp [hzz, Real.zero_rpow (by linarith : α - (N : ℝ) ≠ 0)]
          · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzz))]
        · rw [indicator_of_notMem (fun h : z.1 ∈ ball 0 R ∧ z.2 ∈ ball 0 R₁ ↦ hy h.2),
            zero_add, indicator_of_mem hxB]
          have hx_norm : ‖z.1‖ < R := mem_ball_zero_iff.mp hxB
          have hx₀_norm : ‖x₀‖ < R₀' := mem_ball_zero_iff.mp hx₀
          have hy_norm : 2 * R + R₀' + 1 ≤ ‖z.2‖ := by simpa [mem_ball_zero_iff, R₁] using hy
          have hsub_le : ‖z.2‖ - ‖z.1‖ ≤ ‖z.1 - z.2‖ := by
            have htri := norm_add_le (z.2 - z.1) z.1
            simp only [sub_add_cancel] at htri; rw [norm_sub_rev] at htri; linarith
          have hdist1 : 0 < ‖z.1 - z.2‖ := by linarith
          have hdist2 : ‖x₀ - z.2‖ ≤ 2 * ‖z.1 - z.2‖ := by
            have := norm_sub_le x₀ z.2; linarith
          have hdist_x₀ : 0 < ‖x₀ - z.2‖ := by
            have htri := norm_add_le (z.2 - x₀) x₀
            simp only [sub_add_cancel] at htri; rw [norm_sub_rev] at htri; linarith
          have hker_le : choquardRieszKernel N α (z.1 - z.2) ≤
              2 ^ ((N : ℝ) - α) * choquardRieszKernel N α (x₀ - z.2) := by
            rw [choquardRieszKernel_def, choquardRieszKernel_def]
            have hle1 : (2 * ‖z.1 - z.2‖) ^ (α - (N : ℝ)) ≤ ‖x₀ - z.2‖ ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hdist_x₀ hdist2 (by linarith)
            rw [Real.mul_rpow zero_le_two hdist1.le] at hle1
            have h2eq : (2 : ℝ) ^ (α - (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) - α) = 1 := by
              rw [← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero 2
            have hpow : ‖z.1 - z.2‖ ^ (α - (N : ℝ)) ≤
                2 ^ ((N : ℝ) - α) * ‖x₀ - z.2‖ ^ (α - (N : ℝ)) := by
              calc _ = 2 ^ ((N : ℝ) - α) * (2 ^ (α - (N : ℝ)) * ‖z.1 - z.2‖ ^ (α - (N : ℝ))) := by
                    linear_combination (‖z.1 - z.2‖ ^ (α - (N : ℝ))) * h2eq.symm
                _ ≤ 2 ^ ((N : ℝ) - α) * ‖x₀ - z.2‖ ^ (α - (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left hle1 (by positivity)
            calc _ ≤ rieszNormConst N α * (2 ^ ((N : ℝ) - α) * ‖x₀ - z.2‖ ^ (α - (N : ℝ))) :=
                  mul_le_mul_of_nonneg_left hpow (rieszNormConst_nonneg hα₀ hαN)
              _ = 2 ^ ((N : ℝ) - α) * (rieszNormConst N α * ‖x₀ - z.2‖ ^ (α - (N : ℝ))) := by ring
          have hnn1 : 0 ≤ choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r :=
            mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) (Real.rpow_nonneg (abs_nonneg _) _)
          have hnn2 : 0 ≤ choquardRieszKernel N α (x₀ - z.2) * |W1p.value u z.2| ^ r :=
            mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) (Real.rpow_nonneg (abs_nonneg _) _)
          rw [Real.eNorm_of_nonneg hnn1, Real.eNorm_of_nonneg hnn2,
            ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hker_le (Real.rpow_nonneg (abs_nonneg _) _))
      · simp [hxB]
    have hG1_lt : (∫⁻ z : ℝ^[N] × ℝ^[N], G₁ z ∂(volume.prod volume)) < (∞ : ℝ≥0∞) := by
      rw [lintegral_prod_symm _ hG1_meas]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
      set κ : ℝ := α / (N : ℝ)
      have hκ0 : 0 < κ := div_pos hα₀ hN_pos
      have hκ1 : κ ≤ 1 := (div_le_one hN_pos).mpr hαN.le
      have hexp : (finrank ℝ ℝ^[N] : ℝ) * (κ - 1) = α - (N : ℝ) := by
        rw [finrank_euclideanSpace_fin]; dsimp only [κ]; field_simp [hN_pos.ne']
      let vol1 : ℝ := volume.real (ball (0 : ℝ^[N]) 1)
      let C_B : ℝ≥0∞ := ENNReal.ofReal (rieszNormConst N α) *
        (ENNReal.ofReal (κ⁻¹ * vol1 ^ (1 - κ)) * volume (ball (0 : ℝ^[N]) R) ^ κ)
      have hC_B_ne : C_B ≠ (∞ : ℝ≥0∞) :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg hκ0.le measure_ball_lt_top.ne))
      have hinner_le : ∀ y : ℝ^[N], (∫⁻ x : ℝ^[N], G₁ (x, y)) ≤
          (ball (0 : ℝ^[N]) R₁).indicator
            (fun z ↦ C_B * ENNReal.ofReal (|W1p.value u z| ^ r)) y := by
        intro y
        by_cases hy : y ∈ ball (0 : ℝ^[N]) R₁
        · rw [indicator_of_mem hy]
          have hrew : (fun x : ℝ^[N] ↦ G₁ (x, y)) = (ball (0 : ℝ^[N]) R).indicator (fun x ↦
              (ENNReal.ofReal (rieszNormConst N α) * ENNReal.ofReal (|W1p.value u y| ^ r)) *
                ‖x - y‖ₑ ^ (α - (N : ℝ))) := by
            funext x; dsimp only [G₁]
            by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
            · rw [indicator_of_mem (mk_mem_prod hxB hy), indicator_of_mem hxB]; ring
            · rw [indicator_of_notMem (fun h : x ∈ ball 0 R ∧ y ∈ ball 0 R₁ ↦ hxB h.1),
                indicator_of_notMem hxB]
          rw [hrew, lintegral_indicator measurableSet_ball,
            lintegral_const_mul'
              (ENNReal.ofReal (rieszNormConst N α) * ENNReal.ofReal (|W1p.value u y| ^ r)) _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
          have hsymm : (∫⁻ a in ball (0 : ℝ^[N]) R, ‖a - y‖ₑ ^ (α - (N : ℝ))) =
              ∫⁻ z in ball (0 : ℝ^[N]) R, ‖y - z‖ₑ ^ (α - (N : ℝ)) :=
            setLIntegral_congr_fun measurableSet_ball (fun a _ ↦ by rw [eNorm_sub_rev])
          have hker_b := TauCeti.setLIntegral_enorm_sub_rpow_le (μ := volume) hκ0 hκ1
            (measurableSet_ball (x := (0 : ℝ^[N])) (ε := R)) y
          rw [hexp] at hker_b
          calc (ENNReal.ofReal (rieszNormConst N α) * ENNReal.ofReal (|W1p.value u y| ^ r)) *
                  (∫⁻ a in ball (0 : ℝ^[N]) R, ‖a - y‖ₑ ^ (α - (N : ℝ)))
              = (ENNReal.ofReal (rieszNormConst N α) * ENNReal.ofReal (|W1p.value u y| ^ r)) *
                  (∫⁻ z in ball (0 : ℝ^[N]) R, ‖y - z‖ₑ ^ (α - (N : ℝ))) := by rw [hsymm]
            _ ≤ (ENNReal.ofReal (rieszNormConst N α) * ENNReal.ofReal (|W1p.value u y| ^ r)) *
                  (ENNReal.ofReal (κ⁻¹ * vol1 ^ (1 - κ)) * volume (ball (0 : ℝ^[N]) R) ^ κ) :=
                mul_le_mul_of_nonneg_left hker_b bot_le
            _ = C_B * ENNReal.ofReal (|W1p.value u y| ^ r) := by dsimp only [C_B]; ring
        · rw [indicator_of_notMem hy]
          have h0 : ∀ x : ℝ^[N], G₁ (x, y) = 0 := fun x ↦ by
            dsimp only [G₁]
            rw [indicator_of_notMem (fun h : x ∈ ball 0 R ∧ y ∈ ball 0 R₁ ↦ hy h.2)]
          simp [h0]
      calc (∫⁻ y : ℝ^[N], ∫⁻ x : ℝ^[N], G₁ (x, y))
          ≤ ∫⁻ y : ℝ^[N], (ball (0 : ℝ^[N]) R₁).indicator
              (fun z ↦ C_B * ENNReal.ofReal (|W1p.value u z| ^ r)) y := lintegral_mono hinner_le
        _ = C_B * ∫⁻ y in ball (0 : ℝ^[N]) R₁, ENNReal.ofReal (|W1p.value u y| ^ r) := by
            rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' C_B _ hC_B_ne]
        _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC_B_ne)
              ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
                Real.rpow_nonneg (abs_nonneg _) _)).mp hint_ball1.hasFiniteIntegral)
    have hG2_lt : (∫⁻ z : ℝ^[N] × ℝ^[N], G₂ z ∂(volume.prod volume)) < (∞ : ℝ≥0∞) := by
      rw [lintegral_prod_mul (measurable_const.indicator measurableSet_ball).aemeasurable
        hint₀.aestronglyMeasurable.eNorm,
        lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
        hint₀.hasFiniteIntegral
    calc (∫⁻ z : ℝ^[N] × ℝ^[N], ‖F z‖ₑ ∂(volume.prod volume))
        ≤ ∫⁻ z : ℝ^[N] × ℝ^[N], G₁ z + G₂ z ∂(volume.prod volume) := lintegral_mono hle_sum
      _ = (∫⁻ z : ℝ^[N] × ℝ^[N], G₁ z ∂(volume.prod volume)) +
            ∫⁻ z : ℝ^[N] × ℝ^[N], G₂ z ∂(volume.prod volume) := lintegral_add_left' hG1_meas _
      _ < (∞ : ℝ≥0∞) := ENNReal.add_lt_top.mpr ⟨hG1_lt, hG2_lt⟩
  filter_upwards [hF_int.prod_right_ae] with x hx hxB
  refine hx.congr (.of_forall fun y ↦ ?_); dsimp only [F]; rw [indicator_of_mem hxB]

end LocalRieszPower

/-! ### 2. Lower convolution bounds, local $L^2$ control of $|u|^{r-1}$, and Fubini integrability -/

section BallGradientIntegrability

private lemma exists_conv_lower_bound_ball {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0)) (R : ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᵐ x : ℝ^[N], x ∈ ball 0 R →
      δ₀ ≤ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨1, zero_lt_one, .of_forall fun x hx ↦ by simp [ball_eq_empty.mpr hR] at hx⟩
  obtain ⟨R₀, c, S, hR₀, hc, hS_meas, hS_ball, hS_pos, _, hS_lb⟩ :=
    exists_pos_slice_of_not_ae_zero (aesm_val u) hne
  have hae_slice := integrable_riesz_slice_on_ball_of_weakSol hN hα₀ hαN hr hs hu hne R
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial ℝ^[N] := inferInstance
  set δ₀ : ℝ := rieszNormConst N α * (R + R₀) ^ (α - (N : ℝ)) * c ^ r * volume.real S
  have hδ₀_pos : 0 < δ₀ := mul_pos (mul_pos (mul_pos (rieszNormConst_pos hα₀ hαN)
    (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos hc r))
    (ENNReal.toReal_pos hS_pos.ne' ((measure_mono hS_ball).trans_lt measure_ball_lt_top).ne)
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  filter_upwards [hae_slice] with x hxsl hxB
  rw [choquardRieszConv_def]
  set S' : Set ℝ^[N] := S \ {x}
  have hS'_meas : MeasurableSet S' := hS_meas.diff (measurableSet_singleton x)
  have hpt_lb : ∀ᵐ y ∂(volume.restrict S'),
      rieszNormConst N α * (R + R₀) ^ (α - (N : ℝ)) * c ^ r ≤
        choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r := by
    filter_upwards [ae_restrict_of_ae hS_lb, ae_restrict_mem hS'_meas] with y hlb ⟨hyS, hyx⟩
    have hdist_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
    have hdist_le : ‖x - y‖ ≤ R + R₀ := by
      have hxR : ‖x‖ < R := mem_ball_zero_iff.mp hxB
      have hyR₀ : ‖y‖ < R₀ := mem_ball_zero_iff.mp (hS_ball hyS)
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ R + R₀ := by linarith
    have hker : rieszNormConst N α * (R + R₀) ^ (α - (N : ℝ)) ≤
        choquardRieszKernel N α (x - y) := by
      rw [choquardRieszKernel_def]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hdist_pos hdist_le (by linarith))
        (rieszNormConst_nonneg hα₀ hαN)
    exact mul_le_mul hker (Real.rpow_le_rpow hc.le (hlb hyS) (by positivity))
      (by positivity) (choquardRieszKernel_nonneg hα₀ hαN _)
  have hfin_S' : volume S' ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono (sdiff_subset.trans hS_ball)).trans_lt measure_ball_lt_top).ne
  calc δ₀ = ∫ _ in S', rieszNormConst N α * (R + R₀) ^ (α - (N : ℝ)) * c ^ r := by
        dsimp only [δ₀]
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        congr 1; simp only [Measure.real, S', measure_sdiff_null (measure_singleton x)]
    _ ≤ ∫ y in S', choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r :=
        integral_mono_ae (integrableOn_const hfin_S') ((hxsl hxB).integrableOn) hpt_lb
    _ ≤ ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r :=
        setIntegral_le_integral (hxsl hxB) (.of_forall fun y ↦
          mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _) (Real.rpow_nonneg (abs_nonneg _) _))

private lemma memLp_abs_rpow_sub_one_ball_of_weakSol {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u) (hu2 : IsChoquardLocH2 u) (R : ℝ) :
    MemLp (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (r - 1)) 2 (volume.restrict (ball 0 R)) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [ball_eq_empty.mpr hR, Measure.restrict_empty]
    exact memLp_iff.mpr (by simp [eLpNorm_measure_zero])
  have : IsFiniteMeasure (volume.restrict (ball (0 : ℝ^[N]) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  by_cases hr1 : r = 1
  · subst hr1
    exact (memLp_const (1 : ℝ)).ae_eq (.of_forall fun _ ↦ by simp)
  have hf_meas : AEStronglyMeasurable (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (r - 1))
      (volume.restrict (ball 0 R)) := by
    simpa only [Real.norm_eq_abs] using
      ((aesm_val u).norm.aemeasurable.pow_const (r - 1)).aestronglyMeasurable.restrict
        (s := ball 0 R)
  by_cases hzero : (W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0
  · refine (memLp_const (0 : ℝ)).ae_eq ?_
    filter_upwards [ae_restrict_of_ae hzero] with x hx
    simp [hx, Real.zero_rpow (sub_ne_zero.mpr hr1)]
  obtain ⟨δ₀, hδ₀_pos, hconv_s⟩ :=
    exists_conv_lower_bound_ball hN hα₀ hαN (by positivity) (by positivity)
      (isChoquardWeakSol_comm.mp hu) hzero R
  have hmem_nl := (memLp_rieszConv_rpow_ball_of_locH2 hα₀ hαN (by positivity) (by positivity)
    (isChoquardWeakSol_comm.mp hu) hu2 R).1
  refine MemLp.of_le (hmem_nl.const_mul δ₀⁻¹) hf_meas ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).mpr hconv_s] with x hcs
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
    abs_of_pos (inv_pos.mpr hδ₀_pos), le_inv_mul_iff₀ hδ₀_pos]
  calc δ₀ * |W1p.value u x| ^ (r - 1)
      ≤ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ s) x * |W1p.value u x| ^ (r - 1) :=
        mul_le_mul_of_nonneg_right hcs (Real.rpow_nonneg (abs_nonneg _) _)
    _ = |choquardRieszConv α (fun y ↦ |W1p.value u y| ^ s) x *
          |W1p.value u x| ^ (r - 2) * W1p.value u x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hδ₀_pos.le.trans hcs),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
          abs_rpow_sub_two_mul_abs _ r hr1]

/-- Local integrability of $|u|^{r - 1} \|\nabla u\|$ on every ball $B_R(0)$ for weak
solutions `IsChoquardWeakSol α r s u` satisfying `IsChoquardLocH2 u` with $r, s > 0$. -/
lemma integrableOn_abs_rpow_sub_one_mul_norm_gradient_ball_of_weakSol {N : ℕ}
    {α r s : ℝ} (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u) (hu2 : IsChoquardLocH2 u) (R : ℝ) :
    IntegrableOn (fun x : ℝ^[N] ↦ |W1p.value u x| ^ (r - 1) * ‖W1p.gradient u x‖)
      (ball 0 R) volume :=
  (memLp_abs_rpow_sub_one_ball_of_weakSol hN hα₀ hαN hr hs hu hu2 R).integrable_mul
    (((memLp_grad u).restrict (ball 0 R)).norm)

/-- Product-measure integrability on $\mathbb{R}^N \times \mathbb{R}^N$ of
$(x, y) \mapsto I_\alpha(x - y) |u(y)|^r |u(x)|^{s - 1} \|\nabla u(x)\| \mathbf{1}_{B_R(0)}(x)$
for nontrivial weak solutions `IsChoquardWeakSol α r s u` satisfying `IsChoquardLocH2 u` with
$r, s > 0$. -/
lemma integrable_prod_riesz_ball_gradient_of_weakSol {N : ℕ} {α r s : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α) (hαN : α < (N : ℝ)) (hr : 0 < r) (hs : 0 < s)
    {u : ChoquardH1 N} (hu : IsChoquardWeakSol α r s u) (hu2 : IsChoquardLocH2 u)
    (hne : ¬ ((W1p.value u : ℝ^[N] → ℝ) =ᵐ[volume] 0)) (R : ℝ) :
    Integrable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r *
        (|W1p.value u z.1| ^ (s - 1) * ‖W1p.gradient u z.1‖ *
          (ball (0 : ℝ^[N]) R).indicator 1 z.1)) (volume.prod volume) := by
  have hprod_meas : AEStronglyMeasurable (fun z : ℝ^[N] × ℝ^[N] ↦
      choquardRieszKernel N α (z.1 - z.2) * |W1p.value u z.2| ^ r *
        (|W1p.value u z.1| ^ (s - 1) * ‖W1p.gradient u z.1‖ *
          (ball (0 : ℝ^[N]) R).indicator 1 z.1)) (volume.prod volume) :=
    (((measurable_rieszKernel_sub N α).aestronglyMeasurable.mul
      ((aesm_val u).norm.aemeasurable.pow_const r).aestronglyMeasurable.comp_snd).mul
      ((((aesm_val u).norm.aemeasurable.pow_const (s - 1)).aestronglyMeasurable.mul
        (aesm_grad u).norm).mul
        (measurable_const.indicator measurableSet_ball).aestronglyMeasurable).comp_fst)
  rw [integrable_prod_iff hprod_meas]
  have hae_slice := integrable_riesz_slice_on_ball_of_weakSol hN hα₀ hαN (by positivity)
    (by positivity) hu hne R
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_slice] with x hx
    by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
    · exact (hx hxB).mul_const _
    · simp [hxB]
  · have hm0 := (memLp_rieszConv_rpow_ball_of_locH2 hα₀ hαN (by positivity) (by positivity)
      hu hu2 R).1
    have hint_raw : IntegrableOn (fun x : ℝ^[N] ↦
        ‖choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x *
          |W1p.value u x| ^ (s - 2) * W1p.value u x‖ * ‖W1p.gradient u x‖)
        (ball 0 R) volume :=
      hm0.norm.integrable_mul (((memLp_grad u).restrict (ball 0 R)).norm)
    have hgrad_lvl : ∀ᵐ x : ℝ^[N], W1p.value u x = 0 → W1p.gradient u x = 0 := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        W1p.gradient_ae_eq_zero_on_level_set (by simp : (2 : ℝ≥0∞) ≠ ∞) u 0
    have hint_ball : IntegrableOn (fun x : ℝ^[N] ↦
        choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x *
          |W1p.value u x| ^ (s - 1) * ‖W1p.gradient u x‖) (ball 0 R) volume := by
      refine hint_raw.congr_fun_ae (ae_restrict_of_ae (hgrad_lvl.mono fun x hx0 ↦ ?_))
      dsimp only
      have hconv_nn : 0 ≤ choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x :=
        choquardRieszConv_nonneg hα₀ hαN (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) x
      by_cases hux : W1p.value u x = 0
      · simp [hx0 hux]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hconv_nn,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc, ← mul_assoc]
        by_cases hs1 : s = 1
        · subst hs1
          rw [sub_self, Real.rpow_zero, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one,
            show choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x * |W1p.value u x|⁻¹ *
                |W1p.value u x| =
              choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x *
                (|W1p.value u x|⁻¹ * |W1p.value u x|) by ring,
            inv_mul_cancel₀ (abs_ne_zero.mpr hux), mul_one]
        · rw [show choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x *
                |W1p.value u x| ^ (s - 2) * |W1p.value u x| =
              choquardRieszConv α (fun y ↦ |W1p.value u y| ^ r) x *
                (|W1p.value u x| ^ (s - 2) * |W1p.value u x|) by ring,
            abs_rpow_sub_two_mul_abs _ s hs1]
    refine ((integrable_indicator_iff measurableSet_ball).mpr hint_ball).congr ?_
    filter_upwards [hae_slice] with x hx
    by_cases hxB : x ∈ ball (0 : ℝ^[N]) R
    · rw [indicator_of_mem hxB, indicator_of_mem hxB, Pi.one_apply, mul_one,
        choquardRieszConv_def]
      have hfold : (∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r) *
            |W1p.value u x| ^ (s - 1) * ‖W1p.gradient u x‖ =
          ∫ y : ℝ^[N], choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r *
            (|W1p.value u x| ^ (s - 1) * ‖W1p.gradient u x‖) := by
        rw [← integral_mul_const, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun _ ↦ by ring)
      rw [hfold]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hnn : 0 ≤ choquardRieszKernel N α (x - y) * |W1p.value u y| ^ r *
          (|W1p.value u x| ^ (s - 1) * ‖W1p.gradient u x‖) :=
        mul_nonneg (mul_nonneg (choquardRieszKernel_nonneg hα₀ hαN _)
          (Real.rpow_nonneg (abs_nonneg _) _))
          (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · simp [hxB]

end BallGradientIntegrability

end Papers.arxiv_1706_00706
