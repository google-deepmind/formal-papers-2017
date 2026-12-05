module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Zhang, "Quantitative unique
   continuation for the heat equation with Coulomb potentials", arXiv:1707.07744v1,
   https://arxiv.org/abs/1707.07744. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1707_07744.FrequencyGalerkin
public import Papers.arxiv_1707_07744.FrequencySmooth

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Integrated Frequency Monotonicity for Weak Heat Solutions (Lemma 1)

Weak-solution integrated forms of Lemma 1 for general
`IsInhomogeneousHeatSolution` trajectories via smooth finite-eigenmode Galerkin approximation:
`half_log_weightedEnergy_div_eq_integral_of_isInhomogeneousHeatSolution` (Lemma 1(i)) and
`mul_weightedFrequency_sub_le*_of_isInhomogeneousHeatSolution*` (Lemma 1(ii)).
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Integrated Lemma 1 for Weak `IsInhomogeneousHeatSolution` via Galerkin Approximation -/

section WeakSolutionLemma1

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma tendstoUniformlyOn_weighted_vSeq
    {T lam a b M c₀ : ℝ}
    (hM : 0 ≤ M) (hc₀ : 0 < c₀) (hab : a ≤ b) (x₀ : EuclideanSpace ℝ (Fin n))
    {G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hG_bd : ∀ τ, ‖G_op τ‖ ≤ M)
    {uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_cont : ContinuousOn u (Icc a b))
    (hu_unif_ab : TendstoUniformlyOn uSeq u atTop (Icc a b))
    (hc₀_le : ∀ t ∈ Icc a b, c₀ ≤ weightedEnergy Ω T lam x₀ u t)
    (hH_k_lb : ∀ᶠ k in atTop, ∀ t ∈ Icc a b,
      c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (uSeq k) t)
    (hH_unif : TendstoUniformlyOn
      (fun k ↦ weightedEnergy Ω T lam x₀ (uSeq k))
      (weightedEnergy Ω T lam x₀ u) atTop (Icc a b)) :
    TendstoUniformlyOn
      (fun k τ ↦ (weightedEnergy Ω T lam x₀ (uSeq k) τ)⁻¹ • G_op τ (uSeq k τ))
      (fun τ ↦ (weightedEnergy Ω T lam x₀ u τ)⁻¹ • G_op τ (u τ)) atTop (Icc a b) := by
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hu_cont.norm
  let U_bd := max ‖u tM‖ 1
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let K := (2 / c₀) * M + M * U_bd * (2 / c₀ ^ 2) + 1
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu_unif_ab (ε / K) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp hH_unif (ε / K) (by positivity), hH_k_lb] with
    k hku hkH hkHlb t ht
  have hHk_pos : 0 < weightedEnergy Ω T lam x₀ (uSeq k) t := by linarith [hkHlb t ht, hc₀]
  have hH_pos : 0 < weightedEnergy Ω T lam x₀ u t := by linarith [hc₀_le t ht, hc₀]
  have hinv_diff : |(weightedEnergy Ω T lam x₀ u t)⁻¹ -
        (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹| ≤
      (2 / c₀ ^ 2) * |weightedEnergy Ω T lam x₀ u t - weightedEnergy Ω T lam x₀ (uSeq k) t| := by
    rw [show (weightedEnergy Ω T lam x₀ u t)⁻¹ - (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹ =
        (weightedEnergy Ω T lam x₀ (uSeq k) t - weightedEnergy Ω T lam x₀ u t) /
          (weightedEnergy Ω T lam x₀ u t * weightedEnergy Ω T lam x₀ (uSeq k) t) by
      field_simp [hH_pos.ne', hHk_pos.ne'], abs_div, abs_of_pos (mul_pos hH_pos hHk_pos),
      abs_sub_comm]
    calc _ ≤ |weightedEnergy Ω T lam x₀ u t - weightedEnergy Ω T lam x₀ (uSeq k) t| /
            (c₀ * (c₀ / 2)) := by gcongr; exacts [hc₀_le t ht, hkHlb t ht]
      _ = _ := by field_simp [hc₀.ne']
  have hinv_k : |(weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹| ≤ 2 / c₀ := by
    rw [abs_of_pos (inv_pos.mpr hHk_pos)]
    calc (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹ ≤ (c₀ / 2)⁻¹ :=
          inv_anti₀ (half_pos hc₀) (hkHlb t ht)
      _ = 2 / c₀ := by ring
  rw [dist_eq_norm, show (weightedEnergy Ω T lam x₀ u t)⁻¹ • G_op t (u t) -
        (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹ • G_op t (uSeq k t) =
      ((weightedEnergy Ω T lam x₀ u t)⁻¹ -
        (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹) • G_op t (u t) +
      (weightedEnergy Ω T lam x₀ (uSeq k) t)⁻¹ • (G_op t (u t - uSeq k t)) by
    rw [map_sub, sub_smul, smul_sub]; abel]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (2 / c₀ ^ 2 * (ε / K)) * (M * U_bd) + (2 / c₀) * (M * (ε / K)) := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hinv_diff.trans (mul_le_mul_of_nonneg_left
            (Real.dist_eq _ _ ▸ hkH t ht).le (by positivity)))
            (((G_op t).le_opNorm _).trans (mul_le_mul (hG_bd t)
              ((htM ht).trans (le_max_left _ _)) (norm_nonneg _) hM)) (norm_nonneg _)
            (by positivity)
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul hinv_k (((G_op t).le_opNorm _).trans (mul_le_mul (hG_bd t)
            (dist_eq_norm (u t) (uSeq k t) ▸ hku t ht).le (norm_nonneg _) hM)) (norm_nonneg _)
            (by positivity)
    _ = ((2 / c₀) * M + M * U_bd * (2 / c₀ ^ 2)) * (ε / K) := by ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendsto_Ioo_norm_mul_v_diff {a b : ℝ}
    {F : Type*} [NormedAddCommGroup F]
    {f : ℝ → F} {v : ℝ → F} {vSeq : ℕ → ℝ → F}
    (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)))
    (hvSeq_meas : ∀ k, AEStronglyMeasurable (vSeq k) (volume.restrict (Ioo a b)))
    (hv_unif : TendstoUniformlyOn vSeq v atTop (Icc a b)) :
    Tendsto (fun k ↦ ∫ τ in Ioo a b, ‖f τ‖ * ‖vSeq k τ - v τ‖) atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hf_norm_int : Integrable (fun τ ↦ ‖f τ‖) (volume.restrict (Ioo a b)) :=
    (hf_ab.integrable one_le_two).norm
  let C_f := ∫ τ in Ioo a b, ‖f τ‖
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ := ε / (C_f + 1); have hC_f : 0 ≤ C_f := integral_nonneg fun _ ↦ norm_nonneg _
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hv_unif δ hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
    (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hle : ∫ τ in Ioo a b, ‖f τ‖ * ‖vSeq k τ - v τ‖ ≤ ∫ τ in Ioo a b, ‖f τ‖ * δ := by
    refine setIntegral_mono_on ?_ (hf_norm_int.mul_const δ) measurableSet_Ioo fun τ hτ ↦
      mul_le_mul_of_nonneg_left (by
        rw [← dist_eq_norm, dist_comm]; exact (hK k hk τ (Ioo_subset_Icc_self hτ)).le)
        (norm_nonneg _)
    refine (hf_norm_int.mul_const δ).mono'
      (hf_ab.aestronglyMeasurable.norm.mul ((hvSeq_meas k).sub hv_meas).norm)
      (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_norm]
    exact mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm, dist_comm]; exact (hK k hk τ (Ioo_subset_Icc_self hτ)).le)
      (norm_nonneg _)
  calc ∫ τ in Ioo a b, ‖f τ‖ * ‖vSeq k τ - v τ‖ ≤ C_f * δ := by
        simpa only [integral_mul_const, C_f] using hle
    _ < (C_f + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C_f) hδ
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma weighted_forcing_dist_lt
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b B_v ε : ℝ}
    (hab : a ≤ b) (hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam) (x₀ : EuclideanSpace ℝ (Fin n))
    {f u fk uk : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {v vk : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hfk_cont : Continuous fk) (huk_cont : Continuous uk)
    (hv_cont : ContinuousOn v (Icc a b)) (hvk_cont : ContinuousOn vk (Icc a b))
    (hF_eq : ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ = ⟪f τ, v τ⟫_ℝ)
    (hFk_eq : ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (uk τ x) * (fk τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ uk τ = ⟪fk τ, vk τ⟫_ℝ)
    (hint_F : IntervalIntegrable (fun τ ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) volume a b)
    (hnek : ∀ τ ∈ Icc a b, uk τ ≠ 0) (hv_bd : ∀ τ ∈ Ioo a b, ‖v τ‖ ≤ B_v)
    (hv_kk : ∀ τ ∈ Icc a b, ‖vk τ - v τ‖ ≤ 1)
    (h1k : (B_v + 1) * ∫ τ in Ioo a b, ‖fk τ - f τ‖ < ε / 2)
    (h2k : ∫ τ in Ioo a b, ‖f τ‖ * ‖vk τ - v τ‖ < ε / 2) :
    dist
      (∫ τ in a..b, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (uk τ x) * (fk τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ uk τ)
      (∫ τ in a..b, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) < ε := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hf_norm_int : Integrable (fun τ ↦ ‖f τ‖) (volume.restrict (Ioo a b)) :=
    (hf_ab.integrable one_le_two).norm
  have hHk_pos : ∀ τ ∈ Icc a b, 0 < weightedEnergy Ω T lam x₀ uk τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hnek τ hτ)
  have hFk_int : IntervalIntegrable (fun τ ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (uk τ x) * (fk τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ uk τ) volume a b :=
    ((continuousOn_integral_mul_backwardCaloricAt hΩ x₀ huk_cont.continuousOn
      hfk_cont.continuousOn hs).div
      (continuousOn_weightedEnergy hΩ x₀ huk_cont.continuousOn hs)
      fun τ hτ ↦ (hHk_pos τ hτ).ne').intervalIntegrable_of_Icc hab
  rw [dist_eq_norm, Real.norm_eq_abs, ← intervalIntegral.integral_sub hFk_int hint_F,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hi_diff : Integrable (fun τ ↦ |⟪fk τ, vk τ⟫_ℝ - ⟪f τ, v τ⟫_ℝ|)
      (volume.restrict (Ioo a b)) :=
    ((hFk_int.1.mono_set Ioo_subset_Ioc_self).sub
      (hint_F.1.mono_set Ioo_subset_Ioc_self)).norm.congr
      (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦ by
        dsimp only [Pi.sub_apply]
        rw [Real.norm_eq_abs, hFk_eq τ (Ioo_subset_Icc_self hτ), hF_eq τ (Ioo_subset_Icc_self hτ)])
  have hi_v_term : Integrable (fun τ ↦ ‖f τ‖ * ‖vk τ - v τ‖)
      (volume.restrict (Ioo a b)) := by
    refine (hf_norm_int.mul_const 1).mono'
      (hf_ab.aestronglyMeasurable.norm.mul
        ((hvk_cont.sub hv_cont).norm.aestronglyMeasurable measurableSet_Icc |>.mono_set
          Ioo_subset_Icc_self))
      (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_norm]
    exact mul_le_mul_of_nonneg_left (hv_kk τ (Ioo_subset_Icc_self hτ)) (norm_nonneg _)
  have hi_bd : Integrable (fun τ ↦ (B_v + 1) * ‖fk τ - f τ‖ + ‖f τ‖ * ‖vk τ - v τ‖)
      (volume.restrict (Ioo a b)) :=
    ((((memLp_two_of_continuous_Ioo hfk_cont).sub hf_ab).integrable one_le_two |>.norm.const_mul
      (B_v + 1)).congr (.of_forall fun τ ↦ by dsimp only [Pi.sub_apply])).add hi_v_term
  calc |∫ τ in Ioo a b, ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (uk τ x) * (fk τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ uk τ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ)|
      ≤ ∫ τ in Ioo a b, |((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (uk τ x) * (fk τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ uk τ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ)| := abs_integral_le_integral_abs
    _ = ∫ τ in Ioo a b, |⟪fk τ, vk τ⟫_ℝ - ⟪f τ, v τ⟫_ℝ| := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
        rw [hFk_eq τ (Ioo_subset_Icc_self hτ), hF_eq τ (Ioo_subset_Icc_self hτ)]
    _ ≤ ∫ τ in Ioo a b, ((B_v + 1) * ‖fk τ - f τ‖ + ‖f τ‖ * ‖vk τ - v τ‖) := by
        refine setIntegral_mono_on hi_diff hi_bd measurableSet_Ioo fun τ hτ ↦ ?_
        have hτc := Ioo_subset_Icc_self hτ
        have hv_k_bd : ‖vk τ‖ ≤ B_v + 1 :=
          calc ‖vk τ‖ = ‖v τ + (vk τ - v τ)‖ := by rw [add_sub_cancel]
            _ ≤ ‖v τ‖ + ‖vk τ - v τ‖ := norm_add_le _ _
            _ ≤ B_v + 1 := add_le_add (hv_bd τ hτ) (hv_kk τ hτc)
        rw [show ⟪fk τ, vk τ⟫_ℝ - ⟪f τ, v τ⟫_ℝ =
            ⟪fk τ - f τ, vk τ⟫_ℝ + ⟪f τ, vk τ - v τ⟫_ℝ by
          rw [inner_sub_left, inner_sub_right]; ring]
        calc |⟪fk τ - f τ, vk τ⟫_ℝ + ⟪f τ, vk τ - v τ⟫_ℝ|
            ≤ |⟪fk τ - f τ, vk τ⟫_ℝ| + |⟪f τ, vk τ - v τ⟫_ℝ| := abs_add_le _ _
          _ ≤ ‖fk τ - f τ‖ * ‖vk τ‖ + ‖f τ‖ * ‖vk τ - v τ‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ (B_v + 1) * ‖fk τ - f τ‖ + ‖f τ‖ * ‖vk τ - v τ‖ := by
              rw [mul_comm (B_v + 1)]; gcongr
    _ = (B_v + 1) * (∫ τ in Ioo a b, ‖fk τ - f τ‖) +
          ∫ τ in Ioo a b, ‖f τ‖ * ‖vk τ - v τ‖ := by
        have hi_fdiff : Integrable (fun τ ↦ (B_v + 1) * ‖fk τ - f τ‖)
            (volume.restrict (Ioo a b)) :=
          (((memLp_two_of_continuous_Ioo hfk_cont).sub hf_ab).integrable
            one_le_two |>.norm.const_mul (B_v + 1)).congr
            (.of_forall fun τ ↦ by dsimp only [Pi.sub_apply])
        rw [integral_add hi_fdiff hi_v_term, integral_const_mul]
    _ < ε / 2 + ε / 2 := add_lt_add h1k h2k
    _ = ε := add_halves ε

private lemma tendsto_Ioo_const_mul_norm_sub {a b c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b)
    {F : Type*} [NormedAddCommGroup F] {fSeq : ℕ → ℝ → F} {f : ℝ → F}
    (hf_cont : ∀ k, Continuous (fSeq k)) (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hf_L2 : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦ c * ∫ τ in Ioo a b, ‖fSeq k τ - f τ‖) atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have h_mul := tendsto_Ioo_abs_mul_of_l2 (a := a) (b := b) (B := c ^ 2 * (b - a))
    (hSeq := fun _ _ ↦ c)
    (gSeq := fun k τ ↦ ‖fSeq k τ - f τ‖) (fun _ ↦ memLp_const _)
    (fun k ↦ ((memLp_two_of_continuous_Ioo (hf_cont k)).sub hf_ab).norm)
    (.of_forall fun _ ↦ by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab, mul_comm])
    (by simpa only [sq_abs, norm_norm] using hf_L2)
  refine h_mul.congr fun k ↦ ?_
  rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only; rw [abs_of_nonneg hc, abs_of_nonneg (norm_nonneg _)]

private lemma tendsto_weighted_forcing_integral_of_v
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b c₀ B_v : ℝ}
    (hc₀ : 0 < c₀) (hBv : 0 ≤ B_v) (hab : a ≤ b) (hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hG_cont : Continuous G_op)
    {uVSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (huSeq_eq : ∀ k t, uSeq k t = TauCeti.W1p0.valueL (uVSeq k t))
    {v : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {vSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hv_cont : ContinuousOn v (Icc a b))
    (hv_bd : ∀ τ ∈ Ioo a b, ‖v τ‖ ≤ B_v)
    (hv_unif : TendstoUniformlyOn vSeq v atTop (Icc a b))
    (hvSeq_def : ∀ k τ, vSeq k τ = (weightedEnergy Ω T lam x₀ (uSeq k) τ)⁻¹ • G_op τ (uSeq k τ))
    (hF_eq : ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ = ⟪f τ, v τ⟫_ℝ)
    (hFk_eq : ∀ k, ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (uSeq k τ x) * (fSeq k τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ (uSeq k) τ = ⟪fSeq k τ, vSeq k τ⟫_ℝ)
    (hf_cont : ∀ k, Continuous (fSeq k))
    (huV_deriv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t)
    (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hf_L2_ab : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    (hH_k_lb : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (uSeq k) t)
    (hne_k : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, uSeq k t ≠ 0) :
    Tendsto (fun k ↦ ∫ τ in a..b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (uSeq k τ x) * (fSeq k τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ (uSeq k) τ) atTop
      (𝓝 (∫ τ in a..b, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_F : IntervalIntegrable (fun τ ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrable_Ioo_f_inner_v hf_ab (hv_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set
        Ioo_subset_Icc_self) hv_bd).congr (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦
        (hF_eq τ (Ioo_subset_Icc_self hτ)).symm))
  have h1 := tendsto_Ioo_const_mul_norm_sub (add_nonneg hBv zero_le_one) hab hf_cont hf_ab
    hf_L2_ab
  have h2 : Tendsto (fun k ↦ ∫ τ in Ioo a b, ‖f τ‖ * ‖vSeq k τ - v τ‖) atTop (𝓝 0) :=
    tendsto_Ioo_norm_mul_v_diff hf_ab
      (hv_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self)
      (fun k ↦ by
        have huVk : Continuous (uVSeq k) :=
          continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
        have huSk : Continuous (uSeq k) :=
          (TauCeti.W1p0.valueL.continuous.comp huVk).congr fun t ↦ (huSeq_eq k t).symm
        have hm : AEStronglyMeasurable
            (fun τ ↦ (weightedEnergy Ω T lam x₀ (uSeq k) τ)⁻¹ • G_op τ (uSeq k τ))
            (volume.restrict (Ioo a b)) :=
          ((((continuousOn_weightedEnergy hΩ x₀ huSk.continuousOn hs).aestronglyMeasurable
            measurableSet_Icc).aemeasurable.inv.aestronglyMeasurable).smul
            ((hG_cont.continuousOn.clm_apply huSk.continuousOn).aestronglyMeasurable
              measurableSet_Icc)).mono_set Ioo_subset_Icc_self
        exact hm.congr (.of_forall fun τ ↦ (hvSeq_def k τ).symm))
      hv_unif
  rw [Metric.tendsto_atTop]; intro ε hε
  have hv_le1 : ∀ᶠ k in atTop, ∀ τ ∈ Icc a b, ‖vSeq k τ - v τ‖ ≤ 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv_unif 1 one_pos] with k hk τ hτ
    rw [← dist_eq_norm, dist_comm]; exact (hk τ hτ).le
  have hev : ∀ᶠ k in atTop,
      ((∀ τ ∈ Icc a b, uSeq k τ ≠ 0) ∧
        ∀ τ ∈ Icc a b, c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (uSeq k) τ) ∧
      (∀ τ ∈ Icc a b, ‖vSeq k τ - v τ‖ ≤ 1) ∧
      (B_v + 1) * (∫ τ in Ioo a b, ‖fSeq k τ - f τ‖) < ε / 2 ∧
      (∫ τ in Ioo a b, ‖f τ‖ * ‖vSeq k τ - v τ‖) < ε / 2 :=
    (hne_k.and hH_k_lb).and (hv_le1.and
      ((h1.eventually (gt_mem_nhds (half_pos hε))).and
        (h2.eventually (gt_mem_nhds (half_pos hε)))))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  refine ⟨K, fun k hk ↦ ?_⟩
  rcases hK k hk with ⟨⟨hne_kk, hH_kk⟩, hv_kk, h1k, h2k⟩
  have huVk_cont : Continuous (uVSeq k) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
  have huSk_cont : Continuous (uSeq k) :=
    (TauCeti.W1p0.valueL.continuous.comp huVk_cont).congr fun t ↦ (huSeq_eq k t).symm
  have hvseq_cont : ContinuousOn (vSeq k) (Icc a b) :=
    (((continuousOn_weightedEnergy hΩ x₀ huSk_cont.continuousOn hs).inv₀
      fun τ hτ ↦ (by linarith [hH_kk τ hτ, hc₀] :
        0 < weightedEnergy Ω T lam x₀ (uSeq k) τ).ne').smul
      (hG_cont.continuousOn.clm_apply huSk_cont.continuousOn)).congr
      fun τ _ ↦ hvSeq_def k τ
  exact weighted_forcing_dist_lt hΩ hab hs x₀ hf_ab (hf_cont k) huSk_cont hv_cont hvseq_cont
    hF_eq (hFk_eq k) hint_F hne_kk hv_bd hv_kk h1k h2k

private lemma tendsto_weighted_forcing_integral
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b M c₀ : ℝ}
    (hM : 0 ≤ M) (hc₀ : 0 < c₀) (hab : a ≤ b) (hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hG_cont : Continuous G_op) (hG_bd : ∀ τ, ‖G_op τ‖ ≤ M)
    (hG_in : ∀ τ ∈ Icc a b, ∀ u₁ u₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪u₁, G_op τ u₂⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x τ * ⟪u₁ x, u₂ x⟫_ℝ)
    {uVSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu_cont : ContinuousOn u (Icc a b))
    (hf_cont : ∀ k, Continuous (fSeq k))
    (huV_deriv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t)
    (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hf_L2_ab : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    (hu_unif_ab : TendstoUniformlyOn
      (fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)) u atTop (Icc a b))
    (hc₀_le : ∀ t ∈ Icc a b, c₀ ≤ weightedEnergy Ω T lam x₀ u t)
    (hH_k_lb : ∀ᶠ k in atTop, ∀ t ∈ Icc a b,
      c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)) t)
    (hne_k : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, TauCeti.W1p0.valueL (uVSeq k t) ≠ 0)
    (hH_unif : TendstoUniformlyOn
      (fun k ↦ weightedEnergy Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)))
      (weightedEnergy Ω T lam x₀ u) atTop (Icc a b)) :
    Tendsto (fun k ↦ ∫ τ in a..b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (TauCeti.W1p0.valueL (uVSeq k τ) x) * (fSeq k τ x) *
          backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)) τ) atTop
      (𝓝 (∫ τ in a..b, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ)) := by
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  let uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)
  let v : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun τ ↦ (weightedEnergy Ω T lam x₀ u τ)⁻¹ • G_op τ (u τ)
  let vSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun k τ ↦ (weightedEnergy Ω T lam x₀ (uSeq k) τ)⁻¹ • G_op τ (uSeq k τ)
  have hv_cont : ContinuousOn v (Icc a b) :=
    (hH_cont.inv₀ fun t ht ↦ by linarith [hc₀_le t ht, hc₀]).smul
      (hG_cont.continuousOn.clm_apply hu_cont)
  rcases isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hv_cont.norm with ⟨tV, _, htV⟩
  have hBv_ex : ∃ B_v : ℝ, 0 ≤ B_v ∧ ∀ τ ∈ Ioo a b, ‖v τ‖ ≤ B_v :=
    ⟨max ‖v tV‖ 1, le_trans zero_le_one (le_max_right _ _),
      fun τ hτ ↦ (htV (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _)⟩
  rcases hBv_ex with ⟨B_v, hBv, hv_bd⟩
  have hv_unif : TendstoUniformlyOn vSeq v atTop (Icc a b) :=
    tendstoUniformlyOn_weighted_vSeq hM hc₀ hab x₀ hG_bd hu_cont hu_unif_ab hc₀_le hH_k_lb
      hH_unif
  have hF_eq : ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ = ⟪f τ, v τ⟫_ℝ := fun τ hτ ↦ by
    change _ = ⟪f τ, (weightedEnergy Ω T lam x₀ u τ)⁻¹ • G_op τ (u τ)⟫_ℝ
    rw [real_inner_smul_right, hG_in τ hτ (f τ) (u τ), div_eq_inv_mul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hFk_eq : ∀ k, ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (uSeq k τ x) * (fSeq k τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ (uSeq k) τ = ⟪fSeq k τ, vSeq k τ⟫_ℝ := fun k τ hτ ↦ by
    change _ = ⟪fSeq k τ, (weightedEnergy Ω T lam x₀ (uSeq k) τ)⁻¹ • G_op τ (uSeq k τ)⟫_ℝ
    rw [real_inner_smul_right, hG_in τ hτ (fSeq k τ) (uSeq k τ), div_eq_inv_mul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  exact tendsto_weighted_forcing_integral_of_v hΩ hc₀ hBv hab hs x₀ hG_cont (uSeq := uSeq)
    (fun _ _ ↦ rfl) (v := v) (vSeq := vSeq) hv_cont hv_bd hv_unif (fun _ _ ↦ rfl)
    hF_eq hFk_eq hf_cont huV_deriv hf_ab hf_L2_ab hH_k_lb hne_k

private lemma half_log_of_galerkin_data
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b M c₀ : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (hM : 0 ≤ M) (hc₀ : 0 < c₀)
    (x₀ : EuclideanSpace ℝ (Fin n))
    {G_op : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hG_cont : Continuous G_op) (hG_bd : ∀ τ, ‖G_op τ‖ ≤ M)
    (hG_in : ∀ τ ∈ Icc a b, ∀ u₁ u₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      ⟪u₁, G_op τ u₂⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        backwardCaloricAt n T lam x₀ x τ * ⟪u₁ x, u₂ x⟫_ℝ)
    {uVSeq uVDerivSeq : ℕ → ℝ → TauCeti.W1p0 volume Ω 2}
    {fSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0)
    (hf_cont : ∀ k, Continuous (fSeq k))
    (huV_deriv : ∀ k t, HasDerivAt (uVSeq k) (uVDerivSeq k t) t)
    (hpde_k : ∀ k t (v : TauCeti.W1p0 volume Ω 2),
      ⟪TauCeti.W1p0.valueL (uVDerivSeq k t), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (uVSeq k t : TauCeti.W1p volume Ω 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)⟫_ℝ =
        ⟪fSeq k t, TauCeti.W1p0.valueL v⟫_ℝ)
    (hf_ab : MemLp f 2 (volume.restrict (Ioo a b)))
    (hf_L2_ab : Tendsto (fun k ↦ ∫ t in Ioo a b, ‖fSeq k t - f t‖ ^ 2) atTop (𝓝 0))
    (hu_unif_ab : TendstoUniformlyOn
      (fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)) u atTop (Icc a b))
    (hc₀_le : ∀ t ∈ Icc a b, c₀ ≤ weightedEnergy Ω T lam x₀ u t)
    (hH_k_lb : ∀ᶠ k in atTop, ∀ t ∈ Icc a b,
      c₀ / 2 ≤ weightedEnergy Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)) t)
    (hne_k : ∀ᶠ k in atTop, ∀ t ∈ Icc a b, TauCeti.W1p0.valueL (uVSeq k t) ≠ 0)
    (hH_unif : TendstoUniformlyOn
      (fun k ↦ weightedEnergy Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)))
      (weightedEnergy Ω T lam x₀ u) atTop (Icc a b))
    (hN_unif : TendstoUniformlyOn
      (fun k ↦ weightedFrequency Ω T lam x₀ (fun t ↦ TauCeti.W1p0.valueL (uVSeq k t)))
      (weightedFrequency Ω T lam x₀ u) atTop (Icc a b)) :
    (1 / 2 : ℝ) * Real.log (weightedEnergy Ω T lam x₀ u a / weightedEnergy Ω T lam x₀ u b) =
      ∫ τ in a..b, (weightedFrequency Ω T lam x₀ u τ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ) := by
  let uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hfin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hu_cont : ContinuousOn u (Icc a b) :=
    ((isWeakDirichletHeatEvolution_iff Ω T f u).1
      ((isInhomogeneousHeatSolution_iff Ω T f u).1 hu)).2.1.mono
        (hsub_Ioc.trans Ioc_subset_Icc_self)
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  let v : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun τ ↦ (weightedEnergy Ω T lam x₀ u τ)⁻¹ • G_op τ (u τ)
  have hv_cont : ContinuousOn v (Icc a b) :=
    (hH_cont.inv₀ fun t ht ↦ by linarith [hc₀_le t ht, hc₀]).smul
      (hG_cont.continuousOn.clm_apply hu_cont)
  obtain ⟨tV, _, htV⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hv_cont.norm
  let B_v := max ‖v tV‖ 1
  have hv_bd : ∀ τ ∈ Ioo a b, ‖v τ‖ ≤ B_v := fun τ hτ ↦
    (htV (Ioo_subset_Icc_self hτ)).trans (le_max_left _ _)
  have hF_eq : ∀ g₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))), ∀ τ ∈ Icc a b,
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (g₁ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ = ⟪g₁, v τ⟫_ℝ := fun g₁ τ hτ ↦ by
    dsimp only [v]; rw [real_inner_smul_right, hG_in τ hτ g₁ (u τ), div_eq_inv_mul]; congr 1
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hint_N : IntervalIntegrable (weightedFrequency Ω T lam x₀ u) volume a b :=
    (continuousOn_weightedFrequency_of_isInhomogeneousHeatSolution hΩ hlam x₀ hu hsub_Ioc
      hne).intervalIntegrable_of_Icc hab
  have hint_F : IntervalIntegrable (fun τ ↦
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      ((integrable_Ioo_f_inner_v hf_ab (hv_cont.aestronglyMeasurable measurableSet_Icc |>.mono_set
        Ioo_subset_Icc_self) hv_bd).congr (ae_restrict_mem measurableSet_Ioo |>.mono fun τ hτ ↦
        (hF_eq (f τ) τ (Ioo_subset_Icc_self hτ)).symm))
  have hLHS_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * Real.log
      (weightedEnergy Ω T lam x₀ (uSeq k) a / weightedEnergy Ω T lam x₀ (uSeq k) b))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log
        (weightedEnergy Ω T lam x₀ u a / weightedEnergy Ω T lam x₀ u b))) :=
    tendsto_const_nhds.mul ((hH_unif.tendsto_at ⟨le_rfl, hab⟩).div
      (hH_unif.tendsto_at ⟨hab, le_rfl⟩)
        (by linarith [hc₀_le b ⟨hab, le_rfl⟩, hc₀]) |>.log
      (div_ne_zero (by linarith [hc₀_le a ⟨le_rfl, hab⟩, hc₀])
        (by linarith [hc₀_le b ⟨hab, le_rfl⟩, hc₀])))
  have hN_lim : Tendsto (fun k ↦ ∫ τ in a..b, weightedFrequency Ω T lam x₀ (uSeq k) τ)
      atTop (𝓝 (∫ τ in a..b, weightedFrequency Ω T lam x₀ u τ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ := ε / (b - a + 1); have hδ : 0 < δ := by positivity [sub_nonneg.mpr hab]
    have hev : ∀ᶠ k in atTop, (∀ τ ∈ Icc a b,
          dist (weightedFrequency Ω T lam x₀ u τ) (weightedFrequency Ω T lam x₀ (uSeq k) τ) < δ) ∧
        (∀ τ ∈ Icc a b, uSeq k τ ≠ 0) :=
      (Metric.tendstoUniformlyOn_iff.mp hN_unif δ hδ).and hne_k
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev
    refine ⟨K, fun k hk ↦ ?_⟩
    have huVk_cont : Continuous (uVSeq k) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
    have hNk_int : IntervalIntegrable (weightedFrequency Ω T lam x₀ (uSeq k)) volume a b :=
      (continuousOn_weightedFrequency_of_lift hΩ x₀ huVk_cont.continuousOn (fun _ _ ↦ rfl)
        (hK k hk).2 hs).intervalIntegrable_of_Icc hab
    rw [dist_eq_norm, Real.norm_eq_abs, ← intervalIntegral.integral_sub hNk_int hint_N]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := δ)
      fun τ hτ ↦ by
        rw [uIoc_of_le hab] at hτ
        rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
        exact ((hK k hk).1 τ (Ioc_subset_Icc_self hτ)).le
    rw [Real.norm_eq_abs] at hle
    calc |∫ τ in a..b, weightedFrequency Ω T lam x₀ (uSeq k) τ -
            weightedFrequency Ω T lam x₀ u τ| ≤ δ * |b - a| := hle
      _ = δ * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      _ < δ * (b - a + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hF_lim := tendsto_weighted_forcing_integral hΩ hM hc₀ hab hs x₀ hG_cont hG_bd hG_in
    hu_cont hf_cont huV_deriv hf_ab hf_L2_ab hu_unif_ab hc₀_le hH_k_lb hne_k hH_unif
  have hRHS_lim := hN_lim.sub hF_lim
  have heq_ev : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * Real.log (weightedEnergy Ω T lam x₀ (uSeq k) a /
        weightedEnergy Ω T lam x₀ (uSeq k) b) =
      (∫ τ in a..b, weightedFrequency Ω T lam x₀ (uSeq k) τ) -
        ∫ τ in a..b, (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (uSeq k τ x) * (fSeq k τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ (uSeq k) τ := by
    filter_upwards [hne_k] with k hnek
    have huVk_cont : Continuous (uVSeq k) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
    have huSk_cont : Continuous (uSeq k) := TauCeti.W1p0.valueL.continuous.comp huVk_cont
    have hHk_pos : ∀ τ ∈ Icc a b, 0 < weightedEnergy Ω T lam x₀ (uSeq k) τ := fun τ hτ ↦
      weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hnek τ hτ)
    have hNk_int : IntervalIntegrable (weightedFrequency Ω T lam x₀ (uSeq k)) volume a b :=
      (continuousOn_weightedFrequency_of_lift hΩ x₀ huVk_cont.continuousOn
        (fun _ _ ↦ rfl) hnek hs).intervalIntegrable_of_Icc hab
    have hFk_int : IntervalIntegrable (fun τ ↦
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (uSeq k τ x) * (fSeq k τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ (uSeq k) τ) volume a b :=
      ((continuousOn_integral_mul_backwardCaloricAt hΩ x₀ huSk_cont.continuousOn
        (hf_cont k).continuousOn hs).div
        (continuousOn_weightedEnergy hΩ x₀ huSk_cont.continuousOn hs)
        fun τ hτ ↦ (hHk_pos τ hτ).ne').intervalIntegrable_of_Icc hab
    have hk_eq := half_log_weightedEnergy_div_eq_integral hΩ hlam ha hab hb x₀
      (uV := uVSeq k) (uV' := uVDerivSeq k) (f := fSeq k) (u := uSeq k)
      (fun _ _ ↦ rfl) huVk_cont.continuousOn (hf_cont k).continuousOn
      (fun τ _ ↦ huV_deriv k τ) (fun τ _ v ↦ hpde_k k τ v) hnek
    rw [hk_eq]
    exact intervalIntegral.integral_sub hNk_int hFk_int
  rw [intervalIntegral.integral_sub hint_N hint_F]
  exact tendsto_nhds_unique (hLHS_lim.congr' heq_ev) hRHS_lim

/-- **Integrated Lemma 1(i) for general weak solutions of (2.1)** on any `[a, b] ⊆ (0, T]` with
`u ≠ 0` on `[a, b]`, proved by smooth finite-eigenmode Galerkin approximation. -/
theorem half_log_weightedEnergy_div_eq_integral_of_isInhomogeneousHeatSolution
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (x₀ : EuclideanSpace ℝ (Fin n))
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    (1 / 2 : ℝ) * Real.log (weightedEnergy Ω T lam x₀ u a / weightedEnergy Ω T lam x₀ u b) =
      ∫ τ in a..b, (weightedFrequency Ω T lam x₀ u τ -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (u τ x) * (f τ x) * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ) := by
  rcases galerkin_weighted_data hΩ hlam ha hab hb x₀ hu hne with
    ⟨uVSeq, uVDerivSeq, fSeq, M, c₀, G_op, hM, hc₀, hG_cont, hG_bd, hG_in, hf_cont,
      huV_deriv, hpde_k, hf_ab, hf_L2_ab, hu_unif_ab, hc₀_le, hH_k_lb, hne_k, hH_unif, hN_unif⟩
  exact half_log_of_galerkin_data hΩ hlam ha hab hb hM hc₀ x₀ hG_cont hG_bd hG_in hu hne hf_cont
    huV_deriv hpde_k hf_ab hf_L2_ab hu_unif_ab hc₀_le hH_k_lb hne_k hH_unif hN_unif

/-- **Sharp integrated Lemma 1(ii) for general weak solutions of (2.1)** on any `[a, b] ⊆ (0, T]`
with `u ≠ 0` on `[a, b]`, on star-convex `Ω`. -/
theorem mul_weightedFrequency_sub_le_half_of_isInhomogeneousHeatSolution
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          (2 * weightedEnergy Ω T lam x₀ u τ) := by
  obtain ⟨uVSeq, uVDerivSeq, fSeq, M, c₀, G_op, hM, hc₀, hG_cont, hG_bd, hG_in, hf_cont,
    huV_deriv, hpde_k, hf_ab, hf_L2_ab, _, hc₀_le, hH_k_lb, hne_k, hH_unif, hN_unif⟩ :=
    galerkin_weighted_data hΩ hlam ha hab hb x₀ hu hne
  let uSeq : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun k t ↦ TauCeti.W1p0.valueL (uVSeq k t)
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hu_cont : ContinuousOn u (Icc a b) :=
    ((isWeakDirichletHeatEvolution_iff Ω T f u).1
      ((isInhomogeneousHeatSolution_iff Ω T f u).1 hu)).2.1.mono
        (hsub_Ioc.trans Ioc_subset_Icc_self)
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_cont hs
  let c : ℝ → ℝ := fun τ ↦ (T - τ + lam) / (2 * weightedEnergy Ω T lam x₀ u τ)
  let cSeq : ℕ → ℝ → ℝ := fun k τ ↦ (T - τ + lam) / (2 * weightedEnergy Ω T lam x₀ (uSeq k) τ)
  have hwt_cont : Continuous (fun τ : ℝ ↦ T - τ + lam) :=
    (continuous_const.sub continuous_id).add continuous_const
  have hc_cont : ContinuousOn c (Icc a b) :=
    hwt_cont.continuousOn.div (continuousOn_const.mul hH_cont)
      fun τ hτ ↦ by linarith [hc₀_le τ hτ, hc₀]
  let C_bd := (T - a + lam) / c₀ + 1
  have hC_bd_pos : 0 < C_bd := by
    have hTa : 0 < T - a + lam := hs a ⟨le_rfl, hab⟩; positivity
  have hc_bd : ∀ τ ∈ Icc a b, |c τ| ≤ C_bd := fun τ hτ ↦ by
    have hH2 : c₀ ≤ 2 * weightedEnergy Ω T lam x₀ u τ := by linarith [hc₀_le τ hτ, hc₀]
    rw [abs_of_nonneg (div_nonneg (hs τ hτ).le (by linarith))]
    calc (T - τ + lam) / (2 * weightedEnergy Ω T lam x₀ u τ)
        ≤ (T - a + lam) / c₀ := div_le_div₀ (by linarith [hs a ⟨le_rfl, hab⟩])
          (by linarith [hτ.1]) hc₀ hH2
      _ ≤ C_bd := le_add_of_nonneg_right zero_le_one
  have hc_unif : TendstoUniformlyOn cSeq c atTop (Icc a b) :=
    tendstoUniformlyOn_div_of_lb (by positivity : 0 < 2 * c₀) (I_bd := T - a + lam)
      (fun τ hτ ↦ by rw [abs_of_nonneg (hs τ hτ).le]; linarith [hτ.1])
      (fun τ hτ ↦ by linarith [hc₀_le τ hτ])
      (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦
        .of_forall fun _ _ _ ↦ by simpa only [dist_self])
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        (Metric.tendstoUniformlyOn_iff.mp hH_unif (ε / 2) (half_pos hε)).mono fun k hk τ hτ ↦ by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos two_pos, ← Real.dist_eq]
          linarith [hk τ hτ])
      (hH_k_lb.mono fun k hk τ hτ ↦ by linarith [hk τ hτ])
  have hf_sq_int : Integrable (fun τ ↦ ‖f τ‖ ^ 2) (volume.restrict (Ioo a b)) :=
    (memLp_two_iff_integrable_sq_norm hf_ab.aestronglyMeasurable).mp hf_ab
  let B_f := 2 + 2 * ∫ τ in Ioo a b, ‖f τ‖ ^ 2
  have hB_f : 0 ≤ B_f := by
    have hnn : 0 ≤ ∫ τ in Ioo a b, ‖f τ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp [B_f]; linarith
  have hfk_sq_bd : ∀ᶠ k in atTop, ∫ τ in Ioo a b, ‖fSeq k τ‖ ^ 2 ≤ B_f := by
    filter_upwards [hf_L2_ab.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hdiff_mem := (memLp_two_of_continuous_Ioo (hf_cont k)).sub hf_ab
    have hdiff_sq : Integrable (fun τ ↦ ‖fSeq k τ - f τ‖ ^ 2) (volume.restrict (Ioo a b)) :=
      (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
    have hfk_sq : Integrable (fun τ ↦ ‖fSeq k τ‖ ^ 2) (volume.restrict (Ioo a b)) :=
      (memLp_two_iff_integrable_sq_norm (hf_cont k).aestronglyMeasurable).mp
        (memLp_two_of_continuous_Ioo (hf_cont k))
    have hmono : ∫ τ in Ioo a b, ‖fSeq k τ‖ ^ 2 ≤
        ∫ τ in Ioo a b, (2 * ‖fSeq k τ - f τ‖ ^ 2 + 2 * ‖f τ‖ ^ 2) := by
      refine setIntegral_mono_on hfk_sq ((hdiff_sq.const_mul 2).add (hf_sq_int.const_mul 2))
        measurableSet_Ioo fun τ _ ↦ ?_
      have htri : ‖fSeq k τ‖ ≤ ‖fSeq k τ - f τ‖ + ‖f τ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (fSeq k τ - f τ) (f τ)
      nlinarith [norm_nonneg (fSeq k τ), norm_nonneg (fSeq k τ - f τ), norm_nonneg (f τ),
        sq_nonneg (‖fSeq k τ - f τ‖ - ‖f τ‖)]
    rw [integral_add (hdiff_sq.const_mul 2) (hf_sq_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono
    dsimp only [B_f]; linarith
  let Fsq : ℝ → ℝ := fun τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ
  let FsqSeq : ℕ → ℝ → ℝ := fun k τ ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
    (fSeq k τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ
  have hFsq_eq : ∀ τ ∈ Icc a b, Fsq τ = ⟪f τ, G_op τ (f τ)⟫_ℝ := fun τ hτ ↦ by
    rw [hG_in τ hτ]; exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hFsqSeq_eq : ∀ k, ∀ τ ∈ Icc a b, FsqSeq k τ = ⟪fSeq k τ, G_op τ (fSeq k τ)⟫_ℝ :=
    fun k τ hτ ↦ by
      rw [hG_in τ hτ]; exact integral_congr_ae (.of_forall fun x ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring)
  have hFsqSeq_bd : ∀ k, ∀ τ ∈ Icc a b, |FsqSeq k τ| ≤ M * ‖fSeq k τ‖ ^ 2 := fun k τ hτ ↦ by
    rw [hFsqSeq_eq k τ hτ]
    exact (abs_real_inner_le_norm _ _).trans (by
      calc ‖fSeq k τ‖ * ‖G_op τ (fSeq k τ)‖ ≤ ‖fSeq k τ‖ * (M * ‖fSeq k τ‖) :=
            mul_le_mul_of_nonneg_left (((G_op τ).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hG_bd τ) (norm_nonneg _))) (norm_nonneg _)
        _ = M * ‖fSeq k τ‖ ^ 2 := by ring)
  have hterm1 : Tendsto (fun k ↦ ∫ τ in Ioo a b, |cSeq k τ - c τ| * |FsqSeq k τ|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let δ := ε / (M * B_f + 1); have hδ : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc_unif δ hδ, hfk_sq_bd, hH_k_lb] with
      k hkc hkB hkH
    have huVk : Continuous (uVSeq k) :=
      continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
    have huSk_cont : ContinuousOn (uSeq k) (Icc a b) :=
      (TauCeti.W1p0.valueL.continuous.comp huVk).continuousOn
    have hck_cont : ContinuousOn (cSeq k) (Icc a b) :=
      hwt_cont.continuousOn.div ((continuousOn_weightedEnergy hΩ x₀ huSk_cont hs).const_mul 2)
        fun τ hτ ↦ by linarith [hkH τ hτ, hc₀]
    have hFk_cont : ContinuousOn (FsqSeq k) (Icc a b) :=
      continuousOn_integral_sq_backwardCaloricAt hΩ x₀ (hf_cont k).continuousOn hs
    have hi_lhs : Integrable (fun τ ↦ |cSeq k τ - c τ| * |FsqSeq k τ|)
        (volume.restrict (Ioo a b)) :=
      ((hck_cont.sub hc_cont).abs.mul hFk_cont.abs).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hi_sq : Integrable (fun τ ↦ ‖fSeq k τ‖ ^ 2) (volume.restrict (Ioo a b)) :=
      (memLp_two_iff_integrable_sq_norm (hf_cont k).aestronglyMeasurable).mp
        (memLp_two_of_continuous_Ioo (hf_cont k))
    have hle : ∫ τ in Ioo a b, |cSeq k τ - c τ| * |FsqSeq k τ| ≤
        ∫ τ in Ioo a b, (δ * M) * ‖fSeq k τ‖ ^ 2 := by
      refine setIntegral_mono_on hi_lhs (hi_sq.const_mul (δ * M)) measurableSet_Ioo fun τ hτ ↦ ?_
      have hcτ : |cSeq k τ - c τ| ≤ δ :=
        (Real.dist_eq _ _ ▸ dist_comm (c τ) (cSeq k τ) ▸ hkc τ (Ioo_subset_Icc_self hτ)).le
      calc |cSeq k τ - c τ| * |FsqSeq k τ| ≤ δ * (M * ‖fSeq k τ‖ ^ 2) :=
            mul_le_mul hcτ (hFsqSeq_bd k τ (Ioo_subset_Icc_self hτ)) (abs_nonneg _) hδ.le
        _ = (δ * M) * ‖fSeq k τ‖ ^ 2 := by ring
    rw [integral_const_mul] at hle
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
      (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    calc ∫ τ in Ioo a b, |cSeq k τ - c τ| * |FsqSeq k τ| ≤ δ * M * ∫ τ in Ioo a b, ‖fSeq k τ‖ ^ 2 :=
          hle
      _ ≤ δ * M * B_f := mul_le_mul_of_nonneg_left hkB (mul_nonneg hδ.le hM)
      _ < δ * (M * B_f + 1) := by nlinarith
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hterm2 : Tendsto (fun k ↦ ∫ τ in Ioo a b, C_bd * M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖)
      atTop (𝓝 0) := by
    have h_mul := tendsto_Ioo_abs_mul_of_l2 (a := a) (b := b)
      (B := 2 * B_f + 2 * ∫ τ in Ioo a b, ‖f τ‖ ^ 2)
      (hSeq := fun k τ ↦ ‖fSeq k τ‖ + ‖f τ‖) (gSeq := fun k τ ↦ ‖fSeq k τ - f τ‖)
      (fun k ↦ (memLp_two_of_continuous_Ioo (hf_cont k)).norm.add hf_ab.norm)
      (fun k ↦ ((memLp_two_of_continuous_Ioo (hf_cont k)).sub hf_ab).norm)
      (by
        filter_upwards [hfk_sq_bd] with k hk
        have hfk_sq : Integrable (fun τ ↦ ‖fSeq k τ‖ ^ 2) (volume.restrict (Ioo a b)) :=
          (memLp_two_iff_integrable_sq_norm (hf_cont k).aestronglyMeasurable).mp
            (memLp_two_of_continuous_Ioo (hf_cont k))
        have hsum_mem := (memLp_two_of_continuous_Ioo (hf_cont k)).norm.add hf_ab.norm
        have hsum_sq : Integrable (fun τ ↦ (‖fSeq k τ‖ + ‖f τ‖) ^ 2)
            (volume.restrict (Ioo a b)) :=
          ((memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).mp hsum_mem).congr
            (.of_forall fun τ ↦ by
              dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)])
        have h2_int : Integrable (fun τ ↦ 2 * ‖fSeq k τ‖ ^ 2 + 2 * ‖f τ‖ ^ 2)
            (volume.restrict (Ioo a b)) := (hfk_sq.const_mul 2).add (hf_sq_int.const_mul 2)
        have hm := setIntegral_mono_on hsum_sq h2_int measurableSet_Ioo fun τ _ ↦ by
          nlinarith [sq_nonneg (‖fSeq k τ‖ - ‖f τ‖)]
        rw [integral_add (hfk_sq.const_mul 2) (hf_sq_int.const_mul 2), integral_const_mul,
          integral_const_mul] at hm
        linarith)
      (by simpa only [sq_abs, norm_norm] using hf_L2_ab)
    have hCM : Tendsto (fun k ↦ (C_bd * M) * ∫ τ in Ioo a b,
        |‖fSeq k τ‖ + ‖f τ‖| * |‖fSeq k τ - f τ‖|) atTop (𝓝 0) := by
      simpa only [mul_zero] using h_mul.const_mul (C_bd * M)
    refine hCM.congr fun k ↦ ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only; rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]; ring
  have hRHS_lim : Tendsto (fun k ↦ ∫ τ in a..b, (T - τ + lam) * FsqSeq k τ /
      (2 * weightedEnergy Ω T lam x₀ (uSeq k) τ)) atTop
      (𝓝 (∫ τ in a..b, (T - τ + lam) * Fsq τ / (2 * weightedEnergy Ω T lam x₀ u τ))) := by
    have hf_int : Integrable (fun τ ↦ c τ * Fsq τ) (volume.restrict (Ioo a b)) :=
      intervalIntegrable_weighted_sq_div x₀ hC_bd_pos hG_cont hG_bd hG_in hc_cont hc_bd hf_ab
    have hcF_lim : Tendsto (fun k ↦ ∫ τ in a..b, cSeq k τ * FsqSeq k τ) atTop
        (𝓝 (∫ τ in a..b, c τ * Fsq τ)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hH_k_lb, hterm1.eventually (gt_mem_nhds (half_pos hε)),
        hterm2.eventually (gt_mem_nhds (half_pos hε))] with k hkH h1k h2k
      have huVk : Continuous (uVSeq k) :=
        continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
      have huSk_cont : ContinuousOn (uSeq k) (Icc a b) :=
        (TauCeti.W1p0.valueL.continuous.comp huVk).continuousOn
      have hck_cont : ContinuousOn (cSeq k) (Icc a b) :=
        hwt_cont.continuousOn.div ((continuousOn_weightedEnergy hΩ x₀ huSk_cont hs).const_mul 2)
          fun τ hτ ↦ by linarith [hkH τ hτ, hc₀]
      have hFk_cont : ContinuousOn (FsqSeq k) (Icc a b) :=
        continuousOn_integral_sq_backwardCaloricAt hΩ x₀ (hf_cont k).continuousOn hs
      have hfk_int : Integrable (fun τ ↦ cSeq k τ * FsqSeq k τ) (volume.restrict (Ioo a b)) :=
        (hck_cont.mul hFk_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi1 : Integrable (fun τ ↦ |cSeq k τ - c τ| * |FsqSeq k τ|)
          (volume.restrict (Ioo a b)) :=
        ((hck_cont.sub hc_cont).abs.mul hFk_cont.abs).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hi2 : Integrable (fun τ ↦ C_bd * M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖)
          (volume.restrict (Ioo a b)) :=
        ((((memLp_two_of_continuous_Ioo (hf_cont k)).norm.add hf_ab.norm).const_mul
          (C_bd * M)).integrable_mul
            (((memLp_two_of_continuous_Ioo (hf_cont k)).sub hf_ab).norm)).congr
          (.of_forall fun τ ↦ by dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply])
      rw [dist_eq_norm, Real.norm_eq_abs, ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hfk_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hf_int),
        intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      calc |∫ τ in Ioo a b, (cSeq k τ * FsqSeq k τ - c τ * Fsq τ)|
          ≤ ∫ τ in Ioo a b, |cSeq k τ * FsqSeq k τ - c τ * Fsq τ| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ τ in Ioo a b, (|cSeq k τ - c τ| * |FsqSeq k τ| +
              C_bd * M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖) := by
            refine setIntegral_mono_on (hfk_int.sub hf_int).abs (hi1.add hi2) measurableSet_Ioo
              fun τ hτ ↦ ?_
            have hτc := Ioo_subset_Icc_self hτ
            rw [show cSeq k τ * FsqSeq k τ - c τ * Fsq τ =
                (cSeq k τ - c τ) * FsqSeq k τ + c τ * (FsqSeq k τ - Fsq τ) by ring]
            have hFd : |FsqSeq k τ - Fsq τ| ≤ M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖ := by
              rw [hFsqSeq_eq k τ hτc, hFsq_eq τ hτc, show ⟪fSeq k τ, G_op τ (fSeq k τ)⟫_ℝ -
                  ⟪f τ, G_op τ (f τ)⟫_ℝ =
                  ⟪fSeq k τ - f τ, G_op τ (fSeq k τ)⟫_ℝ + ⟪f τ, G_op τ (fSeq k τ - f τ)⟫_ℝ by
                rw [inner_sub_left, map_sub, inner_sub_right]; ring]
              have hA : |⟪fSeq k τ - f τ, G_op τ (fSeq k τ)⟫_ℝ| ≤
                  M * ‖fSeq k τ‖ * ‖fSeq k τ - f τ‖ :=
                (abs_real_inner_le_norm _ _).trans (by
                  calc ‖fSeq k τ - f τ‖ * ‖G_op τ (fSeq k τ)‖
                      ≤ ‖fSeq k τ - f τ‖ * (M * ‖fSeq k τ‖) :=
                        mul_le_mul_of_nonneg_left (((G_op τ).le_opNorm _).trans
                          (mul_le_mul_of_nonneg_right (hG_bd τ) (norm_nonneg _))) (norm_nonneg _)
                    _ = M * ‖fSeq k τ‖ * ‖fSeq k τ - f τ‖ := by ring)
              have hB : |⟪f τ, G_op τ (fSeq k τ - f τ)⟫_ℝ| ≤ M * ‖f τ‖ * ‖fSeq k τ - f τ‖ :=
                (abs_real_inner_le_norm _ _).trans (by
                  calc ‖f τ‖ * ‖G_op τ (fSeq k τ - f τ)‖
                      ≤ ‖f τ‖ * (M * ‖fSeq k τ - f τ‖) :=
                        mul_le_mul_of_nonneg_left (((G_op τ).le_opNorm _).trans
                          (mul_le_mul_of_nonneg_right (hG_bd τ) (norm_nonneg _))) (norm_nonneg _)
                    _ = M * ‖f τ‖ * ‖fSeq k τ - f τ‖ := by ring)
              calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
                _ ≤ M * ‖fSeq k τ‖ * ‖fSeq k τ - f τ‖ + M * ‖f τ‖ * ‖fSeq k τ - f τ‖ :=
                    add_le_add hA hB
                _ = M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖ := by ring
            calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
              _ = |cSeq k τ - c τ| * |FsqSeq k τ| + |c τ| * |FsqSeq k τ - Fsq τ| := by
                  rw [abs_mul, abs_mul]
              _ ≤ |cSeq k τ - c τ| * |FsqSeq k τ| +
                    C_bd * (M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖) :=
                  add_le_add le_rfl (mul_le_mul (hc_bd τ hτc) hFd (abs_nonneg _) hC_bd_pos.le)
              _ = _ := by ring
        _ = (∫ τ in Ioo a b, |cSeq k τ - c τ| * |FsqSeq k τ|) +
              ∫ τ in Ioo a b, C_bd * M * (‖fSeq k τ‖ + ‖f τ‖) * ‖fSeq k τ - f τ‖ :=
            integral_add hi1 hi2
        _ < ε / 2 + ε / 2 := add_lt_add h1k h2k
        _ = ε := add_halves ε
    have heq : ∫ τ in a..b, (T - τ + lam) * Fsq τ / (2 * weightedEnergy Ω T lam x₀ u τ) =
        ∫ τ in a..b, c τ * Fsq τ :=
      intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [c, Fsq]; ring
    rw [heq]
    exact hcF_lim.congr' (.of_forall fun k ↦
      intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [cSeq, FsqSeq]; ring)
  have hLHS_lim : Tendsto (fun k ↦ (T - b + lam) * weightedFrequency Ω T lam x₀ (uSeq k) b -
      (T - a + lam) * weightedFrequency Ω T lam x₀ (uSeq k) a) atTop
      (𝓝 ((T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a)) :=
    (tendsto_const_nhds.mul (hN_unif.tendsto_at ⟨hab, le_rfl⟩)).sub
      (tendsto_const_nhds.mul (hN_unif.tendsto_at ⟨le_rfl, hab⟩))
  refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim ?_
  filter_upwards [hne_k] with k hnek
  have huVk_cont : Continuous (uVSeq k) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (huV_deriv k τ).differentiableAt.continuousAt
  exact mul_weightedFrequency_sub_le_half hΩ hstar hlam ha hab hb (fun _ _ ↦ rfl)
    huVk_cont.continuousOn (hf_cont k).continuousOn (fun τ _ ↦ huV_deriv k τ)
    (fun τ _ v ↦ hpde_k k τ v) hnek

/-- **Integrated Lemma 1(ii) for general weak solutions of (2.1)** on any `[a, b] ⊆ (0, T]` with
`u ≠ 0` on `[a, b]`, on star-convex `Ω`. -/
theorem mul_weightedFrequency_sub_le_of_isInhomogeneousHeatSolution
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hstar : StarConvex ℝ x₀ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ := by
  have hw := (isWeakDirichletHeatEvolution_iff Ω T f u).1
    ((isInhomogeneousHeatSolution_iff Ω T f u).1 hu)
  rcases hw with ⟨_, hu_cont, hf_mem, _⟩
  have hsub_Ioc : Icc a b ⊆ Ioc 0 T := fun τ hτ ↦ ⟨lt_of_lt_of_le ha hτ.1, hτ.2.trans hb⟩
  have hs : ∀ τ ∈ Icc a b, 0 < T - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  obtain ⟨M, _, G_op, hG_cont, hG_bd, hG_in⟩ :=
    exists_continuous_backwardCaloricOp hΩ T lam a b hab (hs b ⟨hab, le_rfl⟩) x₀ ℝ
  have hu_ab : ContinuousOn u (Icc a b) := hu_cont.mono (hsub_Ioc.trans Ioc_subset_Icc_self)
  have hH_cont := continuousOn_weightedEnergy hΩ x₀ hu_ab hs
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩ hH_cont
  let c₀ := weightedEnergy Ω T lam x₀ u t_min
  have hc₀ : 0 < c₀ := weightedEnergy_pos_of_ne_zero Ω (hs t_min ht_min) x₀ (hne t_min ht_min)
  have hwt_cont : Continuous (fun τ : ℝ ↦ T - τ + lam) :=
    (continuous_const.sub continuous_id).add continuous_const
  let C_bd := (T - a + lam) / c₀ + 1
  have hC_pos : 0 < C_bd := by have := hs a ⟨le_rfl, hab⟩; positivity
  have hc₁_int : IntervalIntegrable (fun τ ↦ (T - τ + lam) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
        (2 * weightedEnergy Ω T lam x₀ u τ)) volume a b := by
    have hi := intervalIntegrable_weighted_sq_div x₀ hC_pos hG_cont hG_bd hG_in
      (hwt_cont.continuousOn.div (continuousOn_const.mul hH_cont)
        fun τ hτ ↦ (mul_pos zero_lt_two (hc₀.trans_le (hmin hτ))).ne')
      (fun τ hτ ↦ by
        dsimp only [Pi.div_apply, Pi.mul_apply]
        have hmin_τ : c₀ ≤ weightedEnergy Ω T lam x₀ u τ := hmin hτ
        rw [abs_of_nonneg (div_nonneg (hs τ hτ).le (mul_pos zero_lt_two (hc₀.trans_le hmin_τ)).le)]
        calc (T - τ + lam) / (2 * weightedEnergy Ω T lam x₀ u τ)
            ≤ (T - a + lam) / c₀ := div_le_div₀ (hs a ⟨le_rfl, hab⟩).le (by linarith [hτ.1])
              hc₀ (by linarith)
          _ ≤ C_bd := le_add_of_nonneg_right zero_le_one)
      (hf_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha.le hb) le_rfl))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hi.congr (.of_forall fun τ ↦ by dsimp only [Pi.div_apply, Pi.mul_apply]; ring))
  have hc₂_int : IntervalIntegrable (fun τ ↦ (T - τ + lam) *
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
        weightedEnergy Ω T lam x₀ u τ) volume a b := by
    have hi := intervalIntegrable_weighted_sq_div x₀ hC_pos hG_cont hG_bd hG_in
      (hwt_cont.continuousOn.div hH_cont fun τ hτ ↦ (hc₀.trans_le (hmin hτ)).ne')
      (fun τ hτ ↦ by
        dsimp only [Pi.div_apply]
        rw [abs_of_nonneg (div_nonneg (hs τ hτ).le (hc₀.trans_le (hmin hτ)).le)]
        exact (div_le_div₀ (hs a ⟨le_rfl, hab⟩).le (by linarith [hτ.1]) hc₀
          (hmin hτ)).trans (le_add_of_nonneg_right zero_le_one))
      (hf_mem.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha.le hb) le_rfl))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hi.congr (.of_forall fun τ ↦ by dsimp only [Pi.div_apply]; ring))
  refine (mul_weightedFrequency_sub_le_half_of_isInhomogeneousHeatSolution hΩ hstar hlam ha hab hb
    hu hne).trans (intervalIntegral.integral_mono_on hab hc₁_int hc₂_int fun τ hτ ↦ ?_)
  have hH := weightedEnergy_pos_of_ne_zero Ω (hs τ hτ) x₀ (hne τ hτ)
  have hnum : 0 ≤ (T - τ + lam) * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ :=
    mul_nonneg (hs τ hτ).le (integral_nonneg fun x ↦
      mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos (hs τ hτ) x₀ x).le)
  rw [div_le_div_iff₀ (by positivity) hH]; nlinarith

/-- Sharp integrated Lemma 1(ii) for general weak solutions of (2.1) on convex `Ω` with `x₀ ∈ Ω`. -/
theorem mul_weightedFrequency_sub_le_half_of_isInhomogeneousHeatSolution_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          (2 * weightedEnergy Ω T lam x₀ u τ) :=
  mul_weightedFrequency_sub_le_half_of_isInhomogeneousHeatSolution hΩ (hconv.starConvex hx₀)
    hlam ha hab hb hu hne

/-- Integrated Lemma 1(ii) for general weak solutions of (2.1) on convex `Ω` with `x₀ ∈ Ω`. -/
theorem mul_weightedFrequency_sub_le_of_isInhomogeneousHeatSolution_of_convex
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) {T lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T)
    {f u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsInhomogeneousHeatSolution Ω T f u) (hne : ∀ t ∈ Icc a b, u t ≠ 0) :
    (T - b + lam) * weightedFrequency Ω T lam x₀ u b -
        (T - a + lam) * weightedFrequency Ω T lam x₀ u a ≤
      ∫ τ in a..b, (T - τ + lam) *
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          (f τ x) ^ 2 * backwardCaloricAt n T lam x₀ x τ) /
          weightedEnergy Ω T lam x₀ u τ :=
  mul_weightedFrequency_sub_le_of_isInhomogeneousHeatSolution hΩ (hconv.starConvex hx₀)
    hlam ha hab hb hu hne

end WeakSolutionLemma1

end Papers.arxiv_1707_07744

end
