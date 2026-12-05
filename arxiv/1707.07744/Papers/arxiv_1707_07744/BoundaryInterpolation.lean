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

public import Papers.arxiv_1707_07744.BackwardEstimate
public import Papers.arxiv_1707_07744.BoundaryCutoffs
public import Papers.arxiv_1707_07744.FrequencyMonotonicity
public import PaperLib.Analysis.PDE.DirichletHeatCutoff

import Papers.arxiv_1707_07744.FrequencyEnergy
import Papers.arxiv_1707_07744.FrequencySmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative Boundary Interpolation Estimate (Lemma 6)

Formalizes Subsection 3.2 (`Lemma 6`, `Eq. (3.13)`) of Can Zhang's *Quantitative unique
continuation for the heat equation with Coulomb potentials* (`arXiv:1707.07744v1`,
`main.tex:976–1170`) on `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`) under standard Lean axioms:

* **Frequency integration (`Eqs. (3.17)–(3.19)`)** (`gronwall_frequency_bound`,
  `integral_frequency_le_log_energy`, `log_weightedEnergy_ratio_le`): Grönwall integration of the
  localized frequency differential inequality and logarithmic energy ratio estimate.
* **Boundary interpolation (`interpolation_upto_boundary`,
  `interpolation_upto_boundary_global`)**: localized three-ball interpolation estimate
  `Eq. (3.13)` on `Ω ∩ B_R(x₀)` with constants `N ≥ 1` and `θ ∈ (0, 1)` independent of
  `x₀`, `T ∈ (0, 1]`, and `u`.
* **Intended-domain witness (`exists_interpolation_upto_boundary_witness`)**: concrete realization
  on `ball 0 2 ⊂ ℝ³` with a ball `ball x₀ R` crossing `frontier Ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_1707_07744

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Frequency Integration (`Eqs. (3.17)–(3.19)`) -/

section FrequencyIntegration

private lemma gronwall_frequency_bound {n : ℕ}
    {Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_B : IsBounded (Ω_B : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hstar_B : StarConvex ℝ x₀ (Ω_B : Set (EuclideanSpace ℝ (Fin n))))
    {T' lam a' b' K C_cut2 : ℝ} (hlam : 0 < lam) (hT'1 : T' ≤ 1)
    (ha' : 0 < a') (hab' : a' < b') (hb'T' : b' < T')
    (hK : 0 ≤ K) (hC_cut2 : 0 ≤ C_cut2) (hb_len : b' - a' = T' - b')
    (hTa' : T' - a' + lam ≤ 2 * (T' - a'))
    {zV_shift zV'_shift : ℝ → TauCeti.W1p0 volume Ω_B 2}
    {f_shift z_shift : ℝ → Lp ℝ 2 (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n))))}
    (hz_val : ∀ τ ∈ Ioc 0 T', TauCeti.W1p0.valueL (zV_shift τ) = z_shift τ)
    (hzV_cont : ContinuousOn zV_shift (Icc a' T'))
    (hderiv : ∀ τ ∈ Ioo a' T', HasDerivAt zV_shift (zV'_shift τ) τ)
    (hpde : ∀ τ ∈ Ioo a' T', ∀ v : TauCeti.W1p0 volume Ω_B 2,
      ⟪TauCeti.W1p0.valueL (zV'_shift τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (zV_shift τ : TauCeti.W1p volume Ω_B 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω_B 2)⟫_ℝ =
        ⟪f_shift τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a' T', z_shift τ ≠ 0)
    (h21_3 : ∀ τ ∈ Icc a' T',
      (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
            (f_shift τ x) ^ 2 * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy Ω_B T' lam x₀ z_shift τ ≤
        K * weightedFrequency Ω_B T' lam x₀ z_shift τ +
          (n : ℝ) * K / (4 * (T' - τ + lam)) + C_cut2) :
    lam * weightedFrequency Ω_B T' lam x₀ z_shift T' ≤
      Real.exp K * (4 * (∫ s in a'..b', weightedFrequency Ω_B T' lam x₀ z_shift s) +
        ((n : ℝ) * K / 4 + 2 * C_cut2)) := by
  let N := weightedFrequency Ω_B T' lam x₀ z_shift
  let R_fn : ℝ → ℝ := fun τ ↦ (n : ℝ) * K / (4 * (T' - τ + lam)) + C_cut2
  have hsub_Ioc : Icc a' T' ⊆ Ioc 0 T' := fun τ hτ ↦ ⟨lt_of_lt_of_le ha' hτ.1, hτ.2⟩
  have hs_pos : ∀ τ ∈ Icc a' T', 0 < T' - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
  have hN_cont : ContinuousOn N (Icc a' T') :=
    continuousOn_weightedFrequency_of_lift hΩ_B x₀ hzV_cont
      (fun τ hτ ↦ hz_val τ (hsub_Ioc hτ)) hne hs_pos
  have hR_cont : ContinuousOn R_fn (Icc a' T') := by
    have hd : ContinuousOn (fun τ : ℝ ↦ 4 * (T' - τ + lam)) (Icc a' T') :=
      (continuous_const.mul
        ((continuous_const.sub continuous_id).add continuous_const)).continuousOn
    exact (continuousOn_const.div hd fun τ hτ ↦
      (mul_pos (by norm_num) (hs_pos τ hτ)).ne').add continuousOn_const
  have hpt : ∀ s ∈ Icc a' b',
      lam * N T' ≤ Real.exp K * (2 * (T' - a') * N s + ((n : ℝ) * K / 4 + 2 * C_cut2)) := by
    intro s hs
    have hIcc_s : Icc s T' ⊆ Icc a' T' := Icc_subset_Icc_left hs.1
    have hIoo_s : Ioo s T' ⊆ Ioo a' T' := Ioo_subset_Ioo_left hs.1
    have hsT' : s ≤ T' := hs.2.trans hb'T'.le
    have hgr := exp_mul_sub_weighted_le_of_deriv_le N R_fn T' lam s T' K hsT' (by linarith)
      (hN_cont.mono hIcc_s)
      (fun τ hτ ↦ differentiableAt_weightedFrequency hΩ_B hlam x₀ hz_val
        ⟨lt_trans (lt_of_lt_of_le ha' hs.1) hτ.1, hτ.2⟩
        (hne τ (hIcc_s (Ioo_subset_Icc_self hτ))) (hderiv τ (hIoo_s hτ)))
      (hR_cont.mono hIcc_s)
      (fun τ hτ ↦ by
        have hτ_ab : τ ∈ Ioo a' T' := hIoo_s hτ
        have hd := deriv_weightedFrequency_le hΩ_B hstar_B hlam hz_val
          ⟨lt_trans ha' hτ_ab.1, hτ_ab.2⟩
          (hne τ (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self hτ)))
          (hderiv τ hτ_ab) (hpde τ hτ_ab)
        have hτ21 := h21_3 τ (hIcc_s (Ioo_subset_Icc_self hτ))
        dsimp only [N, R_fn]
        linarith only [hd, hτ21])
    have hexp_s : Real.exp (-K * s) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hK (lt_of_lt_of_le ha' hs.1).le)
    have hN_nn : 0 ≤ N s := weightedFrequency_nonneg Ω_B (hs_pos s (hIcc_s ⟨le_rfl, hsT'⟩)) x₀ _
    have hterm1 : Real.exp (-K * s) * (T' - s + lam) * N s ≤ 2 * (T' - a') * N s := by
      have hts : T' - s + lam ≤ 2 * (T' - a') := by linarith [hs.1, hTa']
      calc _ ≤ 1 * (2 * (T' - a')) * N s :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hexp_s hts (hs_pos s (hIcc_s ⟨le_rfl, hsT'⟩)).le zero_le_one) hN_nn
        _ = 2 * (T' - a') * N s := by ring
    have hint_R : ∫ τ in s..T', Real.exp (-K * τ) * (T' - τ + lam) * R_fn τ ≤
        (n : ℝ) * K / 4 + 2 * C_cut2 := by
      have hwt_cont : ContinuousOn (fun τ ↦ Real.exp (-K * τ) * (T' - τ + lam) * R_fn τ)
          (Icc s T') :=
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          ((continuous_const.sub continuous_id).add continuous_const)).continuousOn).mul
          (hR_cont.mono hIcc_s)
      have hmono := intervalIntegral.integral_mono_on hsT'
        (hwt_cont.intervalIntegrable_of_Icc hsT')
        (intervalIntegrable_const :
          IntervalIntegrable (fun _ ↦ (n : ℝ) * K / 4 + 2 * C_cut2) volume s T')
        fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := (lt_of_lt_of_le ha' (hs.1.trans hτ.1)).le
          have hexp_τ : Real.exp (-K * τ) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_mul]
            exact neg_nonpos.mpr (mul_nonneg hK hτ0)
          have hs_τ : 0 < T' - τ + lam := hs_pos τ (hIcc_s hτ)
          have hτ_le : T' - τ + lam ≤ 2 * (T' - a') := by linarith [hs.1, hτ.1, hTa']
          have hR_τ : 0 ≤ R_fn τ := by dsimp [R_fn]; positivity
          have hprod : (T' - τ + lam) * R_fn τ = (n : ℝ) * K / 4 + C_cut2 * (T' - τ + lam) := by
            dsimp [R_fn]; field_simp [hs_τ.ne']
          calc Real.exp (-K * τ) * (T' - τ + lam) * R_fn τ
              ≤ 1 * ((T' - τ + lam) * R_fn τ) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hexp_τ (mul_nonneg hs_τ.le hR_τ)
            _ = (n : ℝ) * K / 4 + C_cut2 * (T' - τ + lam) := by rw [one_mul, hprod]
            _ ≤ (n : ℝ) * K / 4 + C_cut2 * (2 * (T' - a')) := by gcongr
            _ ≤ (n : ℝ) * K / 4 + C_cut2 * 2 := by
                have h2Ta : 2 * (T' - a') ≤ 2 := by linarith only [hT'1, ha']
                gcongr
            _ = (n : ℝ) * K / 4 + 2 * C_cut2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : T' - s ≤ 1 := by linarith only [hs.1, hT'1, ha']
      exact hmono.trans (mul_le_of_le_one_left (by positivity) hlen)
    have h_sub : Real.exp (-K * T') * lam * N T' ≤
        2 * (T' - a') * N s + ((n : ℝ) * K / 4 + 2 * C_cut2) := by
      have hT_eq : T' - T' + lam = lam := by ring
      rw [hT_eq] at hgr
      linarith only [hgr, hterm1, hint_R]
    have hmul := mul_le_mul_of_nonneg_left h_sub (Real.exp_pos (K * T')).le
    have hcan : Real.exp (K * T') * (Real.exp (-K * T') * lam * N T') = lam * N T' := by
      have he : Real.exp (K * T') * Real.exp (-K * T') = 1 := by
        rw [← Real.exp_add]; simp
      calc _ = (Real.exp (K * T') * Real.exp (-K * T')) * (lam * N T') := by ring
        _ = lam * N T' := by rw [he, one_mul]
    have hexp_K : Real.exp (K * T') ≤ Real.exp K :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hT'1)
    have hrhs_nn : 0 ≤ 2 * (T' - a') * N s + ((n : ℝ) * K / 4 + 2 * C_cut2) := by
      have : 0 ≤ T' - a' := by linarith [hb'T', hab']
      positivity
    rw [hcan] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hexp_K hrhs_nn)
  have hN_ab : IntervalIntegrable N volume a' b' :=
    (hN_cont.mono (Icc_subset_Icc_right hb'T'.le)).intervalIntegrable_of_Icc hab'.le
  have hint := intervalIntegral.integral_mono_on hab'.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ lam * N T') volume a' b')
    ((hN_ab.const_mul (2 * (T' - a')) |>.add intervalIntegrable_const).const_mul (Real.exp K))
    hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hN_ab.const_mul (2 * (T' - a'))) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hlen_pos : 0 < b' - a' := sub_pos.mpr hab'
  have hlen_eq : T' - a' = 2 * (b' - a') := by linarith [hb_len]
  have hdiv := (div_le_div_iff_of_pos_right hlen_pos).mpr hint
  have h_l : (b' - a') * (lam * N T') / (b' - a') = lam * N T' := by field_simp [hlen_pos.ne']
  have h_r : Real.exp K * (2 * (T' - a') * (∫ x in a'..b', N x) +
      (b' - a') * ((n : ℝ) * K / 4 + 2 * C_cut2)) / (b' - a') =
      Real.exp K * (4 * (∫ x in a'..b', N x) + ((n : ℝ) * K / 4 + 2 * C_cut2)) := by
    rw [hlen_eq]; field_simp [hlen_pos.ne']; ring
  rwa [h_l, h_r] at hdiv

private lemma integral_frequency_le_log_energy {n : ℕ}
    {Ω_B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_B : IsBounded (Ω_B : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n)) {T' lam a' b' C_1' : ℝ}
    (hlam : 0 < lam) (ha' : 0 < a') (hab' : a' < b') (hb'T' : b' < T')
    (hC_1' : 0 ≤ C_1') (hb_len : b' - a' = T' - b') (hb_le1 : b' - a' ≤ 1)
    {zV_shift zV'_shift : ℝ → TauCeti.W1p0 volume Ω_B 2}
    {f_shift z_shift : ℝ → Lp ℝ 2 (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n))))}
    (hz_val : ∀ τ ∈ Ioc 0 T', TauCeti.W1p0.valueL (zV_shift τ) = z_shift τ)
    (hzV_cont : ContinuousOn zV_shift (Icc a' b'))
    (hf_cont : ContinuousOn f_shift (Icc a' b'))
    (hderiv : ∀ τ ∈ Ioo a' b', HasDerivAt zV_shift (zV'_shift τ) τ)
    (hpde : ∀ τ ∈ Ioo a' b', ∀ v : TauCeti.W1p0 volume Ω_B 2,
      ⟪TauCeti.W1p0.valueL (zV'_shift τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (zV_shift τ : TauCeti.W1p volume Ω_B 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω_B 2)⟫_ℝ =
        ⟪f_shift τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a' b', z_shift τ ≠ 0)
    (h21_4 : ∀ τ ∈ Icc a' b',
      (∫ x in (Ω_B : Set (EuclideanSpace ℝ (Fin n))),
            z_shift τ x * f_shift τ x * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy Ω_B T' lam x₀ z_shift τ ≤
        (1 / 2 : ℝ) * weightedFrequency Ω_B T' lam x₀ z_shift τ +
          (n : ℝ) / (8 * (T' - τ + lam)) + C_1') :
    ∫ s in a'..b', weightedFrequency Ω_B T' lam x₀ z_shift s ≤
      Real.log (weightedEnergy Ω_B T' lam x₀ z_shift a' /
        weightedEnergy Ω_B T' lam x₀ z_shift b') + (n : ℝ) / 4 + 2 * C_1' := by
  have hlog := half_log_weightedEnergy_div_eq_integral hΩ_B hlam ha' hab'.le hb'T'.le x₀
    hz_val hzV_cont hf_cont hderiv hpde hne
  have hsub_Ioc : Icc a' b' ⊆ Ioc 0 T' := fun τ hτ ↦ ⟨lt_of_lt_of_le ha' hτ.1, hτ.2.trans hb'T'.le⟩
  have hs_pos : ∀ τ ∈ Icc a' b', 0 < T' - τ + lam := fun τ hτ ↦ by linarith [(hsub_Ioc hτ).2]
  have hz_cont : ContinuousOn z_shift (Icc a' b') :=
    (TauCeti.W1p0.valueL.continuous.comp_continuousOn hzV_cont).congr
      fun τ hτ ↦ (hz_val τ (hsub_Ioc hτ)).symm
  have hH_cont := continuousOn_weightedEnergy hΩ_B x₀ hz_cont hs_pos
  have hH_pos : ∀ τ ∈ Icc a' b', 0 < weightedEnergy Ω_B T' lam x₀ z_shift τ := fun τ hτ ↦
    weightedEnergy_pos_of_ne_zero Ω_B (hs_pos τ hτ) x₀ (hne τ hτ)
  have hN_cont := continuousOn_weightedFrequency_of_lift hΩ_B x₀ hzV_cont
    (fun τ hτ ↦ hz_val τ (hsub_Ioc hτ)) hne hs_pos
  have hF_cont : ContinuousOn (fun τ ↦
      (∫ x in (Ω_B : Set _), z_shift τ x * f_shift τ x * backwardCaloricAt n T' lam x₀ x τ) /
        weightedEnergy Ω_B T' lam x₀ z_shift τ) (Icc a' b') :=
    (continuousOn_integral_mul_backwardCaloricAt hΩ_B x₀ hz_cont hf_cont hs_pos).div hH_cont
      fun τ hτ ↦ (hH_pos τ hτ).ne'
  have hN_int : IntervalIntegrable (weightedFrequency Ω_B T' lam x₀ z_shift) volume a' b' :=
    hN_cont.intervalIntegrable_of_Icc hab'.le
  have hF_int : IntervalIntegrable (fun τ ↦
      (∫ x in (Ω_B : Set _), z_shift τ x * f_shift τ x * backwardCaloricAt n T' lam x₀ x τ) /
        weightedEnergy Ω_B T' lam x₀ z_shift τ) volume a' b' :=
    hF_cont.intervalIntegrable_of_Icc hab'.le
  have hrem_cont : ContinuousOn (fun τ ↦ (n : ℝ) / (8 * (T' - τ + lam)) + C_1') (Icc a' b') :=
    (continuousOn_const.div
      ((continuous_const.mul ((continuous_const.sub continuous_id).add
        continuous_const)).continuousOn)
      fun τ hτ ↦ (mul_pos (by norm_num) (hs_pos τ hτ)).ne').add continuousOn_const
  have hrem_int : IntervalIntegrable (fun τ ↦ (n : ℝ) / (8 * (T' - τ + lam)) + C_1')
      volume a' b' := hrem_cont.intervalIntegrable_of_Icc hab'.le
  have hmono := intervalIntegral.integral_mono_on hab'.le
    ((hN_int.const_mul (1 / 2 : ℝ)).sub hrem_int) (hN_int.sub hF_int)
    fun τ hτ ↦ by
      have hτ4 := h21_4 τ hτ
      linarith only [hτ4]
  rw [intervalIntegral.integral_sub (hN_int.const_mul (1 / 2 : ℝ)) hrem_int,
    intervalIntegral.integral_const_mul] at hmono
  have hrem_le : ∫ τ in a'..b', ((n : ℝ) / (8 * (T' - τ + lam)) + C_1') ≤
      (n : ℝ) / 8 + C_1' := by
    have hm : ∫ τ in a'..b', ((n : ℝ) / (8 * (T' - τ + lam)) + C_1') ≤
        ∫ _ in a'..b', ((n : ℝ) / (8 * (b' - a')) + C_1') :=
      intervalIntegral.integral_mono_on hab'.le hrem_int intervalIntegrable_const
        fun τ hτ ↦ by
          have hlen_pos : 0 < b' - a' := sub_pos.mpr hab'
          have hden_ge : b' - a' ≤ T' - τ + lam := by linarith [hτ.2, hb_len]
          have h1 : (n : ℝ) / (8 * (T' - τ + lam)) ≤ (n : ℝ) / (8 * (b' - a')) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
          linarith only [h1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hlen_pos : 0 < b' - a' := sub_pos.mpr hab'
    have hcalc : (b' - a') * ((n : ℝ) / (8 * (b' - a')) + C_1') =
        (n : ℝ) / 8 + (b' - a') * C_1' := by field_simp [hlen_pos.ne']
    rw [hcalc] at hm
    have hC1 : (b' - a') * C_1' ≤ 1 * C_1' := mul_le_mul_of_nonneg_right hb_le1 hC_1'
    linarith only [hm, hC1]
  linarith only [hlog, hmono, hrem_le]

private lemma log_weightedEnergy_ratio_le {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))} (x₀ : EuclideanSpace ℝ (Fin n))
    {k R δ T' lam t₁ C_b h₀ a' b' : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hC_b : 0 < C_b) (hh₀ : 0 < h₀) (hlam : 0 < lam)
    (hab' : a' < b') (hb'T' : b' < T')
    (hTa'_le : T' - a' ≤ 2 * (T' - b'))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ_1 : ∀ x, |ψ x| ≤ 1)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {z_shift : ℝ → Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens _) : Set _))}
    (hza_ae : z_shift a' =ᵐ[volume.restrict ((Ω ⊓ B : Opens _) : Set _)]
      fun x ↦ ψ x * u (t₁ + a') x)
    (hzb_ae : z_shift b' =ᵐ[volume.restrict ((Ω ⊓ B : Opens _) : Set _)]
      fun x ↦ ψ x * u (t₁ + b') x)
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set _))
    (hu0 : u 0 ≠ 0)
    (hback_b : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u (t₁ + b') x) ^ 2)
    (hu_a_norm : ‖u (t₁ + a')‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) :
    Real.log (weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift a' /
        weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift b') ≤
      max 0 (Real.log C_b) + 4 * k ^ 2 + 1 / h₀ + ((1 + δ) * R) ^ 2 / (2 * (T' - a')) := by
  let Ω_B := Ω ⊓ B
  have hsub : (Ω_B : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_subset_coe.mpr inf_le_left
  have hsa : 0 < T' - a' + lam := by linarith
  have hsb : 0 < T' - b' + lam := by linarith
  have hTb_pos : 0 < T' - b' := sub_pos.mpr hb'T'
  have hTa_pos : 0 < T' - a' := by linarith
  have hHa_ub : weightedEnergy Ω_B T' lam x₀ z_shift a' ≤
      (T' - a' + lam) ^ (-(n : ℝ) / 2) * (Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) := by
    rw [weightedEnergy_def]
    have hi_l : Integrable (fun x ↦ (z_shift a' x) ^ 2 * backwardCaloricAt n T' lam x₀ x a')
        (volume.restrict (Ω_B : Set _)) := by
      have h1 := integrable_sq_on Ω_B (z_shift a')
      refine (h1.const_mul ((T' - a' + lam) ^ (-(n : ℝ) / 2))).mono'
        (h1.aestronglyMeasurable.mul (contDiff_backwardCaloricAt n T' lam x₀
          a').continuous.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (backwardCaloricAt_pos hsa x₀ x).le),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (backwardCaloricAt_le hsa x₀ x) (sq_nonneg _)
    have hi_r : Integrable (fun x ↦ (u (t₁ + a') x) ^ 2 * (T' - a' + lam) ^ (-(n : ℝ) / 2))
        (volume.restrict (Ω_B : Set _)) :=
      ((integrable_sq_on Ω (u (t₁ + a'))).mono_measure
        (Measure.restrict_mono hsub le_rfl)).mul_const _
    have hm1 : ∫ x in (Ω_B : Set _), (z_shift a' x) ^ 2 * backwardCaloricAt n T' lam x₀ x a' ≤
        ∫ x in (Ω_B : Set _), (u (t₁ + a') x) ^ 2 * (T' - a' + lam) ^ (-(n : ℝ) / 2) := by
      refine integral_mono_ae hi_l hi_r ?_
      filter_upwards [hza_ae] with x hx
      have hz_le : (z_shift a' x) ^ 2 ≤ (u (t₁ + a') x) ^ 2 := by
        rw [hx, mul_pow]
        have hψsq : ψ x ^ 2 ≤ 1 := by
          have := pow_le_pow_left₀ (abs_nonneg (ψ x)) (hψ_1 x) 2
          simpa [sq_abs] using this
        exact mul_le_of_le_one_left (sq_nonneg _) hψsq
      exact mul_le_mul hz_le (backwardCaloricAt_le hsa x₀ x)
        (backwardCaloricAt_pos hsa x₀ x).le (sq_nonneg _)
    have hm2 : ∫ x in (Ω_B : Set _), (u (t₁ + a') x) ^ 2 ≤ ‖u (t₁ + a')‖ ^ 2 := by
      have hnorm : ‖u (t₁ + a')‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖u (t₁ + a') x‖ ^ 2 := by
        simpa using (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (u (t₁ + a'))).symm
      rw [hnorm]
      have : ∫ x in (Ω_B : Set _), (u (t₁ + a') x) ^ 2 =
          ∫ x in (Ω_B : Set _), ‖u (t₁ + a') x‖ ^ 2 :=
        integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
      rw [this]
      have hi_u2 : IntegrableOn (fun x ↦ ‖u (t₁ + a') x‖ ^ 2)
          (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
        (integrable_sq_on Ω (u (t₁ + a'))).congr
          (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
      exact setIntegral_mono_set hi_u2 (.of_forall fun _ ↦ by positivity) hsub.eventuallySubset
    rw [integral_mul_const] at hm1
    calc _ ≤ (∫ x in (Ω_B : Set _), (u (t₁ + a') x) ^ 2) *
            (T' - a' + lam) ^ (-(n : ℝ) / 2) := hm1
      _ = (T' - a' + lam) ^ (-(n : ℝ) / 2) * ∫ x in (Ω_B : Set _), (u (t₁ + a') x) ^ 2 :=
          mul_comm _ _
      _ ≤ (T' - a' + lam) ^ (-(n : ℝ) / 2) * ‖u (t₁ + a')‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hm2 (Real.rpow_nonneg hsa.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hu_a_norm (Real.rpow_nonneg hsa.le _)
  have hHb_lb := weightedEnergy_shift_lower x₀ hR hδ hC_b hsb hψ_one hzb_ae hB_sub hback_b
  have hpow_le : (T' - a' + lam) ^ (-(n : ℝ) / 2) ≤ (T' - b' + lam) ^ (-(n : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hsb (by linarith)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by norm_num))
  have hHa_ub' : weightedEnergy Ω_B T' lam x₀ z_shift a' ≤
      (T' - b' + lam) ^ (-(n : ℝ) / 2) * (Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) :=
    hHa_ub.trans (mul_le_mul_of_nonneg_right hpow_le (by positivity))
  have hpow_pos : 0 < (T' - b' + lam) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos hsb _
  have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  have hHb_pos : 0 < weightedEnergy Ω_B T' lam x₀ z_shift b' :=
    lt_of_lt_of_le (mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_b) (Real.exp_pos _)) hu0_pos)
      (mul_pos hpow_pos (Real.exp_pos _))) hHb_lb
  by_cases hHa0 : weightedEnergy Ω_B T' lam x₀ z_shift a' = 0
  · have hdiv : weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift a' /
        weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift b' = 0 := by
      change weightedEnergy Ω_B T' lam x₀ z_shift a' /
        weightedEnergy Ω_B T' lam x₀ z_shift b' = 0
      rw [hHa0, zero_div]
    rw [hdiv, Real.log_zero]
    have hlog_nn : 0 ≤ max 0 (Real.log C_b) := le_max_left _ _
    positivity
  have hHa_pos : 0 < weightedEnergy Ω_B T' lam x₀ z_shift a' :=
    lt_of_le_of_ne (weightedEnergy_nonneg Ω_B hsa x₀ z_shift) (Ne.symm hHa0)
  have hratio_le : weightedEnergy Ω_B T' lam x₀ z_shift a' /
        weightedEnergy Ω_B T' lam x₀ z_shift b' ≤
      C_b * Real.exp (4 * k ^ 2 + 1 / h₀ + ((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam))) := by
    have hdiv := div_le_div₀ (by positivity) hHa_ub'
      (mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_b) (Real.exp_pos _)) hu0_pos)
        (mul_pos hpow_pos (Real.exp_pos _))) hHb_lb
    have heq : (T' - b' + lam) ^ (-(n : ℝ) / 2) * (Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) /
        (C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 * ((T' - b' + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam))))) =
        C_b * Real.exp (4 * k ^ 2 + 1 / h₀ + ((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam))) := by
      rw [show (-1 : ℝ) / h₀ = -(1 / h₀) from by ring,
        show -((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam)) =
          -(((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam))) from by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp [hC_b.ne', hpow_pos.ne', hu0_pos.ne', (Real.exp_pos (1 / h₀)).ne',
        (Real.exp_pos (((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam)))).ne']
    exact hdiv.trans_eq heq
  have hlog := Real.log_le_log (div_pos hHa_pos hHb_pos) hratio_le
  rw [Real.log_mul hC_b.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hCb_le : Real.log C_b ≤ max 0 (Real.log C_b) := le_max_right _ _
  have hexp_le : ((1 + δ) * R) ^ 2 / (4 * (T' - b' + lam)) ≤
      ((1 + δ) * R) ^ 2 / (2 * (T' - a')) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hTa'_le, hlam])
  linarith only [hlog, hCb_le, hexp_le]

end FrequencyIntegration

/-! ### Quantitative Boundary Interpolation (`Lemma 6`, `Eq. (3.13)`) -/

section InterpolationUptoBoundary

private lemma norm_fderiv_fderiv_le_norm_fderiv_grad_local {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ ‖fderiv ℝ (∇ ψ) x‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have heq : fderiv ℝ ψ = fun y ↦ L (∇ ψ y) := by
    funext y
    simp only [L, _root_.gradient, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  have hgrad_cd : ContDiff ℝ ∞ (∇ ψ) := by
    have hf : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
    exact (InnerProductSpace.toDual ℝ
      E).symm.toLinearIsometry.toContinuousLinearMap.contDiff.comp hf
  have hcomp : HasFDerivAt (fun y ↦ L (∇ ψ y)) (L.comp (fderiv ℝ (∇ ψ) x)) x :=
    L.hasFDerivAt.comp x ((hgrad_cd.differentiable (by simp) x).hasFDerivAt)
  rw [heq, hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le L (fderiv ℝ (∇ ψ) x)).trans ?_
  have hL : ‖L‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  exact (mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _)

private lemma exists_uniform_annulus_cutoff (n : ℕ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    ∃ c_cut : ℝ, 0 ≤ c_cut ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin n),
        ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧
          EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)) ∧
          tsupport ψ ⊆ ball x₀ ((1 + 2 * δ) * R) ∧
          (∀ x, |ψ x| ≤ 1) ∧
          (∀ x, ‖∇ ψ x‖ ≤ 4 * c_cut / (δ * R)) ∧
          (∀ x, |Δ ψ x| ≤ 16 * (n : ℝ) * c_cut / (δ * R) ^ 2) ∧
          (∀ x ∈ ball x₀ ((1 + 3 * δ / 2) * R), ∇ ψ x = 0 ∧ Δ ψ x = 0) := by
  obtain ⟨c_cut, hc_cut, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨c_cut, hc_cut, fun x₀ ↦ ?_⟩
  let r_in := (1 + 3 * δ / 2) * R
  let r_out := (1 + 7 * δ / 4) * R
  have hr_in0 : 0 ≤ r_in := by positivity
  have hr_lt : r_in < r_out := by dsimp [r_in, r_out]; nlinarith
  obtain ⟨ψ, hψ, hψ_range, hψ_one, hψ_ts, hgrad, hhess⟩ := hcut x₀ hr_in0 hr_lt
  have hgap : r_out - r_in = δ * R / 4 := by dsimp [r_in, r_out]; ring
  refine ⟨ψ, hψ, hψ_range, hψ_one,
    hψ_ts.trans (closedBall_subset_ball (by dsimp [r_out]; nlinarith)),
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have h01 := hψ_range (mem_range_self x)
    rw [abs_of_nonneg h01.1]
    exact h01.2
  · have hgx := hgrad x
    rw [hgap] at hgx
    exact hgx.trans_eq (by field_simp [hδ.ne', hR.ne'])
  · have hΔ := (TauCeti.norm_laplacian_le ψ x).trans
      (mul_le_mul_of_nonneg_left (norm_fderiv_fderiv_le_norm_fderiv_grad_local hψ x)
        (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, finrank_euclideanSpace_fin] at hΔ
    have hhx := hhess x
    rw [hgap] at hhx
    calc |Δ ψ x| ≤ (n : ℝ) * ‖fderiv ℝ (∇ ψ) x‖ := hΔ
      _ ≤ (n : ℝ) * (c_cut / (δ * R / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left hhx (Nat.cast_nonneg _)
      _ = 16 * (n : ℝ) * c_cut / (δ * R) ^ 2 := by
          field_simp [hδ.ne', hR.ne']; ring
  · have hev : ψ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hx)
        fun y hy ↦ hψ_one (ball_subset_closedBall hy)
    refine ⟨?_, ?_⟩
    · rw [_root_.gradient, hev.fderiv_eq, fderiv_const_apply, map_zero]
    · rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const, Pi.zero_apply]

private lemma rpow_interpolation_le {A C E B : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hE : 0 < E) (hB : 0 < B)
    (hle : A ≤ (E / A) ^ B * C) :
    A ≤ E ^ (B / (1 + B)) * C ^ (1 - B / (1 + B)) := by
  have h1B : 0 < 1 + B := by linarith
  have hmul : A ^ (1 + B) ≤ E ^ B * C := by
    rw [Real.div_rpow hE.le hA.le] at hle
    have hAB : 0 < A ^ B := Real.rpow_pos_of_pos hA B
    have h1 := mul_le_mul_of_nonneg_right hle hAB.le
    have hpow : A * A ^ B = A ^ (1 + B) := by
      rw [Real.rpow_add hA, Real.rpow_one]
    have hrhs : E ^ B / A ^ B * C * A ^ B = E ^ B * C := by
      field_simp [hAB.ne']
    rwa [hpow, hrhs] at h1
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _) hmul (one_div_pos.mpr h1B).le
  rw [← Real.rpow_mul hA.le, mul_one_div_cancel h1B.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg hE.le _) hC, ← Real.rpow_mul hE.le] at hrpow
  have hexp1 : B * (1 / (1 + B)) = B / (1 + B) := by ring
  have hexp2 : 1 / (1 + B) = 1 - B / (1 + B) := by
    field_simp [h1B.ne']; ring
  rwa [hexp1, hexp2] at hrpow

private lemma u_norm_and_grad_bounds {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {k T : ℝ} (hT1 : T ≤ 1)
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) :
    (∀ s ∈ Icc 0 T, ‖u s‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * s) * ‖u 0‖ ^ 2) ∧
    (∀ s ∈ Ioc 0 T, ‖u s‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2) := by
  have h1 : ∀ s ∈ Icc 0 T, ‖u s‖ ^ 2 ≤ Real.exp (k ^ 2 / hardyMuStar n * s) * ‖u 0‖ ^ 2 :=
    fun s hs ↦ by
      simpa only [sub_zero] using norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hs.1 hs.2
  refine ⟨h1, fun s hs ↦ (h1 s (Ioc_subset_Icc_self hs)).trans ?_⟩
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  have hmu4 : (1 / 4 : ℝ) ≤ hardyMuStar n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hardyMuStar_apply]; nlinarith
  have hk_le : k ^ 2 / hardyMuStar n ≤ 4 * k ^ 2 := by
    rw [div_le_iff₀ hμ]
    calc k ^ 2 = 4 * k ^ 2 * (1 / 4 : ℝ) := by ring
      _ ≤ 4 * k ^ 2 * hardyMuStar n := mul_le_mul_of_nonneg_left hmu4 (by positivity)
  have hks : k ^ 2 / hardyMuStar n * s ≤ 4 * k ^ 2 :=
    (mul_le_mul_of_nonneg_right hk_le hs.1.le).trans
      (mul_le_of_le_one_right (by positivity) (hs.2.trans hT1))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hks) (sq_nonneg _)

private lemma step3_lambda_N_bound {n : ℕ}
    {C_b k C_1' C_cut2 K D₁ R_delta C_rem C_sing h₀ T' a' lam freq int_ab log_ratio : ℝ}
    (hD₁_pos : 0 < D₁) (hh₀_pos : 0 < h₀) (hTa'_eq : T' - a' = D₁ * h₀)
    (hC_rem : C_rem = Real.exp K * (4 * (max 0 (Real.log C_b) + 4 * k ^ 2 +
      (n : ℝ) / 4 + 2 * C_1') + ((n : ℝ) * K / 4 + 2 * C_cut2)))
    (hC_sing : C_sing = 4 * Real.exp K * (1 + R_delta ^ 2 / (2 * D₁)))
    (hint_log : int_ab ≤ log_ratio + (n : ℝ) / 4 + 2 * C_1')
    (hlog_ratio : log_ratio ≤ max 0 (Real.log C_b) + 4 * k ^ 2 + 1 / h₀ +
      R_delta ^ 2 / (2 * (T' - a')))
    (hgron : lam * freq ≤ Real.exp K * (4 * int_ab + ((n : ℝ) * K / 4 + 2 * C_cut2))) :
    lam * freq ≤ C_rem + C_sing / h₀ := by
  have hlog_D₁ : 1 / h₀ + R_delta ^ 2 / (2 * (T' - a')) =
      (1 + R_delta ^ 2 / (2 * D₁)) / h₀ := by
    rw [hTa'_eq]; field_simp [hD₁_pos.ne', hh₀_pos.ne']
  have hint2 : int_ab ≤
      (max 0 (Real.log C_b) + 4 * k ^ 2 + (n : ℝ) / 4 + 2 * C_1') +
        (1 + R_delta ^ 2 / (2 * D₁)) / h₀ := by
    linarith only [hint_log, hlog_ratio, hlog_D₁]
  have h4 : 4 * int_ab + ((n : ℝ) * K / 4 + 2 * C_cut2) ≤
      4 * ((max 0 (Real.log C_b) + 4 * k ^ 2 + (n : ℝ) / 4 + 2 * C_1') +
        (1 + R_delta ^ 2 / (2 * D₁)) / h₀) + ((n : ℝ) * K / 4 + 2 * C_cut2) :=
    add_le_add (mul_le_mul_of_nonneg_left hint2 (by norm_num : (0 : ℝ) ≤ 4)) le_rfl
  have hgron2 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos K).le
  refine hgron.trans (hgron2.trans_eq ?_)
  rw [hC_rem, hC_sing]; ring

private lemma step4_lambda_bound {n : ℕ} {r D₁ C_rem C_sing M₀ ε h₀ lam : ℝ}
    (hr : 0 < r) (hD₁ : 0 < D₁) (hC_rem : 0 ≤ C_rem)
    (hM₀ : M₀ = (16 * D₁ / r ^ 2) * (C_rem + (n : ℝ) / 4 + C_sing) + 1)
    (hε_pos : 0 < ε) (hε_M₀ : ε * M₀ ≤ 1 / 2)
    (hh₀_pos : 0 < h₀) (hh₀_le1 : h₀ ≤ 1) (hlam : lam = ε * D₁ * h₀)
    {freq : ℝ} (hlamN_bd : lam * freq ≤ C_rem + C_sing / h₀) :
    (16 * lam / r ^ 2) * (lam * freq + (n : ℝ) / 4) ≤ 1 / 2 := by
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have hinner : lam * (lam * freq + (n : ℝ) / 4) ≤
      ε * D₁ * (C_rem + (n : ℝ) / 4 + C_sing) := by
    have h1 : lam * (lam * freq + (n : ℝ) / 4) ≤
        lam * (C_rem + (n : ℝ) / 4 + C_sing / h₀) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlamN_bd]) hlam_pos.le
    have h2 : lam * (C_rem + (n : ℝ) / 4 + C_sing / h₀) =
        ε * D₁ * h₀ * (C_rem + (n : ℝ) / 4) + ε * D₁ * C_sing := by
      rw [hlam]; field_simp [hh₀_pos.ne']
    have h3 : ε * D₁ * h₀ * (C_rem + (n : ℝ) / 4) ≤
        ε * D₁ * 1 * (C_rem + (n : ℝ) / 4) := by
      have hnn : 0 ≤ C_rem + (n : ℝ) / 4 := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh₀_le1 (by positivity)) hnn
    linarith only [h1, h2, h3]
  have h4 : (16 * lam / r ^ 2) * (lam * freq + (n : ℝ) / 4) =
      (16 / r ^ 2) * (lam * (lam * freq + (n : ℝ) / 4)) := by ring
  have h5 : (16 / r ^ 2) * (ε * D₁ * (C_rem + (n : ℝ) / 4 + C_sing)) ≤ ε * M₀ := by
    rw [hM₀]
    have hle : (16 / r ^ 2) * (ε * D₁ * (C_rem + (n : ℝ) / 4 + C_sing)) =
        ε * ((16 * D₁ / r ^ 2) * (C_rem + (n : ℝ) / 4 + C_sing)) := by ring
    rw [hle]
    nlinarith only [hε_pos]
  rw [h4]
  exact ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans h5).trans hε_M₀

private lemma step5_rpow_finish
    {R δ C₁ T u0_sq I_R I_ball D₁ ε h₀ B_exp N E : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hC₁ : 1 ≤ C₁) (hT0 : 0 < T) (hu0_pos : 0 < u0_sq)
    (hI_R_pos : 0 < I_R) (hI_ball_nn : 0 ≤ I_ball)
    (hD₁_pos : 0 < D₁) (hε_pos : 0 < ε) (hh₀_pos : 0 < h₀)
    (hh₀_eq : h₀ = δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 *
      Real.log (C₁ / (δ ^ 2 * R ^ 2) * Real.exp (1 / T) * (u0_sq / I_R))))
    (hB_eq : B_exp = 2 * (1 + δ) ^ 2 / (ε * D₁ * δ ^ 3))
    (hB_ge1 : 1 ≤ B_exp)
    (hN_ge1 : 1 ≤ N) (hC1_N : 2 * C₁ / (δ ^ 2 * R ^ 2) ≤ N)
    (hE_eq : E = N * Real.exp (N / T) * u0_sq)
    (hIR_2exp : I_R ≤ 2 * Real.exp (R ^ 2 / (4 * (ε * D₁ * h₀))) * I_ball) :
    I_R ≤ E ^ (B_exp / (1 + B_exp)) * I_ball ^ (1 - B_exp / (1 + B_exp)) := by
  set Q := C₁ / (δ ^ 2 * R ^ 2) * Real.exp (1 / T) * (u0_sq / I_R)
  have hQ_pos : 0 < Q := by positivity
  have hexp_eq_QB : Real.exp (R ^ 2 / (4 * (ε * D₁ * h₀))) = Q ^ B_exp := by
    have hlog_pos : 0 < Real.log Q := by
      have hT0_div : (0 : ℝ) < δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2) := by positivity
      have hh₀_form : h₀ = (δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2)) / Real.log Q := by
        rw [hh₀_eq, div_div]
      by_contra! hle
      rcases eq_or_lt_of_le hle with hz | hlt
      · have : h₀ = 0 := by rw [hh₀_form, hz, div_zero]
        linarith only [hh₀_pos, this]
      · have : h₀ < 0 := by rw [hh₀_form]; exact div_neg_of_pos_of_neg hT0_div hlt
        linarith only [hh₀_pos, this]
    have harg : R ^ 2 / (4 * (ε * D₁ * h₀)) = B_exp * Real.log Q := by
      rw [hh₀_eq, hB_eq]
      field_simp [hε_pos.ne', hD₁_pos.ne', hδ0.ne', hR.ne', hlog_pos.ne']
      norm_num
    rw [harg, mul_comm, Real.exp_mul, Real.exp_log hQ_pos]
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have hQ_le : Q ≤ (E / I_R) / 2 := by
    have hC1_le : C₁ / (δ ^ 2 * R ^ 2) ≤ N / 2 := by
      rw [mul_div_assoc] at hC1_N
      linarith only [hC1_N]
    have hexp_le : Real.exp (1 / T) ≤ Real.exp (N / T) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hN_ge1 hT0.le)
    rw [hE_eq]
    calc Q ≤ (N / 2) * Real.exp (N / T) * (u0_sq / I_R) := by dsimp only [Q]; gcongr
      _ = (N * Real.exp (N / T) * u0_sq / I_R) / 2 := by ring
  have hQB_le : 2 * Q ^ B_exp ≤ (E / I_R) ^ B_exp := by
    have h1 : Q ^ B_exp ≤ ((E / I_R) / 2) ^ B_exp :=
      Real.rpow_le_rpow hQ_pos.le hQ_le (by linarith only [hB_ge1])
    rw [Real.div_rpow (by positivity) zero_le_two] at h1
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ B_exp := by
      have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ B_exp :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hB_ge1
      simpa using this
    calc 2 * Q ^ B_exp ≤ 2 * ((E / I_R) ^ B_exp / 2 ^ B_exp) := by gcongr
      _ ≤ 2 * ((E / I_R) ^ B_exp / 2) := by gcongr
      _ = (E / I_R) ^ B_exp := by ring
  have hIR_le_pow : I_R ≤ (E / I_R) ^ B_exp * I_ball := by
    rw [hexp_eq_QB] at hIR_2exp
    exact hIR_2exp.trans (mul_le_mul_of_nonneg_right hQB_le hI_ball_nn)
  exact rpow_interpolation_le hI_R_pos hI_ball_nn hE_pos (by linarith only [hB_ge1]) hIR_le_pow

private lemma cutoff_shifted_step4 {n : ℕ} {Ω B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_B : IsBounded ((Ω ⊓ B : Opens _) : Set (EuclideanSpace ℝ (Fin n))))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (hstar : StarConvex ℝ x₀ ((Ω ⊓ B : Opens _) : Set (EuclideanSpace ℝ (Fin n))))
    {k R δ r T' t₁ a' b' lam C_b D₁ K C_1' C_cut2 C_rem C_sing M₀ ε h₀ : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hr : 0 < r) (hC_b : 0 < C_b)
    (hD₁_pos : 0 < D₁) (hK : 0 ≤ K) (hC_1' : 0 ≤ C_1') (hC_cut2 : 0 ≤ C_cut2)
    (hC_rem : 0 ≤ C_rem)
    (hC_rem_eq : C_rem = Real.exp K * (4 * (max 0 (Real.log C_b) + 4 * k ^ 2 +
      (n : ℝ) / 4 + 2 * C_1') + ((n : ℝ) * K / 4 + 2 * C_cut2)))
    (hC_sing_eq : C_sing = 4 * Real.exp K * (1 + ((1 + δ) * R) ^ 2 / (2 * D₁)))
    (hM₀_eq : M₀ = (16 * D₁ / r ^ 2) * (C_rem + (n : ℝ) / 4 + C_sing) + 1)
    (hε_pos : 0 < ε) (hε_M₀ : ε * M₀ ≤ 1 / 2)
    (hh₀_pos : 0 < h₀) (hh₀_le1 : h₀ ≤ 1)
    (hlam_pos : 0 < lam) (hlam_eq : lam = ε * D₁ * h₀)
    (hT'1 : T' ≤ 1) (ha'_pos : 0 < a') (hab' : a' < b') (hb'T' : b' < T')
    (hb_len : b' - a' = T' - b') (hb_le1 : b' - a' ≤ 1)
    (hTa'_eq : T' - a' = D₁ * h₀) (hTa'_le : T' - a' ≤ 2 * (T' - b'))
    (hTa'_lam : T' - a' + lam ≤ 2 * (T' - a'))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_1 : ∀ x, |ψ x| ≤ 1) (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    (hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu0 : u 0 ≠ 0)
    (hback_b : ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
      ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u (t₁ + b') x) ^ 2)
    (hu_4k_a : ‖u (t₁ + a')‖ ^ 2 ≤ Real.exp (4 * k ^ 2) * ‖u 0‖ ^ 2)
    {zV_shift zV'_shift : ℝ → TauCeti.W1p0 volume (Ω ⊓ B) 2}
    {z_shift f_shift : ℝ → Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens _) : Set _))}
    (hz_val : ∀ τ ∈ Ioc 0 T', TauCeti.W1p0.valueL (zV_shift τ) = z_shift τ)
    (hz_ae_a : z_shift a' =ᵐ[volume.restrict ((Ω ⊓ B : Opens _) : Set _)]
      fun x ↦ ψ x * u (t₁ + a') x)
    (hz_ae_b : z_shift b' =ᵐ[volume.restrict ((Ω ⊓ B : Opens _) : Set _)]
      fun x ↦ ψ x * u (t₁ + b') x)
    (hzV_cont : ContinuousOn zV_shift (Icc a' T'))
    (hf_cont : ContinuousOn f_shift (Icc a' T'))
    (hderiv : ∀ τ ∈ Ioo a' T', HasDerivAt zV_shift (zV'_shift τ) τ)
    (hpde : ∀ τ ∈ Ioo a' T', ∀ v : TauCeti.W1p0 volume (Ω ⊓ B) 2,
      ⟪TauCeti.W1p0.valueL (zV'_shift τ), TauCeti.W1p0.valueL v⟫_ℝ +
        ⟪TauCeti.W1p.gradient (zV_shift τ : TauCeti.W1p volume (Ω ⊓ B) 2),
          TauCeti.W1p.gradient (v : TauCeti.W1p volume (Ω ⊓ B) 2)⟫_ℝ =
        ⟪f_shift τ, TauCeti.W1p0.valueL v⟫_ℝ)
    (hne : ∀ τ ∈ Icc a' T', z_shift τ ≠ 0)
    (h21_4 : ∀ τ ∈ Icc a' b',
      (∫ x in ((Ω ⊓ B : Opens _) : Set _),
            z_shift τ x * f_shift τ x * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift τ ≤
        (1 / 2 : ℝ) * weightedFrequency (Ω ⊓ B) T' lam x₀ z_shift τ +
          (n : ℝ) / (8 * (T' - τ + lam)) + C_1')
    (h21_3 : ∀ τ ∈ Icc a' T',
      (∫ x in ((Ω ⊓ B : Opens _) : Set _),
            (f_shift τ x) ^ 2 * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy (Ω ⊓ B) T' lam x₀ z_shift τ ≤
        K * weightedFrequency (Ω ⊓ B) T' lam x₀ z_shift τ +
          (n : ℝ) * K / (4 * (T' - τ + lam)) + C_cut2) :
    (16 * lam / r ^ 2) *
      (lam * weightedFrequency (Ω ⊓ B) T' lam x₀ z_shift T' + (n : ℝ) / 4) ≤ 1 / 2 := by
  have hint_log := integral_frequency_le_log_energy hΩ_B x₀ hlam_pos ha'_pos hab' hb'T'
    hC_1' hb_len hb_le1 hz_val (hzV_cont.mono (Icc_subset_Icc_right hb'T'.le))
    (hf_cont.mono (Icc_subset_Icc_right hb'T'.le))
    (fun τ hτ ↦ hderiv τ (Ioo_subset_Ioo_right hb'T'.le hτ))
    (fun τ hτ ↦ hpde τ (Ioo_subset_Ioo_right hb'T'.le hτ))
    (fun τ hτ ↦ hne τ (Icc_subset_Icc_right hb'T'.le hτ)) h21_4
  have hlog_ratio := log_weightedEnergy_ratio_le x₀ hR hδ0 hC_b hh₀_pos hlam_pos hab'
    hb'T' hTa'_le hψ_1 hψ_one hz_ae_a hz_ae_b hB_sub hu0 hback_b hu_4k_a
  have hgron := gronwall_frequency_bound hΩ_B x₀ hstar hlam_pos hT'1 ha'_pos hab' hb'T'
    hK hC_cut2 hb_len hTa'_lam hz_val hzV_cont hderiv hpde hne h21_3
  have hlamN_bd := step3_lambda_N_bound hD₁_pos hh₀_pos hTa'_eq hC_rem_eq hC_sing_eq
    hint_log hlog_ratio hgron
  exact step4_lambda_bound hr hD₁_pos hC_rem hM₀_eq hε_pos hε_M₀ hh₀_pos hh₀_le1 hlam_eq hlamN_bd

private lemma cutoff_gaussian_energy_doubling {n : ℕ}
    {Ω B : Opens (EuclideanSpace ℝ (Fin n))}
    (x₀ : EuclideanSpace ℝ (Fin n)) {R δ r T' t₁ lam freq : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hrR : r < R) (hlam_pos : 0 < lam)
    (hball_r : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hball_B : ball x₀ r ⊆ ((Ω ⊓ B : Opens _) : Set (EuclideanSpace ℝ (Fin n))))
    (hR_sub : (Ω : Set _) ∩ ball x₀ R ⊆ ((Ω ⊓ B : Opens _) : Set (EuclideanSpace ℝ (Fin n))))
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (zT' : Lp ℝ 2 (volume.restrict ((Ω ⊓ B : Opens _) : Set _)))
    (hzT'_ae : zT' =ᵐ[volume.restrict ((Ω ⊓ B : Opens _) : Set _)] fun x ↦ ψ x * u (t₁ + T') x)
    (hstep4 : (16 * lam / r ^ 2) * (lam * freq + (n : ℝ) / 4) ≤ 1 / 2)
    (hcomp : ∫ x in ((Ω ⊓ B : Opens _) : Set _),
        (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤
      (∫ x in ball x₀ r, (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) +
        (16 * lam / r ^ 2) * (lam * freq + (n : ℝ) / 4) *
          ∫ x in ((Ω ⊓ B : Opens _) : Set _),
            (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))) :
    ∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2 ≤
      2 * Real.exp (R ^ 2 / (4 * lam)) * ∫ x in ball x₀ r, (u (t₁ + T') x) ^ 2 := by
  let Ω_B := Ω ⊓ B
  set J_all := ∫ x in (Ω_B : Set _), (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))
  set J_r := ∫ x in ball x₀ r, (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam))
  have hJ_all_nn : 0 ≤ J_all := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hJ_le : J_all ≤ 2 * J_r := by
    have h1 : (16 * lam / r ^ 2) * (lam * freq + (n : ℝ) / 4) * J_all ≤ (1 / 2 : ℝ) * J_all :=
      mul_le_mul_of_nonneg_right hstep4 hJ_all_nn
    linarith only [hcomp, h1]
  have hi_J : Integrable (fun x ↦ (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)))
      (volume.restrict (Ω_B : Set _)) := by
    have hi1 := integrable_sq_on Ω_B zT'
    refine hi1.mono' (hi1.aestronglyMeasurable.mul
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).norm.pow 2).neg.div_const
        _)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have hexp : Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg _) hexp
  have hJr_le : J_r ≤ ∫ x in ball x₀ r, (u (t₁ + T') x) ^ 2 := by
    have hmono_r := ae_mono (Measure.restrict_mono hball_B (le_refl volume))
    have hi_ball : Integrable (fun x ↦ (u (t₁ + T') x) ^ 2) (volume.restrict (ball x₀ r)) :=
      (integrable_sq_on Ω (u (t₁ + T'))).mono_measure (Measure.restrict_mono hball_r le_rfl)
    refine integral_mono_ae (hi_J.mono_measure (Measure.restrict_mono hball_B le_rfl)) hi_ball ?_
    filter_upwards [hzT'_ae.filter_mono hmono_r, ae_restrict_mem measurableSet_ball] with x hx hxr
    have hx_in : x ∈ closedBall x₀ ((1 + 3 * δ / 2) * R) := by
      rw [mem_closedBall, dist_eq_norm]
      have hlt : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using hxr
      nlinarith only [hlt, hrR, hR, hδ0]
    have hψ1 : ψ x = 1 := hψ_one hx_in
    have hz_eq : (zT' x) ^ 2 = (u (t₁ + T') x) ^ 2 := by rw [hx, hψ1, one_mul]
    have hexp : Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    rw [hz_eq]
    exact mul_le_of_le_one_right (sq_nonneg _) hexp
  have hIR_le_J : Real.exp (-R ^ 2 / (4 * lam)) *
      (∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2) ≤ J_all := by
    have hmono_R := ae_mono (Measure.restrict_mono hR_sub (le_refl volume))
    have hi_R : Integrable (fun x ↦ (u (t₁ + T') x) ^ 2)
        (volume.restrict ((Ω : Set _) ∩ ball x₀ R)) :=
      (integrable_sq_on Ω (u (t₁ + T'))).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)
    have hm1 : Real.exp (-R ^ 2 / (4 * lam)) *
          (∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2) ≤
        ∫ x in (Ω : Set _) ∩ ball x₀ R,
          (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (hi_R.const_mul _)
        (hi_J.mono_measure (Measure.restrict_mono hR_sub le_rfl)) ?_
      filter_upwards [hzT'_ae.filter_mono hmono_R,
        ae_restrict_mem (Ω.isOpen.measurableSet.inter measurableSet_ball)] with x hx hxR
      have hx_norm : ‖x - x₀‖ < R := by simpa [dist_eq_norm] using hxR.2
      have hx_in : x ∈ closedBall x₀ ((1 + 3 * δ / 2) * R) := by
        rw [mem_closedBall, dist_eq_norm]; nlinarith only [hx_norm, hR, hδ0]
      have hψ1 : ψ x = 1 := hψ_one hx_in
      have hz_eq : (zT' x) ^ 2 = (u (t₁ + T') x) ^ 2 := by rw [hx, hψ1, one_mul]
      have hsq : ‖x - x₀‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_norm.le 2
      have hexp : Real.exp (-R ^ 2 / (4 * lam)) ≤ Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))
      rw [hz_eq]
      exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hm2 : ∫ x in (Ω : Set _) ∩ ball x₀ R,
          (zT' x) ^ 2 * Real.exp (-‖x - x₀‖ ^ 2 / (4 * lam)) ≤ J_all :=
      setIntegral_mono_set hi_J (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _)
        (Real.exp_pos _).le) hR_sub.eventuallySubset
    exact hm1.trans hm2
  have h1 : Real.exp (-R ^ 2 / (4 * lam)) * (∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2) ≤
      2 * ∫ x in ball x₀ r, (u (t₁ + T') x) ^ 2 :=
    hIR_le_J.trans (hJ_le.trans (by linarith only [hJr_le]))
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (R ^ 2 / (4 * lam))).le
  have hcan : Real.exp (R ^ 2 / (4 * lam)) * Real.exp (-R ^ 2 / (4 * lam)) = 1 := by
    rw [← Real.exp_add]; simp [neg_div]
  calc ∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2
      = (Real.exp (R ^ 2 / (4 * lam)) * Real.exp (-R ^ 2 / (4 * lam))) *
          ∫ x in (Ω : Set _) ∩ ball x₀ R, (u (t₁ + T') x) ^ 2 := by rw [hcan, one_mul]
    _ ≤ Real.exp (R ^ 2 / (4 * lam)) * (2 * ∫ x in ball x₀ r, (u (t₁ + T') x) ^ 2) := by
        simpa only [mul_assoc] using h2
    _ = 2 * Real.exp (R ^ 2 / (4 * lam)) * ∫ x in ball x₀ r, (u (t₁ + T') x) ^ 2 := by ring

private lemma interpolation_upto_boundary_energy_est {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k R δ r T : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr : 0 < r) (hrR : r < R) (hT0 : 0 < T) (hT1 : T ≤ 1)
    {C_b G_bd L_bd D₁ K C_1' C_cut2 C_rem C_sing M₀ ε h₀ : ℝ}
    (hC_b : 0 < C_b) (hG_bd : 0 ≤ G_bd) (hL_bd : 0 ≤ L_bd)
    (hD₁_pos : 0 < D₁) (hD₁_le : D₁ ≤ 1 / 16) (hD₁_eq : D₁ = δ ^ 2 * R ^ 2 / 16)
    (hK : 0 ≤ K) (hK_eq : K = 3 * k ^ 2 / hardyMuStar n)
    (hC_1' : 0 ≤ C_1')
    (hC_1'_eq : C_1' = improvedHardyConst (2 * |k|) 1 / 2 +
      C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd))
    (hC_cut2 : 0 ≤ C_cut2)
    (hC_cut2_eq : C_cut2 = C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2))
    (hC_rem : 0 ≤ C_rem)
    (hC_rem_eq : C_rem = Real.exp K * (4 * (max 0 (Real.log C_b) + 4 * k ^ 2 +
      (n : ℝ) / 4 + 2 * C_1') + ((n : ℝ) * K / 4 + 2 * C_cut2)))
    (hC_sing_eq : C_sing = 4 * Real.exp K * (1 + ((1 + δ) * R) ^ 2 / (2 * D₁)))
    (hM₀_eq : M₀ = (16 * D₁ / r ^ 2) * (C_rem + (n : ℝ) / 4 + C_sing) + 1)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_M₀ : ε * M₀ ≤ 1 / 2)
    (hh₀_pos : 0 < h₀) (hh₀_T : h₀ < T) (hh₀_le1 : h₀ ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hball_r : ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hstar : StarConvex ℝ x₀ ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
      ball x₀ ((1 + 2 * δ) * R)))
    {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hu : IsCoulombHeatSolutionOn hn Ω k T u) (hu0 : u 0 ≠ 0)
    (hback_est : ∀ t ∈ Icc (T - h₀) T,
      ‖u 0‖ ^ 2 ≤ C_b * Real.exp (1 / h₀) *
        ∫ x in (Ω : Set _) ∩ ball x₀ ((1 + δ) * R), (u t x) ^ 2)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ_one : EqOn ψ 1 (closedBall x₀ ((1 + 3 * δ / 2) * R)))
    (hψ_ts : tsupport ψ ⊆ ball x₀ ((1 + 2 * δ) * R))
    (hψ_1 : ∀ x, |ψ x| ≤ 1)
    (hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ G_bd)
    (hψ_lap : ∀ x, |Δ ψ x| ≤ L_bd)
    (hψ_zero : ∀ x ∈ ball x₀ ((1 + 3 * δ / 2) * R), ∇ ψ x = 0 ∧ Δ ψ x = 0) :
    ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2 ≤
      2 * Real.exp (R ^ 2 / (4 * (ε * D₁ * h₀))) * ∫ x in ball x₀ r, (u T x) ^ 2 := by
  let Mψ : ℝ := max 1 (max G_bd L_bd)
  have hMψ : 0 ≤ Mψ := le_max_of_le_left zero_le_one
  have hψM : ∀ x ∈ (Ω : Set _), |ψ x| ≤ Mψ := fun x _ ↦ (hψ_1 x).trans (le_max_left _ _)
  have hgradM : ∀ x ∈ (Ω : Set _), ‖∇ ψ x‖ ≤ Mψ :=
    fun x _ ↦ (hψ_grad x).trans (le_max_of_le_right (le_max_left _ _))
  have hΔM : ∀ x ∈ (Ω : Set _), |Δ ψ x| ≤ Mψ :=
    fun x _ ↦ (hψ_lap x).trans (le_max_of_le_right (le_max_right _ _))
  let t₁ : ℝ := T / 2
  let T' : ℝ := T / 2
  let a' : ℝ := T' - D₁ * h₀
  let b' : ℝ := T' - D₁ * h₀ / 2
  let lam : ℝ := ε * D₁ * h₀
  have ha'_pos : 0 < a' := by
    have h1 : D₁ * h₀ ≤ (1 / 16 : ℝ) * T := mul_le_mul hD₁_le hh₀_T.le hh₀_pos.le (by norm_num)
    dsimp only [a', T']; linarith only [hT0, h1]
  have hab' : a' < b' := by dsimp only [a', b']; linarith [mul_pos hD₁_pos hh₀_pos]
  have hb'T' : b' < T' := by dsimp only [b']; linarith [mul_pos hD₁_pos hh₀_pos]
  have hlam_pos : 0 < lam := by positivity
  have hT'1 : T' ≤ 1 := by dsimp only [T']; linarith only [hT0, hT1]
  have hb_len : b' - a' = T' - b' := by dsimp only [a', b']; ring
  have hb_le1 : b' - a' ≤ 1 := by
    have h1 : D₁ * h₀ ≤ 1 / 16 := by nlinarith only [hD₁_le, hh₀_pos, hh₀_le1]
    dsimp only [a', b']; linarith only [h1]
  have hTa'_eq : T' - a' = D₁ * h₀ := by dsimp only [a']; ring
  have hTa'_le : T' - a' ≤ 2 * (T' - b') := by linarith only [hb_len]
  have hTa'_lam : T' - a' + lam ≤ 2 * (T' - a') := by
    have h1 : lam ≤ D₁ * h₀ := by
      dsimp only [lam]; rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right hε_le1 (mul_pos hD₁_pos hh₀_pos).le).trans_eq (one_mul _)
    linarith only [hTa'_eq, h1]
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ ((1 + 2 * δ) * R), isOpen_ball⟩
  let Ω_B : Opens (EuclideanSpace ℝ (Fin n)) := Ω ⊓ B
  have hΩ_B : IsBounded (Ω_B : Set (EuclideanSpace ℝ (Fin n))) := hΩ.subset inf_le_left
  have hB_sub : ball x₀ ((1 + δ) * R) ⊆ (B : Set (EuclideanSpace ℝ (Fin n))) :=
    ball_subset_ball (by nlinarith only [hR, hδ0])
  have hball_B : ball x₀ r ⊆ (Ω_B : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    ⟨hball_r hx, ball_subset_ball (by nlinarith only [hrR, hR, hδ0]) hx⟩
  have hR_sub : (Ω : Set _) ∩ ball x₀ R ⊆ (Ω_B : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hx.1, ball_subset_ball (by nlinarith only [hR, hδ0]) hx.2⟩
  obtain ⟨uV', hu_val, huV_cont, _, _, huV_d, hpde_u, _, hu_grad, _⟩ :=
    isCoulombHeatSolutionOn_smoothing_and_bounds hΩ hu
  obtain ⟨hu_norm, hu_4k⟩ := u_norm_and_grad_bounds hn hT1 hu
  let uV := dirichletHeatLift Ω u
  let zV_shift : ℝ → TauCeti.W1p0 volume Ω_B 2 := fun τ ↦
    w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hMψ hψM hgradM hψ_ts (uV (t₁ + τ))
  let zV'_shift : ℝ → TauCeti.W1p0 volume Ω_B 2 := fun τ ↦
    w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hMψ hψM hgradM hψ_ts (uV' (t₁ + τ))
  let z_shift : ℝ → Lp ℝ 2 (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := fun τ ↦
    TauCeti.W1p0.valueL (zV_shift τ)
  let f_shift : ℝ → Lp ℝ 2 (volume.restrict (Ω_B : Set (EuclideanSpace ℝ (Fin n)))) := fun τ ↦
    cutoffForcingLp Ω B hψ hMψ hψM hgradM hΔM
      (coulombPotentialOp hn Ω k (uV (t₁ + τ))) (uV (t₁ + τ))
  have ht_sub : ∀ τ ∈ Icc a' T', t₁ + τ ∈ Ioc 0 T ∧ t₁ + τ ∈ Icc (T - h₀) T ∧
      T / 2 ≤ t₁ + τ ∧ t₁ + τ ≤ T := fun τ hτ ↦ by
    have hD1_le1 : D₁ ≤ 1 := hD₁_le.trans (by norm_num)
    have hDh : D₁ * h₀ ≤ h₀ := mul_le_of_le_one_left hh₀_pos.le hD1_le1
    have ht_ge : T - h₀ ≤ t₁ + τ := by dsimp only [t₁, a', T'] at *; linarith [hτ.1]
    have ht_half : T / 2 ≤ t₁ + τ := by
      have := lt_of_lt_of_le ha'_pos hτ.1
      dsimp only [t₁]; linarith
    have ht_pos : 0 < t₁ + τ := lt_of_lt_of_le (half_pos hT0) ht_half
    have ht_T : t₁ + τ ≤ T := by dsimp only [t₁, T'] at *; linarith [hτ.2]
    exact ⟨⟨ht_pos, ht_T⟩, ⟨ht_ge, ht_T⟩, ht_half, ht_T⟩
  have hshift_Ioc : ∀ τ ∈ Ioc 0 T', t₁ + τ ∈ Ioc 0 T := fun τ hτ ↦
    ⟨by dsimp only [t₁]; linarith [hT0, hτ.1], by dsimp only [t₁, T'] at *; linarith [hτ.2]⟩
  have hz_ae : ∀ τ ∈ Ioc 0 T', z_shift τ =ᵐ[volume.restrict (Ω_B : Set _)]
      fun x ↦ ψ x * u (t₁ + τ) x := fun τ hτ ↦ by
    have h1 := value_w1p0CutoffRestrictL_ae (Ω := Ω) (B := B) 2 hψ hMψ hψM hgradM hψ_ts
      (uV (t₁ + τ))
    have h2 : TauCeti.W1p.value (uV (t₁ + τ) : TauCeti.W1p volume Ω 2) = u (t₁ + τ) := by
      simpa only [TauCeti.W1p0.valueL_apply] using hu_val (t₁ + τ) (hshift_Ioc τ hτ)
    filter_upwards [h1] with x hx
    change (TauCeti.W1p0.valueL (zV_shift τ)) x = ψ x * u (t₁ + τ) x
    rw [TauCeti.W1p0.valueL_apply, hx, h2]
  have hs_ub : ∀ τ ∈ Icc a' T', T' - τ + lam ≤ δ ^ 2 * R ^ 2 / 8 * h₀ := fun τ hτ ↦ by
    have h1 : T' - τ + lam ≤ D₁ * h₀ + D₁ * h₀ := by
      have hlam_le : lam ≤ D₁ * h₀ := by
        dsimp only [lam]; rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right hε_le1
          (mul_pos hD₁_pos hh₀_pos).le).trans_eq (one_mul _)
      linarith [hτ.1, hTa'_eq]
    rw [hD₁_eq] at h1
    exact h1.trans_eq (by ring)
  have hs_pos : ∀ τ ∈ Icc a' T', 0 < T' - τ + lam := fun τ hτ ↦ by linarith [hτ.2]
  have hne : ∀ τ ∈ Icc a' T', z_shift τ ≠ 0 := fun τ hτ h0 ↦ by
    have hτ_Ioc : τ ∈ Ioc 0 T' := ⟨lt_of_lt_of_le ha'_pos hτ.1, hτ.2⟩
    have hlb := weightedEnergy_shift_lower x₀ hR hδ0 hC_b (hs_pos τ hτ) hψ_one
      (hz_ae τ hτ_Ioc) hB_sub (hback_est (t₁ + τ) (ht_sub τ hτ).2.1)
    have hHz : weightedEnergy Ω_B T' lam x₀ z_shift τ = 0 := by
      rw [weightedEnergy_def, h0]
      refine integral_eq_zero_of_ae ((Lp.coeFn_zero ℝ 2 _).mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; simp only [Pi.zero_apply]; ring
    have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hpos : 0 < C_b⁻¹ * Real.exp (-1 / h₀) * ‖u 0‖ ^ 2 *
        ((T' - τ + lam) ^ (-(n : ℝ) / 2) *
          Real.exp (-((1 + δ) * R) ^ 2 / (4 * (T' - τ + lam)))) :=
      mul_pos (mul_pos (mul_pos (inv_pos.mpr hC_b) (Real.exp_pos _)) hu0_pos)
        (mul_pos (Real.rpow_pos_of_pos (hs_pos τ hτ) _) (Real.exp_pos _))
    linarith only [hlb, hHz, hpos]
  have huV_shift_cont : ContinuousOn (fun τ ↦ uV (t₁ + τ)) (Icc a' T') :=
    huV_cont.comp (continuous_const.add continuous_id).continuousOn fun τ hτ ↦ (ht_sub τ hτ).1
  have hzV_cont : ContinuousOn zV_shift (Icc a' T') :=
    (w1p0CutoffRestrictL (Ω := Ω) (B := B) 2 hψ hMψ hψM hgradM hψ_ts).continuous.comp_continuousOn
      huV_shift_cont
  have hf_cont : ContinuousOn f_shift (Icc a' T') :=
    continuousOn_cutoffForcingLp hψ hMψ hψM hgradM hΔM
      ((coulombPotentialOp hn Ω k).continuous.comp_continuousOn huV_shift_cont) huV_shift_cont
  have hpde_and_deriv : ∀ τ ∈ Ioo a' T', HasDerivAt zV_shift (zV'_shift τ) τ ∧
      ∀ v : TauCeti.W1p0 volume Ω_B 2,
        ⟪TauCeti.W1p0.valueL (zV'_shift τ), TauCeti.W1p0.valueL v⟫_ℝ +
          ⟪TauCeti.W1p.gradient (zV_shift τ : TauCeti.W1p volume Ω_B 2),
            TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω_B 2)⟫_ℝ =
          ⟪f_shift τ, TauCeti.W1p0.valueL v⟫_ℝ := fun τ hτ ↦ by
    have hτ_sub := ht_sub τ (Ioo_subset_Icc_self hτ)
    have ht_Ioo : t₁ + τ ∈ Ioo 0 T := by
      have : τ < T' := hτ.2
      exact ⟨hτ_sub.1.1, by dsimp only [t₁, T'] at *; linarith⟩
    have hweak := hasDerivAt_w1p0CutoffRestrictL_weak_pde (B := B) hψ hMψ hψM hgradM hΔM hψ_ts
      (g := fun t ↦ coulombPotentialOp hn Ω k (uV t))
      (huV_d (t₁ + τ) ht_Ioo) (hpde_u (t₁ + τ) hτ_sub.1)
    refine ⟨?_, hweak.2⟩
    have hcomp := hweak.1.scomp τ ((hasDerivAt_id' τ).const_add t₁)
    simpa only [Function.comp_def, one_smul] using hcomp
  have h21_4 : ∀ τ ∈ Icc a' b',
      (∫ x in (Ω_B : Set _), z_shift τ x * f_shift τ x * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy Ω_B T' lam x₀ z_shift τ ≤
        (1 / 2 : ℝ) * weightedFrequency Ω_B T' lam x₀ z_shift τ +
          (n : ℝ) / (8 * (T' - τ + lam)) + C_1' := fun τ hτ ↦ by
    have hτ_Icc : τ ∈ Icc a' T' := Icc_subset_Icc_right hb'T'.le hτ
    have hτ_sub := ht_sub τ hτ_Icc
    have hfb := forcing_bilinear_bound hn hΩ_B x₀ hT0 hT1 hR hδ0 hδ1 hC_b hh₀_pos hh₀_T
      hG_bd hL_bd hMψ (hs_pos τ hτ_Icc) (hs_ub τ hτ_Icc) hτ_sub.2.2.1 hτ_sub.2.2.2 hψ hψM hgradM
      hΔM hψ_1 hψ_one hψ_grad hψ_lap hψ_zero zV_shift rfl
      (hz_ae τ ⟨lt_of_lt_of_le ha'_pos hτ_Icc.1, hτ_Icc.2⟩) hB_sub hu0
      (hback_est (t₁ + τ) hτ_sub.2.1) (hu_norm (t₁ + τ) (Ioc_subset_Icc_self hτ_sub.1))
      (hu_grad (t₁ + τ) hτ_sub.1) (hu_val (t₁ + τ) hτ_sub.1)
    exact hfb.trans_eq (by rw [hC_1'_eq]; ring)
  have h21_3 : ∀ τ ∈ Icc a' T',
      (∫ x in (Ω_B : Set _), (f_shift τ x) ^ 2 * backwardCaloricAt n T' lam x₀ x τ) /
          weightedEnergy Ω_B T' lam x₀ z_shift τ ≤
        K * weightedFrequency Ω_B T' lam x₀ z_shift τ +
          (n : ℝ) * K / (4 * (T' - τ + lam)) + C_cut2 := fun τ hτ ↦ by
    have hτ_sub := ht_sub τ hτ
    have hfs := forcing_sq_bound hn hΩ_B x₀ hT0 hT1 hR hδ0 hδ1 hC_b hh₀_pos hh₀_T hMψ
      (hs_pos τ hτ) (hs_ub τ hτ) hτ_sub.2.2.1 hτ_sub.2.2.2 hψ hψM hgradM hΔM hψ_one
      hψ_grad hψ_lap hψ_zero zV_shift rfl (hz_ae τ ⟨lt_of_lt_of_le ha'_pos hτ.1, hτ.2⟩)
      hB_sub hu0 (hback_est (t₁ + τ) hτ_sub.2.1) (hu_norm (t₁ + τ) (Ioc_subset_Icc_self hτ_sub.1))
      (hu_grad (t₁ + τ) hτ_sub.1) (hu_val (t₁ + τ) hτ_sub.1)
    refine hfs.trans_eq ?_
    rw [hK_eq, hC_cut2_eq]
    have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
    dsimp only [Ω_B]
    field_simp [hμ.ne', (hs_pos τ hτ).ne']
  have hstep4 := cutoff_shifted_step4 hΩ_B x₀ hstar hR hδ0 hr hC_b hD₁_pos hK hC_1' hC_cut2 hC_rem
    hC_rem_eq hC_sing_eq hM₀_eq hε_pos hε_M₀ hh₀_pos hh₀_le1 hlam_pos rfl hT'1 ha'_pos hab' hb'T'
    hb_len hb_le1 hTa'_eq hTa'_le hTa'_lam hψ_1 hψ_one hB_sub hu0
    (hback_est (t₁ + b') (ht_sub b' ⟨hab'.le, hb'T'.le⟩).2.1)
    (hu_4k (t₁ + a') (ht_sub a' ⟨le_rfl, (hab'.trans hb'T').le⟩).1)
    (fun τ _ ↦ rfl) (hz_ae a' ⟨ha'_pos, (hab'.trans hb'T').le⟩)
    (hz_ae b' ⟨ha'_pos.trans hab', hb'T'.le⟩) hzV_cont hf_cont
    (fun τ hτ ↦ (hpde_and_deriv τ hτ).1) (fun τ hτ ↦ (hpde_and_deriv τ hτ).2) hne h21_4 h21_3
  have hT'_Ioc : T' ∈ Ioc 0 T' := ⟨by dsimp only [T']; linarith [hT0], le_rfl⟩
  have hzT'_ne : z_shift T' ≠ 0 := hne T' ⟨(hab'.trans hb'T').le, le_rfl⟩
  have hval_lift : TauCeti.W1p0.valueL (dirichletHeatLift Ω_B z_shift T') = z_shift T' := by
    rw [dirichletHeatLift_eq_of_valueL_eq Ω_B
      (rfl : TauCeti.W1p0.valueL (zV_shift T') = z_shift T')]
  have hcomp := gaussian_ball_complement_le_weightedFrequency_of_lift hn hΩ_B hlam_pos hr hball_B
    hval_lift hzT'_ne
  have ht1_T : t₁ + T' = T := by dsimp only [t₁, T']; ring
  simpa only [ht1_T, lam] using
    cutoff_gaussian_energy_doubling x₀ hR hδ0 hrR hlam_pos hball_r hball_B hR_sub hψ_one
      (z_shift T') (hz_ae T' hT'_Ioc) hstep4 hcomp

/-- **Lemma 6 (`Eq. (3.13)`)**:
for any `3 ≤ n`, bounded open `Ω ⊂ ℝⁿ`, Coulomb coupling `k`, `0 < R ≤ 1`, and `0 < δ ≤ 1`, there
exists `N = N(Ω, δ, R, k) ≥ 1`, and for any `0 < r < R` there exists `θ = θ(Ω, δ, R, r, k) ∈ (0, 1)`
such that whenever `x₀ ∈ Ω`, `B_r(x₀) ⊆ Ω`, and `Ω ∩ B_{(1+2δ)R}(x₀)` is star-shaped with respect
to `x₀`, every Coulomb heat solution `u` on `[0, T]` (`0 < T ≤ 1`) satisfies `Eq. (3.13)`. -/
theorem interpolation_upto_boundary {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {R δ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {r : ℝ}, 0 < r → r < R →
        ∃ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧
          ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
            x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            StarConvex ℝ x₀ ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
              ball x₀ ((1 + 2 * δ) * R)) →
            ∀ {T : ℝ}, 0 < T → T ≤ 1 →
              ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
                IsCoulombHeatSolutionOn hn Ω k T u →
                ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2 ≤
                  (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ θ *
                    (∫ x in ball x₀ r, (u T x) ^ 2) ^ (1 - θ) := by
  obtain ⟨C_b, C₁, hC_b, hC₁, hback⟩ := backwardenergyestimate hn hΩ k
  obtain ⟨c_cut, hc_cut, hcut_all⟩ := exists_uniform_annulus_cutoff n hR hδ0
  let G_bd : ℝ := 4 * c_cut / (δ * R)
  let L_bd : ℝ := 16 * (n : ℝ) * c_cut / (δ * R) ^ 2
  let D₁ : ℝ := δ ^ 2 * R ^ 2 / 16
  have hG_bd : 0 ≤ G_bd := by positivity
  have hL_bd : 0 ≤ L_bd := by positivity
  have hD₁_pos : 0 < D₁ := by positivity
  have hD₁_le : D₁ ≤ 1 / 16 := by
    have hδsq : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
    have hRsq : R ^ 2 ≤ 1 := by nlinarith only [hR, hR1]
    have hprod : δ ^ 2 * R ^ 2 ≤ 1 := by nlinarith only [hδsq, hRsq]
    dsimp only [D₁]; linarith only [hprod]
  have hμ : 0 < hardyMuStar n := hardyMuStar_pos hn
  let K : ℝ := 3 * k ^ 2 / hardyMuStar n
  let C_1' : ℝ := improvedHardyConst (2 * |k|) 1 / 2 +
    C_b * Real.exp (4 * k ^ 2) * (7 * G_bd + L_bd)
  let C_cut2 : ℝ := C_b * Real.exp (4 * k ^ 2) * (72 * G_bd ^ 2 + 3 * L_bd ^ 2)
  have hK : 0 ≤ K := by positivity
  have hC_1' : 0 ≤ C_1' := by
    have h1 := (improvedHardyConst_pos (by positivity : 0 ≤ 2 * |k|) ⟨zero_lt_one, one_lt_two⟩).le
    positivity
  have hC_cut2 : 0 ≤ C_cut2 := by positivity
  let C_rem : ℝ := Real.exp K * (4 * (max 0 (Real.log C_b) + 4 * k ^ 2 +
    (n : ℝ) / 4 + 2 * C_1') + ((n : ℝ) * K / 4 + 2 * C_cut2))
  let C_sing : ℝ := 4 * Real.exp K * (1 + ((1 + δ) * R) ^ 2 / (2 * D₁))
  have hC_rem : 0 ≤ C_rem := by
    have : 0 ≤ max 0 (Real.log C_b) := le_max_left _ _
    positivity
  let N : ℝ := max 2 (2 * C₁ / (δ ^ 2 * R ^ 2))
  have hN_ge2 : 2 ≤ N := le_max_left _ _
  have hN_ge1 : 1 ≤ N := by linarith only [hN_ge2]
  refine ⟨N, hN_ge1, fun {r} hr hrR ↦ ?_⟩
  let M₀ : ℝ := (16 * D₁ / r ^ 2) * (C_rem + (n : ℝ) / 4 + C_sing) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  let ε : ℝ := min 1 (1 / (2 * M₀))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_M₀ : ε * M₀ ≤ 1 / 2 := by
    have h1 : ε ≤ 1 / (2 * M₀) := min_le_right _ _
    calc ε * M₀ ≤ (1 / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right h1 hM₀_pos.le
      _ = 1 / 2 := by field_simp [hM₀_pos.ne']
  let B_exp : ℝ := 2 * (1 + δ) ^ 2 / (ε * D₁ * δ ^ 3)
  have hB_ge1 : 1 ≤ B_exp := by
    have hden_pos : 0 < ε * D₁ * δ ^ 3 := by positivity
    have hδ3 : δ ^ 3 ≤ 1 := by
      have : δ ^ 2 ≤ 1 := by nlinarith only [hδ0, hδ1]
      nlinarith only [hδ0, hδ1, this]
    have hden_le : ε * D₁ * δ ^ 3 ≤ 1 / 16 := by
      calc ε * D₁ * δ ^ 3 ≤ 1 * (1 / 16) * 1 := by gcongr
        _ = 1 / 16 := by ring
    have hnum_gt : 1 ≤ 2 * (1 + δ) ^ 2 := by nlinarith only [hδ0]
    calc (1 : ℝ) ≤ 2 * (1 + δ) ^ 2 := hnum_gt
      _ ≤ 2 * (1 + δ) ^ 2 / (1 / 16) := by linarith only [hnum_gt]
      _ ≤ B_exp := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  let θ : ℝ := B_exp / (1 + B_exp)
  have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨θ, hθ_mem, fun {x₀} hx₀ hball_r hstar {T} hT0 hT1 {u} hu ↦ ?_⟩
  set I_R := ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2
  set I_ball := ∫ x in ball x₀ r, (u T x) ^ 2
  have hI_R_nn : 0 ≤ I_R := integral_nonneg fun _ ↦ sq_nonneg _
  have hI_ball_nn : 0 ≤ I_ball := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hIR0 : I_R = 0
  · rw [hIR0]
    have h0_nn : 0 ≤ ∫ x in (Ω : Set _), (u 0 x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    positivity
  have hI_R_pos : 0 < I_R := lt_of_le_of_ne hI_R_nn (Ne.symm hIR0)
  have hu0 : u 0 ≠ 0 := by
    intro hz
    have hle := norm_sq_le_exp_mul_of_isCoulombHeatSolutionOn hu le_rfl hT0.le le_rfl
    rw [hz, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have huT0 : u T = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hae : (u T : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [huT0]; exact Lp.coeFn_zero ℝ 2 _
    have hae_sub := hae.filter_mono
      (ae_mono (Measure.restrict_mono (inter_subset_left (s := (Ω : Set _)) (t := ball x₀ R))
        le_rfl))
    have hint0 : I_R = 0 := by
      refine integral_eq_zero_of_ae (hae_sub.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]; simp only [Pi.zero_apply]; ring
    exact hIR0 hint0
  obtain ⟨ψ, hψ, _, hψ_one, hψ_ts, hψ_1, hψ_grad, hψ_lap, hψ_zero⟩ := hcut_all x₀
  obtain ⟨hh₀_Ioo, hback_est⟩ := hback hx₀ hT0 hT1 hR hR1 hδ0 hδ1 hu hu0 hI_R_pos
  set h₀ := δ ^ 3 * R ^ 2 / (8 * (1 + δ) ^ 2 * Real.log (C₁ / (δ ^ 2 * R ^ 2) *
    Real.exp (1 / T) * (‖u 0‖ ^ 2 / I_R)))
  have hh₀_pos : 0 < h₀ := hh₀_Ioo.1
  have hh₀_T : h₀ < T := hh₀_Ioo.2
  have hh₀_le1 : h₀ ≤ 1 := hh₀_T.le.trans hT1
  have hIR_2exp := interpolation_upto_boundary_energy_est hn hΩ hR hδ0 hδ1 hr hrR hT0 hT1
    hC_b hG_bd hL_bd hD₁_pos hD₁_le rfl hK rfl hC_1' rfl hC_cut2 rfl hC_rem rfl rfl rfl
    hε_pos hε_le1 hε_M₀ hh₀_pos hh₀_T hh₀_le1 hball_r hstar hu hu0 hback_est
    hψ hψ_one hψ_ts hψ_1 hψ_grad hψ_lap hψ_zero
  have hu0_pos : 0 < ‖u 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
  let E : ℝ := N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2
  have hE_eq : E = N * Real.exp (N / T) * ‖u 0‖ ^ 2 := by
    have hnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (u 0 x) ^ 2 = ‖u 0‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (u 0)
    dsimp only [E]; rw [hnorm]
  exact step5_rpow_finish hR hδ0 hC₁ hT0 hu0_pos hI_R_pos hI_ball_nn hD₁_pos hε_pos hh₀_pos
    rfl rfl hB_ge1 hN_ge1 (le_max_right _ _) hE_eq hIR_2exp

/-- Global-solution specialization of **Lemma 6 (`interpolation_upto_boundary`)**. -/
theorem interpolation_upto_boundary_global {n : ℕ} (hn : 3 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (k : ℝ) {R δ : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ {r : ℝ}, 0 < r → r < R →
        ∃ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧
          ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
            x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            ball x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
            StarConvex ℝ x₀ ((Ω : Set (EuclideanSpace ℝ (Fin n))) ∩
              ball x₀ ((1 + 2 * δ) * R)) →
            ∀ {T : ℝ}, 0 < T → T ≤ 1 →
              ∀ {u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))},
                IsCoulombHeatSolution hn Ω k u →
                ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2 ≤
                  (N * Real.exp (N / T) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ θ *
                    (∫ x in ball x₀ r, (u T x) ^ 2) ^ (1 - θ) := by
  obtain ⟨N, hN, hmain⟩ := interpolation_upto_boundary hn hΩ k hR hR1 hδ0 hδ1
  exact ⟨N, hN, fun {r} hr hrR ↦
    let ⟨θ, hθ, hball⟩ := hmain hr hrR
    ⟨θ, hθ, fun {_} hx₀ hbr hstar {_} hT0 hT1 {_} hu ↦
      hball hx₀ hbr hstar hT0 hT1 (hu.on hT0)⟩⟩

end InterpolationUptoBoundary

/-! ### Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness for Lemma 6 (`interpolation_upto_boundary`) on `Ω = ball 0 2 ⊂ ℝ³`
with `x₀ = (3/2, 0, 0) ∈ Ω`, `r = 1/4`, `R = 3/4`, `δ = 1/2`, where `ball x₀ R` genuinely meets
`frontier Ω` and `Ω ∩ ball x₀ ((1 + 2δ) R)` is star-shaped with center `x₀`. -/
theorem exists_interpolation_upto_boundary_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
    let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (3 / 2 : ℝ)
      else 0)
    ∃ (N θ : ℝ) (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))),
      1 ≤ N ∧ θ ∈ Ioo (0 : ℝ) 1 ∧
      x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ball x₀ (1 / 4 : ℝ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
      StarConvex ℝ x₀ ((Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩
        ball x₀ ((1 + 2 * (1 / 2 : ℝ)) * (3 / 4 : ℝ))) ∧
      IsCoulombHeatSolution (by decide : 3 ≤ 3) Ω 1 u ∧ u 0 ≠ 0 ∧ u 1 ≠ 0 ∧
      ∫ x in (Ω : Set _) ∩ ball x₀ (3 / 4 : ℝ), (u 1 x) ^ 2 ≤
        (N * Real.exp (N / 1) * ∫ x in (Ω : Set _), (u 0 x) ^ 2) ^ θ *
          (∫ x in ball x₀ (1 / 4 : ℝ), (u 1 x) ^ 2) ^ (1 - θ) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨ball 0 2, isOpen_ball⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (3 / 2 : ℝ) else 0)
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) := isBounded_ball
  have hx₀_norm : ‖x₀‖ = 3 / 2 := by
    have hsq : ‖x₀‖ ^ 2 = (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x₀]
    have h0 : 0 ≤ ‖x₀‖ := norm_nonneg _
    nlinarith only [hsq, h0]
  have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
    change x₀ ∈ ball 0 2
    rw [mem_ball, dist_zero_right, hx₀_norm]; norm_num
  have hball : ball x₀ (1 / 4 : ℝ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    change x ∈ ball 0 2
    rw [mem_ball, dist_zero_right]
    have htr := norm_le_insert' x x₀
    linarith only [htr, hx, hx₀_norm]
  have hstar : StarConvex ℝ x₀ ((Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩
      ball x₀ ((1 + 2 * (1 / 2 : ℝ)) * (3 / 4 : ℝ))) :=
    ((convex_ball 0 2).inter (convex_ball x₀ _)).starConvex
      ⟨hx₀, mem_ball_self (by norm_num)⟩
  obtain ⟨N, hN, hN_all⟩ := interpolation_upto_boundary_global (by decide : 3 ≤ 3) hbdd 1
    (R := 3 / 4) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨θ, hθ, hball_est⟩ := hN_all (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, _, u, hu, hu0, hu1⟩ := exists_nontrivial_coulombHeatSolution_ball3
  exact ⟨N, θ, u, hN, hθ, hx₀, hball, hstar, hu, hu0, hu1,
    hball_est hx₀ hball hstar zero_lt_one le_rfl hu⟩

end Witness

end Papers.arxiv_1707_07744

end
