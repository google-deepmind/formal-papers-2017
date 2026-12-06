module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. K. Panchal, Pravinkumar V. Dole, "Linear
   Canonical Transform On Boehmian Space", arXiv:1710.04864, https://arxiv.org/abs/1710.04864.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04864.ErrataBasic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refutations of Surjectivity and $\delta$-Continuity

Zero-`sorry`, standard-Lean-axioms refutations of two key claims in S. K.
Panchal and Pravinkumar V. Dole, *"Linear Canonical Transform On Boehmian Space"*
(`arXiv:1710.04864v1`).

## Main declarations

- `Papers.arxiv_1710_04864.lctBoehmian_not_surjective`: refutation of line 164
  ($\mathcal{L}_A : \mathcal{B}_{\mathcal{L}^{1,2}} \to \mathcal{B}_{\bigtriangledown}$ is not
  surjective).
- `Papers.arxiv_1710_04864.lctBoehmianCont_not_continuous_of_isDeltaConvergent`:
  refutation of lines 178–181 ($\mathcal{L}_A^{\mathrm{cont}}$ is not continuous from
  $L^2$-$\delta$-convergence to uniform convergence on compact sets).

## Source correspondence

- `main.tex`: Section 3 lines 164, 178–181. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_1710_04864

open MeasureTheory Complex Filter Set Topology HarmonicAnalysis
open scoped Real ENNReal Matrix.SpecialLinearGroup

/-! ### 1. Refutation 1: non-surjectivity of `lctBoehmian` (line 164) -/

private lemma lctC0L2Mul_smul_eq_chirpMulLpTwo {A : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hb : paramB A ≠ 0) (s : L12With A hb) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lctC0L2Mul A hb s • g = chirpMulLpTwo A (lctZeroAtInfty hb s.toL12.integrable) g := by
  have hc := lctDomainAddHom_compat hb s ⟨l12Gauss A⟩
  simp only [lctDomainAddHom_apply, smul_eq_mul, L12With.toL12_mul] at hc
  have h_ae :
      (fun u : ℝ ↦ lctChi A u * lctFun A s.toL12 u * lctFun A (l12Gauss A) u) =ᵐ[volume]
      fun u : ℝ ↦
        lctChi A u * (lctC0L2Mul A hb s).toC0L2.toZeroAtInfty u * lctFun A (l12Gauss A) u := by
    filter_upwards [coeFn_lct1DLIE_of_l12 A (L12.lctConv A s.toL12 (l12Gauss A)),
      Lp.ext_iff.mp hc,
      coeFn_chirpMulLpTwo A (lctC0L2Mul A hb s).toC0L2.toZeroAtInfty
        (MeasureTheory.lct1DLIE A (l12Gauss A).toLpTwo),
      coeFn_lct1DLIE_of_l12 A (l12Gauss A)] with u h1 h2 h3 h4
    have h5 : ((lctC0L2Mul A hb s • MeasureTheory.lct1DLIE A (l12Gauss A).toLpTwo :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) u =
        (chirpMulLpTwo A (lctC0L2Mul A hb s).toC0L2.toZeroAtInfty
          (MeasureTheory.lct1DLIE A (l12Gauss A).toLpTwo) : ℝ → ℂ) u := by rfl
    rw [← lctFun_lctConvFun hb s.toL12.integrable (l12Gauss A).integrable u,
      ← lctFun_congr_ae hb (L12.coeFn_lctConv A _ _) u, ← h1, h2, h5, h3, h4]
  have hae_pt : ((lctC0L2Mul A hb s).toC0L2.toZeroAtInfty : ℝ → ℂ) =ᵐ[volume]
      (lctZeroAtInfty hb s.toL12.integrable : ℝ → ℂ) := by
    filter_upwards [h_ae] with u hu
    have h1 := mul_right_cancel₀ (lctFun_l12Gauss_ne_zero hb u) hu
    have h2 := mul_left_cancel₀ (lctChi_ne_zero hb u) h1.symm
    simpa only [coe_lctZeroAtInfty] using h2
  have hφ : (lctC0L2Mul A hb s).toC0L2.toZeroAtInfty = lctZeroAtInfty hb s.toL12.integrable :=
    ZeroAtInftyContinuousMap.ext (congrFun
      (((lctC0L2Mul A hb s).toC0L2.toZeroAtInfty.continuous.ae_eq_iff_eq volume
        (lctZeroAtInfty hb s.toL12.integrable).continuous).mp hae_pt))
  change chirpMulLpTwo A (lctC0L2Mul A hb s).toC0L2.toZeroAtInfty g = _
  rw [hφ]

/-- Formal refutation of line 164: $\mathcal{L}_A : \mathcal{B}_{\mathcal{L}^{1,2}} \to
\mathcal{B}_{\bigtriangledown}$ is not surjective. -/
theorem lctBoehmian_not_surjective (A : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hb : paramB A ≠ 0) : ¬ Function.Surjective (lctBoehmian A hb) := by
  intro hsurj
  let r₀ : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun t : ℝ ↦ (1 + t)⁻¹
  let h₀ : ℝ → ℂ := fun t ↦ (r₀ t : ℂ)
  let h : ℝ → ℂ := fun t ↦ lctChirp (-(paramA A / paramB A)) t * h₀ t
  have hr₀_two : MemLp r₀ 2 volume := by
    have hcon : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (Ici 0) := fun t ht ↦
      ((continuousAt_const.add continuousAt_id).inv₀ (by
        dsimp only [Pi.add_apply, id_eq]; linarith [show (0 : ℝ) ≤ t from ht])).continuousWithinAt
    have hsq : (fun t ↦ r₀ t ^ 2) = (Ici (0 : ℝ)).indicator fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ) := by
      ext t; by_cases ht : t ∈ Ici (0 : ℝ)
      · simp only [r₀, Set.indicator_of_mem ht]
        rw [add_comm 1 t, ← Real.rpow_neg_one, ← Real.rpow_natCast,
          ← Real.rpow_mul (by linarith [show (0 : ℝ) ≤ t from ht])]
        congr 1; norm_num
      · simp [r₀, ht]
    refine (memLp_two_iff_integrable_sq
      ((aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr
        (hcon.aestronglyMeasurable measurableSet_Ici))).mpr ?_
    rw [hsq, integrable_indicator_iff measurableSet_Ici]
    exact (integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := 0) (m := 1)
      (by norm_num) (by norm_num)).congr_set_ae Ioi_ae_eq_Ici.symm
  have h_memLp : MemLp h 2 volume := memLp_chirp_mul _ hr₀_two.ofReal
  obtain ⟨F, hF⟩ := hsurj (Boehmian.embed (MeasureTheory.lct1DLIE A (h_memLp.toLp h)))
  induction F using Boehmian.ind with
  | h p =>
    have hden := congrArg (lctBoehmian A hb) (Boehmian.den_smul_mk p 0)
    rw [← L12With.ofL12_toL12 (p.num 0), ← embedL12_apply, lctBoehmian_action, lctBoehmian_embed,
      hF, Boehmian.smul_embed] at hden
    have hden' : MeasureTheory.lct1DLIE A (p.num 0).toL12.toLpTwo =
        chirpMulLpTwo A (lctZeroAtInfty hb (p.den 0).toL12.integrable)
          (MeasureTheory.lct1DLIE A (h_memLp.toLp h)) :=
      (Boehmian.embed_injective hden.symm).trans
        (lctC0L2Mul_smul_eq_chirpMulLpTwo hb (p.den 0) _)
    have heq_lp := (MeasureTheory.lct1DLIE A).injective
      (hden'.trans (lct1DLIE_lctConvLpTwo hb (p.den 0).toL12 (h_memLp.toLp h)).symm)
    have hae_num : ((p.num 0).toL12 : ℝ → ℂ) =ᵐ[volume]
        lctConvFun A (p.den 0).toL12 (h_memLp.toLp h) :=
      (p.num 0).toL12.coeFn_toLpTwo.symm.trans
        ((Lp.ext_iff.mp heq_lp).trans (coeFn_lctConvLpTwo A _ _))
    have hδ := mem_deltaSeqSetWith_iff.mp p.den_mem
    let ψ : ℝ → ℂ := fun τ ↦ lctChirp (paramA A / paramB A) τ * (p.den 0).toL12 τ
    have hψ_int : Integrable ψ volume := integrable_chirp_mul _ (p.den 0).toL12.integrable
    have hψ_one : ∫ τ : ℝ, ψ τ = 1 := hδ.integral_chirp_eq_one 0
    let g : ℝ → ℂ := fun t ↦ ∫ τ : ℝ, ψ τ * h₀ (t - τ)
    have hg_eq : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t *
        lctConvFun A (p.den 0).toL12 (h_memLp.toLp h) t) =ᵐ[volume] g := by
      refine Eventually.of_forall fun t ↦ ?_
      dsimp only
      rw [congrFun (lctConvFun_congr_ae A EventuallyEq.rfl h_memLp.coeFn_toLp) t,
        chirp_mul_lctConvFun]
      change (∫ τ : ℝ, _) = _
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      dsimp only [ψ, h, ContinuousLinearMap.mul_apply']
      rw [← mul_assoc (lctChirp _ (t - τ)), lctChirp_mul_neg, one_mul]
    have hint_g : Integrable g volume := by
      refine (integrable_chirp_mul (paramA A / paramB A) (p.num 0).toL12.integrable).congr ?_
      filter_upwards [hae_num, hg_eq] with t ht1 ht2
      rw [ht1]
      exact ht2
    have hR_tail : ∃ R : ℝ, 0 ≤ R ∧ ∫ τ in (Icc (-R) R)ᶜ, ‖ψ τ‖ ≤ 1 / 2 := by
      have htend_ind : Tendsto (fun n : ℕ ↦
          ∫ τ : ℝ, (Icc (-(n : ℝ)) n).indicator (fun τ ↦ ‖ψ τ‖) τ) atTop
          (𝓝 (∫ τ : ℝ, ‖ψ τ‖)) := by
        refine tendsto_integral_of_dominated_convergence (fun τ ↦ ‖ψ τ‖)
          (fun n ↦ hψ_int.norm.aestronglyMeasurable.indicator measurableSet_Icc) hψ_int.norm
          (fun n ↦ .of_forall fun τ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
            by_cases hτ : τ ∈ Icc (-(n : ℝ)) n <;> simp [hτ])
          (.of_forall fun τ ↦ ?_)
        obtain ⟨N, hN⟩ := exists_nat_ge |τ|
        exact tendsto_atTop_of_eventually_const fun n hn ↦ Set.indicator_of_mem
          (abs_le.mp (hN.trans (by exact_mod_cast hn))) _
      have htend_c : Tendsto (fun n : ℕ ↦ ∫ τ in (Icc (-(n : ℝ)) n)ᶜ, ‖ψ τ‖) atTop (𝓝 0) := by
        have heq : (fun n : ℕ ↦ ∫ τ in (Icc (-(n : ℝ)) n)ᶜ, ‖ψ τ‖) = fun n : ℕ ↦
            (∫ τ : ℝ, ‖ψ τ‖) - ∫ τ : ℝ, (Icc (-(n : ℝ)) n).indicator (fun τ ↦ ‖ψ τ‖) τ := by
          ext n; rw [integral_indicator measurableSet_Icc,
            ← integral_add_compl measurableSet_Icc hψ_int.norm]; ring
        rw [heq]
        simpa only [sub_self] using (tendsto_const_nhds (x := ∫ τ : ℝ, ‖ψ τ‖)).sub htend_ind
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_c (1 / 2) (by norm_num)
      have h0 := hN N le_rfl
      rw [dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ norm_nonneg _)] at h0
      exact ⟨N, Nat.cast_nonneg _, h0.le⟩
    obtain ⟨R, hR, htail⟩ := hR_tail
    have hr₀_meas : Measurable r₀ :=
      ((measurable_const.add measurable_id).inv).indicator measurableSet_Ici
    have hr₀_nn : ∀ t : ℝ, 0 ≤ r₀ t := fun t ↦ by
      by_cases ht : 0 ≤ t
      · simp only [r₀, Set.indicator_of_mem (mem_Ici.mpr ht)]; positivity
      · simp [r₀, ht]
    have hr₀_le1 : ∀ t : ℝ, r₀ t ≤ 1 := fun t ↦ by
      by_cases ht : 0 ≤ t
      · simp only [r₀, Set.indicator_of_mem (mem_Ici.mpr ht)]
        exact inv_le_one_of_one_le₀ (by linarith)
      · simp [r₀, ht]
    have hI_int : ∀ a b : ℝ, IntegrableOn r₀ (Icc a b) := fun a b ↦
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        hr₀_meas.aestronglyMeasurable (.of_forall fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hr₀_nn t)]; exact hr₀_le1 t)
    have hmain : ∀ M : ℝ, R ≤ M →
        (1 / 2 : ℝ) * (∫ t in Icc 0 M, r₀ t) ≤
          (∫ t : ℝ, ‖g t‖) + R * (∫ τ : ℝ, ‖ψ τ‖) := fun M hRM ↦ by
      let I : ℝ := ∫ t in Icc 0 M, r₀ t
      let J : ℝ → ℝ := fun τ ↦ ∫ t in Icc 0 M, r₀ (t - τ)
      have hM : 0 ≤ M := hR.trans hRM
      have hF_int : Integrable (Function.uncurry fun t τ : ℝ ↦ ψ τ * h₀ (t - τ))
          ((volume.restrict (Icc 0 M)).prod volume) := by
        have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Icc 0 M)) :=
          integrableOn_const (hs := measure_Icc_lt_top.ne)
        refine (h1.mul_prod hψ_int.norm).mono' ?_ (.of_forall fun ⟨t, τ⟩ ↦ ?_)
        · exact (hψ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd).mul
            ((Complex.measurable_ofReal.comp hr₀_meas).comp
              (measurable_fst.sub measurable_snd)).aestronglyMeasurable
        · dsimp only [Function.uncurry]; rw [norm_mul, one_mul]
          refine mul_le_of_le_one_right (norm_nonneg _) ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr₀_nn _)]; exact hr₀_le1 _
      have hswap : ∫ t in Icc 0 M, g t = ∫ τ : ℝ, ψ τ * (J τ : ℂ) := by
        dsimp only [g]; rw [integral_integral_swap hF_int]
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only [J]; rw [integral_const_mul, ← integral_complex_ofReal]
      have hψJ_int : Integrable (fun τ : ℝ ↦ ψ τ * (J τ : ℂ)) volume :=
        hF_int.integral_prod_right.congr (.of_forall fun τ ↦ by
          dsimp only [Function.uncurry, J]; rw [integral_const_mul, ← integral_complex_ofReal])
      have hdiff : (I : ℂ) - ∫ t in Icc 0 M, g t = ∫ τ : ℝ, ψ τ * ((I - J τ : ℝ) : ℂ) := by
        rw [hswap, ← one_mul (I : ℂ), ← hψ_one, ← integral_mul_const,
          ← integral_sub (hψ_int.mul_const (I : ℂ)) hψJ_int]
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only [Pi.sub_apply]; push_cast; ring
      have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hr₀_nn _
      have hJ_nn : ∀ τ : ℝ, 0 ≤ J τ := fun τ ↦
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hr₀_nn _
      have hJ_shift : ∀ τ : ℝ, J τ = ∫ s : ℝ, (Icc (-τ) (M - τ)).indicator r₀ s := fun τ ↦ by
        dsimp only [J]
        rw [← integral_indicator measurableSet_Icc, ← integral_add_right_eq_self _ τ]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hs : s ∈ Icc (-τ) (M - τ)
        · have hst : s + τ ∈ Icc 0 M := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          simp [hs, hst]
        · have hst : s + τ ∉ Icc 0 M := fun h ↦ hs ⟨by linarith [h.1], by linarith [h.2]⟩
          simp [hs, hst]
      have hJ_le_I : ∀ τ : ℝ, J τ ≤ I := fun τ ↦ by
        rcases le_or_gt τ 0 with hτ | hτ
        · have hJr_int : IntegrableOn (fun t : ℝ ↦ r₀ (t - τ)) (Icc 0 M) :=
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
              (hr₀_meas.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
              (.of_forall fun t ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hr₀_nn _)]; exact hr₀_le1 _)
          refine setIntegral_mono_on hJr_int (hI_int 0 M) measurableSet_Icc fun t ht ↦ ?_
          have ht0 : 0 ≤ t := ht.1
          have htτ : 0 ≤ t - τ := by linarith
          simp only [r₀, Set.indicator_of_mem (mem_Ici.mpr htτ),
            Set.indicator_of_mem (mem_Ici.mpr ht0)]
          exact inv_anti₀ (by linarith) (by linarith)
        · rw [hJ_shift τ, show I = ∫ s : ℝ, (Icc 0 M).indicator r₀ s from
            (integral_indicator measurableSet_Icc).symm]
          refine integral_mono ((hI_int (-τ) (M - τ)).integrable_indicator measurableSet_Icc)
            ((hI_int 0 M).integrable_indicator measurableSet_Icc) fun s ↦ ?_
          by_cases hs : s ∈ Icc (-τ) (M - τ)
          · by_cases hs0 : 0 ≤ s
            · have hsM : s ∈ Icc 0 M := ⟨hs0, by linarith [hs.2]⟩
              simp [hs, hsM]
            · have hr0 : r₀ s = 0 := by simp [r₀, hs0]
              simp only [Set.indicator_of_mem hs, hr0]
              exact Set.indicator_nonneg (fun _ _ ↦ hr₀_nn _) _
          · simp only [Set.indicator_of_notMem hs]
            exact Set.indicator_nonneg (fun _ _ ↦ hr₀_nn _) _
      have hI_sub_J_le : ∀ τ ∈ Icc (-R) R, I - J τ ≤ R := fun τ hτ ↦ by
        rw [hJ_shift τ, show I = ∫ s : ℝ, (Icc 0 M).indicator r₀ s from
          (integral_indicator measurableSet_Icc).symm,
          ← integral_sub ((hI_int 0 M).integrable_indicator measurableSet_Icc)
            ((hI_int (-τ) (M - τ)).integrable_indicator measurableSet_Icc)]
        rcases le_or_gt 0 τ with hτ0 | hτ0
        · have hint_one : Integrable
              ((Icc (M - τ) M).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
              measurableSet_Icc
          have hle_one : ∫ s : ℝ, ((Icc 0 M).indicator r₀ s -
              (Icc (-τ) (M - τ)).indicator r₀ s) ≤
              ∫ s : ℝ, (Icc (M - τ) M).indicator (fun _ : ℝ ↦ (1 : ℝ)) s := by
            refine integral_mono (((hI_int 0 M).integrable_indicator measurableSet_Icc).sub
              ((hI_int (-τ) (M - τ)).integrable_indicator measurableSet_Icc)) hint_one fun s ↦ ?_
            by_cases hs1 : s ∈ Icc 0 M
            · by_cases hs2 : s ∈ Icc (-τ) (M - τ)
              · simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, sub_self]
                exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
              · have hs3 : s ∈ Icc (M - τ) M := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hs2
                  rcases hs2 with hlt | hgt
                  · exfalso; linarith [hs1.1]
                  · exact ⟨hgt.le, hs1.2⟩
                simp only [Set.indicator_of_mem hs1, Set.indicator_of_notMem hs2, sub_zero,
                  Set.indicator_of_mem hs3]
                exact hr₀_le1 s
            · simp only [Set.indicator_of_notMem hs1, zero_sub]
              exact le_trans (neg_nonpos.mpr (Set.indicator_nonneg (fun _ _ ↦ hr₀_nn _) _))
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          refine hle_one.trans ?_
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), sub_sub_cancel]
          exact hτ.2
        · have hint_one : Integrable ((Icc 0 (-τ)).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
            (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
              measurableSet_Icc
          have hle_one : ∫ s : ℝ, ((Icc 0 M).indicator r₀ s -
              (Icc (-τ) (M - τ)).indicator r₀ s) ≤
              ∫ s : ℝ, (Icc 0 (-τ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) s := by
            refine integral_mono (((hI_int 0 M).integrable_indicator measurableSet_Icc).sub
              ((hI_int (-τ) (M - τ)).integrable_indicator measurableSet_Icc)) hint_one fun s ↦ ?_
            by_cases hs1 : s ∈ Icc 0 M
            · by_cases hs2 : s ∈ Icc (-τ) (M - τ)
              · simp only [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2, sub_self]
                exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
              · have hs3 : s ∈ Icc 0 (-τ) := by
                  rw [mem_Icc, not_and_or, not_le, not_le] at hs2
                  rcases hs2 with hlt | hgt
                  · exact ⟨hs1.1, hlt.le⟩
                  · exfalso; linarith [hs1.2]
                simp only [Set.indicator_of_mem hs1, Set.indicator_of_notMem hs2, sub_zero,
                  Set.indicator_of_mem hs3]
                exact hr₀_le1 s
            · simp only [Set.indicator_of_notMem hs1, zero_sub]
              exact le_trans (neg_nonpos.mpr (Set.indicator_nonneg (fun _ _ ↦ hr₀_nn _) _))
                (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          refine hle_one.trans ?_
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), sub_zero]
          linarith [hτ.1]
      have hint_sub : Integrable (fun τ : ℝ ↦ ψ τ * ((I - J τ : ℝ) : ℂ)) volume :=
        ((hψ_int.mul_const (I : ℂ)).sub hψJ_int).congr (.of_forall fun τ ↦ by
          dsimp only [Pi.sub_apply]; push_cast; ring)
      have hnorm_diff : ‖(I : ℂ) - ∫ t in Icc 0 M, g t‖ ≤
          R * (∫ τ : ℝ, ‖ψ τ‖) + (1 / 2 : ℝ) * I := by
        rw [hdiff]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_add_compl (s := Icc (-R) R) measurableSet_Icc hint_sub.norm]
        refine add_le_add ?_ ?_
        · calc
            ∫ τ in Icc (-R) R, ‖ψ τ * ((I - J τ : ℝ) : ℂ)‖
              ≤ ∫ τ in Icc (-R) R, R * ‖ψ τ‖ := by
                refine setIntegral_mono_on hint_sub.norm.integrableOn
                  (hψ_int.norm.const_mul R).integrableOn measurableSet_Icc fun τ hτ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr (hJ_le_I τ)), mul_comm]
                exact mul_le_mul_of_nonneg_right (hI_sub_J_le τ hτ) (norm_nonneg _)
            _ ≤ ∫ τ : ℝ, R * ‖ψ τ‖ := setIntegral_le_integral (hψ_int.norm.const_mul R)
                (.of_forall fun _ ↦ mul_nonneg hR (norm_nonneg _))
            _ = R * ∫ τ : ℝ, ‖ψ τ‖ := integral_const_mul _ _
        · calc
            ∫ τ in (Icc (-R) R)ᶜ, ‖ψ τ * ((I - J τ : ℝ) : ℂ)‖
              ≤ ∫ τ in (Icc (-R) R)ᶜ, I * ‖ψ τ‖ := by
                refine setIntegral_mono_on hint_sub.norm.integrableOn
                  (hψ_int.norm.const_mul I).integrableOn measurableSet_Icc.compl fun τ _ ↦ ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (sub_nonneg.mpr (hJ_le_I τ)), mul_comm]
                exact mul_le_mul_of_nonneg_right (sub_le_self I (hJ_nn τ)) (norm_nonneg _)
            _ = I * ∫ τ in (Icc (-R) R)ᶜ, ‖ψ τ‖ := integral_const_mul _ _
            _ ≤ I * (1 / 2) := mul_le_mul_of_nonneg_left htail hI_nn
            _ = (1 / 2 : ℝ) * I := mul_comm _ _
      have htri : I - ‖∫ t in Icc 0 M, g t‖ ≤ ‖(I : ℂ) - ∫ t in Icc 0 M, g t‖ := by
        have h1 := norm_sub_norm_le (I : ℂ) (∫ t in Icc 0 M, g t)
        rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nn] at h1
      have hg_bnd : ‖∫ t in Icc 0 M, g t‖ ≤ ∫ t : ℝ, ‖g t‖ :=
        (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral hint_g.norm (.of_forall fun _ ↦ norm_nonneg _))
      linarith
    let C₀ : ℝ := (∫ t : ℝ, ‖g t‖) + R * (∫ τ : ℝ, ‖ψ τ‖)
    let M : ℝ := max R (Real.exp (2 * C₀ + 2))
    have hM_nn : 0 ≤ M := hR.trans (le_max_left _ _)
    have hI_eq : ∫ t in Icc 0 M, r₀ t = Real.log (1 + M) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hM_nn]
      have hcon : ∫ t in (0 : ℝ)..M, r₀ t = ∫ t in (0 : ℝ)..M, (1 + t)⁻¹ := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hM_nn] at ht
        simp only [r₀, Set.indicator_of_mem (mem_Ici.mpr ht.1)]
      have hder : ∀ t ∈ uIcc (0 : ℝ) M, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + t)⁻¹ t := by
        intro t ht; rw [uIcc_of_le hM_nn] at ht
        simpa using ((hasDerivAt_id t).const_add 1).log (by
          dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (uIcc 0 M) := fun t ht ↦ by
        rw [uIcc_of_le hM_nn] at ht
        exact ((continuousAt_const.add continuousAt_id).inv₀ (by
          dsimp only [Pi.add_apply, id_eq]; linarith [ht.1])).continuousWithinAt
      rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable,
        add_zero, Real.log_one, sub_zero]
    have hlog : 2 * C₀ + 2 ≤ Real.log (1 + M) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (le_max_right R (Real.exp (2 * C₀ + 2))).trans (by linarith)
    linarith [hmain M (le_max_left _ _)]

/-! ### 2. Refutation 2: failure of continuity under $L^2$-$\delta$-convergence
(lines 178–181) -/

/-- Formal refutation of lines 178–181: there exists $F_n \to 0$ in $\delta$-convergence such that
$\mathcal{L}_A^{\mathrm{cont}}[F_n]$ fails to converge uniformly on $[-1, 1]$ to $0$. -/
theorem lctBoehmianCont_not_continuous_of_isDeltaConvergent
    (A : Matrix.SpecialLinearGroup (Fin 2) ℝ) (hb : paramB A ≠ 0) :
    ∃ F : ℕ → BoehmianL12 A hb, Boehmian.IsDeltaConvergent F 0 ∧
      ¬ TendstoUniformlyOn (fun n u ↦ lctBoehmianCont A hb (F n) u)
        (lctBoehmianCont A hb 0) atTop (Icc (-1 : ℝ) 1) := by
  let bump : ℝ → ℝ := smoothDeltaBump 0
  let fMap : ℕ → CompactlySupportedContinuousMap ℝ ℂ := fun n ↦
    { toFun := fun t ↦ lctChirp (-(paramA A / paramB A)) t *
        ((((n : ℝ) + 1) ^ (-2 : ℝ) * bump (t / ((n : ℝ) + 1) ^ 3) : ℝ) : ℂ)
      continuous_toFun := (continuous_lctChirp _).mul (Complex.continuous_ofReal.comp
        (continuous_const.mul ((smoothDeltaBump_contDiff 0).continuous.comp
          (continuous_id.div_const _))))
      hasCompactSupport' := by
        have hm3 : ((n : ℝ) + 1) ^ 3 ≠ 0 := by positivity
        have hcomp : HasCompactSupport (fun t : ℝ ↦ bump (t / ((n : ℝ) + 1) ^ 3)) := by
          rw [show (fun t : ℝ ↦ bump (t / ((n : ℝ) + 1) ^ 3)) =
            fun t ↦ bump (t * (((n : ℝ) + 1) ^ 3)⁻¹) from
            funext fun t ↦ congr_arg bump (div_eq_mul_inv t _)]
          exact (smoothDeltaBump_hasCompactSupport 0).comp_homeomorph
            (Homeomorph.mulRight₀ (((n : ℝ) + 1) ^ 3)⁻¹ (inv_ne_zero hm3))
        exact (hcomp.mul_left.comp_left Complex.ofReal_zero).mul_left }
  let f : ℕ → L12 := fun n ↦ L12.ofCompactContinuous (fMap n)
  let F : ℕ → BoehmianL12 A hb := fun n ↦ embedL12 A hb (f n)
  obtain ⟨C, hC⟩ := (smoothDeltaBump_hasCompactSupport 0).isCompact.exists_bound_of_continuousOn
    (smoothDeltaBump_contDiff 0).continuous.continuousOn
  have hC_all : ∀ s : ℝ, ‖bump s‖ ≤ max C 0 := fun s ↦ by
    by_cases hs : s ∈ tsupport bump
    · exact (hC s hs).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]; exact le_max_right _ _
  have hnorm_le : ∀ n : ℕ, ‖L12With.ofL12 (A := A) (_hb := hb) (f n)‖ ≤
      (max C 0 * Real.sqrt 2) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := fun n ↦ by
    let m : ℝ := (n : ℝ) + 1; have hm_pos : 0 < m := by positivity
    let K : Set ℝ := Icc (-(m ^ 3)) (m ^ 3); let M : ℝ := m ^ (-2 : ℝ) * max C 0
    have hM_nn : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hm_pos.le _) (le_max_right _ _)
    have hle_eLp :
        eLpNorm (f n : ℝ → ℂ) 2 volume ≤ ENNReal.ofReal M * (volume K) ^ (1 / 2 : ℝ) := by
      have h1 : ENNReal.ofReal M * (volume K) ^ (1 / 2 : ℝ) =
          eLpNorm (K.indicator fun _ : ℝ ↦ M) 2 volume := by
        rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet (by norm_num)
          ENNReal.ofNat_ne_top, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM_nn, ENNReal.toReal_ofNat]
      rw [h1]
      refine (eLpNorm_congr_ae (L12.coeFn_ofCompactContinuous (fMap n))).trans_le
        (eLpNorm_mono_real (fMap n).continuous.aestronglyMeasurable fun t ↦ ?_)
      by_cases ht : t ∈ K
      · rw [Set.indicator_of_mem ht]
        change ‖lctChirp (-(paramA A / paramB A)) t *
          ((((n : ℝ) + 1) ^ (-2 : ℝ) * bump (t / ((n : ℝ) + 1) ^ 3) : ℝ) : ℂ)‖ ≤ M
        rw [norm_mul, norm_lctChirp, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hC_all (t / m ^ 3))
          (Real.rpow_nonneg hm_pos.le _)
      · have hgt : 1 / (((0 : ℕ) : ℝ) + 1) < |t / m ^ 3| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          have h1 : (1 : ℝ) < |t| / m ^ 3 := by
            rw [lt_div_iff₀ (by positivity), one_mul]
            rcases ht with hlt | hgt
            · rw [abs_of_neg (by linarith [pow_pos hm_pos 3])]; linarith
            · rw [abs_of_pos (by linarith [pow_pos hm_pos 3])]; exact hgt
          simpa [abs_div, abs_of_pos (by positivity : 0 < m ^ 3)] using h1
        change ‖lctChirp (-(paramA A / paramB A)) t *
          ((((n : ℝ) + 1) ^ (-2 : ℝ) * bump (t / ((n : ℝ) + 1) ^ 3) : ℝ) : ℂ)‖ ≤ _
        rw [show bump (t / ((n : ℝ) + 1) ^ 3) = 0 from smoothDeltaBump_eq_zero_of_lt 0 hgt,
          mul_zero, Complex.ofReal_zero, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ hM_nn) _
    have hvol : volume K = ENNReal.ofReal (2 * m ^ 3) := by rw [Real.volume_Icc]; congr 1; ring
    have hfin : ENNReal.ofReal M * volume K ^ (1 / 2 : ℝ) ≠ ∞ := by
      rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    have htr := ENNReal.toReal_mono hfin hle_eLp
    have hnorm_f :
        ‖L12With.ofL12 (A := A) (_hb := hb) (f n)‖ =
          (eLpNorm (f n : ℝ → ℂ) 2 volume).toReal := by
      rw [L12With.norm_eq, L12.norm_eq_norm_toLpTwo, Lp.norm_def,
        eLpNorm_congr_ae (f n).coeFn_toLpTwo]
    rw [← hnorm_f, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity)] at htr
    refine htr.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.rpow_natCast m 3, ← Real.rpow_mul hm_pos.le]
    dsimp only [M]
    calc m ^ (-2 : ℝ) * max C 0 * (Real.sqrt 2 * m ^ ((3 : ℝ) * (1 / 2 : ℝ)))
      _ = (max C 0 * Real.sqrt 2) * (m ^ (-2 : ℝ) * m ^ (3 / 2 : ℝ)) := by
          rw [show (3 : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num]; ring
      _ = (max C 0 * Real.sqrt 2) * m ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hm_pos]; congr 2; norm_num
  have htend_f : Tendsto (fun n : ℕ ↦ L12With.ofL12 (A := A) (_hb := hb) (f n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      change Tendsto ((fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) ∘ fun n : ℕ ↦ (n : ℝ) + 1) atTop (𝓝 0)
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv
  have hdelta : Boehmian.IsDeltaConvergent F 0 := by
    rw [show F = fun n ↦ Boehmian.embed (L12With.ofL12 (A := A) (_hb := hb) (f n)) from
        funext fun n ↦ embedL12_apply (f n),
      show (0 : BoehmianL12 A hb) = Boehmian.embed (0 : L12With A hb) from (map_zero _).symm]
    exact Boehmian.isDeltaConvergent_embed htend_f L12With.continuous_mul_right
  refine ⟨F, hdelta, fun hunif ↦ ?_⟩
  have ht0 := hunif.tendsto_at (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)
  have hzero0 : lctBoehmianCont A hb 0 0 = 0 := by
    rw [show (0 : BoehmianL12 A hb) = embedL12 A hb 0 from (map_zero _).symm,
      lctBoehmianCont_embed, lctFun_congr_ae hb L12.coeFn_zero 0, lctFun_zero, Pi.zero_apply]
  have hval : ∀ n : ℕ, lctBoehmianCont A hb (F n) 0 =
      MeasureTheory.lctNormConst (paramB A) * (((n : ℝ) + 1 : ℝ) : ℂ) := fun n ↦ by
    rw [lctBoehmianCont_embed, lctFun_congr_ae hb (L12.coeFn_ofCompactContinuous (fMap n)) 0,
      lctFun_eq_factored_integral hb]
    simp only [lctChirp_zero_right, mul_one, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul]
    have hae : (fun t : ℝ ↦ lctChirp (paramA A / paramB A) t * fMap n t) =
        fun t : ℝ ↦
          ((((n : ℝ) + 1) ^ (-2 : ℝ) * bump (t / ((n : ℝ) + 1) ^ 3) : ℝ) : ℂ) := by
      ext t; change lctChirp _ t * (lctChirp _ t * _) = _
      rw [← mul_assoc, lctChirp_mul_neg, one_mul]
    have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [hae, integral_complex_ofReal, integral_const_mul,
      Measure.integral_comp_div bump (((n : ℝ) + 1) ^ 3), smul_eq_mul, smoothDeltaBump_integral 0,
      mul_one, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1) ^ 3)]
    congr 1; congr 1
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 3, ← Real.rpow_add hm_pos]; norm_num
  rw [hzero0] at ht0
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht0 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / ‖MeasureTheory.lctNormConst (paramB A)‖)
  let N := max N₀ N₁
  have hlt := hN₀ N (le_max_left _ _)
  rw [dist_zero_right, hval N, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)] at hlt
  have hc : 0 < ‖MeasureTheory.lctNormConst (paramB A)‖ :=
    norm_pos_iff.mpr (lctNormConst_ne_zero hb)
  have hgt : 1 < ‖MeasureTheory.lctNormConst (paramB A)‖ * ((N : ℝ) + 1) := by
    rw [← div_lt_iff₀' hc]; have : (N₁ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ N₁
    linarith
  linarith

end Papers.arxiv_1710_04864

end
