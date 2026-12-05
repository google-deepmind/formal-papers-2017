module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Athanasiadou and C. Papachristodoulos,
"Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E.,
using some new results for continuous convergences", arXiv:1703.10014 (arXiv:1703.10014v1),
https://arxiv.org/abs/1703.10014v1. Original paper copyright (c) 2017 E. Athanasiadou and
C. Papachristodoulos, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_1703_10014.RetardedSolutions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Retarded Functional Differential Equations: Schauder Existence and Fixed-Point Extension

Schauder fixed-point theorem for Hale's integral operator under an integrable dominating bound,
local Carathéodory existence for retarded functional differential equations, $\sigma$-dependence of
fixed points for non-autonomous vector fields, the three-term shift bound, and fixed-point
extension on subintervals $[0, a_1] \subseteq [0, a]$.

## Main declarations

* **Schauder fixed-point existence and local Carathéodory solvability**:
  `Papers.arxiv_1703_10014.mapsTo_and_exists_fixedPt_fdeOperator_of_dominated`,
  `Papers.arxiv_1703_10014.exists_mapsTo_and_fixedPt_fdeOperator`,
  `Papers.arxiv_1703_10014.exists_isCaratheodoryFDESolOn`.
* **Non-autonomous $\sigma$-dependence and shift bound**:
  `Papers.arxiv_1703_10014.timeLinearField`,
  `Papers.arxiv_1703_10014.exists_nonautonomous_fixedPt_ne_of_sigma_ne`,
  `Papers.arxiv_1703_10014.norm_sub_shift_le`.
* **Subinterval existence and extension of fixed points**:
  `Papers.arxiv_1703_10014.exists_fixedPt_and_extension_fdeOperator`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Fact 3.3 (lines 171–173): Schauder fixed-point existence for $T$ and local Carathéodory
    existence.
  - Fact 3.4 & Remarks 3.6(i) (lines 174–180, 225–270): $\sigma$-dependence of fixed points for
    non-autonomous $f$, and the three-term shift inequality.
  - Lemma 3.7 (lines 276–316): existence of fixed points on $A(a_1, \beta)$ for $0 < a_1 \le a$
    and extension to fixed points on $A(a, \beta)$ when $M a < \beta$.

## Formalization Notes

* None beyond the zero-initial ball closedness note in `Papers.arxiv_1703_10014.zeroInitBall`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

private lemma integrableOn_fdeIntegrand_of_dominated {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    (hmeas : ∀ ψ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, ψ) ∈ D} ↦ f (t, ψ)))
    (hcont : ∀ t : ℝ, ContinuousOn (fun ψ : HistorySpace r N ↦ f (t, ψ)) {ψ | (t, ψ) ∈ D})
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Set.Icc 0 a) volume)
    (hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ m s)
    {η : BaseTrajectorySpace r a N} (hη : η ∈ zeroInitBall r a β N) :
    IntegrableOn (fdeIntegrand hr ha.le f σ φ η) (Set.Icc 0 a) volume := by
  let γ (u : ℝ) : HistorySpace r N :=
    tildeHistorySeg hr φ (u - σ) +
      baseHistorySeg η (Set.projIcc 0 a ha.le (u - σ)) (Set.projIcc 0 a ha.le (u - σ)).2
  have hγ : Continuous γ :=
    ((continuous_tildeHistorySeg hr).comp ((continuous_id.sub continuous_const).prodMk
      continuous_const)).add
      ((continuous_baseHistorySeg η).comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const)))
  have hγ_mem : ∀ u ∈ Set.Icc σ (σ + a), (u, γ u) ∈ D := fun u hu ↦ by
    have hs : u - σ ∈ Set.Icc 0 a := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hp : Set.projIcc 0 a ha.le (u - σ) = ⟨u - σ, hs⟩ := Set.projIcc_of_mem ha.le hs
    have hseg : γ u = tildeHistorySeg hr φ (u - σ) + baseHistorySeg η (u - σ) hs := by
      dsimp only [γ]; rw [hp]
    rw [hseg]
    simpa only [add_sub_cancel] using hmem η hη (u - σ) hs
  have haesm_u : AEStronglyMeasurable (fun u ↦ f (u, γ u))
      (volume.restrict (Set.Icc σ (σ + a))) :=
    aestronglyMeasurable_comp_of_measurable_of_continuousOn hD hmeas hcont
      (hγ.continuousOn.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono hγ_mem)
  have hmp : MeasurePreserving (fun s : ℝ ↦ σ + s)
      (volume.restrict (Set.Icc 0 a)) (volume.restrict (Set.Icc σ (σ + a))) := by
    have hpre : (fun s : ℝ ↦ σ + s) ⁻¹' Set.Icc σ (σ + a) = Set.Icc 0 a := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simpa only [hpre] using
      (measurePreserving_add_left (volume : Measure ℝ) σ).restrict_preimage
        (s := Set.Icc σ (σ + a)) measurableSet_Icc
  have haesm_s : AEStronglyMeasurable (fdeIntegrand hr ha.le f σ φ η)
      (volume.restrict (Set.Icc 0 a)) := by
    refine (haesm_u.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [Function.comp_apply, γ]
    rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η hs, add_sub_cancel_left]
    have hp : Set.projIcc 0 a ha.le s = ⟨s, hs⟩ := Set.projIcc_of_mem ha.le hs
    congr 2
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [ContinuousMap.add_apply, baseHistorySeg_apply, hp]
  refine hm.mono' haesm_s ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η hs]
  exact hbound η hη s hs

private lemma mapsTo_fdeOperator_of_dominated {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hr : 0 ≤ r) (ha : 0 < a) (hβ : 0 ≤ β) (φ : HistorySpace r N)
    {m : ℝ → ℝ} (hm_nn : ∀ s ∈ Set.Icc 0 a, 0 ≤ m s) (hm_i : IntervalIntegrable m volume 0 a)
    (hint_η : ∀ η ∈ zeroInitBall r a β N,
      IntegrableOn (fdeIntegrand hr ha.le f σ φ η) (Set.Icc 0 a) volume)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ m s)
    (hm_int : ∫ s in (0 : ℝ)..a, m s ≤ β) :
    MapsTo (fdeOperator hr ha.le f σ φ) (zeroInitBall r a β N) (zeroInitBall r a β N) := by
  intro η hη
  refine mem_zeroInitBall_iff.mpr
    ⟨fun t ht ↦ fdeOperator_apply_nonpos hr ha.le f σ φ η t ht, ?_⟩
  refine (ContinuousMap.norm_le _ hβ).mpr fun t ↦ ?_
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · rw [fdeOperator_apply_nonpos hr ha.le f σ φ η t ht, norm_zero]; exact hβ
  · rw [fdeOperator_apply_nonneg_of_integrableOn hr ha.le f σ φ η (hint_η η hη) t ht.le]
    have hm_it : IntervalIntegrable m volume 0 (t : ℝ) :=
      hm_i.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩))
    have hm_ta : IntervalIntegrable m volume (t : ℝ) a :=
      hm_i.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩) right_mem_uIcc)
    have hb_le : ‖∫ s in (0 : ℝ)..(t : ℝ), fdeIntegrand hr ha.le f σ φ η s‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), m s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.le ?_ hm_it
      exact Eventually.of_forall fun s hs ↦ by
        have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1.le, hs.2.trans t.2.2⟩
        rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η hs_a]
        exact hbound η hη s hs_a
    have hnonneg_ta : 0 ≤ ∫ s in (t : ℝ)..a, m s :=
      intervalIntegral.integral_nonneg t.2.2 fun s hs ↦ hm_nn s ⟨ht.le.trans hs.1, hs.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hm_it hm_ta
    linarith

private lemma continuousOn_fdeOperator_of_dominated {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    (hcont : ∀ t : ℝ, ContinuousOn (fun ψ : HistorySpace r N ↦ f (t, ψ)) {ψ | (t, ψ) ∈ D})
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Set.Icc 0 a) volume)
    (hint_η : ∀ η ∈ zeroInitBall r a β N,
      IntegrableOn (fdeIntegrand hr ha.le f σ φ η) (Set.Icc 0 a) volume)
    (hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ m s) :
    ContinuousOn (fdeOperator hr ha.le f σ φ) (zeroInitBall r a β N) := by
  let Cset := zeroInitBall r a β N
  let T := fdeOperator hr ha.le f σ φ
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u η₀ hu
  have hη_lim : Tendsto (fun n ↦ (u n).1) atTop (𝓝 η₀.1) :=
    continuous_subtype_val.tendsto _ |>.comp hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  let F (n : ℕ) (s : ℝ) : ℝ :=
    ‖fdeIntegrand hr ha.le f σ φ (u n).1 s - fdeIntegrand hr ha.le f σ φ η₀.1 s‖
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Icc 0 a)) := fun n ↦
    ((hint_η (u n).1 (u n).2).sub (hint_η η₀.1 η₀.2)).aestronglyMeasurable.norm
  have hbound_2m : Integrable (fun s ↦ 2 * m s) (volume.restrict (Set.Icc 0 a)) := hm.const_mul 2
  have hF_le : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Icc 0 a), ‖F n s‖ ≤ 2 * m s := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 := hbound (u n).1 (u n).2 s hs
    have h2 := hbound η₀.1 η₀.2 s hs
    dsimp only [F]
    rw [Real.norm_of_nonneg (norm_nonneg _), fdeIntegrand_of_mem_Icc hr ha.le f σ φ (u n).1 hs,
      fdeIntegrand_of_mem_Icc hr ha.le f σ φ η₀.1 hs]
    linarith [norm_sub_le
      (f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg (u n).1 s hs))
      (f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₀.1 s hs))]
  have hF_tend : ∀ᵐ s ∂volume.restrict (Set.Icc 0 a),
      Tendsto (fun n ↦ F n s) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hc_s : Continuous (fun ψ : HistorySpace r N ↦ (σ + s, ψ)) :=
      continuous_const.prodMk continuous_id
    have hU : IsOpen {ψ : HistorySpace r N | (σ + s, ψ) ∈ D} := hD.preimage hc_s
    have hca : ContinuousAt (fun ψ ↦ f (σ + s, ψ))
        (tildeHistorySeg hr φ s + baseHistorySeg η₀.1 s hs) :=
      (hcont (σ + s)).continuousAt (hU.mem_nhds (hmem η₀.1 η₀.2 s hs))
    have hseg_tend : Tendsto
        (fun n ↦ tildeHistorySeg hr φ s + baseHistorySeg (u n).1 s hs)
        atTop (𝓝 (tildeHistorySeg hr φ s + baseHistorySeg η₀.1 s hs)) := by
      rw [Metric.tendsto_atTop] at hη_lim ⊢
      intro δ hδ
      obtain ⟨K, hK⟩ := hη_lim δ hδ
      refine ⟨K, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, add_sub_add_left_eq_sub]
      exact (norm_baseHistorySeg_sub_le (u n).1 η₀.1 s hs).trans_lt
        (by simpa only [dist_eq_norm] using hK n hn)
    have hf_tend := hca.tendsto.comp hseg_tend
    have hnorm_tend : Tendsto
        (fun n ↦ ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg (u n).1 s hs) -
          f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₀.1 s hs)‖)
        atTop (𝓝 0) := by
      have hsub_t := hf_tend.sub_const
        (f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₀.1 s hs))
      simpa only [Function.comp_def, sub_self, norm_zero] using hsub_t.norm
    refine hnorm_tend.congr fun n ↦ ?_
    dsimp only [F]
    rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ (u n).1 hs,
      fdeIntegrand_of_mem_Icc hr ha.le f σ φ η₀.1 hs]
  have hint_tend : Tendsto (fun n ↦ ∫ s in Set.Icc 0 a, F n s) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun s ↦ 2 * m s) hF_meas hbound_2m hF_le hF_tend
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hint_tend ε hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro t
  rw [dist_eq_norm]
  change ‖T (u n).1 t - T η₀.1 t‖ < ε
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · dsimp only [T]
    rw [fdeOperator_apply_nonpos hr ha.le f σ φ (u n).1 t ht,
      fdeOperator_apply_nonpos hr ha.le f σ φ η₀.1 t ht, sub_self, norm_zero]
    exact hε
  · dsimp only [T]
    rw [fdeOperator_apply_nonneg_of_integrableOn hr ha.le f σ φ (u n).1
        (hint_η (u n).1 (u n).2) t ht.le,
      fdeOperator_apply_nonneg_of_integrableOn hr ha.le f σ φ η₀.1
        (hint_η η₀.1 η₀.2) t ht.le,
      ← intervalIntegral.integral_sub
        (((intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
          (hint_η (u n).1 (u n).2)).mono_set
          (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩)))
        (((intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr
          (hint_η η₀.1 η₀.2)).mono_set
          (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩)))]
    have hFn_int : IntegrableOn (F n) (Set.Icc 0 a) volume :=
      ((hint_η (u n).1 (u n).2).sub (hint_η η₀.1 η₀.2)).norm
    have hFn_ii : IntervalIntegrable (F n) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hFn_int
    have hFn_it : IntervalIntegrable (F n) volume 0 (t : ℝ) :=
      hFn_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩))
    have hFn_ta : IntervalIntegrable (F n) volume (t : ℝ) a :=
      hFn_ii.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩) right_mem_uIcc)
    have h1 : ‖∫ s in (0 : ℝ)..(t : ℝ),
        (fdeIntegrand hr ha.le f σ φ (u n).1 s - fdeIntegrand hr ha.le f σ φ η₀.1 s)‖ ≤
        ∫ s in (0 : ℝ)..(t : ℝ), F n s :=
      intervalIntegral.norm_integral_le_of_norm_le ht.le
        (Eventually.of_forall fun _ _ ↦ le_rfl) hFn_it
    have h2 : 0 ≤ ∫ s in (t : ℝ)..a, F n s :=
      intervalIntegral.integral_nonneg t.2.2 fun _ _ ↦ norm_nonneg _
    have h3 := intervalIntegral.integral_add_adjacent_intervals hFn_it hFn_ta
    have h4 : ∫ s in (0 : ℝ)..a, F n s = ∫ s in Set.Icc 0 a, F n s := by
      rw [intervalIntegral.integral_of_le ha.le,
        Measure.restrict_congr_set (Ioc_ae_eq_Icc (a := 0) (b := a))]
    have h5 : ∫ s in Set.Icc 0 a, F n s < ε := by
      have hd := hN₀ n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hd
      exact hd
    linarith

private lemma isCompact_closure_image_fdeOperator_of_dominated {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N)
    {m : ℝ → ℝ} (hm_nn : ∀ s ∈ Set.Icc 0 a, 0 ≤ m s) (hm_i : IntervalIntegrable m volume 0 a)
    (hint_η : ∀ η ∈ zeroInitBall r a β N,
      IntegrableOn (fdeIntegrand hr ha.le f σ φ η) (Set.Icc 0 a) volume)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ m s)
    (hmaps : MapsTo (fdeOperator hr ha.le f σ φ) (zeroInitBall r a β N)
      (zeroInitBall r a β N)) :
    IsCompact (closure (fdeOperator hr ha.le f σ φ '' zeroInitBall r a β N)) := by
  let Cset := zeroInitBall r a β N
  let T := fdeOperator hr ha.le f σ φ
  let P : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..(Set.projIcc 0 a ha.le u : ℝ), m s
  have hP_cont : Continuous P := by
    have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, m s) (Set.uIcc 0 a) :=
      (hm_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
    exact hprim.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun u ↦ by
      rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le u).2
  have hP_mono : Monotone P := by
    intro u₁ u₂ hu
    have hle_p : (Set.projIcc 0 a ha.le u₁ : ℝ) ≤ (Set.projIcc 0 a ha.le u₂ : ℝ) :=
      Set.monotone_projIcc ha.le hu
    have hm_p1 : IntervalIntegrable m volume 0 (Set.projIcc 0 a ha.le u₁ : ℝ) :=
      hm_i.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le u₁).2))
    have hm_p12 : IntervalIntegrable m volume
        (Set.projIcc 0 a ha.le u₁ : ℝ) (Set.projIcc 0 a ha.le u₂ : ℝ) :=
      hm_i.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le u₁).2)
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le u₂).2))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hm_p1 hm_p12
    have hnn_12 : 0 ≤ ∫ s in (Set.projIcc 0 a ha.le u₁ : ℝ)..
        (Set.projIcc 0 a ha.le u₂ : ℝ), m s :=
      intervalIntegral.integral_nonneg hle_p fun s hs ↦
        hm_nn s ⟨(Set.projIcc 0 a ha.le u₁).2.1.trans hs.1,
          hs.2.trans (Set.projIcc 0 a ha.le u₂).2.2⟩
    dsimp only [P]
    linarith
  have haux : ∀ η : Cset, ∀ u v : Set.Icc (-r) a, (u : ℝ) ≤ (v : ℝ) →
      dist (T η.1 u) (T η.1 v) ≤ P v - P u := by
    intro η u v huv
    have hg_ii : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ η.1) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr (hint_η η.1 η.2)
    have hT_eq : ∀ w : Set.Icc (-r) a, T η.1 w =
        ∫ s in (0 : ℝ)..(Set.projIcc 0 a ha.le (w : ℝ) : ℝ),
          fdeIntegrand hr ha.le f σ φ η.1 s := by
      intro w
      rcases le_or_gt (w : ℝ) 0 with hw | hw
      · rw [fdeOperator_apply_nonpos hr ha.le f σ φ η.1 w hw,
          Set.projIcc_of_le_left ha.le hw, intervalIntegral.integral_same]
      · rw [fdeOperator_apply_nonneg_of_integrableOn hr ha.le f σ φ η.1
            (hint_η η.1 η.2) w hw.le,
          Set.projIcc_of_mem ha.le ⟨hw.le, w.2.2⟩]
    rw [dist_comm, dist_eq_norm, hT_eq v, hT_eq u]
    have hp_le : (Set.projIcc 0 a ha.le (u : ℝ) : ℝ) ≤
        (Set.projIcc 0 a ha.le (v : ℝ) : ℝ) := Set.monotone_projIcc ha.le huv
    have hg_1 : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ η.1) volume
        0 (Set.projIcc 0 a ha.le (u : ℝ) : ℝ) :=
      hg_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le (u : ℝ)).2))
    have hg_2 : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ η.1) volume
        0 (Set.projIcc 0 a ha.le (v : ℝ) : ℝ) :=
      hg_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le (v : ℝ)).2))
    rw [intervalIntegral.integral_interval_sub_left hg_2 hg_1]
    have hm_1 : IntervalIntegrable m volume 0 (Set.projIcc 0 a ha.le (u : ℝ) : ℝ) :=
      hm_i.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le (u : ℝ)).2))
    have hm_12 : IntervalIntegrable m volume
        (Set.projIcc 0 a ha.le (u : ℝ) : ℝ) (Set.projIcc 0 a ha.le (v : ℝ) : ℝ) :=
      hm_i.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le (u : ℝ)).2)
        (by rw [Set.uIcc_of_le ha.le]; exact (Set.projIcc 0 a ha.le (v : ℝ)).2))
    have hsub_P : P v - P u = ∫ s in (Set.projIcc 0 a ha.le (u : ℝ) : ℝ)..
        (Set.projIcc 0 a ha.le (v : ℝ) : ℝ), m s := by
      dsimp only [P]; linarith [intervalIntegral.integral_add_adjacent_intervals hm_1 hm_12]
    rw [hsub_P]
    refine intervalIntegral.norm_integral_le_of_norm_le hp_le ?_ hm_12
    exact Eventually.of_forall fun s hs ↦ by
      have hs_a : s ∈ Set.Icc 0 a :=
        ⟨(Set.projIcc 0 a ha.le (u : ℝ)).2.1.trans hs.1.le,
          hs.2.trans (Set.projIcc 0 a ha.le (v : ℝ)).2.2⟩
      rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η.1 hs_a]
      exact hbound η.1 η.2 s hs_a
  have hdist_T : ∀ η : Cset, ∀ t₁ t₂ : Set.Icc (-r) a,
      dist (T η.1 t₁) (T η.1 t₂) ≤ |P t₁ - P t₂| := by
    intro η t₁ t₂
    rcases le_total (t₁ : ℝ) (t₂ : ℝ) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hP_mono hle))]; exact haux η t₁ t₂ hle
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (hP_mono hle))]; exact haux η t₂ t₁ hle
  have hequi : Equicontinuous (fun η : Cset ↦ ⇑(T η.1)) := by
    intro t₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hPc : ContinuousAt (fun t : Set.Icc (-r) a ↦ P t) t₀ :=
      (hP_cont.comp continuous_subtype_val).continuousAt
    filter_upwards [Metric.tendsto_nhds.mp hPc ε hε] with t ht η
    exact (hdist_T η t₀ t).trans_lt (by rwa [Real.dist_eq, abs_sub_comm] at ht)
  have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (f := fun η : Cset ↦ T η.1) hequi fun t ↦
      ⟨Metric.closedBall 0 β, isCompact_closedBall 0 β, fun η ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (ContinuousMap.norm_coe_le_norm (T η.1) t).trans
          (mem_zeroInitBall_iff.mp (hmaps η.2)).2⟩
  rwa [Set.image_eq_range T Cset]

/-- **Dominated Schauder fixed-point theorem for Hale's operator**: if $f$ is measurable in $t$ and
continuous in $\psi$ on an open set $D$, $(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s)
\in D$ and $\|f(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s)\| \le m(s)$ for all
$s \in [0, a]$ and $\eta \in A(a, \beta)$ where $m \in L^1([0, a])$ satisfies
$\int_0^a m(s)\,ds \le \beta$ ($\beta \ge 0$, $a > 0$), then `fdeOperator` maps $A(a, \beta)$ into
itself and admits a fixed point in $A(a, \beta)$. -/
theorem mapsTo_and_exists_fixedPt_fdeOperator_of_dominated {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    (hmeas : ∀ ψ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, ψ) ∈ D} ↦ f (t, ψ)))
    (hcont : ∀ t : ℝ, ContinuousOn (fun ψ : HistorySpace r N ↦ f (t, ψ)) {ψ | (t, ψ) ∈ D})
    (hr : 0 ≤ r) (ha : 0 < a) (hβ : 0 ≤ β) (φ : HistorySpace r N)
    {m : ℝ → ℝ} (hm : IntegrableOn m (Set.Icc 0 a) volume)
    (hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ m s)
    (hm_int : ∫ s in (0 : ℝ)..a, m s ≤ β) :
    MapsTo (fdeOperator hr ha.le f σ φ) (zeroInitBall r a β N) (zeroInitBall r a β N) ∧
      ∃ η ∈ zeroInitBall r a β N, fdeOperator hr ha.le f σ φ η = η := by
  have hm_nn : ∀ s ∈ Set.Icc 0 a, 0 ≤ m s := fun s hs ↦
    (norm_nonneg _).trans (hbound 0 (zero_mem_zeroInitBall hβ) s hs)
  have hm_i : IntervalIntegrable m volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hm
  have hint_η : ∀ η ∈ zeroInitBall r a β N,
      IntegrableOn (fdeIntegrand hr ha.le f σ φ η) (Set.Icc 0 a) volume := fun η hη ↦
    integrableOn_fdeIntegrand_of_dominated hD hmeas hcont hr ha φ hm hmem hbound hη
  have hmaps := mapsTo_fdeOperator_of_dominated hr ha hβ φ hm_nn hm_i hint_η hbound hm_int
  have hT_cont := continuousOn_fdeOperator_of_dominated hD hcont hr ha φ hm hint_η hmem hbound
  have hK := isCompact_closure_image_fdeOperator_of_dominated hr ha φ hm_nn hm_i hint_η hbound hmaps
  obtain ⟨η, hηC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    (isClosed_zeroInitBall r a β N) (convex_zeroInitBall r a β N)
    ⟨0, zero_mem_zeroInitBall hβ⟩ hT_cont hmaps hK
  exact ⟨hmaps, η, hηC, hfix⟩

/-- **Local operator invariance and fixed-point existence** under the Carathéodory condition on an
open set $D$: for every $(\sigma, \varphi) \in D$ and $r \ge 0$, there exist $a > 0$ and $\beta > 0$
such that `fdeOperator` maps $A(a, \beta)$ into itself and has a fixed point in $A(a, \beta)$. -/
theorem exists_mapsTo_and_fixedPt_fdeOperator {σ r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) {φ : HistorySpace r N} (hσφ : (σ, φ) ∈ D) :
    ∃ (a : ℝ) (ha : 0 < a) (β : ℝ) (_ : 0 < β),
      (∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
        (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) ∧
      MapsTo (fdeOperator hr ha.le f σ φ)
        (zeroInitBall r a β N) (zeroInitBall r a β N) ∧
      ∃ η ∈ zeroInitBall r a β N, fdeOperator hr ha.le f σ φ η = η := by
  rcases (isCaratheodoryOn_iff f D).mp hf with ⟨hmeas, hcont, hdom⟩
  obtain ⟨V, hV, m, hm, hb⟩ := hdom (σ, φ) hσφ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hD.mem_nhds hσφ))
  let β : ℝ := δ / 2
  have hβ : 0 < β := half_pos hδ
  have hcont_t : ContinuousAt (fun s : ℝ ↦ tildeHistorySeg hr φ s) 0 := by
    have hc_in : Continuous (fun s : ℝ ↦ (s, φ)) := continuous_id.prodMk continuous_const
    exact ((continuous_tildeHistorySeg hr).comp hc_in).continuousAt
  obtain ⟨δ₁, hδ₁, ht_ball⟩ := Metric.continuousAt_iff.mp hcont_t (δ / 2) (half_pos hδ)
  have hm_shift : Integrable (fun s : ℝ ↦ |m (σ + s)|) volume := (hm.comp_add_left σ).norm
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, |m (σ + s)|) := by
    have hloc : ∀ R : ℝ, ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, |m (σ + s)|)
        (Set.uIcc (-|R| - 1) (|R| + 1)) := fun R ↦
      (hm_shift.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [Set.uIcc_of_le (by linarith [abs_nonneg R])]
            exact ⟨by linarith [abs_nonneg R], by linarith [abs_nonneg R]⟩)).continuousOn
    rw [continuous_iff_continuousAt]
    intro u
    exact (hloc u).continuousAt (by
      rw [Set.uIcc_of_le (by linarith [abs_nonneg u])]
      exact Icc_mem_nhds (by linarith [le_abs_self u, neg_le_abs u])
        (by linarith [le_abs_self u]))
  have hprim_zero : (∫ s in (0 : ℝ)..0, |m (σ + s)|) = 0 := intervalIntegral.integral_same
  obtain ⟨δ₂, hδ₂, hint_ball⟩ := Metric.continuousAt_iff.mp hprim_cont.continuousAt β hβ
  let a : ℝ := min (min (δ / 2) (δ₁ / 2)) (δ₂ / 2)
  have ha : 0 < a := lt_min (lt_min (half_pos hδ) (half_pos hδ₁)) (half_pos hδ₂)
  have ha_δ : a < δ := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ha_δ₁ : a < δ₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
  have ha_δ₂ : a < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
  have hq_ball : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ Metric.ball (σ, φ) δ := by
    intro η hη s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2.trans_lt ha_δ
    · rw [dist_eq_norm]
      have hs_δ₁ : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt ha_δ₁
      have hd1 : ‖tildeHistorySeg hr φ s - φ‖ < δ / 2 := by
        simpa only [tildeHistorySeg_zero, dist_eq_norm] using ht_ball hs_δ₁
      have hd2 : ‖baseHistorySeg η s hs‖ ≤ δ / 2 :=
        (norm_baseHistorySeg_le η s hs).trans (mem_zeroInitBall_iff.mp hη).2
      calc ‖(tildeHistorySeg hr φ s + baseHistorySeg η s hs) - φ‖
        _ = ‖(tildeHistorySeg hr φ s - φ) + baseHistorySeg η s hs‖ := by abel_nf
        _ ≤ ‖tildeHistorySeg hr φ s - φ‖ + ‖baseHistorySeg η s hs‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hd1 hd2
        _ = δ := add_halves δ
  have hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D :=
    fun η hη s hs ↦ (hball (hq_ball η hη s hs)).2
  have hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ |m (σ + s)| :=
    fun η hη s hs ↦ (hb _ (hball (hq_ball η hη s hs)).1).trans (le_abs_self _)
  have hm_int : ∫ s in (0 : ℝ)..a, |m (σ + s)| ≤ β := by
    have hd_a : dist a 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ha]; exact ha_δ₂
    have hlt := hint_ball hd_a
    rw [hprim_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (intervalIntegral.integral_nonneg ha.le fun _ _ ↦ abs_nonneg _)] at hlt
    exact hlt.le
  obtain ⟨hmaps, hfix⟩ := mapsTo_and_exists_fixedPt_fdeOperator_of_dominated hD hmeas hcont
    hr ha hβ.le φ hm_shift.integrableOn hmem hbound hm_int
  exact ⟨a, ha, β, hβ, hmem, hmaps, hfix⟩

/-- **Local Carathéodory existence theorem** for retarded FDEs: for open $D$, Carathéodory $f$ on
$D$, $r \ge 0$, and $(\sigma, \varphi) \in D$, problem $(P)$ admits a local solution on
$[\sigma - r, \sigma + a]$ for some $a > 0$. -/
theorem exists_isCaratheodoryFDESolOn {σ r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) {φ : HistorySpace r N} (hσφ : (σ, φ) ∈ D) :
    ∃ a > 0, ∃ x : TrajectorySpace σ r a N, IsCaratheodoryFDESolOn f D σ a φ x := by
  obtain ⟨a, ha, β, -, hmem, -, η, hη, hfix⟩ :=
    exists_mapsTo_and_fixedPt_fdeOperator hD hf hr hσφ
  exact ⟨a, ha, perturbToTraj hr φ η,
    (isCaratheodoryFDESolOn_perturbToTraj_iff hD hf hr ha φ hη).mpr ⟨hmem η hη, hfix⟩⟩

/-- Non-autonomous scalar vector field $f(t, \psi) = t e_0$ on $\mathbb{R} \times
C([-r, 0], \mathbb{R}^1)$. -/
def timeLinearField (r : ℝ) : ℝ × HistorySpace r 1 → EuclideanSpace ℝ (Fin 1) :=
  fun p ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm (fun _ ↦ p.1)

/-- `timeLinearField` satisfies `IsCaratheodoryOn` on all of $\mathbb{R} \times C([-r, 0],
\mathbb{R}^1)$, yet for $\sigma_1 \ne \sigma_2$ and $a > 0$, Hale's operator at $\sigma_1$ and
$\sigma_2$ has distinct unique fixed points despite $\widetilde{\varphi}_{\sigma_1 + s} + \eta_s =
\widetilde{\varphi}_{\sigma_2 + s} + \eta_s$. -/
theorem exists_nonautonomous_fixedPt_ne_of_sigma_ne {r a σ₁ σ₂ : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hσ : σ₁ ≠ σ₂) (φ : HistorySpace r 1) :
    IsCaratheodoryOn (timeLinearField r) Set.univ ∧
    (∀ (s : ℝ) (hs : s ∈ Set.Icc 0 a) (η : BaseTrajectorySpace r a 1),
      trajHistorySeg (tildeExt σ₁ a hr φ) (σ₁ + s)
          (Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) +
        baseHistorySeg η s hs =
      trajHistorySeg (tildeExt σ₂ a hr φ) (σ₂ + s)
          (Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) +
        baseHistorySeg η s hs) ∧
    ∃ η₁ η₂ : BaseTrajectorySpace r a 1,
      fdeOperator hr ha.le (timeLinearField r) σ₁ φ η₁ = η₁ ∧
      fdeOperator hr ha.le (timeLinearField r) σ₂ φ η₂ = η₂ ∧
      η₁ ≠ η₂ := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm
  have hcont : Continuous (timeLinearField r) :=
    L.continuous.comp (continuous_pi fun _ ↦ continuous_fst)
  have hcar : IsCaratheodoryOn (timeLinearField r) Set.univ :=
    IsCaratheodoryOn.of_continuousOn isOpen_univ hcont.continuousOn
  refine ⟨hcar, fun s hs η ↦ by simp only [trajHistorySeg_tildeExt hr φ hs], ?_⟩
  let η₁ := fdeOperator hr ha.le (timeLinearField r) σ₁ φ 0
  let η₂ := fdeOperator hr ha.le (timeLinearField r) σ₂ φ 0
  have hconst_T : ∀ (σ : ℝ) (η : BaseTrajectorySpace r a 1),
      fdeOperator hr ha.le (timeLinearField r) σ φ η =
        fdeOperator hr ha.le (timeLinearField r) σ φ 0 := by
    intro σ η
    refine ContinuousMap.ext fun t ↦ ?_
    rcases le_or_gt (t : ℝ) 0 with ht | ht
    · simp only [fdeOperator_apply_nonpos hr ha.le _ σ φ _ t ht]
    · rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hcar isOpen_univ hr ha.le σ φ η
          (fun _ _ ↦ trivial) t ht.le,
        fdeOperator_apply_nonneg_of_isCaratheodoryOn hcar isOpen_univ hr ha.le σ φ 0
          (fun _ _ ↦ trivial) t ht.le]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hs
      have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1, hs.2.trans t.2.2⟩
      simp only [fdeIntegrand_of_mem_Icc hr ha.le _ σ φ _ hs_a, timeLinearField]
  refine ⟨η₁, η₂, hconst_T σ₁ η₁, hconst_T σ₂ η₂, fun heq ↦ ?_⟩
  have hta : a ∈ Set.Icc (-r) a := ⟨by linarith, le_rfl⟩
  have heval : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ))
      (η₁ ⟨a, hta⟩ - η₂ ⟨a, hta⟩) 0 = 0 := by
    rw [heq, sub_self]; rfl
  have hval : ∀ σ : ℝ,
      fdeOperator hr ha.le (timeLinearField r) σ φ 0 ⟨a, hta⟩ =
        ∫ s in (0 : ℝ)..a, L (fun _ ↦ σ + s) := fun σ ↦ by
    rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hcar isOpen_univ hr ha.le σ φ 0
      (fun _ _ ↦ trivial) ⟨a, hta⟩ ha.le]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ha.le] at hs
    rw [fdeIntegrand_of_mem_Icc hr ha.le _ σ φ 0 hs, timeLinearField]
  have hint_diff : η₁ ⟨a, hta⟩ - η₂ ⟨a, hta⟩ =
      ∫ s in (0 : ℝ)..a, L (fun _ ↦ σ₁ - σ₂) := by
    dsimp only [η₁, η₂]
    rw [hval σ₁, hval σ₂]
    have hi : ∀ σ : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ L (fun _ ↦ σ + s)) volume 0 a := fun σ ↦
      (L.continuous.comp
        (continuous_pi fun _ ↦ continuous_const.add continuous_id)).intervalIntegrable 0 a
    rw [← intervalIntegral.integral_sub (hi σ₁) (hi σ₂)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    change (σ₁ + s) - (σ₂ + s) = σ₁ - σ₂
    ring
  rw [hint_diff, intervalIntegral.integral_const, sub_zero, map_smul] at heval
  have hcalc : a * (σ₁ - σ₂) = 0 := by
    change a * ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)) (L (fun _ ↦ σ₁ - σ₂)) 0) = 0
      at heval
    simpa only [L, ContinuousLinearEquiv.apply_symm_apply] using heval
  exact hσ (sub_eq_zero.mp ((mul_eq_zero.mp hcalc).resolve_left ha.ne'))

/-- Quantitative three-term shift bound comparing $\eta_k(\sigma_k, t) - \eta_k(\sigma, t)$ via a
reference trajectory $\eta_0$ at $\sigma_0$ and $\sigma$. -/
theorem norm_sub_shift_le {E : Type*} [SeminormedAddCommGroup E]
    (a b c d : E) :
    ‖a - b‖ ≤ ‖a - d‖ + ‖b - c‖ + ‖c - d‖ := by
  calc ‖a - b‖
    _ = ‖(a - d) + (d - c) + (c - b)‖ := by abel_nf
    _ ≤ ‖(a - d) + (d - c)‖ + ‖c - b‖ := norm_add_le _ _
    _ ≤ ‖a - d‖ + ‖d - c‖ + ‖c - b‖ := add_le_add_left (norm_add_le _ _) _
    _ = ‖a - d‖ + ‖b - c‖ + ‖c - d‖ := by rw [norm_sub_rev d c, norm_sub_rev c b]; ring

private lemma zeroInitBall_clamp_extension {r a a₁ β : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (ha₁ : 0 < a₁) (hle : a₁ ≤ a) (hβ : 0 ≤ β)
    (η₁ : BaseTrajectorySpace r a₁ N) (hη₁ : η₁ ∈ zeroInitBall r a₁ β N) :
    ∃ ηext : BaseTrajectorySpace r a N,
      ηext ∈ zeroInitBall r a β N ∧
      ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
        baseHistorySeg ηext s (Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hle⟩) =
          baseHistorySeg η₁ s hs := by
  have hra₁ : -r ≤ a₁ := by linarith
  let ηext : BaseTrajectorySpace r a N :=
    ⟨fun t ↦ η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)),
      η₁.continuous.comp (continuous_projIcc.comp continuous_subtype_val)⟩
  refine ⟨ηext, mem_zeroInitBall_iff.mpr ⟨fun t ht ↦ ?_, ?_⟩, fun s hs ↦ ?_⟩
  · change η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) = 0
    rw [Set.projIcc_of_mem hra₁ ⟨t.2.1, ht.trans ha₁.le⟩]
    exact (mem_zeroInitBall_iff.mp hη₁).1 ⟨(t : ℝ), ⟨t.2.1, ht.trans ha₁.le⟩⟩ ht
  · refine (ContinuousMap.norm_le _ hβ).mpr fun t ↦ ?_
    exact (ContinuousMap.norm_coe_le_norm η₁ _).trans (mem_zeroInitBall_iff.mp hη₁).2
  · refine ContinuousMap.ext fun θ ↦ ?_
    rw [baseHistorySeg_apply, baseHistorySeg_apply]
    change η₁ (Set.projIcc (-r) a₁ hra₁ (s + (θ : ℝ))) = _
    rw [Set.projIcc_of_mem hra₁ ⟨by linarith [hs.1, θ.2.1], by linarith [hs.2, θ.2.2]⟩]

private lemma norm_le_mul_of_fixedPt_fdeOperator {σ r a₁ β M : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha₁ : 0 < a₁) (hM : 0 < M) (φ : HistorySpace r N)
    {η₁ : BaseTrajectorySpace r a₁ N} (hη₁ : η₁ ∈ zeroInitBall r a₁ β N)
    (hmem₁ : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs) ∈ D)
    (hbound₁ : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs)‖ ≤ M)
    (hfix₁ : fdeOperator hr ha₁.le f σ φ η₁ = η₁) :
    ‖η₁‖ ≤ M * a₁ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · rw [(mem_zeroInitBall_iff.mp hη₁).1 t ht, norm_zero]; positivity
  · rw [← hfix₁, fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha₁.le σ φ η₁
      hmem₁ t ht.le]
    have hb : ‖∫ s in (0 : ℝ)..(t : ℝ), fdeIntegrand hr ha₁.le f σ φ η₁ s‖ ≤
        M * |(t : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht.le] at hs
      have hs_a₁ : s ∈ Set.Icc 0 a₁ := ⟨hs.1.le, hs.2.trans t.2.2⟩
      rw [fdeIntegrand_of_mem_Icc hr ha₁.le f σ φ η₁ hs_a₁]
      exact hbound₁ s hs_a₁
    rw [sub_zero, abs_of_pos ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left t.2.2 hM.le)

private def pastePerturb {r a a₁ : ℝ} {N : ℕ} (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    (η₁ : BaseTrajectorySpace r a₁ N) (η₀ : BaseTrajectorySpace r (a - a₁) N) :
    BaseTrajectorySpace r a N :=
  ⟨fun t ↦ η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) +
      η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁)),
    (η₁.continuous.comp ((continuous_projIcc (h := hra₁)).comp continuous_subtype_val)).add
      (η₀.continuous.comp ((continuous_projIcc (h := hra₀)).comp
        (continuous_subtype_val.sub continuous_const)))⟩

private lemma pastePerturb_le_of_mem {r a a₁ β₀ : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    (η₁ : BaseTrajectorySpace r a₁ N) {η₀ : BaseTrajectorySpace r (a - a₁) N}
    (hη₀ : η₀ ∈ zeroInitBall r (a - a₁) β₀ N)
    (t : Set.Icc (-r) a) (ht : (t : ℝ) ≤ a₁) :
    pastePerturb hra₁ hra₀ η₁ η₀ t = η₁ ⟨(t : ℝ), ⟨t.2.1, ht⟩⟩ := by
  change η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) +
    η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁)) = _
  rw [Set.projIcc_of_mem hra₁ ⟨t.2.1, ht⟩]
  have hη₀_z : η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁)) = 0 :=
    (mem_zeroInitBall_iff.mp hη₀).1 _ (by
      change (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁) : ℝ) ≤ 0
      rw [Set.coe_projIcc]
      exact max_le (neg_nonpos.mpr hr) (min_le_of_right_le (by linarith)))
  rw [hη₀_z, add_zero]

private lemma pastePerturb_ge_of_mem {r a a₁ : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    (η₁ : BaseTrajectorySpace r a₁ N) (η₀ : BaseTrajectorySpace r (a - a₁) N)
    (t : Set.Icc (-r) a) (ht : a₁ ≤ (t : ℝ)) :
    pastePerturb hra₁ hra₀ η₁ η₀ t = η₁ ⟨a₁, Set.right_mem_Icc.mpr hra₁⟩ +
      η₀ ⟨(t : ℝ) - a₁, ⟨by linarith [hr], by linarith [t.2.2]⟩⟩ := by
  change η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) +
    η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁)) = _
  rw [Set.projIcc_of_right_le hra₁ ht,
    Set.projIcc_of_mem hra₀ ⟨by linarith [hr], by linarith [t.2.2]⟩]

private lemma pastePerturb_mem_zeroInitBall {r a a₁ β β₀ M : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (ha₁ : 0 < a₁) (hβ : 0 < β) (hβ₀ : β₀ = β - M * a₁)
    (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    {η₁ : BaseTrajectorySpace r a₁ N} (hη₁ : η₁ ∈ zeroInitBall r a₁ β N) (hnorm_η₁ : ‖η₁‖ ≤ M * a₁)
    {η₀ : BaseTrajectorySpace r (a - a₁) N} (hη₀ : η₀ ∈ zeroInitBall r (a - a₁) β₀ N) :
    pastePerturb hra₁ hra₀ η₁ η₀ ∈ zeroInitBall r a β N := by
  refine mem_zeroInitBall_iff.mpr ⟨fun t ht ↦ ?_, ?_⟩
  · rw [pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀ t (ht.trans ha₁.le)]
    exact (mem_zeroInitBall_iff.mp hη₁).1 ⟨(t : ℝ), ⟨t.2.1, ht.trans ha₁.le⟩⟩ ht
  · refine (ContinuousMap.norm_le _ hβ.le).mpr fun t ↦ ?_
    change ‖η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) +
      η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁))‖ ≤ β
    calc ‖η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ)) +
          η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁))‖
      _ ≤ ‖η₁ (Set.projIcc (-r) a₁ hra₁ (t : ℝ))‖ +
            ‖η₀ (Set.projIcc (-r) (a - a₁) hra₀ ((t : ℝ) - a₁))‖ := norm_add_le _ _
      _ ≤ ‖η₁‖ + ‖η₀‖ :=
          add_le_add (ContinuousMap.norm_coe_le_norm η₁ _) (ContinuousMap.norm_coe_le_norm η₀ _)
      _ ≤ M * a₁ + β₀ := add_le_add hnorm_η₁ (mem_zeroInitBall_iff.mp hη₀).2
      _ = β := by rw [hβ₀]; ring

private lemma pastePerturb_historySeg_eq {r a a₁ β₀ : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (ha₁ : 0 < a₁) (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    (φ : HistorySpace r N) (η₁ : BaseTrajectorySpace r a₁ N)
    {η₀ : BaseTrajectorySpace r (a - a₁) N} (hη₀ : η₀ ∈ zeroInitBall r (a - a₁) β₀ N)
    (u : ℝ) (hu : u ∈ Set.Icc 0 (a - a₁)) :
    tildeHistorySeg hr φ (a₁ + u) +
      baseHistorySeg (pastePerturb hra₁ hra₀ η₁ η₀) (a₁ + u)
        (Set.mem_Icc.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) =
      tildeHistorySeg hr
        (tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁ (Set.right_mem_Icc.mpr ha₁.le)) u +
        baseHistorySeg η₀ u hu := by
  have ha₁_mem : a₁ ∈ Set.Icc 0 a₁ := Set.right_mem_Icc.mpr ha₁.le
  have hau_mem : a₁ + u ∈ Set.Icc 0 a := Set.mem_Icc.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  let φ₁ : HistorySpace r N := tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁ ha₁_mem
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨neg_nonpos.mpr hr, le_rfl⟩
  let z0 : Set.Icc (-r) 0 := ⟨0, h0_mem⟩
  refine ContinuousMap.ext fun θ ↦ ?_
  rw [ContinuousMap.add_apply, ContinuousMap.add_apply,
    baseHistorySeg_apply (pastePerturb hra₁ hra₀ η₁ η₀) (a₁ + u) hau_mem,
    baseHistorySeg_apply η₀ u hu,
    tildeHistorySeg_apply_of_nonneg hr φ (by linarith [hu.1] : 0 ≤ a₁ + u),
    tildeHistorySeg_apply_of_nonneg hr φ₁ hu.1]
  rcases le_or_gt (u + (θ : ℝ)) 0 with hθ | hθ
  · have huθ_mem : u + (θ : ℝ) ∈ Set.Icc (-r) 0 := ⟨by linarith [hu.1, θ.2.1], hθ⟩
    let θ' : Set.Icc (-r) 0 := ⟨u + (θ : ℝ), huθ_mem⟩
    have hmin_u : (⟨min 0 (u + (θ : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by linarith [hu.1, θ.2.1]), min_le_left _ _⟩⟩ :
        Set.Icc (-r) 0) = θ' := by ext; exact min_eq_right hθ
    rw [hmin_u]
    dsimp only [φ₁]
    have hz : η₀ ⟨u + (θ : ℝ),
        Set.mem_Icc.mpr ⟨by linarith [hu.1, θ.2.1], by linarith [hu.2, θ.2.2]⟩⟩ = 0 :=
      (mem_zeroInitBall_iff.mp hη₀).1 ⟨u + (θ : ℝ),
        Set.mem_Icc.mpr ⟨by linarith [hu.1, θ.2.1], by linarith [hu.2, θ.2.2]⟩⟩ hθ
    have hp1 := pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀ ⟨a₁ + u + (θ : ℝ),
      Set.mem_Icc.mpr ⟨by linarith [hu.1, θ.2.1], by linarith [hu.2, θ.2.2]⟩⟩ (by linarith)
    rw [ContinuousMap.add_apply, tildeHistorySeg_apply_of_nonneg hr φ ha₁.le,
      baseHistorySeg_apply η₁ a₁ ha₁_mem θ', hp1, hz]
    have hterm1 : φ ⟨min 0 (a₁ + u + (θ : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by linarith [hu.1, θ.2.1]), min_le_left _ _⟩⟩ =
        φ ⟨min 0 (a₁ + (θ' : ℝ)),
          ⟨le_min (neg_nonpos.mpr hr) (by linarith [θ'.2.1]), min_le_left _ _⟩⟩ := by
      congr 1; ext; dsimp only [θ']; ring_nf
    have hterm2 : η₁ ⟨a₁ + u + (θ : ℝ), ⟨by linarith [hu.1, θ.2.1], by linarith⟩⟩ =
        η₁ ⟨a₁ + (θ' : ℝ), ⟨by linarith [θ'.2.1], by linarith [θ'.2.2]⟩⟩ := by
      congr 1; ext; dsimp only [θ']; ring
    rw [hterm1, hterm2]
    exact (add_zero _).symm
  · have hmin_u : (⟨min 0 (u + (θ : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by linarith [hu.1, θ.2.1]), min_le_left _ _⟩⟩ :
        Set.Icc (-r) 0) = z0 := by ext; exact min_eq_left hθ.le
    have hmin_au : (⟨min 0 (a₁ + u + (θ : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by linarith [hu.1, θ.2.1]), min_le_left _ _⟩⟩ :
        Set.Icc (-r) 0) = z0 := by ext; exact min_eq_left (by linarith)
    rw [hmin_u, hmin_au]
    dsimp only [φ₁]
    rw [ContinuousMap.add_apply, tildeHistorySeg_apply_of_nonneg hr φ ha₁.le,
      baseHistorySeg_apply η₁ a₁ ha₁_mem z0,
      pastePerturb_ge_of_mem hr hra₁ hra₀ η₁ η₀ ⟨a₁ + u + (θ : ℝ),
        ⟨by linarith [hu.1, θ.2.1], by linarith [hu.2, θ.2.2]⟩⟩ (by linarith)]
    have hmin_a₁ : (⟨min 0 (a₁ + (z0 : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by dsimp only [z0]; linarith), min_le_left _ _⟩⟩ :
        Set.Icc (-r) 0) = z0 := by ext; dsimp only [z0]; exact min_eq_left (by linarith)
    have ha₁_0 : (⟨a₁ + (z0 : ℝ),
        ⟨by dsimp only [z0]; linarith, by dsimp only [z0]; linarith⟩⟩ : Set.Icc (-r) a₁) =
        ⟨a₁, Set.right_mem_Icc.mpr hra₁⟩ := by ext; exact add_zero a₁
    have hu_sub : (⟨a₁ + u + (θ : ℝ) - a₁,
        ⟨by linarith [hr], by linarith [hu.2, θ.2.2]⟩⟩ : Set.Icc (-r) (a - a₁)) =
        ⟨u + (θ : ℝ), ⟨by linarith [hu.1, θ.2.1], by linarith [hu.2, θ.2.2]⟩⟩ := by ext; ring
    rw [hmin_a₁, ha₁_0, hu_sub]
    abel

private lemma pastePerturb_fixedPt {σ r a a₁ β β₀ : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (ha₁ : 0 < a₁) (hlt : a₁ < a)
    (hra₁ : -r ≤ a₁) (hra₀ : -r ≤ a - a₁)
    (φ : HistorySpace r N)
    {η₁ : BaseTrajectorySpace r a₁ N}
    {η₀ : BaseTrajectorySpace r (a - a₁) N} (hη₀ : η₀ ∈ zeroInitBall r (a - a₁) β₀ N)
    (hηbar_ball : pastePerturb hra₁ hra₀ η₁ η₀ ∈ zeroInitBall r a β N)
    (hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (hmem₁ : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs) ∈ D)
    (hmem₀ : ∀ u : ℝ, ∀ hu : u ∈ Set.Icc 0 (a - a₁),
      ((σ + a₁) + u, tildeHistorySeg hr
        (tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁ (Set.right_mem_Icc.mpr ha₁.le)) u +
        baseHistorySeg η₀ u hu) ∈ D)
    (hfix₁ : fdeOperator hr ha₁.le f σ φ η₁ = η₁)
    (hfix₀ : fdeOperator hr (sub_pos.mpr hlt).le f (σ + a₁)
      (tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁ (Set.right_mem_Icc.mpr ha₁.le)) η₀ = η₀) :
    fdeOperator hr ha.le f σ φ (pastePerturb hra₁ hra₀ η₁ η₀) =
      pastePerturb hra₁ hra₀ η₁ η₀ := by
  let a₀ := a - a₁
  have ha₀ : 0 < a₀ := sub_pos.mpr hlt
  let φ₁ : HistorySpace r N := tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁
    (Set.right_mem_Icc.mpr ha₁.le)
  let ηbar := pastePerturb hra₁ hra₀ η₁ η₀
  refine ContinuousMap.ext fun t ↦ ?_
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · rw [fdeOperator_apply_nonpos hr ha.le f σ φ ηbar t ht,
      (mem_zeroInitBall_iff.mp hηbar_ball).1 t ht]
  · rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha.le σ φ ηbar
      (hmem ηbar hηbar_ball) t ht.le]
    have hg_bar := hf.integrableOn_fdeIntegrand hD hr ha.le σ φ ηbar (hmem ηbar hηbar_ball)
    have hg_ii : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ ηbar) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hg_bar
    rcases le_or_gt (t : ℝ) a₁ with hta₁ | hta₁
    · rw [pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀ t hta₁]
      conv_rhs => rw [← hfix₁]
      rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha₁.le σ φ η₁ hmem₁
        ⟨(t : ℝ), ⟨t.2.1, hta₁⟩⟩ ht.le]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.le] at hs
      have hs_a₁ : s ∈ Set.Icc 0 a₁ := ⟨hs.1, hs.2.trans hta₁⟩
      have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1, hs_a₁.2.trans hlt.le⟩
      rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ ηbar hs_a,
        fdeIntegrand_of_mem_Icc hr ha₁.le f σ φ η₁ hs_a₁]
      congr 2
      refine ContinuousMap.ext fun θ ↦ ?_
      simp only [ContinuousMap.add_apply, baseHistorySeg_apply]
      congr 1
      exact pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀
        ⟨s + (θ : ℝ), ⟨by linarith [hs.1, θ.2.1], by linarith [hs_a.2, θ.2.2]⟩⟩
        (by linarith [hs_a₁.2, θ.2.2])
    · have hg_1 : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ ηbar) volume 0 a₁ :=
        hg_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
          (by rw [Set.uIcc_of_le ha.le]; exact ⟨ha₁.le, hlt.le⟩))
      have hg_2 : IntervalIntegrable (fdeIntegrand hr ha.le f σ φ ηbar) volume a₁ (t : ℝ) :=
        hg_ii.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le ha.le]; exact ⟨ha₁.le, hlt.le⟩)
          (by rw [Set.uIcc_of_le ha.le]; exact ⟨ht.le, t.2.2⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hg_1 hg_2,
        pastePerturb_ge_of_mem hr hra₁ hra₀ η₁ η₀ t hta₁.le]
      congr 1
      · conv_rhs => rw [← hfix₁]
        rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha₁.le σ φ η₁ hmem₁
          ⟨a₁, ⟨by linarith, le_rfl⟩⟩ ha₁.le]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le ha₁.le] at hs
        have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1, hs.2.trans hlt.le⟩
        rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ ηbar hs_a,
          fdeIntegrand_of_mem_Icc hr ha₁.le f σ φ η₁ hs]
        congr 2
        refine ContinuousMap.ext fun θ ↦ ?_
        simp only [ContinuousMap.add_apply, baseHistorySeg_apply]
        congr 1
        exact pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀
          ⟨s + (θ : ℝ), ⟨by linarith [hs.1, θ.2.1], by linarith [hs_a.2, θ.2.2]⟩⟩
          (by linarith [hs.2, θ.2.2])
      · conv_rhs => rw [← hfix₀]
        rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha₀.le (σ + a₁) φ₁ η₀
          hmem₀ ⟨(t : ℝ) - a₁, ⟨by linarith, by linarith [t.2.2]⟩⟩ (by linarith)]
        have hcomp := intervalIntegral.integral_comp_add_left
          (fdeIntegrand hr ha.le f σ φ ηbar) a₁ (a := 0) (b := (t : ℝ) - a₁)
        rw [add_zero, add_sub_cancel] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le (by linarith : 0 ≤ (t : ℝ) - a₁)] at hu
        have hu₀ : u ∈ Set.Icc 0 a₀ := ⟨hu.1, by linarith [hu.2, t.2.2]⟩
        have hau : a₁ + u ∈ Set.Icc 0 a := ⟨by linarith [hu.1], by linarith [hu₀.2]⟩
        rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ ηbar hau,
          fdeIntegrand_of_mem_Icc hr ha₀.le f (σ + a₁) φ₁ η₀ hu₀,
          ← add_assoc, pastePerturb_historySeg_eq hr ha₁ hra₁ hra₀ φ η₁ hη₀ u hu₀]

/-- **Existence and extension of fixed points of Hale's operator**: if $f$ satisfies the
Carathéodory condition on open $D$, $r \ge 0$, $a > 0$, $\beta > 0$, $M > 0$, $M a < \beta$, and
$(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s) \in D$ with
$\|f(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s)\| \le M$ for all $s \in [0, a]$ and
$\eta \in A(a, \beta)$, then:
1. for every $0 < a_1 \le a$, `fdeOperator` on $[-r, a_1]$ admits a fixed point in $A(a_1, \beta)$;
2. every fixed point $\eta_1 \in A(a_1, \beta)$ ($0 < a_1 \le a$) of `fdeOperator` on $[-r, a_1]$
   extends to a fixed point $\overline{\eta} \in A(a, \beta)$ of `fdeOperator` on $[-r, a]$. -/
theorem exists_fixedPt_and_extension_fdeOperator {σ r a β M : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (hβ : 0 < β) (hM : 0 < M) (hMa : M * a < β)
    (φ : HistorySpace r N)
    (hmem : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (hbound : ∀ η ∈ zeroInitBall r a β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs)‖ ≤ M) :
    (∀ a₁ : ℝ, ∀ ha₁ : 0 < a₁, a₁ ≤ a →
      ∃ η₁ ∈ zeroInitBall r a₁ β N, fdeOperator hr ha₁.le f σ φ η₁ = η₁) ∧
    (∀ a₁ : ℝ, ∀ ha₁ : 0 < a₁, ∀ hle : a₁ ≤ a,
      ∀ η₁ ∈ zeroInitBall r a₁ β N, fdeOperator hr ha₁.le f σ φ η₁ = η₁ →
        ∃ ηbar ∈ zeroInitBall r a β N,
          fdeOperator hr ha.le f σ φ ηbar = ηbar ∧
          ∀ t : ℝ, ∀ ht : t ∈ Set.Icc (-r) a₁,
            ηbar ⟨t, ⟨ht.1, ht.2.trans hle⟩⟩ = η₁ ⟨t, ht⟩) := by
  rcases (isCaratheodoryOn_iff f D).mp hf with ⟨hmeas, hcont, _⟩
  have hexists_a₁ : ∀ a₁ : ℝ, ∀ ha₁ : 0 < a₁, a₁ ≤ a →
      ∃ η₁ ∈ zeroInitBall r a₁ β N, fdeOperator hr ha₁.le f σ φ η₁ = η₁ := by
    intro a₁ ha₁ hle
    have hmem₁ : ∀ η₁ ∈ zeroInitBall r a₁ β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
        (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs) ∈ D := by
      intro η₁ hη₁ s hs
      obtain ⟨ηext, hηext, hseg⟩ := zeroInitBall_clamp_extension hr ha₁ hle hβ.le η₁ hη₁
      rw [← hseg s hs]
      exact hmem ηext hηext s (Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hle⟩)
    have hbound₁ : ∀ η₁ ∈ zeroInitBall r a₁ β N, ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
        ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs)‖ ≤ M := by
      intro η₁ hη₁ s hs
      obtain ⟨ηext, hηext, hseg⟩ := zeroInitBall_clamp_extension hr ha₁ hle hβ.le η₁ hη₁
      rw [← hseg s hs]
      exact hbound ηext hηext s (Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hle⟩)
    have hm_int : ∫ _ in (0 : ℝ)..a₁, M ≤ β := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; nlinarith
    exact (mapsTo_and_exists_fixedPt_fdeOperator_of_dominated hD hmeas hcont hr ha₁ hβ.le φ
      (integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := ENNReal.coe_ne_top))
      hmem₁ hbound₁ hm_int).2
  refine ⟨hexists_a₁, fun a₁ ha₁ hle η₁ hη₁ hfix₁ ↦ ?_⟩
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨η₁, hη₁, hfix₁, fun _ _ ↦ rfl⟩
  obtain ⟨η₁_ext, hη₁_ext_ball, hη₁_ext_seg⟩ :=
    zeroInitBall_clamp_extension hr ha₁ hlt.le hβ.le η₁ hη₁
  have hmem₁ : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs) ∈ D := fun s hs ↦ by
    rw [← hη₁_ext_seg s hs]
    exact hmem η₁_ext hη₁_ext_ball s (Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hlt.le⟩)
  have hbound₁ : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a₁,
      ‖f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η₁ s hs)‖ ≤ M := fun s hs ↦ by
    rw [← hη₁_ext_seg s hs]
    exact hbound η₁_ext hη₁_ext_ball s (Set.mem_Icc.mpr ⟨hs.1, hs.2.trans hlt.le⟩)
  have hnorm_η₁ : ‖η₁‖ ≤ M * a₁ :=
    norm_le_mul_of_fixedPt_fdeOperator hD hf hr ha₁ hM φ hη₁ hmem₁ hbound₁ hfix₁
  have ha₁_mem : a₁ ∈ Set.Icc 0 a₁ := Set.right_mem_Icc.mpr ha₁.le
  let φ₁ : HistorySpace r N := tildeHistorySeg hr φ a₁ + baseHistorySeg η₁ a₁ ha₁_mem
  let a₀ : ℝ := a - a₁
  have ha₀ : 0 < a₀ := sub_pos.mpr hlt
  let β₀ : ℝ := β - M * a₁
  have hβ₀ : 0 < β₀ := by dsimp only [β₀]; nlinarith
  have hra₁ : -r ≤ a₁ := by linarith
  have hra₀ : -r ≤ a₀ := by linarith
  have hmem₀ : ∀ η₀ ∈ zeroInitBall r a₀ β₀ N, ∀ u : ℝ, ∀ hu : u ∈ Set.Icc 0 a₀,
      ((σ + a₁) + u, tildeHistorySeg hr φ₁ u + baseHistorySeg η₀ u hu) ∈ D := by
    intro η₀ hη₀ u hu
    rw [add_assoc, ← pastePerturb_historySeg_eq hr ha₁ hra₁ hra₀ φ η₁ hη₀ u hu]
    exact hmem (pastePerturb hra₁ hra₀ η₁ η₀)
      (pastePerturb_mem_zeroInitBall hr ha₁ hβ rfl hra₁ hra₀ hη₁ hnorm_η₁ hη₀)
      (a₁ + u) (Set.mem_Icc.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hbound₀ : ∀ η₀ ∈ zeroInitBall r a₀ β₀ N, ∀ u : ℝ, ∀ hu : u ∈ Set.Icc 0 a₀,
      ‖f ((σ + a₁) + u, tildeHistorySeg hr φ₁ u + baseHistorySeg η₀ u hu)‖ ≤ M := by
    intro η₀ hη₀ u hu
    rw [add_assoc, ← pastePerturb_historySeg_eq hr ha₁ hra₁ hra₀ φ η₁ hη₀ u hu]
    exact hbound (pastePerturb hra₁ hra₀ η₁ η₀)
      (pastePerturb_mem_zeroInitBall hr ha₁ hβ rfl hra₁ hra₀ hη₁ hnorm_η₁ hη₀)
      (a₁ + u) (Set.mem_Icc.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hm_int₀ : ∫ _ in (0 : ℝ)..a₀, M ≤ β₀ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; dsimp only [a₀, β₀]; nlinarith
  obtain ⟨η₀, hη₀, hfix₀⟩ := (mapsTo_and_exists_fixedPt_fdeOperator_of_dominated hD hmeas hcont
    hr ha₀ hβ₀.le φ₁ (integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := ENNReal.coe_ne_top))
    hmem₀ hbound₀ hm_int₀).2
  have hηbar_ball := pastePerturb_mem_zeroInitBall hr ha₁ hβ rfl hra₁ hra₀ hη₁ hnorm_η₁ hη₀
  refine ⟨pastePerturb hra₁ hra₀ η₁ η₀, hηbar_ball,
    pastePerturb_fixedPt hD hf hr ha ha₁ hlt hra₁ hra₀ φ hη₀ hηbar_ball hmem hmem₁
      (hmem₀ η₀ hη₀) hfix₁ hfix₀,
    fun t ht ↦ pastePerturb_le_of_mem hr hra₁ hra₀ η₁ hη₀ ⟨t, ⟨ht.1, ht.2.trans hlt.le⟩⟩ ht.2⟩

end Papers.arxiv_1703_10014
