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

public import Papers.arxiv_1703_10014.RetardedContinuation
public import Papers.arxiv_1703_10014.UniformNeighborhoodBound

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Continuous Dependence for Retarded Functional Differential Equations

Continuous dependence of noncontinuable Carathéodory solutions of retarded functional differential
equations under joint continuous convergence of the vector fields, initial times, and initial
history segments.

## Main declarations

* `Papers.arxiv_1703_10014.continuous_dependence_on_compact_subhorizon`
* `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde`
* `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite`

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Theorem 3.8 (lines 318–450).

## Formalization Notes

* Theorem 3.8 (lines 336, 444): when the unique limit noncontinuable solution $x^{(0)}$ has a
  finite maximal horizon $a_0 < \infty$, continuous convergence yields $a_k > a'$ eventually for
  every $a' \in (0, a_0)$ (equivalently $\liminf_{k \to \infty} a_k \ge a_0$), whereas $a_k \ge a_0$
  need not hold for any $k$ (see `Papers.arxiv_1703_10014.riccatiHorizon_counterexample`). Both
  the general
  $\mathrm{EReal}$ maximal-endpoint formulation
  (`Papers.arxiv_1703_10014.continuous_dependence_retarded_fde`)
  and the finite-$a_k$ formulation
  (`Papers.arxiv_1703_10014.continuous_dependence_retarded_fde_finite`) state
  this sharp eventual sub-horizon exhaustion together with varying-domain continuous convergence and
  uniform convergence on compact subsets.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-! ### Continuous Dependence of Noncontinuable Solutions of Retarded FDEs -/

private lemma dist_halfOpenHistorySeg_le_half_delta
    {r σ₀ σk a' tm h δ : ℝ} {N : ℕ} {bk : EReal}
    {fk : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φk : HistorySpace r N}
    {xk x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hxk : IsCaratheodoryFDESolCurveIco fk D σk bk φk xk)
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hδ : 0 < δ) (htm0 : 0 ≤ tm)
    (hσ_near : |σk - σ₀| < δ / 2)
    (hx_pre : ∀ θ ∈ Set.Icc (-r) tm, ‖xk (σk + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    {u : ℝ} (hu_le : u - σk ≤ tm + h) (hu_a' : u - σk ≤ a')
    (hx_post : ∀ τ : ℝ, σk + tm ≤ τ → τ ≤ u → ‖xk τ - xk (σk + tm)‖ ≤ δ / 6)
    {t : ℝ} (ht_dom : σk ≤ t ∧ (t : EReal) < bk) (htu : t ≤ u) :
    ∃ t₀ : Set.Icc σ₀ (σ₀ + a'),
      dist (t, halfOpenHistorySeg hxk t ht_dom)
        ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2))) ≤ δ / 2 := by
  have hr : 0 ≤ r := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hxk).1
  have ht_shift : t - σk ∈ Set.Icc 0 a' := ⟨by linarith [ht_dom.1], by linarith⟩
  let t₀ : Set.Icc σ₀ (σ₀ + a') :=
    ⟨σ₀ + (t - σk), ⟨by linarith [ht_shift.1], by linarith [ht_shift.2]⟩⟩
  refine ⟨t₀, ?_⟩
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [Real.dist_eq]
    have heq : t - (t₀ : ℝ) = σk - σ₀ := by dsimp only [t₀]; ring
    rw [heq]
    exact hσ_near.le
  · rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ ?_
    rw [ContinuousMap.sub_apply, halfOpenHistorySeg_apply, curveHistorySeg_apply]
    rcases le_or_gt ((t - σk) + (θ : ℝ)) tm with hle_tm | hgt_tm
    · have hθ_mem : (t - σk) + (θ : ℝ) ∈ Set.Icc (-r) tm :=
        ⟨by linarith [ht_shift.1, θ.2.1], hle_tm⟩
      have h1 : t + (θ : ℝ) = σk + ((t - σk) + (θ : ℝ)) := by ring
      have h2 : (t₀ : ℝ) + (θ : ℝ) = σ₀ + ((t - σk) + (θ : ℝ)) := by dsimp only [t₀]; ring
      rw [h1, h2]
      exact (hx_pre _ hθ_mem).trans (by linarith)
    · have hs_nn : 0 ≤ (t - σk) + (θ : ℝ) - tm := by linarith
      have hs_h : (t - σk) + (θ : ℝ) - tm ≤ h := by linarith [θ.2.2]
      have hs_le : tm + ((t - σk) + (θ : ℝ) - tm) ≤ a' := by linarith [ht_shift.2, θ.2.2]
      have hτ1 : σk + tm ≤ t + (θ : ℝ) := by linarith
      have hτ2 : t + (θ : ℝ) ≤ u := by linarith [θ.2.2]
      have hb1 := hx_post (t + (θ : ℝ)) hτ1 hτ2
      have hb2 := hx_pre tm ⟨by linarith, le_rfl⟩
      have hb3 := huc_tm ((t - σk) + (θ : ℝ) - tm) hs_nn hs_h hs_le
      have h_id : σ₀ + tm + ((t - σk) + (θ : ℝ) - tm) = (t₀ : ℝ) + (θ : ℝ) := by
        dsimp only [t₀]; ring
      rw [h_id] at hb3
      calc ‖xk (t + (θ : ℝ)) - x₀ ((t₀ : ℝ) + (θ : ℝ))‖
        _ = ‖(xk (t + (θ : ℝ)) - xk (σk + tm)) + (xk (σk + tm) - x₀ (σ₀ + tm)) +
              (x₀ (σ₀ + tm) - x₀ ((t₀ : ℝ) + (θ : ℝ)))‖ := by abel_nf
        _ ≤ ‖xk (t + (θ : ℝ)) - xk (σk + tm)‖ + ‖xk (σk + tm) - x₀ (σ₀ + tm)‖ +
              ‖x₀ (σ₀ + tm) - x₀ ((t₀ : ℝ) + (θ : ℝ))‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ δ / 6 + δ / 6 + δ / 6 := add_le_add (add_le_add hb1 hb2) hb3
        _ = δ / 2 := by ring

private lemma bootstrap_norm_le_and_mem_open
    {r σ₀ σk a' tm h M δ βend : ℝ} {N : ℕ}
    {fk : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D V : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hfk : IsCaratheodoryOn fk D)
    {φk : HistorySpace r N} {xk x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hxk : IsCaratheodoryFDESolCurveIco fk D σk (βend : EReal) φk xk)
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hthick : Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) ⊆ V)
    (hfk_V : ∀ p ∈ V, ‖fk p‖ ≤ M)
    (hδ : 0 < δ) (hM : 0 < M) (htm0 : 0 ≤ tm) (htma' : tm + h ≤ a')
    (hMh : M * h ≤ δ / 12)
    (hσ_near : |σk - σ₀| < δ / 2)
    (hx_pre : ∀ θ ∈ Set.Icc (-r) tm, ‖xk (σk + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    (hβ_le : βend ≤ σk + (tm + h)) :
    (∀ u ∈ Set.Ico (σk + tm) βend, ‖xk u - xk (σk + tm)‖ ≤ δ / 12) ∧
    ∀ (t : ℝ) (ht : σk ≤ t ∧ (t : EReal) < (βend : EReal)),
      ∃ t₀ : Set.Icc σ₀ (σ₀ + a'),
        dist (t, halfOpenHistorySeg hxk t ht)
          ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
            (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2))) ≤ δ / 2 := by
  have hxk_unw := hxk
  rw [isCaratheodoryFDESolCurveIco_def] at hxk_unw
  rcases hxk_unw with ⟨hr, hσk_lt, _⟩
  have hmem_V_of_post : ∀ {u : ℝ}, u < βend →
      (∀ τ : ℝ, σk + tm ≤ τ → τ ≤ u → ‖xk τ - xk (σk + tm)‖ ≤ δ / 6) →
      ∀ (t : ℝ) (ht : σk ≤ t ∧ (t : EReal) < (βend : EReal)), t ≤ u →
        (t, halfOpenHistorySeg hxk t ht) ∈ V := by
    intro u hu_lt hpost t ht htu
    obtain ⟨t₀, hdist⟩ := dist_halfOpenHistorySeg_le_half_delta hxk hx₀_c hδ htm0
      hσ_near hx_pre huc_tm (by linarith) (by linarith) hpost ht htu
    refine hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨t₀, rfl⟩, ?_⟩)
    linarith
  have hpost_all : ∀ u ∈ Set.Ico (σk + tm) βend, ‖xk u - xk (σk + tm)‖ < δ / 6 := by
    intro u₁ hu₁
    by_contra! hge
    have hle_u₁ : σk + tm ≤ u₁ := hu₁.1
    have hxk_cont : ContinuousOn xk (Set.Icc (σk + tm) u₁) :=
      hxk.continuousOn.mono fun w hw ↦
        (mem_halfOpenTrajDomain_iff hσk_lt).mpr
          ⟨by linarith [hw.1], EReal.coe_lt_coe_iff.mpr (hw.2.trans_lt hu₁.2)⟩
    let g_clamp : ℝ → ℝ := fun w ↦
      ‖xk (Set.projIcc (σk + tm) u₁ hle_u₁ w) - xk (σk + tm)‖
    have hg_cont : Continuous g_clamp :=
      (hxk_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun w ↦ (Set.projIcc (σk + tm) u₁ hle_u₁ w).2).sub continuous_const |>.norm
    let Bset : Set ℝ := Set.Icc (σk + tm) u₁ ∩ {w | δ / 6 ≤ g_clamp w}
    have hB_closed : IsClosed Bset :=
      isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
    have hu₁_B : u₁ ∈ Bset :=
      ⟨⟨hle_u₁, le_rfl⟩, Set.mem_ofPred.mpr (by
        dsimp only [g_clamp]
        rwa [Set.projIcc_of_mem hle_u₁ ⟨hle_u₁, le_rfl⟩])⟩
    have hB_bdd : BddBelow Bset := bddBelow_Icc.mono Set.inter_subset_left
    let u_star : ℝ := sInf Bset
    have hustar_mem : u_star ∈ Bset := hB_closed.csInf_mem ⟨u₁, hu₁_B⟩ hB_bdd
    have hustar_Icc : u_star ∈ Set.Icc (σk + tm) u₁ := hustar_mem.1
    have hustar_ge : δ / 6 ≤ ‖xk u_star - xk (σk + tm)‖ := by
      have h1 : δ / 6 ≤ g_clamp u_star := Set.mem_ofPred.mp hustar_mem.2
      dsimp only [g_clamp] at h1
      rwa [Set.projIcc_of_mem hle_u₁ hustar_Icc] at h1
    have hustar_gt : σk + tm < u_star := by
      rcases hustar_Icc.1.eq_or_lt with heq | hlt
      · exfalso
        rw [← heq, sub_self, norm_zero] at hustar_ge
        linarith
      · exact hlt
    have hustar_eq : ‖xk u_star - xk (σk + tm)‖ = δ / 6 := by
      refine le_antisymm ?_ hustar_ge
      by_contra! hgt
      have hgt' : δ / 6 < g_clamp u_star := by
        dsimp only [g_clamp]
        rwa [Set.projIcc_of_mem hle_u₁ hustar_Icc]
      obtain ⟨r_b, hr_b, hball⟩ :=
        Metric.continuousAt_iff.mp hg_cont.continuousAt (g_clamp u_star - δ / 6) (by linarith)
      let w₀ : ℝ := max (σk + tm) (u_star - r_b / 2)
      have hw₀_lt : w₀ < u_star := max_lt hustar_gt (by linarith)
      have hw₀_dist : dist w₀ u_star < r_b := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hw₀_lt)]
        have hle_max : u_star - r_b / 2 ≤ w₀ := le_max_right _ _
        linarith
      have hgw₀ := hball hw₀_dist
      rw [Real.dist_eq] at hgw₀
      have hw₀_B : w₀ ∈ Bset := ⟨⟨le_max_left _ _, hw₀_lt.le.trans hustar_Icc.2⟩,
        Set.mem_ofPred.mpr (by linarith [(abs_lt.mp hgw₀).1])⟩
      exact not_lt_of_ge (csInf_le hB_bdd hw₀_B) hw₀_lt
    have hpost_ustar : ∀ τ : ℝ, σk + tm ≤ τ → τ ≤ u_star → ‖xk τ - xk (σk + tm)‖ ≤ δ / 6 := by
      intro τ hτ1 hτ2
      rcases hτ2.eq_or_lt with rfl | hτ_lt
      · exact hustar_eq.le
      · by_contra! hτ_gt
        have hτ_B : τ ∈ Bset := ⟨⟨hτ1, hτ_lt.le.trans hustar_Icc.2⟩, Set.mem_ofPred.mpr (by
          dsimp only [g_clamp]
          rw [Set.projIcc_of_mem hle_u₁ ⟨hτ1, hτ_lt.le.trans hustar_Icc.2⟩]
          exact hτ_gt.le)⟩
        exact not_lt_of_ge (csInf_le hB_bdd hτ_B) hτ_lt
    obtain ⟨g_int, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco hD hfk hxk
        (by linarith) hustar_Icc.1 (EReal.coe_lt_coe_iff.mpr (hustar_Icc.2.trans_lt hu₁.2))
    have hint_le : ‖xk u_star - xk (σk + tm)‖ ≤ M * (u_star - (σk + tm)) := by
      rw [hdiff]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (a := σk + tm) (b := u_star) (f := g_int) fun s hs ↦ by
          rw [Set.uIoc_of_le hustar_Icc.1] at hs
          have hs_Icc : s ∈ Set.Icc (σk + tm) u_star := ⟨hs.1.le, hs.2⟩
          rw [hg_eq s hs_Icc]
          exact hfk_V _ (hmem_V_of_post (hustar_Icc.2.trans_lt hu₁.2) hpost_ustar s
            ⟨by linarith [hs_Icc.1],
              EReal.coe_lt_coe_iff.mpr (hs_Icc.2.trans_lt (hustar_Icc.2.trans_lt hu₁.2))⟩
            hs_Icc.2)
      rwa [abs_of_nonneg (sub_nonneg.mpr hustar_Icc.1)] at hb
    have hustar_h : u_star - (σk + tm) ≤ h := by linarith [hustar_Icc.2, hu₁.2]
    have hle_12 : ‖xk u_star - xk (σk + tm)‖ ≤ δ / 12 :=
      hint_le.trans ((mul_le_mul_of_nonneg_left hustar_h hM.le).trans hMh)
    linarith
  refine ⟨fun u hu ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨g_int, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco hD hfk hxk
        (by linarith) hu.1 (EReal.coe_lt_coe_iff.mpr hu.2)
    rw [hdiff]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := σk + tm) (b := u) (f := g_int) fun s hs ↦ by
        rw [Set.uIoc_of_le hu.1] at hs
        have hs_Icc : s ∈ Set.Icc (σk + tm) u := ⟨hs.1.le, hs.2⟩
        rw [hg_eq s hs_Icc]
        exact hfk_V _ (hmem_V_of_post hu.2
          (fun τ hτ1 hτ2 ↦ (hpost_all τ ⟨hτ1, hτ2.trans_lt hu.2⟩).le) s
          ⟨by linarith [hs_Icc.1], EReal.coe_lt_coe_iff.mpr (hs_Icc.2.trans_lt hu.2)⟩
          hs_Icc.2)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (by linarith [hu.2]) hM.le).trans hMh)
  · have ht_lt : t < βend := EReal.coe_lt_coe_iff.mp ht.2
    exact dist_halfOpenHistorySeg_le_half_delta hxk hx₀_c hδ htm0
      hσ_near hx_pre huc_tm (by linarith) (by linarith)
      (fun τ hτ1 hτ2 ↦ (hpost_all τ ⟨hτ1, hτ2.trans_lt ht_lt⟩).le) ht le_rfl

private lemma step_horizon_eventually
    {r σ₀ a' tm h M δ : ℝ} {N : ℕ} {k₁ : ℕ}
    {D V : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {b : ℕ → EReal}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) (b k) (φ k) (x k))
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hVD : V ⊆ D)
    (hthick : Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) ⊆ V)
    (hfk_V : ∀ k ≥ k₁, ∀ p ∈ V, ‖f k p‖ ≤ M)
    (hδ : 0 < δ) (hM : 0 < M) (htm0 : 0 ≤ tm) (htma' : tm + h ≤ a')
    (hMh : M * h ≤ δ / 12)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    (hev_tm : ∀ᶠ k in atTop, ((σ k + tm : ℝ) : EReal) < b k)
    (hunif_tm : TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
      atTop (Set.Icc (-r) tm)) :
    ∀ᶠ k in atTop, ((σ k + (tm + h) : ℝ) : EReal) < b k := by
  have hev_σ : ∀ᶠ k in atTop, |σ k - σ₀| < δ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      hσ.eventually (Metric.ball_mem_nhds σ₀ (half_pos hδ))
  have hev_unif : ∀ᶠ k in atTop,
      ∀ θ ∈ Set.Icc (-r) tm, ‖x k (σ k + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_tm (δ / 6) (by positivity)]
      with k hk θ hθ
    have hd := hk θ hθ
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.le
  filter_upwards [eventually_ge_atTop k₁, hev_tm, hev_σ, hev_unif]
    with k hk₁ hbk_gt hσ_k hx_pre
  by_contra! hbk_le
  have hbk_nbot : b k ≠ ⊥ :=
    ne_bot_of_gt (lt_trans (EReal.bot_lt_coe (σ k + tm)) hbk_gt)
  have hbk_ntop : b k ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hbk_le
  have hmax_k := hx k
  have hxk_sol : IsCaratheodoryFDESolCurveIco (f k) D (σ k) (b k) (φ k) (x k) := hmax_k.sol
  lift b k to ℝ using ⟨hbk_ntop, hbk_nbot⟩ with βend
  have hβ_gt : σ k + tm < βend := EReal.coe_lt_coe_iff.mp hbk_gt
  have hβ_le : βend ≤ σ k + (tm + h) := EReal.coe_le_coe_iff.mp hbk_le
  obtain ⟨_, hdist_half⟩ := bootstrap_norm_le_and_mem_open hD (hf k) hxk_sol hx₀_c
    hthick (hfk_V k hk₁) hδ hM htm0 htma' hMh hσ_k hx_pre huc_tm hβ_le
  have hbdd_M : ∀ (t : ℝ) (ht : σ k ≤ t ∧ (t : EReal) < (βend : EReal)),
      ‖f k (t, halfOpenHistorySeg hmax_k.sol t ht)‖ ≤ M := by
    intro t ht
    obtain ⟨t₀, hd⟩ := hdist_half t ht
    refine hfk_V k hk₁ _ (hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨t₀, rfl⟩, ?_⟩))
    linarith
  obtain ⟨ψ_end, ⟨_, hnot_D⟩, htend_end⟩ :=
    exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco hD (hf k) hmax_k hbdd_M
  obtain ⟨δ₀, hδ₀, hnear_end⟩ := htend_end (δ / 4) (by positivity)
  let t₁ : ℝ := max (σ k) (βend - δ₀ / 2)
  have ht₁_lt : t₁ < βend := max_lt (by linarith) (by linarith)
  have ht₁_dom : σ k ≤ t₁ ∧ (t₁ : EReal) < (βend : EReal) :=
    ⟨le_max_left _ _, EReal.coe_lt_coe_iff.mpr ht₁_lt⟩
  have hd_end : dist (t₁, halfOpenHistorySeg hmax_k.sol t₁ ht₁_dom) (βend, ψ_end) < δ / 4 :=
    hnear_end t₁ ht₁_dom (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  obtain ⟨t₀, hd_W⟩ := hdist_half t₁ ht₁_dom
  have hmem_thick : (βend, ψ_end) ∈ Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨_, ⟨t₀, rfl⟩, ?_⟩
    have htri := dist_triangle (βend, ψ_end)
      (t₁, halfOpenHistorySeg hmax_k.sol t₁ ht₁_dom)
      ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
        (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2)))
    rw [dist_comm] at hd_end
    linarith
  exact hnot_D (hVD (hthick hmem_thick))

private lemma solCurve_lip_and_mem_open_on_step
    {r σ₀ σk a' tm h M δ : ℝ} {N : ℕ} {bk : EReal}
    {fk : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D V : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hfk : IsCaratheodoryOn fk D)
    {φk : HistorySpace r N} {xk x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hxk : IsCaratheodoryFDESolCurveIco fk D σk bk φk xk)
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hthick : Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) ⊆ V)
    (hfk_V : ∀ p ∈ V, ‖fk p‖ ≤ M)
    (hδ : 0 < δ) (hM : 0 < M) (htm0 : 0 ≤ tm) (hh : 0 < h) (htma' : tm + h ≤ a')
    (hMh : M * h ≤ δ / 12)
    (hσ_near : |σk - σ₀| < δ / 2)
    (hx_pre : ∀ θ ∈ Set.Icc (-r) tm, ‖xk (σk + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    (hbk_gt : ((σk + (tm + h) : ℝ) : EReal) < bk) :
    (∀ s : ℝ, s ∈ Set.Icc 0 h → ‖xk (σk + tm + s) - xk (σk + tm)‖ ≤ δ / 12) ∧
    (∀ (s : ℝ) (hs : s ∈ Set.Icc 0 h),
      (∃ t₀ : Set.Icc σ₀ (σ₀ + a'),
        dist (σk + tm + s, halfOpenHistorySeg hxk (σk + tm + s)
          ⟨by linarith [hs.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2]))
            hbk_gt⟩)
          ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
            (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2))) ≤ δ / 2) ∧
      (σk + tm + s, halfOpenHistorySeg hxk (σk + tm + s)
        ⟨by linarith [hs.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2]))
          hbk_gt⟩) ∈ V) ∧
    (∀ s₁ ∈ Set.Icc 0 h, ∀ s₂ ∈ Set.Icc 0 h, s₁ ≤ s₂ →
      ‖xk (σk + tm + s₂) - xk (σk + tm + s₁)‖ ≤ M * (s₂ - s₁)) ∧
    ∀ s ∈ Set.Icc 0 h,
      xk (σk + tm + s) - xk (σk + tm) =
        ∫ τ in (0 : ℝ)..s,
          fk (σk + tm + Set.projIcc 0 h hh.le τ,
            halfOpenHistorySeg hxk (σk + tm + Set.projIcc 0 h hh.le τ)
              ⟨by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le τ).2).1],
                lt_of_le_of_lt
                  (EReal.coe_le_coe_iff.mpr
                    (by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le τ).2).2]))
                  hbk_gt⟩) := by
  have hxk_unw := hxk
  rw [isCaratheodoryFDESolCurveIco_def] at hxk_unw
  rcases hxk_unw with ⟨hr, _, hxk_on⟩
  let βend : ℝ := σk + (tm + h)
  have hxk_sub : IsCaratheodoryFDESolCurveIco fk D σk (βend : EReal) φk xk := by
    rw [isCaratheodoryFDESolCurveIco_def]
    exact ⟨hr, EReal.coe_lt_coe_iff.mpr (by linarith),
      fun a ha hlt ↦ hxk_on a ha (hlt.trans hbk_gt)⟩
  obtain ⟨hbnd_co, _⟩ := bootstrap_norm_le_and_mem_open hD hfk hxk_sub hx₀_c
    hthick hfk_V hδ hM htm0 htma' hMh hσ_near hx_pre huc_tm le_rfl
  have hxk_c_all : ContinuousOn xk (Set.Icc (σk - r) (σk + (tm + h))) := by
    have hsol := hxk_on (tm + h) (by linarith) hbk_gt
    rw [isCaratheodoryFDESolCurveOn_def] at hsol
    exact hsol.2.choose_spec.1
  have hnorm_Icc : ∀ s ∈ Set.Icc 0 h, ‖xk (σk + tm + s) - xk (σk + tm)‖ ≤ δ / 12 := by
    intro s hs
    rcases hs.2.lt_or_eq with hslt | hseq
    · exact hbnd_co (σk + tm + s) ⟨by linarith [hs.1], by dsimp only [βend]; linarith⟩
    · rw [hseq]
      let s_seq : ℕ → ℝ := fun n ↦ h - h / ((n : ℝ) + 2)
      have hs_mem : ∀ n, s_seq n ∈ Set.Ico 0 h := fun n ↦
        ⟨by dsimp only [s_seq]; linarith [div_le_self hh.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)],
         by dsimp only [s_seq]; linarith [div_pos hh (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩
      have hs_tend : Tendsto (fun n ↦ σk + tm + s_seq n) atTop
          (𝓝[Set.Icc (σk - r) (σk + (tm + h))] (σk + tm + h)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun n ↦
          ⟨by linarith [(hs_mem n).1], by linarith [(hs_mem n).2]⟩⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_gt (h / ε)
        refine ⟨K, fun n hn ↦ ?_⟩
        dsimp only [s_seq]
        rw [Real.dist_eq, show (σk + tm + (h - h / ((n : ℝ) + 2))) - (σk + tm + h) =
          -(h / ((n : ℝ) + 2)) by ring, abs_neg,
          abs_of_pos (div_pos hh (by positivity)), div_lt_iff₀ (by positivity)]
        have hKn : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h1 : h < ε * (K : ℝ) := by have := (div_lt_iff₀ hε).mp hK; linarith
        nlinarith
      have hx_tend := (hxk_c_all (σk + tm + h) ⟨by linarith, by linarith⟩).tendsto.comp hs_tend
      have hn_tend : Tendsto (fun n ↦ ‖xk (σk + tm + s_seq n) - xk (σk + tm)‖) atTop
          (𝓝 ‖xk (σk + tm + h) - xk (σk + tm)‖) :=
        (hx_tend.sub_const _).norm
      exact le_of_tendsto hn_tend (Eventually.of_forall fun n ↦
        hbnd_co (σk + tm + s_seq n)
          ⟨by linarith [(hs_mem n).1], by dsimp only [βend]; linarith [(hs_mem n).2]⟩)
  have hmem_V_all : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 h),
      (∃ t₀ : Set.Icc σ₀ (σ₀ + a'),
        dist (σk + tm + s, halfOpenHistorySeg hxk (σk + tm + s)
          ⟨by linarith [hs.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2]))
            hbk_gt⟩)
          ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
            (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2))) ≤ δ / 2) ∧
      (σk + tm + s, halfOpenHistorySeg hxk (σk + tm + s)
        ⟨by linarith [hs.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2]))
          hbk_gt⟩) ∈ V := by
    intro s hs
    have ht_dom : σk ≤ σk + tm + s ∧ ((σk + tm + s : ℝ) : EReal) < bk :=
      ⟨by linarith [hs.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hbk_gt⟩
    obtain ⟨t₀, hd⟩ := dist_halfOpenHistorySeg_le_half_delta hxk hx₀_c hδ htm0 hσ_near hx_pre
      huc_tm (u := σk + tm + h) (by linarith) (by linarith)
      (fun τ hτ1 hτ2 ↦ (hnorm_Icc (τ - (σk + tm)) ⟨by linarith, by linarith⟩).trans (by linarith)
        |> fun hle ↦ by simpa only [add_sub_cancel] using hle)
      ht_dom (by linarith [hs.2])
    refine ⟨⟨t₀, hd⟩, hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨t₀, rfl⟩, ?_⟩)⟩
    linarith
  refine ⟨hnorm_Icc, hmem_V_all, fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨g_int, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco
        (t₁ := σk + tm + s₁) (t₂ := σk + tm + s₂) hD hfk hxk
        (by linarith [hs₁.1]) (by linarith)
        (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs₂.2])) hbk_gt)
    rw [hdiff]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := σk + tm + s₁) (b := σk + tm + s₂) (f := g_int) fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hu
        have hu_Icc : u ∈ Set.Icc (σk + tm + s₁) (σk + tm + s₂) := ⟨hu.1.le, hu.2⟩
        rw [hg_eq u hu_Icc]
        have hs_u : u - (σk + tm) ∈ Set.Icc 0 h :=
          ⟨by linarith [hu_Icc.1, hs₁.1], by linarith [hu_Icc.2, hs₂.2]⟩
        have hmem_u := (hmem_V_all (u - (σk + tm)) hs_u).2
        have heq_seg : (u, halfOpenHistorySeg hxk u
            ⟨(by linarith [hs₁.1] : σk ≤ σk + tm + s₁).trans hu_Icc.1,
              lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hu_Icc.2)
                (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs₂.2])) hbk_gt)⟩) =
            (σk + tm + (u - (σk + tm)), halfOpenHistorySeg hxk (σk + tm + (u - (σk + tm)))
              ⟨by linarith [hs_u.1],
                lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs_u.2])) hbk_gt⟩) := by
          ext
          · ring
          · simp only [halfOpenHistorySeg_apply, add_sub_cancel]
        rw [heq_seg]
        exact hfk_V _ hmem_u
    have hsub_len : |(σk + tm + s₂) - (σk + tm + s₁)| = s₂ - s₁ := by
      rw [show (σk + tm + s₂) - (σk + tm + s₁) = s₂ - s₁ by ring,
        abs_of_nonneg (sub_nonneg.mpr hs₁₂)]
    rwa [hsub_len] at hb
  · obtain ⟨g_int, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco
        (t₁ := σk + tm) (t₂ := σk + tm + s) hD hfk hxk
        (by linarith) (by linarith [hs.1])
        (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hs.2])) hbk_gt)
    rw [hdiff]
    have hcomp := intervalIntegral.integral_comp_add_left g_int (σk + tm) (a := 0) (b := s)
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le hs.1] at hτ
    have hτ_h : τ ∈ Set.Icc 0 h := ⟨hτ.1, hτ.2.trans hs.2⟩
    rw [hg_eq (σk + tm + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    congr 2
    · simp only [Set.projIcc_of_mem hh.le hτ_h]
    · refine ContinuousMap.ext fun θ ↦ ?_
      simp only [halfOpenHistorySeg_apply, Set.projIcc_of_mem hh.le hτ_h]

private lemma subseq_limit_eq_x₀_on_step
    {r σ₀ a' tm h M δ : ℝ} {N : ℕ} {b₀ : EReal}
    {D V : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {f₀ : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D) (hf₀ : IsCaratheodoryOn f₀ D)
    (hcont : TendstoContinuouslyOn f f₀ D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {φ₀ : HistorySpace r N}
    {b : ℕ → EReal}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) (b k) (φ k) (x k))
    (hx₀ : IsNoncontinuableFDESolIco f₀ D σ₀ b₀ φ₀ x₀)
    (hx₀_uniq : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f₀ D σ₀ c φ₀ y →
        c = b₀ ∧ Set.EqOn y x₀ (halfOpenTrajDomain σ₀ r b₀))
    (ha'_lt : ((σ₀ + a' : ℝ) : EReal) < b₀)
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hVD : V ⊆ D)
    (hthick : Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) ⊆ V)
    (hδ : 0 < δ) (hM : 0 < M) (htm0 : 0 ≤ tm) (hh : 0 < h) (htma' : tm + h ≤ a')
    (hMh : M * h ≤ δ / 12)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    (hunif_tm : TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
      atTop (Set.Icc (-r) tm))
    {m : ℕ → ℕ} (hm_top : Tendsto m atTop atTop)
    (hm_fk : ∀ j, ∀ p ∈ V, ‖f (m j) p‖ ≤ M)
    (hm_bk : ∀ j, ((σ (m j) + (tm + h) : ℝ) : EReal) < b (m j))
    (hm_σ : ∀ j, |σ (m j) - σ₀| < δ / 2)
    (hm_pre : ∀ j, ∀ θ ∈ Set.Icc (-r) tm, ‖x (m j) (σ (m j) + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6)
    {y_star : C(Set.Icc 0 h, EuclideanSpace ℝ (Fin N))}
    (hy_tend : Tendsto
      (fun j ↦ (⟨fun s : Set.Icc 0 h ↦ x (m j) (σ (m j) + tm + s.1),
        ((hx (m j)).sol.continuousOn.comp_continuous
          (continuous_const.add continuous_subtype_val) fun s ↦
            (mem_halfOpenTrajDomain_iff
              (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ (hx (m j)).sol).2.1).mpr
              ⟨by
                have hr := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ (hx (m j)).sol).1
                linarith [s.2.1],
               lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2])) (hm_bk j)⟩)⟩ :
        C(Set.Icc 0 h, EuclideanSpace ℝ (Fin N))))
      atTop (𝓝 y_star)) :
    ∀ s : Set.Icc 0 h, y_star s = x₀ (σ₀ + tm + s.1) := by
  classical
  have hx₀_sol_unw := hx₀.sol
  rw [isCaratheodoryFDESolCurveIco_def] at hx₀_sol_unw
  rcases hx₀_sol_unw with ⟨hr, _, hx₀_on⟩
  have hy0_eq : y_star ⟨0, ⟨le_rfl, hh.le⟩⟩ = x₀ (σ₀ + tm) := by
    have heval0 : Tendsto (fun j ↦ x (m j) (σ (m j) + tm)) atTop
        (𝓝 (y_star ⟨0, ⟨le_rfl, hh.le⟩⟩)) := by
      have hc := (continuous_eval_const (⟨0, ⟨le_rfl, hh.le⟩⟩ : Set.Icc 0 h)).tendsto y_star
      simpa only [Function.comp_def, ContinuousMap.coe_mk, add_zero] using hc.comp hy_tend
    have hunif0 : Tendsto (fun j ↦ x (m j) (σ (m j) + tm)) atTop (𝓝 (x₀ (σ₀ + tm))) :=
      (hunif_tm.tendsto_at (x := tm) ⟨by linarith, le_rfl⟩).comp hm_top
    exact tendsto_nhds_unique heval0 hunif0
  let z_star : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦
    if u ≤ σ₀ + tm then x₀ u else y_star (Set.projIcc 0 h hh.le (u - (σ₀ + tm)))
  have hz_cont : ContinuousOn z_star (Set.Icc (σ₀ - r) (σ₀ + (tm + h))) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro u ⟨_, hfr⟩
      have hu_eq : u = σ₀ + tm := frontier_Iic_subset (σ₀ + tm) hfr
      rw [hu_eq, sub_self, Set.projIcc_of_mem hh.le ⟨le_rfl, hh.le⟩, hy0_eq]
    · exact hx₀_c.mono fun u ⟨hu1, _⟩ ↦ ⟨hu1.1, by linarith [hu1.2]⟩
    · exact (y_star.continuous.comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const))).continuousOn
  have hz_eq_x₀ : Set.EqOn z_star x₀ (Set.Icc (σ₀ - r) (σ₀ + tm)) := fun u hu ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd hu.2 hnot
  have hz_eq_y : ∀ s : Set.Icc 0 h, z_star (σ₀ + tm + s.1) = y_star s := fun s ↦ by
    dsimp only [z_star]
    split_ifs with hle
    · have hs0_val : s.1 = 0 := le_antisymm (by linarith) s.2.1
      have hs0 : s = ⟨0, ⟨le_rfl, hh.le⟩⟩ := Subtype.ext hs0_val
      rw [hs0_val, add_zero, hs0, hy0_eq]
    · simp only [add_sub_cancel_left, Set.projIcc_of_mem hh.le s.2]
  have hunif_z : TendstoUniformlyOn (fun j θ ↦ x (m j) (σ (m j) + θ))
      (fun θ ↦ z_star (σ₀ + θ)) atTop (Set.Icc (-r) (tm + h)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h_l := Metric.tendstoUniformlyOn_iff.mp
      (Metric.tendstoUniformlyOn_iff.mpr fun δ_u hδ_u ↦
        (hm_top.eventually (Metric.tendstoUniformlyOn_iff.mp hunif_tm δ_u hδ_u))) ε hε
    have h_r := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hy_tend |>
      Metric.tendstoUniformly_iff.mp) ε hε
    filter_upwards [h_l, h_r] with j hj_l hj_r θ hθ
    rcases le_or_gt θ tm with hle | hgt
    · have hθ_l : θ ∈ Set.Icc (-r) tm := ⟨hθ.1, hle⟩
      have h1 := hj_l θ hθ_l
      rwa [hz_eq_x₀ ⟨by linarith [hθ_l.1], by linarith [hθ_l.2]⟩]
    · have hs_mem : θ - tm ∈ Set.Icc 0 h := ⟨by linarith, by linarith [hθ.2]⟩
      have hj_s := hj_r ⟨θ - tm, hs_mem⟩
      have h1 : σ₀ + θ = σ₀ + tm + (θ - tm) := by ring
      have h2 : σ (m j) + θ = σ (m j) + tm + (θ - tm) := by ring
      rw [h1, hz_eq_y ⟨θ - tm, hs_mem⟩, h2]
      exact hj_s
  have hseg_unif : ∀ ε > 0, ∀ᶠ j in atTop, ∀ s : Set.Icc 0 h,
      dist (halfOpenHistorySeg (hx (m j)).sol (σ (m j) + tm + s.1)
          ⟨by linarith [s.2.1],
            lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2])) (hm_bk j)⟩)
        (curveHistorySeg (r := r) z_star (σ₀ + tm + s.1)
          (hz_cont.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) (by linarith [s.2.2])))) < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_z (ε / 2) (half_pos hε)] with j hj s
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun θ ↦ ?_
    rw [ContinuousMap.sub_apply, halfOpenHistorySeg_apply, curveHistorySeg_apply]
    have hθ_mem : tm + s.1 + (θ : ℝ) ∈ Set.Icc (-r) (tm + h) :=
      ⟨by linarith [s.2.1, θ.2.1], by linarith [s.2.2, θ.2.2]⟩
    have hj_θ := hj (tm + s.1 + (θ : ℝ)) hθ_mem
    rw [dist_comm, dist_eq_norm] at hj_θ
    have h1 : σ (m j) + tm + s.1 + (θ : ℝ) = σ (m j) + (tm + s.1 + (θ : ℝ)) := by ring
    have h2 : σ₀ + tm + s.1 + (θ : ℝ) = σ₀ + (tm + s.1 + (θ : ℝ)) := by ring
    rw [h1, h2]
    exact hj_θ.trans (half_lt_self hε)
  have hz_mem_V : ∀ s : Set.Icc 0 h,
      (σ₀ + tm + s.1, curveHistorySeg (r := r) z_star (σ₀ + tm + s.1)
        (hz_cont.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) (by linarith [s.2.2])))) ∈ V := by
    intro s
    have hσ_ev : ∀ᶠ j in atTop, dist (σ (m j)) σ₀ < δ / 8 :=
      (hσ.comp hm_top).eventually (Metric.ball_mem_nhds σ₀ (by positivity))
    obtain ⟨j, hj_σ, hj_seg⟩ := (hσ_ev.and (hseg_unif (δ / 8) (by positivity))).exists
    have hstep_j := solCurve_lip_and_mem_open_on_step hD (hf (m j)) (hx (m j)).sol hx₀_c
      hthick (hm_fk j) hδ hM htm0 hh htma' hMh (hm_σ j) (hm_pre j) huc_tm (hm_bk j)
    obtain ⟨⟨t₀, hd_j⟩, _⟩ := hstep_j.2.1 s.1 s.2
    refine hthick (Metric.mem_thickening_iff.mpr ⟨_, ⟨t₀, rfl⟩, ?_⟩)
    have hd_pj_p0 : dist
        (σ₀ + tm + s.1, curveHistorySeg (r := r) z_star (σ₀ + tm + s.1)
          (hz_cont.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) (by linarith [s.2.2]))))
        (σ (m j) + tm + s.1, halfOpenHistorySeg (hx (m j)).sol (σ (m j) + tm + s.1)
          ⟨by linarith [s.2.1],
            lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2]))
              (hm_bk j)⟩) < δ / 4 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq,
          show (σ₀ + tm + s.1) - (σ (m j) + tm + s.1) = σ₀ - σ (m j) by ring,
          abs_sub_comm]
        have hσ_d : dist (σ (m j)) σ₀ < δ / 8 := hj_σ
        rw [Real.dist_eq] at hσ_d
        linarith
      · rw [dist_comm]
        exact (hj_seg s).trans (by linarith)
    have htri := dist_triangle
      (σ₀ + tm + s.1, curveHistorySeg (r := r) z_star (σ₀ + tm + s.1)
        (hz_cont.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) (by linarith [s.2.2]))))
      (σ (m j) + tm + s.1, halfOpenHistorySeg (hx (m j)).sol (σ (m j) + tm + s.1)
        ⟨by linarith [s.2.1],
          lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2])) (hm_bk j)⟩)
      ((t₀ : ℝ), curveHistorySeg (r := r) x₀ t₀
        (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t₀.2.1]) t₀.2.2)))
    linarith
  let p_j (j : ℕ) (s : Set.Icc 0 h) : ℝ × HistorySpace r N :=
    (σ (m j) + tm + s.1, halfOpenHistorySeg (hx (m j)).sol (σ (m j) + tm + s.1)
      ⟨by linarith [s.2.1],
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2])) (hm_bk j)⟩)
  let p_0 (s : Set.Icc 0 h) : ℝ × HistorySpace r N :=
    (σ₀ + tm + s.1, curveHistorySeg (r := r) z_star (σ₀ + tm + s.1)
      (hz_cont.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) (by linarith [s.2.2]))))
  have hp_0_cont : Continuous p_0 := by
    have hz_c_step : ContinuousOn z_star (Set.Icc ((σ₀ + tm) - r) ((σ₀ + tm) + h)) :=
      hz_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
    let emb : Set.Icc 0 h → Set.Icc (σ₀ + tm) ((σ₀ + tm) + h) := fun s ↦
      ⟨σ₀ + tm + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
    have hemb : Continuous emb := Continuous.subtype_mk
      (continuous_const.add continuous_subtype_val) _
    refine ((continuous_prod_curveHistorySeg hz_c_step).comp hemb).congr fun s ↦ ?_
    ext
    · rfl
    · simp only [p_0, Function.comp_apply, emb, curveHistorySeg_apply]
  have hF_cont_conv : TendstoContinuously
      (fun j (s : Set.Icc 0 h) ↦ f (m j) (p_j j s))
      (fun s : Set.Icc 0 h ↦ f₀ (p_0 s)) := by
    rw [tendstoContinuously_iff]
    intro s₀ s_seq hs_tend
    refine hcont.comp_subseq hm_top (hVD (hz_mem_V s₀))
      (fun j ↦ hVD ((solCurve_lip_and_mem_open_on_step hD (hf (m j)) (hx (m j)).sol hx₀_c
        hthick (hm_fk j) hδ hM htm0 hh htma' hMh (hm_σ j) (hm_pre j) huc_tm (hm_bk j)).2.1
        (s_seq j).1 (s_seq j).2).2) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp0_at : Tendsto (fun j ↦ p_0 (s_seq j)) atTop (𝓝 (p_0 s₀)) :=
      (hp_0_cont.tendsto s₀).comp hs_tend
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hp0_at (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp (hσ.comp hm_top) (ε / 2) (half_pos hε)
    obtain ⟨J₃, hJ₃⟩ := eventually_atTop.mp (hseg_unif (ε / 2) (half_pos hε))
    refine ⟨max (max J₁ J₂) J₃, fun j hj ↦ ?_⟩
    have hj1 : J₁ ≤ j := (le_max_left J₁ J₂).trans (le_max_left _ _ |>.trans hj)
    have hj2 : J₂ ≤ j := (le_max_right J₁ J₂).trans (le_max_left _ _ |>.trans hj)
    have hj3 : J₃ ≤ j := (le_max_right _ _).trans hj
    have hd_j0 : dist (p_j j (s_seq j)) (p_0 (s_seq j)) < ε / 2 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, hJ₃ j hj3 (s_seq j)⟩
      dsimp only [p_j, p_0]
      rw [Real.dist_eq,
        show (σ (m j) + tm + (s_seq j).1) - (σ₀ + tm + (s_seq j).1) = σ (m j) - σ₀ by ring,
        ← Real.dist_eq]
      exact hJ₂ j hj2
    have h_tri := dist_triangle (p_j j (s_seq j)) (p_0 (s_seq j)) (p_0 s₀)
    have h_sum : dist (p_j j (s_seq j)) (p_0 (s_seq j)) + dist (p_0 (s_seq j)) (p_0 s₀) < ε := by
      linarith [hd_j0, hJ₁ j hj1]
    exact h_tri.trans_lt h_sum
  have hF_unif : TendstoUniformly
      (fun j (s : Set.Icc 0 h) ↦ f (m j) (p_j j s))
      (fun s : Set.Icc 0 h ↦ f₀ (p_0 s)) atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hF_cont_conv.tendstoUniformlyOn_of_isCompact isCompact_univ
  have hy_int : ∀ s : Set.Icc 0 h,
      y_star s = x₀ (σ₀ + tm) + ∫ τ in (0 : ℝ)..s.1,
        f₀ (p_0 (Set.projIcc 0 h hh.le τ)) := by
    intro s
    have hlhs : Tendsto (fun j ↦ x (m j) (σ (m j) + tm + s.1) - x (m j) (σ (m j) + tm)) atTop
        (𝓝 (y_star s - x₀ (σ₀ + tm))) := by
      have hc1 : Tendsto (fun j ↦ x (m j) (σ (m j) + tm + s.1)) atTop (𝓝 (y_star s)) := by
        simpa only [Function.comp_def, ContinuousMap.coe_mk] using
          ((continuous_eval_const s).tendsto y_star).comp hy_tend
      have hc2 : Tendsto (fun j ↦ x (m j) (σ (m j) + tm)) atTop (𝓝 (x₀ (σ₀ + tm))) :=
        (hunif_tm.tendsto_at (x := tm) ⟨by linarith, le_rfl⟩).comp hm_top
      exact hc1.sub hc2
    have hf₀_cont_D : ContinuousOn f₀ D := hcont.continuousOn
    have hg0_cont : Continuous (fun τ : ℝ ↦ f₀ (p_0 (Set.projIcc 0 h hh.le τ))) :=
      hf₀_cont_D.comp_continuous (hp_0_cont.comp continuous_projIcc) fun τ ↦
        hVD (hz_mem_V (Set.projIcc 0 h hh.le τ))
    have hrhs : Tendsto (fun j ↦ x (m j) (σ (m j) + tm + s.1) - x (m j) (σ (m j) + tm)) atTop
        (𝓝 (∫ τ in (0 : ℝ)..s.1, f₀ (p_0 (Set.projIcc 0 h hh.le τ)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := Metric.tendstoUniformly_iff.mp hF_unif (ε / (h + 1))
        (div_pos hε (by positivity)) |> eventually_atTop.mp
      refine ⟨J, fun j hj ↦ ?_⟩
      have hstep_j := solCurve_lip_and_mem_open_on_step hD (hf (m j)) (hx (m j)).sol hx₀_c
        hthick (hm_fk j) hδ hM htm0 hh htma' hMh (hm_σ j) (hm_pre j) huc_tm (hm_bk j)
      rw [hstep_j.2.2.2 s.1 s.2, dist_eq_norm]
      let g_j : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ f (m j) (p_j j (Set.projIcc 0 h hh.le τ))
      have hgj_int : IntegrableOn g_j (Set.Icc 0 h) volume := by
        let γ_j (u : ℝ) : HistorySpace r N :=
          halfOpenHistorySeg (hx (m j)).sol
            (σ (m j) + tm + Set.projIcc 0 h hh.le (u - (σ (m j) + tm)))
            ⟨by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le (u - (σ (m j) + tm))).2).1],
              lt_of_le_of_lt
                (EReal.coe_le_coe_iff.mpr
                  (by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le (u - (σ (m j) + tm))).2).2]))
                (hm_bk j)⟩
        have hxc_j :
            ContinuousOn (x (m j)) (Set.Icc ((σ (m j) + tm) - r) ((σ (m j) + tm) + h)) := by
          refine (hx (m j)).sol.continuousOn.mono fun w hw ↦
            (mem_halfOpenTrajDomain_iff
              (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ (hx (m j)).sol).2.1).mpr
              ⟨by linarith [hw.1],
               lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [hw.2])) (hm_bk j)⟩
        have hγj_c : Continuous γ_j := by
          let emb_j (u : ℝ) : Set.Icc (σ (m j) + tm) ((σ (m j) + tm) + h) :=
            ⟨σ (m j) + tm + Set.projIcc 0 h hh.le (u - (σ (m j) + tm)),
              ⟨by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le (u - (σ (m j) + tm))).2).1],
               by linarith [(Set.mem_Icc.mp (Set.projIcc 0 h hh.le (u - (σ (m j) + tm))).2).2]⟩⟩
          have hemb_j : Continuous emb_j := Continuous.subtype_mk
            (continuous_const.add (continuous_subtype_val.comp
              (continuous_projIcc.comp (continuous_id.sub continuous_const)))) _
          refine ((continuous_snd.comp (continuous_prod_curveHistorySeg hxc_j)).comp hemb_j).congr
            fun u ↦ ?_
          refine ContinuousMap.ext fun θ ↦ ?_
          simp only [γ_j, emb_j, Function.comp_apply, halfOpenHistorySeg_apply,
            curveHistorySeg_apply]
        have hint_u := (hf (m j)).integrableOn_comp hD
            (a := σ (m j) + tm) (b := (σ (m j) + tm) + h) hγj_c.continuousOn fun u hu ↦ by
          have hs_u : u - (σ (m j) + tm) ∈ Set.Icc 0 h :=
            ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hmem := (hstep_j.2.1 (u - (σ (m j) + tm)) hs_u).2
          refine hVD ?_
          convert hmem using 1
          ext
          · ring
          · simp only [γ_j, halfOpenHistorySeg_apply, Set.projIcc_of_mem hh.le hs_u, add_sub_cancel]
        have hmp : MeasurePreserving (fun τ : ℝ ↦ (σ (m j) + tm) + τ)
            (volume.restrict (Set.Icc 0 h))
            (volume.restrict (Set.Icc (σ (m j) + tm) (σ (m j) + tm + h))) := by
          have hpre : (fun τ : ℝ ↦ (σ (m j) + tm) + τ) ⁻¹'
              Set.Icc (σ (m j) + tm) (σ (m j) + tm + h) = Set.Icc 0 h := by
            ext τ; simp only [Set.mem_preimage, Set.mem_Icc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
          simpa only [hpre] using
            (measurePreserving_add_left (volume : Measure ℝ) (σ (m j) + tm)).restrict_preimage
              (s := Set.Icc (σ (m j) + tm) (σ (m j) + tm + h)) measurableSet_Icc
        refine (hmp.integrable_comp_of_integrable hint_u).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        simp only [Function.comp_apply, γ_j, g_j, p_j, add_sub_cancel_left]
        congr 2
        simp only [Set.projIcc_of_mem hh.le hτ]
      have hgj_ii : IntervalIntegrable g_j volume 0 s.1 :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hh.le).mpr hgj_int).mono_set
          (Set.uIcc_subset_uIcc left_mem_uIcc (by rw [Set.uIcc_of_le hh.le]; exact s.2))
      have hg0_ii : IntervalIntegrable (fun τ ↦ f₀ (p_0 (Set.projIcc 0 h hh.le τ))) volume 0 s.1 :=
        hg0_cont.intervalIntegrable 0 s.1
      change ‖(∫ τ in (0 : ℝ)..s.1, g_j τ) -
        ∫ τ in (0 : ℝ)..s.1, f₀ (p_0 (Set.projIcc 0 h hh.le τ))‖ < ε
      rw [← intervalIntegral.integral_sub hgj_ii hg0_ii]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (h + 1))
        (a := 0) (b := s.1) fun τ hτ ↦ by
          have hd_τ := hJ j hj (Set.projIcc 0 h hh.le τ)
          rw [dist_comm, dist_eq_norm] at hd_τ
          exact hd_τ.le
      rw [sub_zero, abs_of_nonneg s.2.1] at hb
      have hlt_ε : ε / (h + 1) * s.1 < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have hs_le : s.1 ≤ h := s.2.2
        nlinarith
      exact hb.trans_lt hlt_ε
    have heq_sub := tendsto_nhds_unique hlhs hrhs
    rw [← sub_add_cancel (y_star s) (x₀ (σ₀ + tm)), heq_sub, add_comm]
  have hz_step : IsCaratheodoryFDESolCurveOn f₀ D (σ₀ + tm) h
      (curveHistorySeg (r := r) x₀ (σ₀ + tm)
        (hx₀_c.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))) z_star := by
    have hz_c_step : ContinuousOn z_star (Set.Icc ((σ₀ + tm) - r) ((σ₀ + tm) + h)) :=
      hz_cont.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
    refine (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf₀).mpr
      ⟨hr, hh, hz_c_step, ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · exact curveHistorySeg_congr _ _
        (hz_eq_x₀.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
    · have hs_t : (t : ℝ) - (σ₀ + tm) ∈ Set.Icc 0 h :=
        ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      have hmem := hVD (hz_mem_V ⟨(t : ℝ) - (σ₀ + tm), hs_t⟩)
      convert hmem using 1
      ext
      · ring
      · simp only [curveHistorySeg_apply, add_sub_cancel]
    · have hs_t : t - (σ₀ + tm) ∈ Set.Icc 0 h := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_id : t = σ₀ + tm + (t - (σ₀ + tm)) := by ring
      conv_lhs => rw [ht_id, hz_eq_y ⟨t - (σ₀ + tm), hs_t⟩, hy_int ⟨t - (σ₀ + tm), hs_t⟩]
      rw [hz_eq_x₀ ⟨by linarith, le_rfl⟩]
      congr 1
      have hle_step : σ₀ + tm ≤ (σ₀ + tm) + h := by linarith
      let rhs_fn (u : ℝ) : EuclideanSpace ℝ (Fin N) :=
        f₀ (u, curveHistorySeg (r := r) z_star (Set.projIcc (σ₀ + tm) ((σ₀ + tm) + h) hle_step u)
          (hz_c_step.mono (Set.Icc_subset_Icc
            (by linarith [(Set.mem_Icc.mp (Set.projIcc (σ₀ + tm) ((σ₀ + tm) + h) hle_step u).2).1])
            (Set.mem_Icc.mp (Set.projIcc (σ₀ + tm) ((σ₀ + tm) + h) hle_step u).2).2)))
      have hcomp := intervalIntegral.integral_comp_add_left rhs_fn (σ₀ + tm)
        (a := 0) (b := t - (σ₀ + tm))
      rw [add_zero, add_sub_cancel] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le hs_t.1] at hτ
      have hτ_h : τ ∈ Set.Icc 0 h := ⟨hτ.1, hτ.2.trans hs_t.2⟩
      have hu_mem : σ₀ + tm + τ ∈ Set.Icc (σ₀ + tm) ((σ₀ + tm) + h) :=
        ⟨by linarith [hτ_h.1], by linarith [hτ_h.2]⟩
      dsimp only [p_0, rhs_fn]
      congr 2
      · simp only [Set.projIcc_of_mem hh.le hτ_h]
      · refine ContinuousMap.ext fun θ ↦ ?_
        simp only [curveHistorySeg_apply, Set.projIcc_of_mem hh.le hτ_h,
          Set.projIcc_of_mem hle_step hu_mem]
  have hz_sol_full : IsCaratheodoryFDESolCurveOn f₀ D σ₀ (tm + h) φ₀ z_star := by
    rcases htm0.eq_or_lt with htm_zero | htm_pos
    · subst htm_zero
      have hx₀_h := hx₀_on h hh (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) ha'_lt)
      have hx₀_init : curveHistorySeg (r := r) x₀ σ₀
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) = φ₀ := by
        rw [isCaratheodoryFDESolCurveOn_def] at hx₀_h
        rcases hx₀_h with ⟨_, _, hxc_h, hinit_h, _, _⟩
        exact (curveHistorySeg_congr _ _ fun u _ ↦ rfl).trans hinit_h
      simpa only [add_zero, zero_add, hx₀_init] using hz_step
    · have hx₀_tm := hx₀_on tm htm_pos
        (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) ha'_lt)
      obtain ⟨z_p, hzp_x, hzp_z, hzp_sol⟩ := hx₀_tm.paste hD hf₀ fun hxc_sub ↦ by
        have hseg_eq : curveHistorySeg (r := r) x₀ (σ₀ + tm) hxc_sub =
            curveHistorySeg (r := r) x₀ (σ₀ + tm)
              (hx₀_c.mono (Set.Icc_subset_Icc (by linarith) (by linarith))) :=
          curveHistorySeg_congr _ _ fun _ _ ↦ rfl
        rwa [hseg_eq]
      refine hzp_sol.congr fun u hu ↦ ?_
      rcases le_or_gt u (σ₀ + tm) with hle | hgt
      · exact (hzp_x ⟨hu.1, hle⟩).trans (hz_eq_x₀ ⟨hu.1, hle⟩).symm
      · exact hzp_z ⟨hgt.le, by linarith [hu.2]⟩
  have hz_eq_on := eqOn_of_unique_isNoncontinuableFDESolIco hD hf₀ hx₀_uniq hz_sol_full
  intro s
  rw [← hz_eq_y s]
  exact hz_eq_on.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩

private lemma step_uniform_convergence
    {r σ₀ a' tm h M δ : ℝ} {N : ℕ} {k₁ : ℕ} {b₀ : EReal}
    {D V : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {f₀ : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D) (hf₀ : IsCaratheodoryOn f₀ D)
    (hcont : TendstoContinuouslyOn f f₀ D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {φ₀ : HistorySpace r N}
    {b : ℕ → EReal}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) (b k) (φ k) (x k))
    (hx₀ : IsNoncontinuableFDESolIco f₀ D σ₀ b₀ φ₀ x₀)
    (hx₀_uniq : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f₀ D σ₀ c φ₀ y →
        c = b₀ ∧ Set.EqOn y x₀ (halfOpenTrajDomain σ₀ r b₀))
    (ha'_lt : ((σ₀ + a' : ℝ) : EReal) < b₀)
    (hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')))
    (hVD : V ⊆ D)
    (hthick : Metric.thickening δ
      (Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) ⊆ V)
    (hfk_V : ∀ k ≥ k₁, ∀ p ∈ V, ‖f k p‖ ≤ M)
    (hδ : 0 < δ) (hM : 0 < M) (htm0 : 0 ≤ tm) (hh : 0 < h) (htma' : tm + h ≤ a')
    (hMh : M * h ≤ δ / 12)
    (huc_tm : ∀ s : ℝ, 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6)
    (hev_next : ∀ᶠ k in atTop, ((σ k + (tm + h) : ℝ) : EReal) < b k)
    (hunif_tm : TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
      atTop (Set.Icc (-r) tm)) :
    TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
      atTop (Set.Icc (-r) (tm + h)) := by
  have hr : 0 ≤ r := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀.sol).1
  have hev_σ : ∀ᶠ k in atTop, |σ k - σ₀| < δ / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq] using
      hσ.eventually (Metric.ball_mem_nhds σ₀ (half_pos hδ))
  have hev_unif : ∀ᶠ k in atTop,
      ∀ θ ∈ Set.Icc (-r) tm, ‖x k (σ k + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_tm (δ / 6) (by positivity)]
      with k hk θ hθ
    have hd := hk θ hθ
    rw [dist_comm, dist_eq_norm] at hd
    exact hd.le
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop k₁).and (hev_next.and (hev_σ.and hev_unif)))
  let idx (n : ℕ) : ℕ := n + K₀
  have hidx_spec : ∀ n, k₁ ≤ idx n ∧
      ((σ (idx n) + (tm + h) : ℝ) : EReal) < b (idx n) ∧
      |σ (idx n) - σ₀| < δ / 2 ∧
      ∀ θ ∈ Set.Icc (-r) tm, ‖x (idx n) (σ (idx n) + θ) - x₀ (σ₀ + θ)‖ ≤ δ / 6 :=
    fun n ↦ hK₀ (idx n) (Nat.le_add_left K₀ n)
  let y_seq (n : ℕ) : C(Set.Icc 0 h, EuclideanSpace ℝ (Fin N)) :=
    ⟨fun s ↦ x (idx n) (σ (idx n) + tm + s.1),
      (hx (idx n)).sol.continuousOn.comp_continuous
        (continuous_const.add continuous_subtype_val) fun s ↦
          (mem_halfOpenTrajDomain_iff
            (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ (hx (idx n)).sol).2.1).mpr
            ⟨by linarith [s.2.1],
             lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith [s.2.2]))
               (hidx_spec n).2.1⟩⟩
  let y_target : C(Set.Icc 0 h, EuclideanSpace ℝ (Fin N)) :=
    ⟨fun s ↦ x₀ (σ₀ + tm + s.1),
      hx₀_c.comp_continuous (continuous_const.add continuous_subtype_val) fun s ↦
        ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  have hy_lip : ∀ n, ∀ s₁ s₂ : Set.Icc 0 h,
      dist (y_seq n s₁) (y_seq n s₂) ≤ M * dist s₁ s₂ := by
    intro n s₁ s₂
    have hstep := (solCurve_lip_and_mem_open_on_step hD (hf (idx n)) (hx (idx n)).sol hx₀_c
      hthick (hfk_V (idx n) (hidx_spec n).1) hδ hM htm0 hh htma' hMh
      (hidx_spec n).2.2.1 (hidx_spec n).2.2.2 huc_tm (hidx_spec n).2.1).2.2.1
    rcases le_total s₁.1 s₂.1 with hle | hle
    · rw [dist_comm, dist_eq_norm]
      have hd : dist s₁ s₂ = s₂.1 - s₁.1 := by
        change dist s₁.1 s₂.1 = s₂.1 - s₁.1
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hd]
      exact hstep s₁.1 s₁.2 s₂.1 s₂.2 hle
    · rw [dist_eq_norm]
      have hd : dist s₁ s₂ = s₁.1 - s₂.1 := by
        change dist s₁.1 s₂.1 = s₁.1 - s₂.1
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
      rw [hd]
      exact hstep s₂.1 s₂.2 s₁.1 s₁.2 hle
  have hy_equi : Equicontinuous (fun n ↦ ⇑(y_seq n)) := by
    intro s₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by positivity), fun s hs n ↦ ?_⟩
    rw [dist_comm]
    calc dist (y_seq n s) (y_seq n s₀)
      _ ≤ M * dist s s₀ := hy_lip n s s₀
      _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hs.le hM.le
      _ < (M + 1) * (ε / (M + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hy_cpt : IsCompact (closure (Set.range y_seq)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hy_equi fun s ↦
      ⟨Metric.closedBall 0 (δ / 12 + δ / 6 + ‖x₀ (σ₀ + tm)‖), isCompact_closedBall _ _, fun n ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb1 := (solCurve_lip_and_mem_open_on_step hD (hf (idx n)) (hx (idx n)).sol hx₀_c
      hthick (hfk_V (idx n) (hidx_spec n).1) hδ hM htm0 hh htma' hMh
      (hidx_spec n).2.2.1 (hidx_spec n).2.2.2 huc_tm (hidx_spec n).2.1).1 s.1 s.2
    have hb2 := (hidx_spec n).2.2.2 tm ⟨by linarith, le_rfl⟩
    calc ‖y_seq n s‖
      _ = ‖x (idx n) (σ (idx n) + tm + s.1)‖ := rfl
      _ = ‖(x (idx n) (σ (idx n) + tm + s.1) - x (idx n) (σ (idx n) + tm)) +
            (x (idx n) (σ (idx n) + tm) - x₀ (σ₀ + tm)) + x₀ (σ₀ + tm)‖ := by
          congr 1; abel
      _ ≤ ‖x (idx n) (σ (idx n) + tm + s.1) - x (idx n) (σ (idx n) + tm)‖ +
            ‖x (idx n) (σ (idx n) + tm) - x₀ (σ₀ + tm)‖ + ‖x₀ (σ₀ + tm)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ δ / 12 + δ / 6 + ‖x₀ (σ₀ + tm)‖ := add_le_add (add_le_add hb1 hb2) le_rfl
  have hy_seq_tend : Tendsto y_seq atTop (𝓝 y_target) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨y_star, _, φ_sub, hφ_mono, hφ_tend⟩ :=
      hy_cpt.tendsto_subseq fun j ↦ subset_closure (Set.mem_range_self (ns j))
    let m_sub (j : ℕ) : ℕ := idx (ns (φ_sub j))
    have hm_top : Tendsto m_sub atTop atTop := by
      have hidx_top : Tendsto idx atTop atTop :=
        tendsto_atTop_atTop.mpr fun b_nat ↦ ⟨b_nat, fun n hn ↦ by dsimp only [idx]; omega⟩
      exact hidx_top.comp (hns.comp hφ_mono.tendsto_atTop)
    have hy_eq : y_star = y_target := ContinuousMap.ext <|
      subseq_limit_eq_x₀_on_step hD hf hf₀ hcont hσ hx hx₀ hx₀_uniq ha'_lt hx₀_c hVD hthick
        hδ hM htm0 hh htma' hMh huc_tm hunif_tm hm_top
        (fun j ↦ hfk_V (m_sub j) (hidx_spec _).1)
        (fun j ↦ (hidx_spec _).2.1)
        (fun j ↦ (hidx_spec _).2.2.1)
        (fun j ↦ (hidx_spec _).2.2.2) hφ_tend
    exact ⟨φ_sub, hy_eq ▸ hφ_tend⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h_l := Metric.tendstoUniformlyOn_iff.mp hunif_tm ε hε
  obtain ⟨N₁, hN₁⟩ := (ContinuousMap.tendsto_iff_tendstoUniformly.mp hy_seq_tend |>
    Metric.tendstoUniformly_iff.mp) ε hε |> eventually_atTop.mp
  filter_upwards [h_l, eventually_ge_atTop (N₁ + K₀)] with k hk_l hk_r θ hθ
  rcases le_or_gt θ tm with hle | hgt
  · exact hk_l θ ⟨hθ.1, hle⟩
  · have hsub_idx : idx (k - K₀) = k := Nat.sub_add_cancel (by omega)
    have hs_mem : θ - tm ∈ Set.Icc 0 h := ⟨by linarith, by linarith [hθ.2]⟩
    have h1 := hN₁ (k - K₀) (by omega) ⟨θ - tm, hs_mem⟩
    have h1' : dist (x₀ (σ₀ + tm + (θ - tm)))
        (x (idx (k - K₀)) (σ (idx (k - K₀)) + tm + (θ - tm))) < ε := h1
    rw [hsub_idx] at h1'
    have ha1 : σ₀ + tm + (θ - tm) = σ₀ + θ := by ring
    have ha2 : σ k + tm + (θ - tm) = σ k + θ := by ring
    rwa [ha1, ha2] at h1'

/-- Compact sub-horizon uniform convergence and eventual existence (`σ_k + a' < b_k` and
`x_k(σ_k + ·) → x₀(σ₀ + ·)` uniformly on `[-r, a']`) for `0 < a'` with `σ₀ + a' < b₀`. -/
theorem continuous_dependence_on_compact_subhorizon
    {r σ₀ a' : ℝ} {N : ℕ} {b₀ : EReal}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {f₀ : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D) (hf₀ : IsCaratheodoryOn f₀ D)
    (hcont : TendstoContinuouslyOn f f₀ D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {φ₀ : HistorySpace r N}
    (hφ : Tendsto φ atTop (𝓝 φ₀))
    {b : ℕ → EReal}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) (b k) (φ k) (x k))
    (hx₀ : IsNoncontinuableFDESolIco f₀ D σ₀ b₀ φ₀ x₀)
    (hx₀_uniq : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f₀ D σ₀ c φ₀ y →
        c = b₀ ∧ Set.EqOn y x₀ (halfOpenTrajDomain σ₀ r b₀))
    (ha'_pos : 0 < a') (ha'_lt : ((σ₀ + a' : ℝ) : EReal) < b₀) :
    (∀ᶠ k in atTop, ((σ k + a' : ℝ) : EReal) < b k) ∧
    TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
      atTop (Set.Icc (-r) a') := by
  have hx₀_sol := hx₀.sol
  have hr : 0 ≤ r := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_sol).1
  have hx₀_c : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')) :=
    hx₀_sol.continuousOn.mono fun u hu ↦
      (mem_halfOpenTrajDomain_iff
        (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_sol).2.1).mpr
        ⟨hu.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hu.2) ha'_lt⟩
  have hW_mem : ∀ t : Set.Icc σ₀ (σ₀ + a'),
      ((t : ℝ), curveHistorySeg (r := r) x₀ t
        (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D := by
    intro t
    have hx₀_a' := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_sol).2.2
      a' ha'_pos ha'_lt
    rw [isCaratheodoryFDESolCurveOn_def] at hx₀_a'
    rcases hx₀_a' with ⟨_, _, hxc, _, hD_a', _⟩
    have ht_mem := hD_a' t
    convert ht_mem using 1
  obtain ⟨V, M, k₁, hVo, hVD, hWV, hM_pos, _, hfk_V⟩ :=
    exists_open_nhds_uniform_bound_curve_of_tendstoContinuouslyOn hD hcont hx₀_c hW_mem
  let W : Set (ℝ × HistorySpace r N) :=
    Set.range fun t : Set.Icc σ₀ (σ₀ + a') ↦
      ((t : ℝ), curveHistorySeg (r := r) x₀ t
        (hx₀_c.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))
  have hW_cpt : IsCompact W := isCompact_range_prod_curveHistorySeg hx₀_c
  have hW_sub_V : W ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact hWV t
  obtain ⟨δ, hδ_pos, hthick⟩ := hW_cpt.exists_thickening_subset_open hVo hW_sub_V
  have hx₀_uc : UniformContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hx₀_c
  obtain ⟨h₀, hh₀_pos, hh₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hx₀_uc (δ / 6) (by positivity)
  let K : ℕ := Nat.ceil (a' / min h₀ (δ / (12 * M)))
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (div_pos ha'_pos (lt_min hh₀_pos (by positivity)))
  let h : ℝ := a' / (K : ℝ)
  have hh_pos : 0 < h := div_pos ha'_pos (Nat.cast_pos.mpr hK_pos)
  have hh_lt_h₀ : h ≤ h₀ := by
    have hK_ge : a' / min h₀ (δ / (12 * M)) ≤ (K : ℝ) := Nat.le_ceil _
    have hmin_pos : 0 < min h₀ (δ / (12 * M)) := lt_min hh₀_pos (by positivity)
    have h1 : a' ≤ (K : ℝ) * min h₀ (δ / (12 * M)) := (div_le_iff₀ hmin_pos).mp hK_ge
    have h2 : (K : ℝ) * min h₀ (δ / (12 * M)) ≤ (K : ℝ) * h₀ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg K)
    rw [mul_comm (K : ℝ) h₀] at h2
    exact (div_le_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (h1.trans h2)
  have hMh : M * h ≤ δ / 12 := by
    have hK_ge : a' / min h₀ (δ / (12 * M)) ≤ (K : ℝ) := Nat.le_ceil _
    have hmin_pos : 0 < min h₀ (δ / (12 * M)) := lt_min hh₀_pos (by positivity)
    have h1 : a' ≤ (K : ℝ) * min h₀ (δ / (12 * M)) := (div_le_iff₀ hmin_pos).mp hK_ge
    have h2 : (K : ℝ) * min h₀ (δ / (12 * M)) ≤ (K : ℝ) * (δ / (12 * M)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg K)
    rw [mul_comm (K : ℝ) (δ / (12 * M))] at h2
    have hh_le : h ≤ δ / (12 * M) := (div_le_iff₀ (Nat.cast_pos.mpr hK_pos)).mpr (h1.trans h2)
    calc M * h ≤ M * (δ / (12 * M)) := mul_le_mul_of_nonneg_left hh_le hM_pos.le
      _ = δ / 12 := by field_simp [hM_pos.ne']
  have huc_step : ∀ (tm s : ℝ), 0 ≤ tm → 0 ≤ s → s ≤ h → tm + s ≤ a' →
      ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s)‖ ≤ δ / 6 := by
    intro tm s htm hs0 hsh htms
    rcases hs0.eq_or_lt with rfl | hs_pos
    · rw [add_zero, sub_self, norm_zero]; positivity
    · have h1 : σ₀ + tm ∈ Set.Icc (σ₀ - r) (σ₀ + a') :=
        ⟨by linarith, by linarith⟩
      have h2 : σ₀ + tm + s ∈ Set.Icc (σ₀ - r) (σ₀ + a') :=
        ⟨by linarith, by linarith⟩
      rcases hsh.lt_or_eq with hslt | rfl
      · have hd : dist (σ₀ + tm) (σ₀ + tm + s) < h₀ := by
          rw [Real.dist_eq, show (σ₀ + tm) - (σ₀ + tm + s) = -s by ring, abs_neg,
            abs_of_pos hs_pos]
          exact hslt.trans_le hh_lt_h₀
        have hu := hh₀_uc (σ₀ + tm) h1 (σ₀ + tm + s) h2 hd
        rw [dist_eq_norm] at hu
        exact hu.le
      · let s_seq : ℕ → ℝ := fun n ↦ h - h / ((n : ℝ) + 2)
        have hs_mem : ∀ n, s_seq n ∈ Set.Ico 0 h := fun n ↦
          ⟨by dsimp only [s_seq]; linarith [div_le_self hh_pos.le (by linarith : (1 : ℝ) ≤ n + 2)],
           by dsimp only [s_seq]; linarith [div_pos hh_pos (by positivity : (0 : ℝ) < n + 2)]⟩
        have hs_tend : Tendsto (fun n ↦ σ₀ + tm + s_seq n) atTop
            (𝓝[Set.Icc (σ₀ - r) (σ₀ + a')] (σ₀ + tm + h)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Eventually.of_forall fun n ↦
            ⟨by linarith [(hs_mem n).1], by linarith [(hs_mem n).2]⟩⟩
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (h / ε)
          refine ⟨N₀, fun n hn ↦ ?_⟩
          dsimp only [s_seq]
          rw [Real.dist_eq,
            show (σ₀ + tm + (h - h / ((n : ℝ) + 2))) - (σ₀ + tm + h) = -(h / ((n : ℝ) + 2)) by ring,
            abs_neg, abs_of_pos (div_pos hh_pos (by positivity)), div_lt_iff₀ (by positivity)]
          have hNn : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have h1' : h < ε * (N₀ : ℝ) := by have := (div_lt_iff₀ hε).mp hN₀; linarith
          nlinarith
        have h_cont_at := (hx₀_c (σ₀ + tm + h) h2).tendsto.comp hs_tend
        have h_norm_tend : Tendsto (fun n ↦ ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + s_seq n)‖) atTop
            (𝓝 ‖x₀ (σ₀ + tm) - x₀ (σ₀ + tm + h)‖) :=
          (tendsto_const_nhds.sub h_cont_at).norm
        refine le_of_tendsto h_norm_tend (Eventually.of_forall fun n ↦ ?_)
        rcases (hs_mem n).1.eq_or_lt with h0 | hpos
        · rw [← h0, add_zero, sub_self, norm_zero]; positivity
        · have hd : dist (σ₀ + tm) (σ₀ + tm + s_seq n) < h₀ := by
            rw [Real.dist_eq, show (σ₀ + tm) - (σ₀ + tm + s_seq n) = -s_seq n by ring,
              abs_neg, abs_of_pos hpos]
            exact (hs_mem n).2.trans_le hh_lt_h₀
          have hu := hh₀_uc (σ₀ + tm) h1 (σ₀ + tm + s_seq n)
            ⟨by linarith [(hs_mem n).1], by linarith [(hs_mem n).2]⟩ hd
          rw [dist_eq_norm] at hu
          exact hu.le
  have h_base : (∀ᶠ k in atTop, ((σ k + 0 : ℝ) : EReal) < b k) ∧
      TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
        atTop (Set.Icc (-r) 0) := by
    refine ⟨Eventually.of_forall fun k ↦ ?_, ?_⟩
    · have hsol_k := (hx k).sol
      rw [isCaratheodoryFDESolCurveIco_def] at hsol_k
      simpa only [add_zero] using hsol_k.2.1
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hφ ε hε)] with k hk θ hθ
      have hθ_mem : θ ∈ Set.Icc (-r) 0 := hθ
      have h_init_k : x k (σ k + θ) = φ k ⟨θ, hθ_mem⟩ := by
        have hsol_k := (hx k).sol
        rw [isCaratheodoryFDESolCurveIco_def] at hsol_k
        obtain ⟨_, hσk_lt, hk_on⟩ := hsol_k
        obtain ⟨w, hw_gt, hw_lt⟩ := exists_between hσk_lt
        have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe (σ k)) hw_gt)
        have hw_ntop : w ≠ ⊤ := ne_top_of_lt hw_lt
        lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
        have ha_pos : 0 < w - σ k := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hw_gt)
        have hsol_w := hk_on (w - σ k) ha_pos (by simpa only [add_sub_cancel] using hw_lt)
        rw [isCaratheodoryFDESolCurveOn_def] at hsol_w
        rcases hsol_w with ⟨_, _, _, hinit, _⟩
        have hpt := DFunLike.congr_fun hinit ⟨θ, hθ_mem⟩
        simpa only [curveHistorySeg_apply] using hpt
      have h_init_0 : x₀ (σ₀ + θ) = φ₀ ⟨θ, hθ_mem⟩ := by
        have hsol_0 := hx₀_sol
        rw [isCaratheodoryFDESolCurveIco_def] at hsol_0
        obtain ⟨_, hσ0_lt, h0_on⟩ := hsol_0
        have hsol_a := h0_on a' ha'_pos ha'_lt
        rw [isCaratheodoryFDESolCurveOn_def] at hsol_a
        rcases hsol_a with ⟨_, _, _, hinit, _⟩
        have hpt := DFunLike.congr_fun hinit ⟨θ, hθ_mem⟩
        simpa only [curveHistorySeg_apply] using hpt
      rw [h_init_k, h_init_0, dist_comm]
      have h_d := hk
      rw [dist_eq_norm] at h_d
      rw [dist_eq_norm]
      exact (ContinuousMap.norm_coe_le_norm (φ k - φ₀) ⟨θ, hθ_mem⟩).trans_lt h_d
  have h_ind : ∀ m : ℕ, m ≤ K →
      (∀ᶠ k in atTop, ((σ k + (m : ℝ) * h : ℝ) : EReal) < b k) ∧
      TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
        atTop (Set.Icc (-r) ((m : ℝ) * h)) := by
    intro m hmK
    induction m with
    | zero => simpa only [Nat.cast_zero, zero_mul] using h_base
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hmK
      rcases ih hm_le with ⟨hev_m, hunif_m⟩
      have htm_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
      have htmh_le : (m : ℝ) * h + h ≤ a' := by
        have hm1 : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hmK
        calc (m : ℝ) * h + h = ((m : ℝ) + 1) * h := by ring
          _ ≤ (K : ℝ) * h := mul_le_mul_of_nonneg_right hm1 hh_pos.le
          _ = a' := by dsimp only [h]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
      have huc_m : ∀ s : ℝ, 0 ≤ s → s ≤ h → (m : ℝ) * h + s ≤ a' →
          ‖x₀ (σ₀ + (m : ℝ) * h) - x₀ (σ₀ + (m : ℝ) * h + s)‖ ≤ δ / 6 :=
        fun s hs0 hsh hms ↦ huc_step ((m : ℝ) * h) s htm_nn hs0 hsh hms
      have hev_next := step_horizon_eventually hD hf hσ hx hx₀_c hVD hthick hfk_V
        hδ_pos hM_pos htm_nn htmh_le hMh huc_m hev_m hunif_m
      have hunif_next := step_uniform_convergence hD hf hf₀ hcont hσ hx hx₀ hx₀_uniq ha'_lt
        hx₀_c hVD hthick hfk_V hδ_pos hM_pos htm_nn hh_pos htmh_le hMh huc_m hev_next hunif_m
      refine ⟨?_, ?_⟩
      · simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hev_next
      · simpa only [Nat.cast_succ, add_mul, one_mul] using hunif_next
  have hK_eq : (K : ℝ) * h = a' := by
    dsimp only [h]
    field_simp [(Nat.cast_pos.mpr hK_pos).ne']
  simpa only [hK_eq] using h_ind K le_rfl

/-- **Continuous dependence of noncontinuable solutions of retarded FDEs (`EReal` horizon)**:
under joint Carathéodory conditions on an open set `D ⊆ ℝ × C([-r, 0], ℝ^N)`, continuous
convergence `f_k → f₀` on `D`, `σ_k → σ₀`, `φ_k → φ₀`, and uniqueness of the noncontinuable
solution `x₀` of `(P₀)` on `[σ₀ - r, b₀)` (`σ₀ < b₀ ≤ ∞`), for every `a' > 0` with
`σ₀ + a' < b₀` we eventually have `σ_k + a' < b k`, the trajectories `x_k` converge to `x₀`
in the varying-domain continuous sense (`TendstoContinuouslyPartial`) from `[σ_k - r, b_k)` to
`[σ₀ - r, b₀)`, `x_k → x₀` uniformly on every common (or eventually common) closed interval
`[c, d]` of their domains, and every closed interval `[c, d] ⊆ (σ₀ - r, b₀)` is eventually
contained in `[σ_k - r, b_k)` with `x_k → x₀` uniformly on `[c, d]`. -/
theorem continuous_dependence_retarded_fde
    {r σ₀ : ℝ} {N : ℕ} {b₀ : EReal}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {f₀ : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D) (hf₀ : IsCaratheodoryOn f₀ D)
    (hcont : TendstoContinuouslyOn f f₀ D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {φ₀ : HistorySpace r N}
    (hφ : Tendsto φ atTop (𝓝 φ₀))
    {b : ℕ → EReal}
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) (b k) (φ k) (x k))
    (hx₀ : IsNoncontinuableFDESolIco f₀ D σ₀ b₀ φ₀ x₀)
    (hx₀_uniq : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f₀ D σ₀ c φ₀ y →
        c = b₀ ∧ Set.EqOn y x₀ (halfOpenTrajDomain σ₀ r b₀)) :
    (∀ a' : ℝ, 0 < a' → ((σ₀ + a' : ℝ) : EReal) < b₀ →
      ∀ᶠ k in atTop, ((σ k + a' : ℝ) : EReal) < b k) ∧
    TendstoContinuouslyPartial
      (fun k ↦ halfOpenTrajDomain (σ k) r (b k)) x
      (halfOpenTrajDomain σ₀ r b₀) x₀ ∧
    (∀ c d : ℝ, Set.Icc c d ⊆ halfOpenTrajDomain σ₀ r b₀ →
      (∀ᶠ k in atTop, Set.Icc c d ⊆ halfOpenTrajDomain (σ k) r (b k)) →
      TendstoUniformlyOn x x₀ atTop (Set.Icc c d)) ∧
    ∀ c d : ℝ, c ≤ d → σ₀ - r < c → (d : EReal) < b₀ →
      (∀ᶠ k in atTop, Set.Icc c d ⊆ halfOpenTrajDomain (σ k) r (b k)) ∧
      TendstoUniformlyOn x x₀ atTop (Set.Icc c d) := by
  have hx₀_sol := hx₀.sol
  have hr : 0 ≤ r := (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_sol).1
  have hσ0_lt : (σ₀ : EReal) < b₀ :=
    (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hx₀_sol).2.1
  have h_sub : ∀ a' : ℝ, 0 < a' → ((σ₀ + a' : ℝ) : EReal) < b₀ →
      (∀ᶠ k in atTop, ((σ k + a' : ℝ) : EReal) < b k) ∧
      TendstoUniformlyOn (fun k θ ↦ x k (σ k + θ)) (fun θ ↦ x₀ (σ₀ + θ))
        atTop (Set.Icc (-r) a') :=
    fun a' ha'_pos ha'_lt ↦ continuous_dependence_on_compact_subhorizon hD hf hf₀ hcont
      hσ hφ hx hx₀ hx₀_uniq ha'_pos ha'_lt
  have h_cont_partial : TendstoContinuouslyPartial
      (fun k ↦ halfOpenTrajDomain (σ k) r (b k)) x
      (halfOpenTrajDomain σ₀ r b₀) x₀ := by
    rw [tendstoContinuouslyPartial_iff]
    intro t₀ ht₀ u hu_dom hu_tend
    have ht₀_mem := (mem_halfOpenTrajDomain_iff hσ0_lt).mp ht₀
    have hmax_lt : ((max t₀ σ₀ : ℝ) : EReal) < b₀ := by
      rcases max_cases t₀ σ₀ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
      · exact ht₀_mem.2
      · exact hσ0_lt
    obtain ⟨w, hw_gt, hw_lt⟩ := exists_between hmax_lt
    have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe (max t₀ σ₀)) hw_gt)
    have hw_ntop : w ≠ ⊤ := ne_top_of_lt hw_lt
    lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
    rw [EReal.coe_lt_coe_iff, max_lt_iff] at hw_gt
    let a' : ℝ := w - σ₀
    have ha'_pos : 0 < a' := sub_pos.mpr hw_gt.2
    have ha'_lt : ((σ₀ + a' : ℝ) : EReal) < b₀ := by
      dsimp only [a']
      simpa only [add_sub_cancel] using hw_lt
    have h_shift_unif := (h_sub a' ha'_pos ha'_lt).2
    have h_cont_x₀ : ContinuousOn x₀ (Set.Icc (σ₀ - r) (σ₀ + a')) :=
      hx₀_sol.continuousOn.mono fun s hs ↦
        (mem_halfOpenTrajDomain_iff hσ0_lt).mpr
          ⟨hs.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs.2) ha'_lt⟩
    have hθ₀ : t₀ - σ₀ ∈ Set.Icc (-r) a' :=
      ⟨by linarith [ht₀_mem.1], by dsimp only [a']; linarith [hw_gt.1]⟩
    have hθ_tend : Tendsto (fun k ↦ u k - σ k) atTop (𝓝 (t₀ - σ₀)) := hu_tend.sub hσ
    have h_ev_mem : ∀ᶠ k in atTop, u k - σ k ∈ Set.Icc (-r) a' := by
      have hev_le : ∀ᶠ k in atTop, u k - σ k ≤ a' :=
        hθ_tend.eventually (Iic_mem_nhds (by dsimp only [a']; linarith [hw_gt.1]))
      filter_upwards [hev_le] with k hk_le
      have hsol_k := (hx k).sol
      have hσk_lt : (σ k : EReal) < b k :=
        (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hsol_k).2.1
      have huk := (mem_halfOpenTrajDomain_iff hσk_lt).mp (hu_dom k)
      exact ⟨by linarith [huk.1], hk_le⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h_cont_θ : ContinuousWithinAt (fun θ ↦ x₀ (σ₀ + θ)) (Set.Icc (-r) a') (t₀ - σ₀) :=
      (h_cont_x₀.comp (continuous_const.add continuous_id).continuousOn fun θ hθ ↦
        ⟨by change σ₀ - r ≤ σ₀ + θ; linarith [hθ.1],
         by change σ₀ + θ ≤ σ₀ + a'; linarith [hθ.2]⟩) (t₀ - σ₀) hθ₀
    obtain ⟨δ_c, hδ_c, hball_c⟩ :=
      Metric.continuousWithinAt_iff.mp h_cont_θ (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp h_shift_unif (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hθ_tend.eventually (Metric.ball_mem_nhds (t₀ - σ₀) hδ_c))
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp h_ev_mem
    refine eventually_atTop.mpr ⟨max (max N₁ N₂) N₃, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hk)
    have hk2 : N₂ ≤ k := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hk)
    have hk3 : N₃ ≤ k := (le_max_right _ _).trans hk
    have hk_mem := hN₃ k hk3
    have hd1 : dist (x k (u k)) (x₀ (σ₀ + (u k - σ k))) < ε / 2 := by
      have h_u := hN₁ k hk1 (u k - σ k) hk_mem
      rw [dist_comm, show σ k + (u k - σ k) = u k by ring] at h_u
      exact h_u
    have hd2 : dist (x₀ (σ₀ + (u k - σ k))) (x₀ t₀) < ε / 2 := by
      have h_c := hball_c hk_mem (hN₂ k hk2)
      rwa [show σ₀ + (t₀ - σ₀) = t₀ by ring] at h_c
    have htri := dist_triangle (x k (u k)) (x₀ (σ₀ + (u k - σ k))) (x₀ t₀)
    linarith
  have hne_dom : ∀ k, (halfOpenTrajDomain (σ k) r (b k)).Nonempty := fun k ↦ by
    have hsol_k := (hx k).sol
    have hσk_lt : (σ k : EReal) < b k :=
      (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hsol_k).2.1
    exact ⟨σ k, (mem_halfOpenTrajDomain_iff hσk_lt).mpr ⟨by linarith, hσk_lt⟩⟩
  have hunif_common : ∀ c d : ℝ, Set.Icc c d ⊆ halfOpenTrajDomain σ₀ r b₀ →
      (∀ᶠ k in atTop, Set.Icc c d ⊆ halfOpenTrajDomain (σ k) r (b k)) →
      TendstoUniformlyOn x x₀ atTop (Set.Icc c d) :=
    fun c d hcd₀ hcd_k ↦
      h_cont_partial.tendstoUniformlyOn_of_isCompact_eventually hne_dom isCompact_Icc hcd₀ hcd_k
  refine ⟨fun a' ha'_pos ha'_lt ↦ (h_sub a' ha'_pos ha'_lt).1, h_cont_partial, hunif_common, ?_⟩
  intro c d hcd hc hd
  have hmax_lt : ((max d σ₀ : ℝ) : EReal) < b₀ := by
    rcases max_cases d σ₀ with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm]
    · exact hd
    · exact hσ0_lt
  obtain ⟨w, hw_gt, hw_lt⟩ := exists_between hmax_lt
  have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe (max d σ₀)) hw_gt)
  have hw_ntop : w ≠ ⊤ := ne_top_of_lt hw_lt
  lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
  rw [EReal.coe_lt_coe_iff, max_lt_iff] at hw_gt
  let a' : ℝ := w - σ₀
  have ha'_pos : 0 < a' := sub_pos.mpr hw_gt.2
  have ha'_lt : ((σ₀ + a' : ℝ) : EReal) < b₀ := by
    dsimp only [a']
    simpa only [add_sub_cancel] using hw_lt
  have h_pair := h_sub a' ha'_pos ha'_lt
  have hev_dom : ∀ᶠ k in atTop, Set.Icc c d ⊆ halfOpenTrajDomain (σ k) r (b k) := by
    have hev_left : ∀ᶠ k in atTop, σ k - r ≤ c :=
      (hσ.sub_const r).eventually (Iic_mem_nhds (by linarith))
    have hev_right : ∀ᶠ k in atTop, d ≤ σ k + a' :=
      (hσ.add_const a').eventually (Ici_mem_nhds (by dsimp only [a']; linarith [hw_gt.1]))
    filter_upwards [h_pair.1, hev_left, hev_right] with k hbk hk_l hk_r t ht
    have hsol_k := (hx k).sol
    have hσk_lt : (σ k : EReal) < b k :=
      (isCaratheodoryFDESolCurveIco_def _ _ _ _ _ _ ▸ hsol_k).2.1
    exact (mem_halfOpenTrajDomain_iff hσk_lt).mpr
      ⟨hk_l.trans ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (ht.2.trans hk_r)) hbk⟩
  have hcd₀ : Set.Icc c d ⊆ halfOpenTrajDomain σ₀ r b₀ := fun t ht ↦
    (mem_halfOpenTrajDomain_iff hσ0_lt).mpr
      ⟨by linarith [ht.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hd⟩
  exact ⟨hev_dom, hunif_common c d hcd₀ hev_dom⟩

/-- **Continuous dependence of noncontinuable solutions (finite maximal horizons)**:
specialization of `Papers.arxiv_1703_10014.continuous_dependence_retarded_fde` to maximal solution
intervals
`[σ_k - r, σ_k + a_k)` and `[σ₀ - r, σ₀ + a₀)` with `a_k, a₀ > 0`. For every `a' ∈ (0, a₀)` we
eventually have `a' < a_k` (`a_k > a'` for large `k`), the trajectories converge in the
varying-domain continuous sense (`TendstoContinuouslyPartial`), `x_k → x₀` uniformly on every
common (or eventually common) closed interval `[c, d]` of their domains, and every closed
subinterval `[c, d] ⊆ (σ₀ - r, σ₀ + a₀)` is eventually contained in `[σ_k - r, σ_k + a_k)` with
`x_k → x₀` uniformly on `[c, d]`. -/
theorem continuous_dependence_retarded_fde_finite
    {r σ₀ a₀ : ℝ} {N : ℕ}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {f₀ : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ k, IsCaratheodoryOn (f k) D) (hf₀ : IsCaratheodoryOn f₀ D)
    (hcont : TendstoContinuouslyOn f f₀ D)
    {σ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    {φ : ℕ → HistorySpace r N} {φ₀ : HistorySpace r N}
    (hφ : Tendsto φ atTop (𝓝 φ₀))
    {a : ℕ → ℝ} (ha₀ : 0 < a₀) (ha : ∀ k, 0 < a k)
    {x : ℕ → ℝ → EuclideanSpace ℝ (Fin N)} {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : ∀ k, IsNoncontinuableFDESolIco (f k) D (σ k) ((σ k + a k : ℝ) : EReal) (φ k) (x k))
    (hx₀ : IsNoncontinuableFDESolIco f₀ D σ₀ ((σ₀ + a₀ : ℝ) : EReal) φ₀ x₀)
    (hx₀_uniq : ∀ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f₀ D σ₀ c φ₀ y →
        c = ((σ₀ + a₀ : ℝ) : EReal) ∧
        Set.EqOn y x₀ (halfOpenTrajDomain σ₀ r ((σ₀ + a₀ : ℝ) : EReal))) :
    (∀ a' : ℝ, 0 < a' → a' < a₀ → ∀ᶠ k in atTop, a' < a k) ∧
    TendstoContinuouslyPartial
      (fun k ↦ Set.Ico (σ k - r) (σ k + a k)) x
      (Set.Ico (σ₀ - r) (σ₀ + a₀)) x₀ ∧
    (∀ c d : ℝ, Set.Icc c d ⊆ Set.Ico (σ₀ - r) (σ₀ + a₀) →
      (∀ᶠ k in atTop, Set.Icc c d ⊆ Set.Ico (σ k - r) (σ k + a k)) →
      TendstoUniformlyOn x x₀ atTop (Set.Icc c d)) ∧
    ∀ c d : ℝ, c ≤ d → σ₀ - r < c → d < σ₀ + a₀ →
      (∀ᶠ k in atTop, Set.Icc c d ⊆ Set.Ico (σ k - r) (σ k + a k)) ∧
      TendstoUniformlyOn x x₀ atTop (Set.Icc c d) := by
  have hx₀_sol := hx₀.sol
  have hσ0_lt : (σ₀ : EReal) < ((σ₀ + a₀ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  have h_main := continuous_dependence_retarded_fde hD hf hf₀ hcont hσ hφ hx hx₀ hx₀_uniq
  have hdom_0 : halfOpenTrajDomain σ₀ r ((σ₀ + a₀ : ℝ) : EReal) = Set.Ico (σ₀ - r) (σ₀ + a₀) := by
    ext t
    rw [mem_halfOpenTrajDomain_iff hσ0_lt, EReal.coe_lt_coe_iff, Set.mem_Ico]
  have hdom_k : ∀ k,
      halfOpenTrajDomain (σ k) r ((σ k + a k : ℝ) : EReal) = Set.Ico (σ k - r) (σ k + a k) := by
    intro k
    ext t
    rw [mem_halfOpenTrajDomain_iff (EReal.coe_lt_coe_iff.mpr (by linarith [ha k])),
      EReal.coe_lt_coe_iff, Set.mem_Ico]
  refine ⟨fun a' ha'_pos ha'_lt ↦ ?_, ?_, ?_, fun c d hcd hc hd ↦ ?_⟩
  · have hev := h_main.1 a' ha'_pos (EReal.coe_lt_coe_iff.mpr (by linarith))
    refine hev.mono fun k hk ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hk
    linarith
  · simpa only [hdom_0, hdom_k] using h_main.2.1
  · intro c d hcd₀ hcd_k
    exact h_main.2.2.1 c d (by rwa [hdom_0]) (by simpa only [hdom_k] using hcd_k)
  · simpa only [hdom_k] using h_main.2.2.2 c d hcd hc (EReal.coe_lt_coe_iff.mpr hd)

end Papers.arxiv_1703_10014
