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
import PaperLib.Analysis.SemilinearEllipticSplitting.EulerLagrange
import Papers.arxiv_1706_00706.NonlocalBrezisLieb
import Papers.arxiv_1706_00706.Vanishing
import TauCeti.Analysis.Sobolev.W1p.Density

/-!
# Concentration-Compactness Minimizer Existence (`arXiv:1706.00706`, Section 3)

Formalization of the existence of a nonnegative minimizer for the constrained minimization problem
`choquardMinValue N α p q` (Proposition 3.1) in Wanwan Wang,
*"Existence and nonexistence of solutions to Choquard equations"* (`arXiv:1706.00706v1`).

## Main declarations

* `Papers.arxiv_1706_00706.proposition3_1_minimizer_exists`: existence of a nonnegative
  minimizer $w \in H^1(\mathbb{R}^N)$ achieving $M_p$ via Lions concentration-compactness,
  spatial translation, weak compactness, and nonlocal plus Hilbert Brezis–Lieb splitting.

## Source correspondence

* `main.tex` (`arXiv:1706.00706v1`), Eq. (1.4) / Eq. (3.1)
  (lines 335–338) and Proposition 3.1 (lines 339–342, 371–407).

## Formalization Notes

None. (See `Defs.lean` and `Vanishing.lean` for the individual exponent bounds in
`IsAdmissibleChoquardExponents N α p q`.)
-/

public noncomputable section

namespace Papers.arxiv_1706_00706

open TauCeti Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private def toW1p0Top {N : ℕ} (u : ChoquardH1 N) : W1p0 volume ⊤Ω[N] 2 :=
  ⟨u, W1p.mem_w1p0Submodule_top (by norm_num) u⟩

private lemma norm_toW1p0Top_sq {N : ℕ} (u : ChoquardH1 N) :
    ‖toW1p0Top u‖ ^ 2 = choquardH1NormSq u := by
  rw [choquardH1NormSq_eq_norm_sq]
  rfl

private lemma ae_volume_of_top {N : ℕ} {α : Type*} {f g : ℝ^[N] → α}
    (h : f =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] g) : f =ᵐ[volume] g := by
  rwa [Opens.coe_top, Measure.restrict_univ] at h

private lemma strict_subadd_rpow {θ t : ℝ} (hθ1 : θ < 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hle : t ^ θ + (1 - t) ^ θ ≤ 1) : t = 1 := by
  by_contra hne
  have hlt1 : t < 1 := lt_of_le_of_ne ht1 hne
  have ha : t < t ^ θ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht0 hlt1 hθ1
  have hb : 1 - t < (1 - t) ^ θ := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hlt1) (sub_lt_self 1 ht0) hθ1
  linarith

private lemma exists_minSeq {N : ℕ} {α p q : ℝ} (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ v : ℕ → ChoquardH1 N, (∀ m : ℕ, v m ∈ choquardMinSet N α p q) ∧
      Tendsto (fun m : ℕ ↦ choquardH1NormSq (v m)) atTop (𝓝 (choquardMinValue N α p q)) := by
  have hne : (choquardH1NormSq '' choquardMinSet N α p q).Nonempty :=
    (choquardMinSet_nonempty h).image choquardH1NormSq
  have hstep : ∀ m : ℕ, ∃ u ∈ choquardMinSet N α p q,
      choquardH1NormSq u < choquardMinValue N α p q + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hlt : choquardMinValue N α p q < choquardMinValue N α p q + 1 / ((m : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    rw [choquardMinValue_def] at hlt
    obtain ⟨_, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hne hlt
    rw [← choquardMinValue_def] at hy
    exact ⟨u, hu, hy⟩
  choose v hv_mem hv_lt using hstep
  refine ⟨v, hv_mem, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (fun m ↦ choquardMinValue_le_of_mem (hv_mem m)) (fun m ↦ (hv_lt m).le)⟩

private lemma bdd_of_tendsto_h1NormSq {N : ℕ} {v : ℕ → ChoquardH1 N} {L : ℝ}
    (hlim : Tendsto (fun m : ℕ ↦ choquardH1NormSq (v m)) atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ m : ℕ, ‖v m‖ ≤ M := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (lt_add_one L)))
  set B : ℝ := max (L + 1) ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    fun k ↦ choquardH1NormSq (v k))
  refine ⟨√B, fun m ↦ ?_⟩
  have hsq : ‖v m‖ ^ 2 ≤ B := by
    rw [← choquardH1NormSq_eq_norm_sq]
    rcases le_or_gt N₀ m with hm | hm
    · exact (hN₀ m hm).le.trans (le_max_left _ _)
    · exact (Finset.le_sup' (fun k ↦ choquardH1NormSq (v k))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  linarith [Real.le_sqrt_of_sq_le hsq]

private lemma exists_shifted_nonvanishing_minSeq {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ (w : ℕ → ChoquardH1 N) (δ : ℝ), 0 < δ ∧
      (∀ m : ℕ, w m ∈ choquardMinSet N α p q) ∧
      Tendsto (fun m : ℕ ↦ choquardH1NormSq (w m)) atTop (𝓝 (choquardMinValue N α p q)) ∧
      ∀ m : ℕ, δ ≤ ∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (w m) x| ^ 2 := by
  obtain ⟨v, hv_mem, hv_lim⟩ := exists_minSeq h
  obtain ⟨M, hM⟩ := bdd_of_tendsto_h1NormSq hv_lim
  have hnonvan : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ N₀ : ℕ, ∀ m ≥ N₀, δ₀ ≤ ballLpSup 1 2 (v m) := by
    by_contra hall
    push Not at hall
    have hex : ∀ (k N₀ : ℕ), ∃ m : ℕ, N₀ ≤ m ∧ ballLpSup 1 2 (v m) < 1 / ((k : ℝ) + 1) :=
      fun k N₀ ↦ hall (1 / ((k : ℝ) + 1)) (by positivity) N₀
    choose step hstep_ge hstep_lt using hex
    let φ : ℕ → ℕ := Nat.rec (step 0 0) fun k prev ↦ step (k + 1) (prev + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hstep_ge (k + 1) _)
    have hφ_lt : ∀ k : ℕ, ballLpSup 1 2 (v (φ k)) < 1 / ((k : ℝ) + 1) := fun k ↦ by
      cases k with
      | zero => exact hstep_lt 0 0
      | succ k => exact hstep_lt (k + 1) (φ k + 1)
    have hvan : Tendsto (fun k ↦ ballLpSup 1 2 (v (φ k))) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ ballLpSup_nonneg h.three_le_dim le_rfl
        (by rw [lt_div_iff₀ h.sub_two_pos]; linarith [h.three_le_dim]) 1 (v (φ k)))
        (fun k ↦ (hφ_lt k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    exact zero_ne_one (tendsto_nhds_unique
      (h.tendsto_choquardNonlocalTerm_zero one_pos ⟨M, fun k ↦ hM (φ k)⟩ hvan)
      (tendsto_const_nhds.congr fun k ↦ (mem_choquardMinSet_iff.mp (hv_mem (φ k))).symm))
  obtain ⟨δ₀, hδ₀, N₀, hN₀⟩ := hnonvan
  let v' : ℕ → ChoquardH1 N := fun m ↦ v (m + N₀)
  have hcenters : ∀ m : ℕ, ∃ z : ℝ^[N], δ₀ / 2 < ∫ x in ball z 1, |W1p.value (v' m) x| ^ 2 :=
    fun m ↦ by
      have hlt : δ₀ / 2 < ballLpSup 1 2 (v' m) :=
        (half_lt_self hδ₀).trans_le (hN₀ (m + N₀) (Nat.le_add_left N₀ m))
      rw [ballLpSup_def] at hlt
      obtain ⟨_, ⟨z, _, rfl⟩, hy⟩ :=
        exists_lt_of_lt_csSup (nonempty_ball_setIntegral_rpow 1 2 (v' m)) hlt
      simp only [Real.rpow_two] at hy
      exact ⟨z, hy⟩
  choose z hz using hcenters
  let w : ℕ → ChoquardH1 N := fun m ↦ (W1p0.translateUniv (-z m) (toW1p0Top (v' m)) : ChoquardH1 N)
  have hw_ae : ∀ m : ℕ, (W1p.value (w m) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (v' m) (x - (-z m)) := fun m ↦
    W1p0.value_translateUniv_ae (-z m) (toW1p0Top (v' m))
  refine ⟨w, δ₀ / 2, half_pos hδ₀, fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · rw [mem_choquardMinSet_iff, choquardNonlocalTerm_congr_ae α p q (hw_ae m),
      choquardNonlocalTerm_translate]
    exact mem_choquardMinSet_iff.mp (hv_mem (m + N₀))
  · have hnorm_eq : ∀ m : ℕ, choquardH1NormSq (w m) = choquardH1NormSq (v' m) := fun m ↦ by
      rw [choquardH1NormSq_eq_norm_sq, choquardH1NormSq_eq_norm_sq]
      change ‖(W1p0.translateUniv (-z m) (toW1p0Top (v' m)) : ChoquardH1 N)‖ ^ 2 = ‖v' m‖ ^ 2
      rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
      rfl
    simp_rw [hnorm_eq]
    exact hv_lim.comp (tendsto_add_atTop_nat N₀)
  · have hcongr : (∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (w m) x| ^ 2) =
        ∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (v' m) (x - (-z m))| ^ 2 :=
      setIntegral_congr_ae isOpen_ball.measurableSet ((hw_ae m).mono fun _ hx _ ↦ by simp only [hx])
    have hz_ind := (hz m).le
    rw [← integral_indicator isOpen_ball.measurableSet] at hz_ind
    rw [hcongr, ← integral_indicator isOpen_ball.measurableSet]
    have hshift : (∫ x : ℝ^[N], (ball (z m) 1).indicator (fun y ↦ |W1p.value (v' m) y| ^ 2) x) =
        ∫ x : ℝ^[N],
          (ball (0 : ℝ^[N]) 1).indicator (fun y ↦ |W1p.value (v' m) (y - -z m)| ^ 2) x := by
      refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans
        (integral_add_right_eq_self
          (fun y ↦ (ball (0 : ℝ^[N]) 1).indicator (fun t ↦ |W1p.value (v' m) (t - -z m)| ^ 2) y)
          (-z m))
      have hmem : x + -z m ∈ ball (0 : ℝ^[N]) 1 ↔ x ∈ ball (z m) 1 := by
        simp only [mem_ball, dist_eq_norm, sub_zero, ← sub_eq_add_neg]
      by_cases hx : x ∈ ball (z m) 1
      · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx),
          sub_neg_eq_add, neg_add_cancel_right]
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]
    exact hz_ind.trans hshift.le

private lemma ne_zero_of_weak_ball_pos {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {u : ℕ → ChoquardH1 N} {w : ChoquardH1 N}
    (hu_ball : ∀ m : ℕ, δ ≤ ∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (u m) x| ^ 2)
    (hu_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top (u m))) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top w)))) : w ≠ 0 := by
  intro hw0
  have hw_val0 : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] 0 := by
    rw [hw0, W1p.value_zero]
    exact ae_volume_of_top (Lp.coeFn_zero ℝ 2 _)
  have hloc' : Tendsto (fun m ↦ ∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (u m) x| ^ 2) atTop (𝓝 0) :=
    (tendsto_setIntegral_sq_sub_zero_of_weak hu_weak 1).congr fun m ↦
      setIntegral_congr_ae isOpen_ball.measurableSet (hw_val0.mono fun x hx _ ↦ by
        change (W1p.value (u m) x - W1p.value w x) ^ 2 = |W1p.value (u m) x| ^ 2
        rw [hx, Pi.zero_apply, sub_zero, sq_abs])
  exact not_lt_of_ge (ge_of_tendsto' hloc' hu_ball) hδ

private lemma tendsto_h1NormSq_sub_of_weak {N : ℕ} {L : ℝ}
    {u : ℕ → ChoquardH1 N} {w : ChoquardH1 N}
    (hu_lim : Tendsto (fun m : ℕ ↦ choquardH1NormSq (u m)) atTop (𝓝 L))
    (hu_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top (u m))) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top w)))) :
    Tendsto (fun m ↦ choquardH1NormSq (u m - w)) atTop (𝓝 (L - choquardH1NormSq w)) := by
  have hbl := (tendsto_norm_sq_sub_of_weak hu_weak).congr fun m ↦ by
    have hsub : toW1p0Top (u m) - toW1p0Top w = toW1p0Top (u m - w) := Subtype.ext rfl
    rw [hsub, norm_toW1p0Top_sq, norm_toW1p0Top_sq]
  rw [norm_toW1p0Top_sq] at hbl
  simpa only [sub_sub_cancel] using hu_lim.sub hbl

private lemma minimizer_of_weak_ae_minSeq {N : ℕ} {α p q δ : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) (hδ : 0 < δ)
    {u : ℕ → ChoquardH1 N} {w : ChoquardH1 N}
    (hu_mem : ∀ m : ℕ, u m ∈ choquardMinSet N α p q)
    (hu_lim : Tendsto (fun m : ℕ ↦ choquardH1NormSq (u m)) atTop (𝓝 (choquardMinValue N α p q)))
    (hu_ball : ∀ m : ℕ, δ ≤ ∫ x in ball (0 : ℝ^[N]) 1, |W1p.value (u m) x| ^ 2)
    (hu_weak : Tendsto (fun m ↦ toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top (u m))) atTop
      (𝓝 (toWeakSpace ℝ (W1p0 volume ⊤Ω[N] 2) (toW1p0Top w))))
    (hu_ae : ∀ᵐ x : ℝ^[N], Tendsto (fun m ↦ W1p.value (u m) x) atTop (𝓝 (W1p.value w x))) :
    w ∈ choquardMinSet N α p q ∧ choquardH1NormSq w = choquardMinValue N α p q := by
  obtain ⟨M, hM⟩ := bdd_of_tendsto_h1NormSq hu_lim
  obtain ⟨_, _, hbound_w⟩ := exists_choquardNonlocalTerm_h1_bound h
  let Iw : ℝ := choquardNonlocalTerm α p q (W1p.value w)
  have hIw_pos : 0 < Iw := (hbound_w w).2.2.mpr (ne_zero_of_weak_ball_pos hδ hu_ball hu_weak)
  have hnl_rem : Tendsto (fun m ↦ choquardNonlocalTerm α p q (W1p.value (u m - w)))
      atTop (𝓝 (1 - Iw)) := by
    have h1 := (tendsto_choquardNonlocalTerm_sub_of_h1_bdd h ⟨M, hM⟩ hu_ae).congr fun m ↦ by
      rw [mem_choquardMinSet_iff.mp (hu_mem m)]
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hIw_le1 : Iw ≤ 1 := by
    have hnonneg : 0 ≤ 1 - Iw := ge_of_tendsto' hnl_rem fun _ ↦
      choquardNonlocalTerm_nonneg h.alpha_pos h.alpha_lt_dim p q _
    linarith only [hnonneg]
  have hh1_rem := tendsto_h1NormSq_sub_of_weak hu_lim hu_weak
  have hθ0 : 0 < 2 / (p + q) := div_pos zero_lt_two (by linarith [h.two_lt_add])
  have hθ1 : 2 / (p + q) < 1 := by
    rw [div_lt_one (by linarith [h.two_lt_add])]
    exact h.two_lt_add
  have hrem_pow := tendsto_const_nhds (x := choquardMinValue N α p q).mul
    ((Real.continuousAt_rpow_const _ (2 / (p + q)) (Or.inr hθ0.le)).tendsto.comp hnl_rem)
  have hle_rem : choquardMinValue N α p q * (1 - Iw) ^ (2 / (p + q)) ≤
      choquardMinValue N α p q - choquardH1NormSq w :=
    le_of_tendsto_of_tendsto hrem_pow hh1_rem
      (.of_forall fun m ↦ choquardMinValue_mul_rpow_le h (u m - w))
  have hw_le : choquardMinValue N α p q * Iw ^ (2 / (p + q)) ≤ choquardH1NormSq w :=
    choquardMinValue_mul_rpow_le h w
  have hmul_le : choquardMinValue N α p q * (Iw ^ (2 / (p + q)) + (1 - Iw) ^ (2 / (p + q))) ≤
      choquardMinValue N α p q * 1 := by
    linarith only [hle_rem, hw_le]
  have hsum_le : Iw ^ (2 / (p + q)) + (1 - Iw) ^ (2 / (p + q)) ≤ 1 :=
    le_of_mul_le_mul_left hmul_le (choquardMinValue_pos h)
  have hIw_eq1 := strict_subadd_rpow hθ1 hIw_pos hIw_le1 hsum_le
  have hw_in : w ∈ choquardMinSet N α p q := mem_choquardMinSet_iff.mpr hIw_eq1
  have hle_min : choquardH1NormSq w ≤ choquardMinValue N α p q := by
    rw [hIw_eq1, sub_self, Real.zero_rpow hθ0.ne', mul_zero] at hle_rem
    linarith only [hle_rem]
  exact ⟨hw_in, le_antisymm hle_min (choquardMinValue_le_of_mem hw_in)⟩

private lemma absW1p0_preserves_min {N : ℕ} {α p q : ℝ} (w₀ : W1p0 volume ⊤Ω[N] 2)
    (hw_in : (w₀ : ChoquardH1 N) ∈ choquardMinSet N α p q)
    (hw_min : choquardH1NormSq (w₀ : ChoquardH1 N) = choquardMinValue N α p q) :
    (absW1p0 w₀ : ChoquardH1 N) ∈ choquardMinSet N α p q ∧
      choquardH1NormSq (absW1p0 w₀ : ChoquardH1 N) = choquardMinValue N α p q ∧
      ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (absW1p0 w₀ : ChoquardH1 N) x := by
  have habs_ae := value_absW1p0_ae w₀
  have habs_in : (absW1p0 w₀ : ChoquardH1 N) ∈ choquardMinSet N α p q := by
    rw [mem_choquardMinSet_iff, choquardNonlocalTerm_congr_ae α p q habs_ae,
      choquardNonlocalTerm_fun_abs]
    exact mem_choquardMinSet_iff.mp hw_in
  refine ⟨habs_in, le_antisymm ?_ (choquardMinValue_le_of_mem habs_in),
    habs_ae.mono fun x hx ↦ hx ▸ abs_nonneg _⟩
  rw [← hw_min, choquardH1NormSq_eq_norm_sq, choquardH1NormSq_eq_norm_sq]
  change ‖absW1p0 w₀‖ ^ 2 ≤ ‖w₀‖ ^ 2
  rw [W1p0.norm_sq_eq, W1p0.norm_sq_eq, norm_value_absW1p0 w₀]
  have hg := norm_gradient_absW1p0_le w₀
  nlinarith [norm_nonneg (W1p.gradient (absW1p0 w₀ : ChoquardH1 N)),
    norm_nonneg (W1p.gradient (w₀ : ChoquardH1 N))]

/-- **Existence of a nonnegative minimizer for $M_p$ (Proposition 3.1).**
Under `IsAdmissibleChoquardExponents N α p q`, there exists a nonnegative minimizer
$w \in \text{choquardMinSet } N\, \alpha\, p\, q$ with
$\forall^{\mathrm{a.e.}}\, x \in \mathbb{R}^N,\; 0 \le w(x)$ and
`choquardH1NormSq w = choquardMinValue N α p q`. -/
theorem proposition3_1_minimizer_exists {N : ℕ} {α p q : ℝ}
    (h : IsAdmissibleChoquardExponents N α p q) :
    ∃ w : ChoquardH1 N, w ∈ choquardMinSet N α p q ∧
      choquardH1NormSq w = choquardMinValue N α p q ∧
      ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value w x := by
  obtain ⟨w_raw, δ, hδ, hw_mem, hw_lim, hw_ball⟩ := exists_shifted_nonvanishing_minSeq h
  obtain ⟨M, hM⟩ := bdd_of_tendsto_h1NormSq hw_lim
  obtain ⟨w₀, φ₁, hφ₁, hw_weak⟩ :=
    exists_weak_tendsto_subseq (u := fun m ↦ toW1p0Top (w_raw m)) ⟨M, fun m ↦ hM m⟩
  obtain ⟨φ₂, hφ₂, hw_ae⟩ := exists_subseq_ae_tendsto_of_weak hw_weak
  obtain ⟨hw_in, hw_min_eq⟩ := minimizer_of_weak_ae_minSeq h hδ
    (fun m ↦ hw_mem (φ₁ (φ₂ m))) (hw_lim.comp (hφ₁.comp hφ₂).tendsto_atTop)
    (fun m ↦ hw_ball (φ₁ (φ₂ m))) (hw_weak.comp hφ₂.tendsto_atTop) hw_ae
  exact ⟨(absW1p0 w₀ : ChoquardH1 N), absW1p0_preserves_min w₀ hw_in hw_min_eq⟩

end Papers.arxiv_1706_00706
