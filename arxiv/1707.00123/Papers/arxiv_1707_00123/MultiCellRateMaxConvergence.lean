module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Hao Xu,
   Ming Chen, "Joint Time Allocation and Power Control in Multi-Cell Networks with Load
   Coupling: Energy Saving and Rate Improvement", arXiv:1707.00123 (v1),
   https://arxiv.org/abs/1707.00123. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_00123.Defs
public import Papers.arxiv_1707_00123.MultiCellRateMax
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic

import Papers.arxiv_1707_00123.SingleCell
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Interference Invariance and Iterate-Vector Convergence for Algorithm 2 (`DTAPC-RM`)

Formalizes the interference-invariance and full iterate-vector convergence guarantees for
Theorem 6 (`\label{rate_convergence}`, Section V-B & Appendix G) of Zhaohui Yang, Cunhua Pan,
Wei Xu, Hao Xu, and Ming Chen, *Joint Time Allocation and Power Control in Multi-Cell Networks with
Load Coupling: Energy Saving and Rate Improvement* (`arXiv:1707.00123v1`).

## Main declarations

- `Papers.arxiv_1707_00123.effectivePMax_eq_cellPower_of_crossGain`,
  `Papers.arxiv_1707_00123.isOptimalBSRateSolver_sum_pBar_eq_effectivePMax`,
  `Papers.arxiv_1707_00123.dtapcRMStep_cellPower_eq_of_crossGain`:
  power-cap saturation and transmit-power invariance under cross-cell coupling.
- `Papers.arxiv_1707_00123.dtapcRMStep_interferenceNoise_eq`,
  `Papers.arxiv_1707_00123.dtapcRMStep_effectiveGain_eq`,
  `Papers.arxiv_1707_00123.dtapcRMStep_effectivePMax_eq`,
  `Papers.arxiv_1707_00123.dtapcRMList_subproblemData_eq`:
  unconditional invariance of inter-cell interference noise, effective channel gains, and
  effective power caps along Algorithm 2 (`DTAPC-RM`) updates.
- `Papers.arxiv_1707_00123.theorem6_dtapcRM_converges`,
  `Papers.arxiv_1707_00123.theorem6_dtapcRM_converges_of_subproblemOnly`:
  full Theorem 6 iterate-vector convergence (`m^{(n)}`, `p^{(n)}`, `r^{(n)}`, and `sumRate`)
  with 1-sweep stabilization, both under Appendix B's distinct-best-effective-gain condition and
  for any subproblem-only deterministic optimal solver.
-/

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_1707_00123

section MultiCellRateMaxConvergence

variable {ι : Type*} {κ : ι → Type*}
  [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

/-- Strictly positive user power spectral density in any feasible multi-cell allocation. -/
private lemma feasible_p_pos (net : MultiCellNetwork κ) {s : AllocationState κ}
    (hs : s.IsFeasible net) (k : ι) (l : κ k) : 0 < s.p k l := by
  by_contra hp
  have hp0 : s.p k l = 0 := le_antisymm (not_lt.mp hp) (hs.p_nonneg k l)
  have hdem := hs.demand_le k l
  rw [hs.rate_eq k l, cellRate_def, sinr_def, hp0] at hdem
  simp only [zero_mul, zero_div, add_zero, Real.log_one, zero_div, mul_zero] at hdem
  linarith [net.rateDemand_pos k l]

/-- Whenever BS `i` has at least one strictly positive cross-cell channel gain `g_{i,(k,l)} > 0`
(`k ≠ i`), its effective power cap `\bar P_i^{\max}` at any feasible state equals its current
average transmit power `∑_{j ∈ κ i} m_{ij} p_{ij}`. -/
public theorem effectivePMax_eq_cellPower_of_crossGain (net : MultiCellNetwork κ)
    {s : AllocationState κ} (hs : s.IsFeasible net) {i : ι}
    (hcross : ∃ k : ι, k ≠ i ∧ ∃ l : κ k, 0 < net.gain i ⟨k, l⟩) :
    effectivePMax net s.m s.p s.r i = ∑ j : κ i, s.m i j * s.p i j := by
  classical
  rw [effectivePMax_def]
  dsimp only
  let otherCaps : Finset ℝ :=
    (Finset.univ.erase i).biUnion fun k ↦
      (Finset.univ.filter fun l : κ k ↦ 0 < net.gain i ⟨k, l⟩).image fun l ↦
        crossPowerCap net s.m s.p s.r k l i
  have hne : otherCaps.Nonempty := by
    rcases hcross with ⟨k, hki, l, hgil⟩
    refine ⟨crossPowerCap net s.m s.p s.r k l i, ?_⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩,
      Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hgil⟩, rfl⟩⟩
  have hmem_eq : ∀ c ∈ otherCaps, c = ∑ j : κ i, s.m i j * s.p i j := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨k, hk_er, hc_img⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk_er).1
    rcases Finset.mem_image.mp hc_img with ⟨l, hl_filt, rfl⟩
    have hgil : 0 < net.gain i ⟨k, l⟩ := (Finset.mem_filter.mp hl_filt).2
    exact crossPowerCap_eq_cellPower net hs.m_nonneg hs.p_nonneg hki.symm
      (hs.m_pos k l) (feasible_p_pos net hs k l) hgil (hs.rate_eq k l)
  have hinf_eq : otherCaps.inf' hne id = ∑ j : κ i, s.m i j * s.p i j := by
    apply le_antisymm
    · rcases hne with ⟨c, hc⟩
      calc
        otherCaps.inf' ⟨c, hc⟩ id ≤ c := Finset.inf'_le id hc
        _ = ∑ j : κ i, s.m i j * s.p i j := hmem_eq c hc
    · exact Finset.le_inf' hne id fun c hc ↦ (hmem_eq c hc).ge
  split_ifs with hne'
  · rw [hinf_eq, min_eq_right (hs.power_le i)]
  · exact (hne' hne).elim

/-- Every admissible optimal BS rate solver saturates the effective power cap `\bar P_i^{\max}`
of Problem (22): `∑_j \bar p_{ij}^* = effectivePMax net s.m s.p s.r i`. -/
public theorem isOptimalBSRateSolver_sum_pBar_eq_effectivePMax (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i : ι) :
    ∑ j : κ i, (solver s i).2 j = effectivePMax net s.m s.p s.r i := by
  classical
  obtain ⟨hpersp, hmax⟩ := hsol s hs i
  by_contra hne
  have hlt : ∑ j : κ i, (solver s i).2 j < effectivePMax net s.m s.p s.r i :=
    lt_of_le_of_ne hpersp.power_le hne
  let δ : ℝ := effectivePMax net s.m s.p s.r i - ∑ j : κ i, (solver s i).2 j
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  obtain ⟨j₀⟩ : Nonempty (κ i) := inferInstance
  let pBar' : κ i → ℝ := fun j ↦ if j = j₀ then (solver s i).2 j + δ else (solver s i).2 j
  have hpBar'_ge : ∀ j, (solver s i).2 j ≤ pBar' j := by
    intro j
    dsimp only [pBar']
    split_ifs
    · linarith
    · exact le_rfl
  have hsum_pBar' : ∑ j : κ i, pBar' j = effectivePMax net s.m s.p s.r i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, pBar' j =
        ∑ j ∈ Finset.univ.erase j₀, (solver s i).2 j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp only [pBar', hjne, ↓reduceIte]
    rw [hrest]
    simp only [pBar', ↓reduceIte]
    have horig := Finset.add_sum_erase Finset.univ (solver s i).2 (Finset.mem_univ j₀)
    dsimp only [δ]
    linarith
  have hrate_le : ∀ j : κ i,
      net.bandwidth * (solver s i).1 j *
        (Real.log (1 + (solver s i).2 j * effectiveGain net s.m s.p i j / (solver s i).1 j) /
          Real.log 2) ≤
      net.bandwidth * (solver s i).1 j *
        (Real.log (1 + pBar' j * effectiveGain net s.m s.p i j / (solver s i).1 j) /
          Real.log 2) := by
    intro j
    have hm_pos := hpersp.m_pos j
    have hg_pos := effectiveGain_pos net hs.m_nonneg hs.p_nonneg i j
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have harg_le : (solver s i).2 j * effectiveGain net s.m s.p i j / (solver s i).1 j ≤
        pBar' j * effectiveGain net s.m s.p i j / (solver s i).1 j :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hpBar'_ge j) hg_pos.le) hm_pos.le
    have harg_nn : 0 ≤ (solver s i).2 j * effectiveGain net s.m s.p i j / (solver s i).1 j :=
      div_nonneg (mul_nonneg (hpersp.pBar_nonneg j) hg_pos.le) hm_pos.le
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith)) hlog2.le)
      (mul_pos net.bandwidth_pos hm_pos).le
  have hpersp' : IsFeasibleBSRatePerspSubproblem net s.m s.p s.r i (solver s i).1 pBar' :=
    { m_nonneg := hpersp.m_nonneg
      pBar_nonneg := fun j ↦ (hpersp.pBar_nonneg j).trans (hpBar'_ge j)
      demand_le := fun j ↦ (hpersp.demand_le j).trans (hrate_le j)
      power_le := hsum_pBar'.le
      time_le := hpersp.time_le }
  have hrate_lt_j₀ :
      net.bandwidth * (solver s i).1 j₀ *
        (Real.log (1 + (solver s i).2 j₀ * effectiveGain net s.m s.p i j₀ / (solver s i).1 j₀) /
          Real.log 2) <
      net.bandwidth * (solver s i).1 j₀ *
        (Real.log (1 + pBar' j₀ * effectiveGain net s.m s.p i j₀ / (solver s i).1 j₀) /
          Real.log 2) := by
    have hm_pos := hpersp.m_pos j₀
    have hg_pos := effectiveGain_pos net hs.m_nonneg hs.p_nonneg i j₀
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hp_lt : (solver s i).2 j₀ < pBar' j₀ := by
      simp only [pBar', ↓reduceIte]
      linarith
    have harg_lt : (solver s i).2 j₀ * effectiveGain net s.m s.p i j₀ / (solver s i).1 j₀ <
        pBar' j₀ * effectiveGain net s.m s.p i j₀ / (solver s i).1 j₀ :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hp_lt hg_pos) hm_pos
    have harg_nn : 0 ≤ (solver s i).2 j₀ * effectiveGain net s.m s.p i j₀ / (solver s i).1 j₀ :=
      div_nonneg (mul_nonneg (hpersp.pBar_nonneg j₀) hg_pos.le) hm_pos.le
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (Real.log_lt_log (by linarith) (by linarith)) hlog2)
      (mul_pos net.bandwidth_pos hm_pos)
  have hsum_lt := Finset.sum_lt_sum (fun j _ ↦ hrate_le j) ⟨j₀, Finset.mem_univ j₀, hrate_lt_j₀⟩
  linarith [hmax (solver s i).1 pBar' hpersp']

/-- Whenever BS `i` has at least one strictly positive cross-cell channel gain, a single optimal
`DTAPC-RM` update at BS `i` preserves BS `i`'s total average transmit power identically. -/
public theorem dtapcRMStep_cellPower_eq_of_crossGain (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i : ι)
    (hcross : ∃ k : ι, k ≠ i ∧ ∃ l : κ k, 0 < net.gain i ⟨k, l⟩) :
    ∑ j : κ i, (dtapcRMStep net solver s i).m i j * (dtapcRMStep net solver s i).p i j =
      ∑ j : κ i, s.m i j * s.p i j := by
  have hpersp := (hsol s hs i).1
  have hmul : ∀ j : κ i,
      (dtapcRMStep net solver s i).m i j * (dtapcRMStep net solver s i).p i j =
        (solver s i).2 j := by
    intro j
    rw [dtapcRMStep_m_self, dtapcRMStep_p_self]
    exact mul_div_cancel₀ _ (hpersp.m_pos j).ne'
  simp_rw [hmul]
  rw [isOptimalBSRateSolver_sum_pBar_eq_effectivePMax net hsol hs i,
    effectivePMax_eq_cellPower_of_crossGain net hs hcross]

/-- **Interference invariance of Algorithm 2 (`DTAPC-RM`)**: a single optimal BS `i` update leaves
`interferenceNoise` unchanged at every user `(k, l)` across all cells (unconditionally). -/
public theorem dtapcRMStep_interferenceNoise_eq (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i k : ι) (l : κ k) :
    interferenceNoise net (dtapcRMStep net solver s i).m (dtapcRMStep net solver s i).p k l =
      interferenceNoise net s.m s.p k l := by
  by_cases hki : k = i
  · subst hki
    rw [interferenceNoise_def, interferenceNoise_def]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hti : t ≠ k := (Finset.mem_erase.mp ht).1
    rw [dtapcRMStep_m_ne net solver s hti, dtapcRMStep_p_ne net solver s hti]
  · rw [interferenceNoise_eq_excl_add net _ _ (Ne.symm hki) l,
      interferenceNoise_eq_excl_add net _ _ (Ne.symm hki) l]
    congr 1
    · rw [exclInterferenceNoise_def, exclInterferenceNoise_def]
      congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hti : t ≠ i := (Finset.mem_erase.mp ht).1
      rw [dtapcRMStep_m_ne net solver s hti, dtapcRMStep_p_ne net solver s hti]
    · rcases (net.crossGain_nonneg i k l).eq_or_lt with hzero | hpos
      · rw [← hzero, mul_zero, mul_zero]
      · rw [dtapcRMStep_cellPower_eq_of_crossGain net hsol hs i ⟨k, hki, l, hpos⟩]

/-- **Effective-gain invariance of Algorithm 2 (`DTAPC-RM`)**: a single optimal BS `i` update
preserves `effectiveGain` at every user `(k, l)`. -/
public theorem dtapcRMStep_effectiveGain_eq (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i k : ι) (l : κ k) :
    effectiveGain net (dtapcRMStep net solver s i).m (dtapcRMStep net solver s i).p k l =
      effectiveGain net s.m s.p k l := by
  rw [effectiveGain_def, effectiveGain_def, dtapcRMStep_interferenceNoise_eq net hsol hs i k l]

/-- **Effective-power-cap invariance of Algorithm 2 (`DTAPC-RM`)**: a single optimal BS `i` update
preserves `effectivePMax` at every BS `k`. -/
public theorem dtapcRMStep_effectivePMax_eq (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i k : ι) :
    effectivePMax net (dtapcRMStep net solver s i).m (dtapcRMStep net solver s i).p
      (dtapcRMStep net solver s i).r k = effectivePMax net s.m s.p s.r k := by
  classical
  have hs' : (dtapcRMStep net solver s i).IsFeasible net :=
    (dtapcRMStep_feasible_and_monotone net hsol hs i).1
  by_cases hcross : ∃ t : ι, t ≠ k ∧ ∃ u : κ t, 0 < net.gain k ⟨t, u⟩
  · rw [effectivePMax_eq_cellPower_of_crossGain net hs' hcross,
      effectivePMax_eq_cellPower_of_crossGain net hs hcross]
    by_cases hki : k = i
    · subst hki
      exact dtapcRMStep_cellPower_eq_of_crossGain net hsol hs k hcross
    · simp_rw [dtapcRMStep_m_ne net solver s hki, dtapcRMStep_p_ne net solver s hki]
  · have hno : ∀ (m' p' r' : ∀ s, κ s → ℝ), effectivePMax net m' p' r' k = net.pMax k := by
      intro m' p' r'
      rw [effectivePMax_def]
      dsimp only
      split_ifs with h
      · exfalso
        rcases h with ⟨c, hc⟩
        rcases Finset.mem_biUnion.mp hc with ⟨t, ht_er, hc_img⟩
        have htk : t ≠ k := (Finset.mem_erase.mp ht_er).1
        rcases Finset.mem_image.mp hc_img with ⟨u, hu_filt, _⟩
        exact hcross ⟨t, htk, u, (Finset.mem_filter.mp hu_filt).2⟩
      · rfl
    rw [hno, hno]

/-- Lifting effective-gain and effective-power-cap invariance across any list `order : List ι` of
sequential `DTAPC-RM` updates. -/
public theorem dtapcRMList_subproblemData_eq (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (order : List ι) {s : AllocationState κ} (hs : s.IsFeasible net) :
    (∀ k l, effectiveGain net (dtapcRMList net solver order s).m
        (dtapcRMList net solver order s).p k l = effectiveGain net s.m s.p k l) ∧
    (∀ k, effectivePMax net (dtapcRMList net solver order s).m
        (dtapcRMList net solver order s).p (dtapcRMList net solver order s).r k =
        effectivePMax net s.m s.p s.r k) := by
  induction order generalizing s with
  | nil => exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | cons i rest ih =>
    have hs1 : (dtapcRMStep net solver s i).IsFeasible net :=
      (dtapcRMStep_feasible_and_monotone net hsol hs i).1
    obtain ⟨hgain_rest, hpmax_rest⟩ := ih hs1
    refine ⟨fun k l ↦ ?_, fun k ↦ ?_⟩
    · exact (hgain_rest k l).trans (dtapcRMStep_effectiveGain_eq net hsol hs i k l)
    · exact (hpmax_rest k).trans (dtapcRMStep_effectivePMax_eq net hsol hs i k)

/-- Equality of feasible `AllocationState`s when their `(m, p)` components coincide. -/
private lemma allocationState_eq_of_mp (net : MultiCellNetwork κ)
    {s₁ s₂ : AllocationState κ} (hs₁ : s₁.IsFeasible net) (hs₂ : s₂.IsFeasible net)
    (hm : s₁.m = s₂.m) (hp : s₁.p = s₂.p) : s₁ = s₂ := by
  cases s₁ with
  | mk m₁ p₁ r₁ =>
    cases s₂ with
    | mk m₂ p₂ r₂ =>
      dsimp only at hm hp
      subst hm hp
      congr 1
      funext k l
      exact (hs₁.rate_eq k l).trans (hs₂.rate_eq k l).symm

/-- Predicate asserting that cell `k`'s current allocation `(s.m k, j ↦ s.m k j * s.p k j)`
already achieves the global maximum of BS `k`'s Problem (22) subproblem at state `s`. -/
private def IsCellOptimal (net : MultiCellNetwork κ) (s : AllocationState κ) (k : ι) : Prop :=
  ∀ m_k' pBar_k', IsFeasibleBSRatePerspSubproblem net s.m s.p s.r k m_k' pBar_k' →
    ∑ j : κ k, net.bandwidth * m_k' j *
      (Real.log (1 + pBar_k' j * effectiveGain net s.m s.p k j / m_k' j) / Real.log 2) ≤
    ∑ j : κ k, net.bandwidth * s.m k j *
      (Real.log (1 + (s.m k j * s.p k j) * effectiveGain net s.m s.p k j / s.m k j) /
        Real.log 2)

/-- Feasibility of Problem (22) is invariant under a single `dtapcRMStep`. -/
private lemma dtapcRMStep_perspSubproblem_iff (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i k : ι) (m_k pBar_k : κ k → ℝ) :
    IsFeasibleBSRatePerspSubproblem net (dtapcRMStep net solver s i).m
        (dtapcRMStep net solver s i).p (dtapcRMStep net solver s i).r k m_k pBar_k ↔
      IsFeasibleBSRatePerspSubproblem net s.m s.p s.r k m_k pBar_k := by
  have hg := dtapcRMStep_effectiveGain_eq net hsol hs i k
  have hp := dtapcRMStep_effectivePMax_eq net hsol hs i k
  constructor <;> intro h
  · exact
      { m_nonneg := h.m_nonneg
        pBar_nonneg := h.pBar_nonneg
        demand_le := fun j ↦ by simpa only [hg j] using h.demand_le j
        power_le := by simpa only [hp] using h.power_le
        time_le := h.time_le }
  · exact
      { m_nonneg := h.m_nonneg
        pBar_nonneg := h.pBar_nonneg
        demand_le := fun j ↦ by simpa only [hg j] using h.demand_le j
        power_le := by simpa only [hp] using h.power_le
        time_le := h.time_le }

/-- After a single `dtapcRMStep` at BS `i`, BS `i` is optimal at the updated state, and every
other BS `k ≠ i` that was already optimal remains optimal. -/
private lemma dtapcRMStep_preserves_and_sets_cellOptimal (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) (i : ι) :
    IsCellOptimal net (dtapcRMStep net solver s i) i ∧
      ∀ k, k ≠ i → IsCellOptimal net s k → IsCellOptimal net (dtapcRMStep net solver s i) k := by
  refine ⟨?_, ?_⟩
  · intro m_i' pBar_i' h'
    have hpersp_i := (hsol s hs i).1
    have hmax_i := (hsol s hs i).2 m_i' pBar_i'
      ((dtapcRMStep_perspSubproblem_iff net hsol hs i i m_i' pBar_i').mp h')
    have hg := dtapcRMStep_effectiveGain_eq net hsol hs i i
    have hmul : ∀ j : κ i,
        (dtapcRMStep net solver s i).m i j * (dtapcRMStep net solver s i).p i j =
          (solver s i).2 j := by
      intro j
      rw [dtapcRMStep_m_self, dtapcRMStep_p_self]
      exact mul_div_cancel₀ _ (hpersp_i.m_pos j).ne'
    have hlhs :
        (∑ j : κ i, net.bandwidth * m_i' j *
          (Real.log (1 + pBar_i' j *
            effectiveGain net (dtapcRMStep net solver s i).m
              (dtapcRMStep net solver s i).p i j / m_i' j) / Real.log 2)) =
        ∑ j : κ i, net.bandwidth * m_i' j *
          (Real.log (1 + pBar_i' j * effectiveGain net s.m s.p i j / m_i' j) / Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hg j]
    have hrhs :
        (∑ j : κ i, net.bandwidth * (dtapcRMStep net solver s i).m i j *
          (Real.log (1 +
            ((dtapcRMStep net solver s i).m i j * (dtapcRMStep net solver s i).p i j) *
              effectiveGain net (dtapcRMStep net solver s i).m
                (dtapcRMStep net solver s i).p i j /
              (dtapcRMStep net solver s i).m i j) / Real.log 2)) =
        ∑ j : κ i, net.bandwidth * (solver s i).1 j *
          (Real.log (1 + (solver s i).2 j * effectiveGain net s.m s.p i j / (solver s i).1 j) /
            Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hmul j, hg j, dtapcRMStep_m_self]
    rw [hlhs, hrhs]
    exact hmax_i
  · intro k hki hk_opt m_k' pBar_k' h'
    have hmax_k := hk_opt m_k' pBar_k'
      ((dtapcRMStep_perspSubproblem_iff net hsol hs i k m_k' pBar_k').mp h')
    have hg := dtapcRMStep_effectiveGain_eq net hsol hs i k
    simpa only [hg, dtapcRMStep_m_ne net solver s hki, dtapcRMStep_p_ne net solver s hki] using
      hmax_k

/-- After running `dtapcRMList net solver order s`, every BS `k ∈ order` is cell-optimal at the
resulting state. -/
private lemma dtapcRMList_isCellOptimal_of_mem (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (order : List ι) {s : AllocationState κ} (hs : s.IsFeasible net) :
    (∀ k ∈ order, IsCellOptimal net (dtapcRMList net solver order s) k) ∧
      (∀ k, IsCellOptimal net s k → IsCellOptimal net (dtapcRMList net solver order s) k) := by
  induction order generalizing s with
  | nil => exact ⟨fun _ hk ↦ (nomatch hk), fun _ h ↦ h⟩
  | cons i rest ih =>
    have hs1 : (dtapcRMStep net solver s i).IsFeasible net :=
      (dtapcRMStep_feasible_and_monotone net hsol hs i).1
    obtain ⟨hself, hpres⟩ := dtapcRMStep_preserves_and_sets_cellOptimal net hsol hs i
    obtain ⟨hrest_mem, hrest_pres⟩ := ih hs1
    refine ⟨?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk_rest
      · exact hrest_pres k hself
      · exact hrest_mem k hk_rest
    · intro k hk_opt
      by_cases hki : k = i
      · subst hki
        exact hrest_pres k hself
      · exact hrest_pres k (hpres k hki hk_opt)

/-- If cell `i` is already optimal at `s` and has a strictly unique best effective-gain user,
then `dtapcRMStep net solver s i = s`. -/
private lemma dtapcRMStep_eq_self_of_cellOptimal_unique (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    {s : AllocationState κ} (hs : s.IsFeasible net) {i : ι}
    (hopt : IsCellOptimal net s i)
    (huniq : ∃ j₀ : κ i, ∀ j : κ i, j ≠ j₀ →
      effectiveGain net s.m s.p i j < effectiveGain net s.m s.p i j₀) :
    dtapcRMStep net solver s i = s := by
  obtain ⟨j₀, hbest⟩ := huniq
  let sc := bsRateNetwork net hs i
  have hcur_feas : IsFeasibleSingleCellPersp sc (s.m i) (fun j ↦ s.m i j * s.p i j) :=
    current_feasible_bsRateNetwork net hs i
  have hsol_feas : IsFeasibleSingleCellPersp sc (solver s i).1 (solver s i).2 :=
    (bsPersp_iff_singleCellPersp net hs i _ _).mp (hsol s hs i).1
  have hcur_max : ∀ m' pBar', IsFeasibleSingleCellPersp sc m' pBar' →
      ∑ j : κ i, singleCellPerspRate sc m' pBar' j ≤
        ∑ j : κ i, singleCellPerspRate sc (s.m i) (fun j ↦ s.m i j * s.p i j) j := by
    intro m' pBar' h'
    have hpersp' := (bsPersp_iff_singleCellPersp net hs i m' pBar').mpr h'
    have hle := hopt m' pBar' hpersp'
    have hlhs : ∑ j : κ i, singleCellPerspRate sc m' pBar' j =
        ∑ j : κ i, net.bandwidth * m' j *
          (Real.log (1 + pBar' j * effectiveGain net s.m s.p i j / m' j) / Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ (bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j).symm
    have hrhs : ∑ j : κ i, singleCellPerspRate sc (s.m i) (fun j ↦ s.m i j * s.p i j) j =
        ∑ j : κ i, net.bandwidth * s.m i j *
          (Real.log (1 + (s.m i j * s.p i j) * effectiveGain net s.m s.p i j / s.m i j) /
            Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ (bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j).symm
    rw [hlhs, hrhs]
    exact hle
  have hsol_max : ∀ m' pBar', IsFeasibleSingleCellPersp sc m' pBar' →
      ∑ j : κ i, singleCellPerspRate sc m' pBar' j ≤
        ∑ j : κ i, singleCellPerspRate sc (solver s i).1 (solver s i).2 j := by
    intro m' pBar' h'
    have hpersp' := (bsPersp_iff_singleCellPersp net hs i m' pBar').mpr h'
    have hle := (hsol s hs i).2 m' pBar' hpersp'
    have hlhs : ∑ j : κ i, singleCellPerspRate sc m' pBar' j =
        ∑ j : κ i, net.bandwidth * m' j *
          (Real.log (1 + pBar' j * effectiveGain net s.m s.p i j / m' j) / Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ (bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j).symm
    have hrhs : ∑ j : κ i, singleCellPerspRate sc (solver s i).1 (solver s i).2 j =
        ∑ j : κ i, net.bandwidth * (solver s i).1 j *
          (Real.log (1 + (solver s i).2 j * effectiveGain net s.m s.p i j / (solver s i).1 j) /
            Real.log 2) :=
      Finset.sum_congr rfl fun j _ ↦ (bsPersp_rate_eq_singleCellPerspRate net hs i _ _ j).symm
    rw [hlhs, hrhs]
    exact hle
  obtain ⟨hm_eq, hpBar_eq⟩ :=
    rmOpt_unique sc j₀ hbest hsol_feas hsol_max hcur_feas hcur_max
  have hs' : (dtapcRMStep net solver s i).IsFeasible net :=
    (dtapcRMStep_feasible_and_monotone net hsol hs i).1
  refine allocationState_eq_of_mp net hs' hs ?_ ?_
  · funext k j
    by_cases hki : k = i
    · subst hki
      rw [dtapcRMStep_m_self, hm_eq]
    · rw [dtapcRMStep_m_ne net solver s hki]
  · funext k j
    by_cases hki : k = i
    · subst hki
      rw [dtapcRMStep_p_self, hm_eq, hpBar_eq]
      exact mul_div_cancel_left₀ (s.p k j) (hs.m_pos k j).ne'
    · rw [dtapcRMStep_p_ne net solver s hki]

/-- **Theorem 6 (Full Iterate-Vector Convergence under Distinct Effective Gains)**
(`\label{rate_convergence}`, Section V-B & Appendix B/G, lines 741–746, 1277–1279, 1602–1620):
for any feasible initial state `s₀`, any sweep order `order : List ι`, and any admissible optimal
BS solver `solver` of Algorithm 2 (`DTAPC-RM`), if every updated BS `i ∈ order` satisfies
Appendix B's standing distinct-best-effective-gain condition
`∃ j₀, ∀ j ≠ j₀, effectiveGain net s₀.m s₀.p i j < effectiveGain net s₀.m s₀.p i j₀`, then:
1. every iterate `s^{(n)} = dtapcRMIter net solver order s₀ n` remains feasible;
2. the sum-rate sequence is monotonically non-decreasing;
3. the iterate sequence stabilizes after the first sweep (`∀ n ≥ 1, s^{(n)} = s^{(1)}`);
4. the load, power, and rate vectors `(m^{(n)}, p^{(n)}, r^{(n)})` all converge pointwise to a
   feasible limit state `sStar`, and the sum rate converges to `sumRate net sStar.m sStar.p`. -/
public theorem theorem6_dtapcRM_converges (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (order : List ι) {s₀ : AllocationState κ} (hs₀ : s₀.IsFeasible net)
    (hunique : ∀ i ∈ order, ∃ j₀ : κ i, ∀ j : κ i, j ≠ j₀ →
      effectiveGain net s₀.m s₀.p i j < effectiveGain net s₀.m s₀.p i j₀) :
    (∀ n : ℕ, (dtapcRMIter net solver order s₀ n).IsFeasible net) ∧
    Monotone (fun n : ℕ ↦
      sumRate net (dtapcRMIter net solver order s₀ n).m
        (dtapcRMIter net solver order s₀ n).p) ∧
    (∀ n : ℕ, 1 ≤ n →
      dtapcRMIter net solver order s₀ n = dtapcRMIter net solver order s₀ 1) ∧
    ∃ sStar : AllocationState κ,
      sStar.IsFeasible net ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).m i j)
        atTop (𝓝 (sStar.m i j))) ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).p i j)
        atTop (𝓝 (sStar.p i j))) ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).r i j)
        atTop (𝓝 (sStar.r i j))) ∧
      Tendsto (fun n : ℕ ↦
        sumRate net (dtapcRMIter net solver order s₀ n).m
          (dtapcRMIter net solver order s₀ n).p)
        atTop (𝓝 (sumRate net sStar.m sStar.p)) := by
  obtain ⟨hfeas_all, hmono, _⟩ := theorem6_dtapcRM_sumRate_converges net hsol order hs₀
  let s₁ := dtapcRMList net solver order s₀
  have hs₁ : s₁.IsFeasible net := (dtapcRMList_feasible_and_monotone net hsol order hs₀).1
  have hgain₁ := (dtapcRMList_subproblemData_eq net hsol order hs₀).1
  have hopt₁ : ∀ k ∈ order, IsCellOptimal net s₁ k :=
    (dtapcRMList_isCellOptimal_of_mem net hsol order hs₀).1
  have hfix_sub : ∀ L : List ι, (∀ k ∈ L, k ∈ order) →
      dtapcRMList net solver L s₁ = s₁ := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i rest ih =>
      have hi_ord : i ∈ order := hL i List.mem_cons_self
      have huniq_s₁ : ∃ j₀ : κ i, ∀ j : κ i, j ≠ j₀ →
          effectiveGain net s₁.m s₁.p i j < effectiveGain net s₁.m s₁.p i j₀ := by
        obtain ⟨j₀, hbest⟩ := hunique i hi_ord
        refine ⟨j₀, fun j hj ↦ ?_⟩
        rw [hgain₁ i j, hgain₁ i j₀]
        exact hbest j hj
      have hstep : dtapcRMStep net solver s₁ i = s₁ :=
        dtapcRMStep_eq_self_of_cellOptimal_unique net hsol hs₁ (hopt₁ i hi_ord) huniq_s₁
      rw [dtapcRMList_def, List.foldl_cons, hstep, ← dtapcRMList_def]
      exact ih fun k hk ↦ hL k (List.mem_cons_of_mem i hk)
  have hfix : dtapcRMList net solver order s₁ = s₁ := hfix_sub order fun _ h ↦ h
  have hiter1 : dtapcRMIter net solver order s₀ 1 = s₁ := rfl
  have hstab : ∀ n : ℕ, 1 ≤ n →
      dtapcRMIter net solver order s₀ n = dtapcRMIter net solver order s₀ 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rfl
    | succ k ih =>
      have hstep : dtapcRMIter net solver order s₀ (k + 1 + 1) =
          dtapcRMList net solver order (dtapcRMIter net solver order s₀ (k + 1)) := by
        rw [dtapcRMIter_def, dtapcRMIter_def, Function.iterate_succ_apply']
      rw [hstep, ih (by omega), hiter1, hfix]
  refine ⟨hfeas_all, hmono, hstab, s₁, hs₁, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]

/-- **Theorem 6 (Full Iterate-Vector Convergence for Subproblem-Only Solvers)**
(`\label{rate_convergence}`, Section V-B & Appendix G, lines 741–746, 1602–1620):
for any feasible initial state `s₀`, any sweep order `order : List ι`, and any subproblem-only
admissible optimal BS solver `solver` of Algorithm 2 (`DTAPC-RM`) — without requiring distinct
effective channel gains — the iterate sequence stabilizes after the first sweep
(`∀ n ≥ 1, s^{(n)} = s^{(1)}`), and the load, power, rate, and sum-rate sequences all converge. -/
public theorem theorem6_dtapcRM_converges_of_subproblemOnly (net : MultiCellNetwork κ)
    {solver : (s : AllocationState κ) → (i : ι) → (κ i → ℝ) × (κ i → ℝ)}
    (hsol : IsOptimalBSRateSolver net solver)
    (hsub : IsSubproblemOnlySolver net solver)
    (order : List ι) {s₀ : AllocationState κ} (hs₀ : s₀.IsFeasible net) :
    (∀ n : ℕ, (dtapcRMIter net solver order s₀ n).IsFeasible net) ∧
    Monotone (fun n : ℕ ↦
      sumRate net (dtapcRMIter net solver order s₀ n).m
        (dtapcRMIter net solver order s₀ n).p) ∧
    (∀ n : ℕ, 1 ≤ n →
      dtapcRMIter net solver order s₀ n = dtapcRMIter net solver order s₀ 1) ∧
    ∃ sStar : AllocationState κ,
      sStar.IsFeasible net ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).m i j)
        atTop (𝓝 (sStar.m i j))) ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).p i j)
        atTop (𝓝 (sStar.p i j))) ∧
      (∀ i j, Tendsto (fun n : ℕ ↦ (dtapcRMIter net solver order s₀ n).r i j)
        atTop (𝓝 (sStar.r i j))) ∧
      Tendsto (fun n : ℕ ↦
        sumRate net (dtapcRMIter net solver order s₀ n).m
          (dtapcRMIter net solver order s₀ n).p)
        atTop (𝓝 (sumRate net sStar.m sStar.p)) := by
  obtain ⟨hfeas_all, hmono, _⟩ := theorem6_dtapcRM_sumRate_converges net hsol order hs₀
  have hlist_set : ∀ (L : List ι) (s : AllocationState κ), s.IsFeasible net →
      (∀ k l, effectiveGain net s.m s.p k l = effectiveGain net s₀.m s₀.p k l) →
      (∀ k, effectivePMax net s.m s.p s.r k = effectivePMax net s₀.m s₀.p s₀.r k) →
      (∀ k ∈ L,
        (dtapcRMList net solver L s).m k = (solver s₀ k).1 ∧
        (dtapcRMList net solver L s).p k = fun j ↦ (solver s₀ k).2 j / (solver s₀ k).1 j) ∧
      (∀ k, s.m k = (solver s₀ k).1 →
        s.p k = (fun j ↦ (solver s₀ k).2 j / (solver s₀ k).1 j) →
        (dtapcRMList net solver L s).m k = (solver s₀ k).1 ∧
        (dtapcRMList net solver L s).p k = fun j ↦ (solver s₀ k).2 j / (solver s₀ k).1 j) := by
    intro L
    induction L with
    | nil =>
      intro s _ _ _
      exact ⟨fun _ hk ↦ (nomatch hk), fun _ hm hp ↦ ⟨hm, hp⟩⟩
    | cons i rest ih =>
      intro s hs hg hp
      have hs1 : (dtapcRMStep net solver s i).IsFeasible net :=
        (dtapcRMStep_feasible_and_monotone net hsol hs i).1
      have hg1 : ∀ k l, effectiveGain net (dtapcRMStep net solver s i).m
          (dtapcRMStep net solver s i).p k l = effectiveGain net s₀.m s₀.p k l :=
        fun k l ↦ (dtapcRMStep_effectiveGain_eq net hsol hs i k l).trans (hg k l)
      have hp1 : ∀ k, effectivePMax net (dtapcRMStep net solver s i).m
          (dtapcRMStep net solver s i).p (dtapcRMStep net solver s i).r k =
          effectivePMax net s₀.m s₀.p s₀.r k :=
        fun k ↦ (dtapcRMStep_effectivePMax_eq net hsol hs i k).trans (hp k)
      have hsol_eq : solver s i = solver s₀ i := hsub s s₀ hs hs₀ i (hg i) (hp i)
      have hm_i : (dtapcRMStep net solver s i).m i = (solver s₀ i).1 := by
        rw [dtapcRMStep_m_self, hsol_eq]
      have hp_i : (dtapcRMStep net solver s i).p i =
          fun j ↦ (solver s₀ i).2 j / (solver s₀ i).1 j := by
        rw [dtapcRMStep_p_self, hsol_eq]
      obtain ⟨hrest_mem, hrest_pres⟩ := ih (dtapcRMStep net solver s i) hs1 hg1 hp1
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk_rest
        · exact hrest_pres k hm_i hp_i
        · exact hrest_mem k hk_rest
      · intro k hmk hpk
        by_cases hki : k = i
        · subst hki
          exact hrest_pres k hm_i hp_i
        · refine hrest_pres k ?_ ?_
          · rw [dtapcRMStep_m_ne net solver s hki, hmk]
          · rw [dtapcRMStep_p_ne net solver s hki, hpk]
  let s₁ := dtapcRMList net solver order s₀
  have hs₁ : s₁.IsFeasible net := (dtapcRMList_feasible_and_monotone net hsol order hs₀).1
  obtain ⟨hg₁, hp₁⟩ := dtapcRMList_subproblemData_eq net hsol order hs₀
  have hval₁ := (hlist_set order s₀ hs₀ (fun _ _ ↦ rfl) (fun _ ↦ rfl)).1
  have hfix_sub : ∀ L : List ι, (∀ k ∈ L, k ∈ order) →
      dtapcRMList net solver L s₁ = s₁ := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i rest ih =>
      have hi_ord : i ∈ order := hL i List.mem_cons_self
      have hsol_eq : solver s₁ i = solver s₀ i := hsub s₁ s₀ hs₁ hs₀ i (hg₁ i) (hp₁ i)
      have hs1' : (dtapcRMStep net solver s₁ i).IsFeasible net :=
        (dtapcRMStep_feasible_and_monotone net hsol hs₁ i).1
      have hstep : dtapcRMStep net solver s₁ i = s₁ := by
        refine allocationState_eq_of_mp net hs1' hs₁ ?_ ?_
        · funext k j
          by_cases hki : k = i
          · subst hki
            rw [dtapcRMStep_m_self, hsol_eq, (hval₁ k hi_ord).1]
          · rw [dtapcRMStep_m_ne net solver s₁ hki]
        · funext k j
          by_cases hki : k = i
          · subst hki
            rw [dtapcRMStep_p_self, hsol_eq, (hval₁ k hi_ord).2]
          · rw [dtapcRMStep_p_ne net solver s₁ hki]
      rw [dtapcRMList_def, List.foldl_cons, hstep, ← dtapcRMList_def]
      exact ih fun k hk ↦ hL k (List.mem_cons_of_mem i hk)
  have hfix : dtapcRMList net solver order s₁ = s₁ := hfix_sub order fun _ h ↦ h
  have hiter1 : dtapcRMIter net solver order s₀ 1 = s₁ := rfl
  have hstab : ∀ n : ℕ, 1 ≤ n →
      dtapcRMIter net solver order s₀ n = dtapcRMIter net solver order s₀ 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => rfl
    | succ k ih =>
      have hstep : dtapcRMIter net solver order s₀ (k + 1 + 1) =
          dtapcRMList net solver order (dtapcRMIter net solver order s₀ (k + 1)) := by
        rw [dtapcRMIter_def, dtapcRMIter_def, Function.iterate_succ_apply']
      rw [hstep, ih (by omega), hiter1, hfix]
  refine ⟨hfeas_all, hmono, hstab, s₁, hs₁, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · intro i j
    exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]
  · exact tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by rw [hstab n hn, hiter1]

end MultiCellRateMaxConvergence

end Papers.arxiv_1707_00123
