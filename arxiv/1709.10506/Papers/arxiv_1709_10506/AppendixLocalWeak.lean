module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Tightness and Weak Convergence Criteria on Polish Metric Spaces

This module formalizes (under standard Lean axioms) general criteria for tightness and weak
convergence of sequences of Borel probability measures on Polish metric spaces:

1. **Doubly-indexed closed exhaustion tightness criterion**: if `F : ℕ → ℕ → Set M` is a
   doubly-indexed family of closed sets increasing to `Set.univ` in the second index for each fixed
   first index, every diagonal intersection `⋂ r, F r (k_r)` is compact, and for each fixed `r`
   the sequence `k ↦ liminf_{n → ∞} (P n).real (F r k)` tends to `1` (equivalently,
   `k ↦ limsup_{n → ∞} (P n).real (F r k)ᶜ` tends to `0`), then the sequence `{P_n}` is tight.
   Both `1`-indexed (`r ≥ 1`) and `0`-indexed (`r : ℕ`) formulations are provided.
2. **Countable bounded-Lipschitz weak convergence criteria**: on a Polish metric space `M`, any
   sequence `{P_n}` admitting compact sets `{K_k}` with `lim_{k → ∞} liminf_{n → ∞} P_n(K_k) = 1`
   is automatically tight, and there exists a countable family `𝒜` of `1`-bounded `1`-Lipschitz
   functions `M → ℝ` separating probability measures and characterizing weak convergence of tight
   sequences via convergence of integrals against `𝒜`. Both a compact-family version depending on
   `K` and a universal version depending only on `M` (together with an unconditional tight-and-`𝒜`
   equivalence) are established, along with concrete non-vacuity checks on `M = ℝ`.

## Main declarations

* `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_compl_limsup_nat`
* `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_nat`
* `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_compl_limsup`
* `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex`
* `Papers.arxiv_1709_10506.isTightMeasureSet_range_of_tendsto_liminf_isCompact`
* `Papers.arxiv_1709_10506.exists_universal_countable_boundedLipschitz`
* `Papers.arxiv_1709_10506.exists_countable_boundedLipschitz_convergence_criterion`
* `Papers.arxiv_1709_10506.exists_countable_boundedLipschitz_tendsto_iff`
* `Papers.arxiv_1709_10506.isTightMeasureSet_real_dirac_inv_succ`
* `Papers.arxiv_1709_10506.existsUnique_tendsto_real_dirac_inv_succ`

## Source correspondence

* `appendix_localweak.tex` (`arXiv:1709.10506`, Appendix B.1,
  lines 3–56):
  - `\label{prop:doubleindex}` (Proposition B.1):
    `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex`,
    `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_compl_limsup`,
    `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_nat`,
    `Papers.arxiv_1709_10506.isTightMeasureSet_of_doubleIndex_compl_limsup_nat`
  - `\label{prop:convergenceappendix}` (Proposition B.2):
    `Papers.arxiv_1709_10506.isTightMeasureSet_range_of_tendsto_liminf_isCompact`,
    `Papers.arxiv_1709_10506.exists_countable_boundedLipschitz_convergence_criterion`,
    `Papers.arxiv_1709_10506.exists_universal_countable_boundedLipschitz`,
    `Papers.arxiv_1709_10506.exists_countable_boundedLipschitz_tendsto_iff`
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private lemma probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma tendsto_limsup_compl_zero_of_tendsto_liminf_one
    {M : Type*} [MeasurableSpace M]
    {S : ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hS : ∀ k : ℕ, MeasurableSet (S k))
    (hlim : Tendsto
      (fun k : ℕ ↦ liminf (fun n : ℕ ↦ (P n : Measure M).real (S k)) atTop)
      atTop (𝓝 1)) :
    Tendsto
      (fun k : ℕ ↦ limsup (fun n : ℕ ↦ (P n : Measure M).real (S k)ᶜ) atTop)
      atTop (𝓝 0) := by
  have heq : ∀ k : ℕ,
      limsup (fun n : ℕ ↦ (P n : Measure M).real (S k)ᶜ) atTop =
        1 - liminf (fun n : ℕ ↦ (P n : Measure M).real (S k)) atTop := fun k ↦ by
    have hcompl : (fun n : ℕ ↦ (P n : Measure M).real (S k)ᶜ) =
        (fun x : ℝ ↦ 1 - x) ∘ fun n : ℕ ↦ (P n : Measure M).real (S k) := by
      ext n
      exact probReal_compl_eq_one_sub (hS k)
    have hanti : Antitone (fun x : ℝ ↦ 1 - x) := fun _ _ hxy ↦ sub_le_sub_left hxy 1
    have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (P n : Measure M).real (S k)) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ probReal_le_one' (P n : Measure M) _)⟩
    have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ (P n : Measure M).real (S k)) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
    rw [hcompl, ← hanti.map_liminf_of_continuousAt (F := atTop)
      (fun n : ℕ ↦ (P n : Measure M).real (S k))
      (continuous_const.sub continuous_id).continuousAt
      hbdd_above.isCoboundedUnder_ge hbdd_below]
  simp_rw [heq]
  have hsub : Tendsto
      (fun k : ℕ ↦ (1 : ℝ) - liminf (fun n : ℕ ↦ (P n : Measure M).real (S k)) atTop)
      atTop (𝓝 ((1 : ℝ) - 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  rwa [sub_self] at hsub

private lemma exists_uniform_measure_compl_le_of_exhaust
    {M : Type*} [MeasurableSpace M]
    {S : ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hS_meas : ∀ k : ℕ, MeasurableSet (S k))
    (hS_mono : Monotone S)
    (hS_exhaust : (⋃ k : ℕ, S k) = Set.univ)
    (hlim : Tendsto
      (fun k : ℕ ↦ limsup (fun n : ℕ ↦ (P n : Measure M).real (S k)ᶜ) atTop)
      atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ n : ℕ, (P n : Measure M) (S k)ᶜ ≤ ENNReal.ofReal δ := by
  have hlt_ev : ∀ᶠ k : ℕ in atTop,
      limsup (fun n : ℕ ↦ (P n : Measure M).real (S k)ᶜ) atTop < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨k₁, hk₁⟩ := hlt_ev.exists
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (P n : Measure M).real (S k₁)ᶜ) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ probReal_le_one' (P n : Measure M) _)⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hk₁ hbdd)
  have hindiv : ∀ n : ℕ, ∀ᶠ k : ℕ in atTop, (P n : Measure M).real (S k)ᶜ ≤ δ := fun n ↦ by
    have hanti : Antitone (fun k : ℕ ↦ (S k)ᶜ) :=
      fun a b hab ↦ compl_subset_compl.mpr (hS_mono hab)
    have hinter : (⋂ k : ℕ, (S k)ᶜ) = ∅ := by
      rw [← compl_iUnion, hS_exhaust, compl_univ]
    have htend_enn : Tendsto (fun k : ℕ ↦ (P n : Measure M) (S k)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop
        (fun k ↦ (hS_meas k).compl.nullMeasurableSet) hanti
        ⟨0, measure_ne_top (P n : Measure M) _⟩
      simpa [Function.comp_def, hinter] using h
    have htend_real : Tendsto (fun k : ℕ ↦ (P n : Measure M).real (S k)ᶜ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
    exact htend_real.eventually (Iic_mem_nhds hδ)
  have hfin : ∀ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n < m, (P n : Measure M).real (S k)ᶜ ≤ δ := by
    intro m
    induction m with
    | zero => exact Eventually.of_forall fun _ _ hn ↦ (Nat.not_lt_zero _ hn).elim
    | succ m ih =>
      refine (ih.and (hindiv m)).mono fun k ⟨h1, h2⟩ n hn ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact h1 n hlt
      · exact h2
  obtain ⟨k₂, hk₂⟩ := (hfin n₀).exists
  refine ⟨max k₁ k₂, fun n ↦ ?_⟩
  have hreal_le : (P n : Measure M).real (S (max k₁ k₂))ᶜ ≤ δ := by
    by_cases hn : n < n₀
    · have hsub : (S (max k₁ k₂))ᶜ ⊆ (S k₂)ᶜ :=
        compl_subset_compl.mpr (hS_mono (le_max_right k₁ k₂))
      exact (measureReal_mono hsub).trans (hk₂ n hn)
    · have hsub : (S (max k₁ k₂))ᶜ ⊆ (S k₁)ᶜ :=
        compl_subset_compl.mpr (hS_mono (le_max_left k₁ k₂))
      exact (measureReal_mono hsub).trans (hn₀ n (not_lt.mp hn)).le
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P n : Measure M) (S (max k₁ k₂))ᶜ)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-! ### Doubly-Indexed Closed Exhaustion Criterion for Tightness -/

section DoubleIndex

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- Zero-indexed complement-`limsup` tightness criterion: if `F : ℕ → ℕ → Set M` consists of
closed sets increasing to `Set.univ` in `k` for each `r : ℕ`, every diagonal intersection
`⋂ r, F r (kSeq r)` is compact, and `lim_{k → ∞} limsup_{n → ∞} P_n((F r k)ᶜ) = 0` for each
`r : ℕ`, then `{P_n}` is tight. -/
theorem isTightMeasureSet_of_doubleIndex_compl_limsup_nat
    {F : ℕ → ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hF_closed : ∀ r k : ℕ, IsClosed (F r k))
    (hF_mono : ∀ r : ℕ, Monotone (F r))
    (hF_exhaust : ∀ r : ℕ, (⋃ k : ℕ, F r k) = Set.univ)
    (hF_compact : ∀ kSeq : ℕ → ℕ, IsCompact (⋂ r : ℕ, F r (kSeq r)))
    (hlim : ∀ r : ℕ, Filter.Tendsto
      (fun k : ℕ ↦ Filter.limsup (fun n : ℕ ↦ (P n : Measure M).real (F r k)ᶜ) Filter.atTop)
      Filter.atTop (nhds 0)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases lt_or_ge 1 ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [hε1.le]
  · have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
    set η : ℝ := ε.toReal
    have hη_pos : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
    have hchoose : ∀ r : ℕ, ∃ k : ℕ, ∀ n : ℕ,
        (P n : Measure M) (F r k)ᶜ ≤ ENNReal.ofReal (η / 2 / 2 ^ r) := fun r ↦
      exists_uniform_measure_compl_le_of_exhaust
        (fun k ↦ (hF_closed r k).measurableSet) (hF_mono r) (hF_exhaust r) (hlim r)
        (by positivity)
    choose kSeq hkSeq using hchoose
    refine ⟨⋂ r : ℕ, F r (kSeq r), hF_compact kSeq, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsum_real : HasSum (fun r : ℕ ↦ η / 2 / 2 ^ r) η := hasSum_geometric_two' η
    have hsum_enn : (∑' r : ℕ, ENNReal.ofReal (η / 2 / 2 ^ r)) = ε := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_real.summable,
        hsum_real.tsum_eq, ENNReal.ofReal_toReal hε_top]
    calc
      (P n : Measure M) (⋂ r : ℕ, F r (kSeq r))ᶜ
        = (P n : Measure M) (⋃ r : ℕ, (F r (kSeq r))ᶜ) := by rw [compl_iInter]
      _ ≤ ∑' r : ℕ, (P n : Measure M) (F r (kSeq r))ᶜ := measure_iUnion_le _
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (η / 2 / 2 ^ r) := tsum_le_tsum (fun r ↦ hkSeq r n)
      _ = ε := hsum_enn

/-- Zero-indexed `liminf` tightness criterion: if `F : ℕ → ℕ → Set M` consists of closed sets
increasing to `Set.univ` in `k` for each `r : ℕ`, every diagonal intersection `⋂ r, F r (kSeq r)`
is compact, and `lim_{k → ∞} liminf_{n → ∞} P_n(F r k) = 1` for each `r : ℕ`, then `{P_n}` is
tight. -/
theorem isTightMeasureSet_of_doubleIndex_nat
    {F : ℕ → ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hF_closed : ∀ r k : ℕ, IsClosed (F r k))
    (hF_mono : ∀ r : ℕ, Monotone (F r))
    (hF_exhaust : ∀ r : ℕ, (⋃ k : ℕ, F r k) = Set.univ)
    (hF_compact : ∀ kSeq : ℕ → ℕ, IsCompact (⋂ r : ℕ, F r (kSeq r)))
    (hlim : ∀ r : ℕ, Filter.Tendsto
      (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ (P n : Measure M).real (F r k)) Filter.atTop)
      Filter.atTop (nhds 1)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) :=
  isTightMeasureSet_of_doubleIndex_compl_limsup_nat hF_closed hF_mono hF_exhaust hF_compact
    fun r ↦ tendsto_limsup_compl_zero_of_tendsto_liminf_one
      (fun k ↦ (hF_closed r k).measurableSet) (hlim r)

/-- One-indexed complement-`limsup` tightness criterion: if for every `r ≥ 1`, `F r : ℕ → Set M`
is a monotone sequence of closed sets exhausting `Set.univ`, every diagonal intersection
`⋂ r ≥ 1, F r (kSeq r)` is compact, and `lim_{k → ∞} limsup_{n → ∞} P_n((F r k)ᶜ) = 0` for each
`r ≥ 1`, then `{P_n}` is tight. -/
theorem isTightMeasureSet_of_doubleIndex_compl_limsup
    {F : ℕ → ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hF_closed : ∀ r ≥ 1, ∀ k : ℕ, IsClosed (F r k))
    (hF_mono : ∀ r ≥ 1, Monotone (F r))
    (hF_exhaust : ∀ r ≥ 1, (⋃ k : ℕ, F r k) = Set.univ)
    (hF_compact : ∀ kSeq : ℕ → ℕ, IsCompact (⋂ (r : ℕ) (_ : 1 ≤ r), F r (kSeq r)))
    (hlim : ∀ r ≥ 1, Filter.Tendsto
      (fun k : ℕ ↦ Filter.limsup (fun n : ℕ ↦ (P n : Measure M).real (F r k)ᶜ) Filter.atTop)
      Filter.atTop (nhds 0)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) := by
  refine isTightMeasureSet_of_doubleIndex_compl_limsup_nat
    (F := fun r k ↦ F (r + 1) k)
    (fun r k ↦ hF_closed (r + 1) (Nat.le_add_left 1 r) k)
    (fun r ↦ hF_mono (r + 1) (Nat.le_add_left 1 r))
    (fun r ↦ hF_exhaust (r + 1) (Nat.le_add_left 1 r))
    (fun kSeq ↦ ?_)
    (fun r ↦ hlim (r + 1) (Nat.le_add_left 1 r))
  have heq : (⋂ r : ℕ, F (r + 1) (kSeq r)) =
      ⋂ (r : ℕ) (_ : 1 ≤ r), F r (kSeq (r - 1)) := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun hx r hr ↦ ?_, fun hx r ↦ hx (r + 1) (Nat.le_add_left 1 r)⟩
    simpa [Nat.sub_add_cancel hr] using hx (r - 1)
  rw [heq]
  exact hF_compact fun r ↦ kSeq (r - 1)

/-- Doubly-indexed closed exhaustion tightness criterion: if for every `r ≥ 1`, `F r : ℕ → Set M`
is a monotone sequence of closed sets exhausting `Set.univ`, every diagonal intersection
`⋂ r ≥ 1, F r (kSeq r)` is compact, and `lim_{k → ∞} liminf_{n → ∞} P_n(F r k) = 1` for each
`r ≥ 1`, then `{P_n}` is tight. -/
theorem isTightMeasureSet_of_doubleIndex
    {F : ℕ → ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hF_closed : ∀ r ≥ 1, ∀ k : ℕ, IsClosed (F r k))
    (hF_mono : ∀ r ≥ 1, Monotone (F r))
    (hF_exhaust : ∀ r ≥ 1, (⋃ k : ℕ, F r k) = Set.univ)
    (hF_compact : ∀ kSeq : ℕ → ℕ, IsCompact (⋂ (r : ℕ) (_ : 1 ≤ r), F r (kSeq r)))
    (hlim : ∀ r ≥ 1, Filter.Tendsto
      (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ (P n : Measure M).real (F r k)) Filter.atTop)
      Filter.atTop (nhds 1)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) :=
  isTightMeasureSet_of_doubleIndex_compl_limsup hF_closed hF_mono hF_exhaust hF_compact
    fun r hr ↦ tendsto_limsup_compl_zero_of_tendsto_liminf_one
      (fun k ↦ (hF_closed r hr k).measurableSet) (hlim r hr)

end DoubleIndex

/-! ### Countable Bounded-Lipschitz Net on Separable Metric Spaces -/

section MetricTent

variable {M : Type*} [MetricSpace M]

/-- Truncated distance tent `x ↦ max (-1) (min 1 (q + dist x z))`, which is bounded in `[-1, 1]`
and `1`-Lipschitz. -/
private def truncatedDistTent (q : ℚ) (z : M) (x : M) : ℝ :=
  max (-1 : ℝ) (min 1 ((q : ℝ) + dist x z))

private lemma abs_truncatedDistTent_le_one (q : ℚ) (z : M) (x : M) :
    |truncatedDistTent q z x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma lipschitzWith_truncatedDistTent (q : ℚ) (z : M) :
    LipschitzWith 1 (truncatedDistTent q z) := by
  have hshift : LipschitzWith 1 (fun x : M ↦ (q : ℝ) + dist x z) :=
    LipschitzWith.of_le_add fun x y ↦ by
      linarith [dist_triangle x y z]
  exact (hshift.const_min 1).const_max (-1)

/-- Finite infima of `1`-bounded `1`-Lipschitz functions remain `1`-bounded and `1`-Lipschitz. -/
private lemma inf'_bounded_and_lipschitz {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → M → ℝ} (hbdd : ∀ i ∈ s, ∀ x : M, |g i x| ≤ 1)
    (hlip : ∀ i ∈ s, LipschitzWith 1 (g i)) :
    (∀ x : M, |s.inf' hs (fun i ↦ g i x)| ≤ 1) ∧
      LipschitzWith 1 (fun x : M ↦ s.inf' hs (fun i ↦ g i x)) := by
  refine ⟨fun x ↦ ?_, LipschitzWith.of_le_add fun x y ↦ ?_⟩
  · have ⟨i₀, hi₀⟩ := hs
    refine abs_le.mpr ⟨Finset.le_inf' hs _ fun i hi ↦ (abs_le.mp (hbdd i hi x)).1, ?_⟩
    exact (Finset.inf'_le _ hi₀).trans (abs_le.mp (hbdd i₀ hi₀ x)).2
  · rw [← sub_le_iff_le_add]
    refine Finset.le_inf' hs _ fun i hi ↦ ?_
    rw [sub_le_iff_le_add]
    have h1 : s.inf' hs (fun j ↦ g j x) ≤ g i x := Finset.inf'_le _ hi
    have h2 : g i x ≤ g i y + dist x y := by
      simpa using (hlip i hi).le_add_mul x y
    exact h1.trans h2

end MetricTent

section SeparableNet

variable {M : Type*} [MetricSpace M] [SeparableSpace M]

/-- Existence of a countable family `𝒜` of `1`-bounded `1`-Lipschitz functions on any separable
metric space that uniformly approximates every `1`-bounded `1`-Lipschitz function on every compact
subset. -/
private lemma exists_countable_net_uniform_on_compacts :
    ∃ 𝒜 : Set (M → ℝ),
      𝒜.Countable ∧
      (∀ g ∈ 𝒜, (∀ x : M, |g x| ≤ 1) ∧ LipschitzWith 1 g) ∧
      (∀ ⦃C : Set M⦄, IsCompact C → ∀ ⦃f : M → ℝ⦄,
        (∀ x : M, |f x| ≤ 1) → LipschitzWith 1 f → ∀ ⦃δ : ℝ⦄, 0 < δ →
        ∃ g ∈ 𝒜, ∀ x ∈ C, |f x - g x| ≤ δ) := by
  classical
  have hzero_lip : LipschitzWith 1 (fun _ : M ↦ (0 : ℝ)) :=
    (LipschitzWith.const (0 : ℝ)).weaken zero_le_one
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · refine ⟨{fun _ ↦ 0}, countable_singleton _, ?_, ?_⟩
    · rintro _ rfl
      exact ⟨fun _ ↦ by norm_num, hzero_lip⟩
    · intro C _ f _ _ δ _
      exact ⟨fun _ ↦ 0, mem_singleton _, fun x _ ↦ hEmpty.elim x⟩
  · obtain ⟨u, hu⟩ := exists_dense_seq M
    let F : {s : Finset (ℚ × ℕ) // s.Nonempty} → M → ℝ :=
      fun s x ↦ s.1.inf' s.2 (fun p ↦ truncatedDistTent p.1 (u p.2) x)
    let 𝒜 : Set (M → ℝ) := insert (fun _ ↦ (0 : ℝ)) (Set.range F)
    refine ⟨𝒜, (countable_range F).insert _, ?_, ?_⟩
    · rintro g (rfl | ⟨s, rfl⟩)
      · exact ⟨fun _ ↦ by norm_num, hzero_lip⟩
      · exact inf'_bounded_and_lipschitz s.2
          (fun p _ x ↦ abs_truncatedDistTent_le_one p.1 (u p.2) x)
          (fun p _ ↦ lipschitzWith_truncatedDistTent p.1 (u p.2))
    · intro C hC f hf_bdd hf_lip δ hδ
      rcases C.eq_empty_or_nonempty with rfl | hC_ne
      · exact ⟨fun _ ↦ 0, mem_insert _ _, fun _ hx ↦ hx.elim⟩
      · set η : ℝ := δ / 5
        have hη : 0 < η := by positivity
        obtain ⟨t, _, hcov⟩ :=
          hC.elim_nhds_subcover (fun y ↦ Metric.ball y η)
            (fun y _ ↦ Metric.ball_mem_nhds y hη)
        have ht_ne : t.Nonempty := by
          obtain ⟨x₀, hx₀⟩ := hC_ne
          obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hcov hx₀)
          exact ⟨y, hy⟩
        have hdense : ∀ y : M, ∃ m : ℕ, dist y (u m) < η :=
          fun y ↦ Metric.denseRange_iff.mp hu y η hη
        choose m hm using hdense
        have hrat : ∀ y : M, ∃ q : ℚ, f y + η < (q : ℝ) ∧ (q : ℝ) < f y + 2 * η :=
          fun y ↦ exists_rat_btwn (by linarith)
        choose q hq₁ hq₂ using hrat
        let p : M → ℚ × ℕ := fun y ↦ (q y, m y)
        let s : Finset (ℚ × ℕ) := t.image p
        have hs : s.Nonempty := ht_ne.image p
        refine ⟨F ⟨s, hs⟩, mem_insert_of_mem _ ⟨⟨s, hs⟩, rfl⟩, fun x hxC ↦ ?_⟩
        have hlow : f x ≤ F ⟨s, hs⟩ x := by
          refine Finset.le_inf' hs _ fun p' hp' ↦ ?_
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp'
          have hfx_fy : f x ≤ f y + dist x y := by simpa using hf_lip.le_add_mul x y
          have htri : dist x y ≤ dist x (u (m y)) + dist y (u (m y)) := dist_triangle_right x y _
          have hlin : f x ≤ (q y : ℝ) + dist x (u (m y)) := by
            linarith [hm y, hq₁ y]
          have hmin : f x ≤ min 1 ((q y : ℝ) + dist x (u (m y))) :=
            le_min (abs_le.mp (hf_bdd x)).2 hlin
          exact hmin.trans (le_max_right _ _)
        obtain ⟨y₀, hy₀_mem, hx_ball⟩ := mem_iUnion₂.mp (hcov hxC)
        have hdist_xy₀ : dist x y₀ < η := Metric.mem_ball.mp hx_ball
        have hp_mem : p y₀ ∈ s := Finset.mem_image_of_mem p hy₀_mem
        have hhigh : F ⟨s, hs⟩ x ≤ f x + δ := by
          have hle_tent : F ⟨s, hs⟩ x ≤ truncatedDistTent (q y₀) (u (m y₀)) x :=
            Finset.inf'_le _ hp_mem
          refine hle_tent.trans (max_le ?_ ?_)
          · linarith [(abs_le.mp (hf_bdd x)).1]
          · refine (min_le_right _ _).trans ?_
            have hfy₀_fx : f y₀ ≤ f x + dist y₀ x := by simpa using hf_lip.le_add_mul y₀ x
            have htri : dist x (u (m y₀)) ≤ dist x y₀ + dist y₀ (u (m y₀)) :=
              dist_triangle x y₀ _
            have hsymm : dist y₀ x = dist x y₀ := dist_comm y₀ x
            have hη_def : 5 * η = δ := by ring
            linarith [hm y₀, hq₂ y₀]
        rw [abs_sub_le_iff]
        exact ⟨by linarith, by linarith⟩

end SeparableNet

/-! ### Countable Bounded-Lipschitz Convergence Criteria on Polish Metric Spaces -/

private lemma abs_integral_sub_le_of_approx_on
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {C : Set M} (hC : MeasurableSet C)
    {f g : M → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ x : M, |f x| ≤ 1) (hg_bdd : ∀ x : M, |g x| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfgC : ∀ x ∈ C, |f x - g x| ≤ δ) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ δ + 2 * μ.real Cᶜ := by
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x)
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bdd x)
  let boundFn : M → ℝ := fun x ↦ C.indicator (fun _ ↦ δ) x + Cᶜ.indicator (fun _ ↦ (2 : ℝ)) x
  have hbound_int : Integrable boundFn μ :=
    ((integrable_const δ).indicator hC).add ((integrable_const (2 : ℝ)).indicator hC.compl)
  have hpt : ∀ x : M, ‖f x - g x‖ ≤ boundFn x := fun x ↦ by
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ C
    · simp [boundFn, hx, show x ∉ Cᶜ by simp [hx], hfgC x hx]
    · have h2 : |f x - g x| ≤ 2 := by
        calc
          |f x - g x| ≤ |f x| + |g x| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hf_bdd x) (hg_bdd x)
          _ = 2 := by norm_num
      simp [boundFn, hx, h2]
  calc
    |∫ x, f x ∂μ - ∫ x, g x ∂μ|
      = ‖∫ x, (f x - g x) ∂μ‖ := by rw [← integral_sub hf_int hg_int, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, boundFn x ∂μ := integral_mono (hf_int.sub hg_int).norm hbound_int hpt
    _ = δ * μ.real C + 2 * μ.real Cᶜ := by
      dsimp only [boundFn]
      rw [integral_add ((integrable_const δ).indicator hC)
        ((integrable_const (2 : ℝ)).indicator hC.compl),
        integral_indicator_const _ hC, integral_indicator_const _ hC.compl,
        smul_eq_mul, smul_eq_mul, mul_comm _ δ, mul_comm _ 2]
    _ ≤ δ * 1 + 2 * μ.real Cᶜ := by gcongr; exact probReal_le_one' μ C
    _ = δ + 2 * μ.real Cᶜ := by ring

section ConvergenceCriterion

variable {M : Type*} [MetricSpace M] [CompleteSpace M] [SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- On a Polish metric space `M`, if `K : ℕ → Set M` is a sequence of compact sets and
`P : ℕ → ProbabilityMeasure M` satisfies `lim_{k → ∞} liminf_{n → ∞} P_n(K_k) = 1`, then `{P_n}`
is tight. -/
theorem isTightMeasureSet_range_of_tendsto_liminf_isCompact
    {K : ℕ → Set M} {P : ℕ → ProbabilityMeasure M}
    (hK : ∀ k : ℕ, IsCompact (K k))
    (hlim : Filter.Tendsto
      (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ (P n : Measure M).real (K k)) Filter.atTop)
      Filter.atTop (nhds 1)) :
    IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) := by
  have hlim_compl : Tendsto
      (fun k : ℕ ↦ limsup (fun n : ℕ ↦ (P n : Measure M).real (K k)ᶜ) atTop)
      atTop (𝓝 0) :=
    tendsto_limsup_compl_zero_of_tendsto_liminf_one
      (fun k ↦ (hK k).isClosed.measurableSet) hlim
  have hfin_tight :
      ∀ m : ℕ, IsTightMeasureSet ((fun n : ℕ ↦ (P n : Measure M)) '' {n | n < m}) := by
    intro m
    induction m with
    | zero =>
      rw [show ({n : ℕ | n < 0} : Set ℕ) = ∅ by ext; simp, image_empty]
      exact isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
        fun _ _ ↦ ⟨∅, isCompact_empty, by simp⟩
    | succ m ih =>
      have hset : ({n : ℕ | n < m + 1} : Set ℕ) = {n | n < m} ∪ {m} := by
        ext n
        simp only [mem_ofPred_eq, mem_union, mem_singleton_iff]
        omega
      rw [hset, image_union, image_singleton]
      exact ih.union isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases lt_or_ge 1 ε with hε1 | hε1
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [hε1.le]
  · have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε1
    set η : ℝ := ε.toReal
    have hη_pos : 0 < η := ENNReal.toReal_pos hε.ne' hε_top
    obtain ⟨k₀, hk₀⟩ := (hlim_compl.eventually (gt_mem_nhds hη_pos)).exists
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ (P n : Measure M).real (K k₀)ᶜ) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ probReal_le_one' (P n : Measure M) _)⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hk₀ hbdd)
    obtain ⟨C₀, hC₀_comp, hC₀⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hfin_tight n₀) ε hε
    refine ⟨K k₀ ∪ C₀, (hK k₀).union hC₀_comp, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n < n₀
    · exact (measure_mono (compl_subset_compl.mpr subset_union_right)).trans
        (hC₀ _ ⟨n, hn, rfl⟩)
    · have hle_real : (P n : Measure M).real (K k₀)ᶜ ≤ η := (hn₀ n (not_lt.mp hn)).le
      have hle_enn : (P n : Measure M) (K k₀)ᶜ ≤ ε := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (P n : Measure M) (K k₀)ᶜ),
          ← ENNReal.ofReal_toReal hε_top]
        exact ENNReal.ofReal_le_ofReal hle_real
      exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans hle_enn

/-- Two Borel probability measures on a Polish metric space that agree on a compact-uniformly dense
family of `1`-bounded `1`-Lipschitz functions are equal. -/
private lemma probabilityMeasure_eq_of_forall_integral_eq
    {𝒜 : Set (M → ℝ)}
    (h𝒜_lip : ∀ g ∈ 𝒜, (∀ x : M, |g x| ≤ 1) ∧ LipschitzWith 1 g)
    (h𝒜_approx : ∀ ⦃C : Set M⦄, IsCompact C → ∀ ⦃f : M → ℝ⦄,
      (∀ x : M, |f x| ≤ 1) → LipschitzWith 1 f → ∀ ⦃δ : ℝ⦄, 0 < δ →
      ∃ g ∈ 𝒜, ∀ x ∈ C, |f x - g x| ≤ δ)
    {Q₁ Q₂ : ProbabilityMeasure M}
    (heq : ∀ g ∈ 𝒜, ∫ x, g x ∂(Q₁ : Measure M) = ∫ x, g x ∂(Q₂ : Measure M)) :
    Q₁ = Q₂ := by
  have h1lip_eq : ∀ f : M → ℝ, (∀ x : M, |f x| ≤ 1) → LipschitzWith 1 f →
      ∫ x, f x ∂(Q₁ : Measure M) = ∫ x, f x ∂(Q₂ : Measure M) := fun f hf_bdd hf_lip ↦ by
    apply eq_of_forall_dist_le
    intro ε hε
    have hpair_tight : IsTightMeasureSet ({(Q₁ : Measure M)} ∪ {(Q₂ : Measure M)}) :=
      isTightMeasureSet_singleton.union isTightMeasureSet_singleton
    obtain ⟨C, hC_comp, hC_tail⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hpair_tight
        (ENNReal.ofReal (ε / 6)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨g, hg_mem, hg_approx⟩ := h𝒜_approx hC_comp hf_bdd hf_lip (by positivity : 0 < ε / 6)
    have hQ₁_tail : (Q₁ : Measure M).real Cᶜ ≤ ε / 6 := by
      have h1 := hC_tail (Q₁ : Measure M) (mem_union_left _ (mem_singleton _))
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hQ₂_tail : (Q₂ : Measure M).real Cᶜ ≤ ε / 6 := by
      have h1 := hC_tail (Q₂ : Measure M) (mem_union_right _ (mem_singleton _))
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h2
    have hd₁ := abs_integral_sub_le_of_approx_on hC_comp.isClosed.measurableSet
      hf_lip.continuous (h𝒜_lip g hg_mem).2.continuous
      hf_bdd (h𝒜_lip g hg_mem).1 (by positivity) hg_approx (μ := (Q₁ : Measure M))
    have hd₂ := abs_integral_sub_le_of_approx_on hC_comp.isClosed.measurableSet
      hf_lip.continuous (h𝒜_lip g hg_mem).2.continuous
      hf_bdd (h𝒜_lip g hg_mem).1 (by positivity) hg_approx (μ := (Q₂ : Measure M))
    rw [Real.dist_eq]
    have hg_eq := heq g hg_mem
    have htri : |∫ x, f x ∂(Q₁ : Measure M) - ∫ x, f x ∂(Q₂ : Measure M)| ≤
        |∫ x, f x ∂(Q₁ : Measure M) - ∫ x, g x ∂(Q₁ : Measure M)| +
          |∫ x, f x ∂(Q₂ : Measure M) - ∫ x, g x ∂(Q₂ : Measure M)| := by
      rw [hg_eq]
      exact (abs_sub_le (∫ x, f x ∂(Q₁ : Measure M))
        (∫ x, g x ∂(Q₂ : Measure M)) (∫ x, f x ∂(Q₂ : Measure M))).trans
        (by rw [abs_sub_comm (∫ x, g x ∂(Q₂ : Measure M))])
    linarith
  have htend : Tendsto (fun _ : ℕ ↦ Q₁) atTop (𝓝 Q₂) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f ⟨B, hB⟩ ⟨L, hL⟩
    rcases isEmpty_or_nonempty M with hEmpty | hNonempty
    · have : IsEmpty M := hEmpty
      simp [integral_of_isEmpty]
    · obtain ⟨x₀⟩ := hNonempty
      set R : ℝ := max 1 (max (|f x₀| + max B 0) (L : ℝ))
      have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let fScaled : M → ℝ := fun x ↦ f x / R
      have hfS_bdd : ∀ x : M, |fScaled x| ≤ 1 := fun x ↦ by
        have hfx : |f x| ≤ |f x₀| + max B 0 := by
          have hd : |f x - f x₀| ≤ max B 0 := by
            have := hB x x₀
            rw [Real.dist_eq] at this
            exact this.trans (le_max_left B 0)
          calc
            |f x| = |(f x - f x₀) + f x₀| := by ring_nf
            _ ≤ |f x - f x₀| + |f x₀| := abs_add_le _ _
            _ ≤ |f x₀| + max B 0 := by linarith
        have hfxR : |f x| ≤ R := hfx.trans ((le_max_left _ _).trans (le_max_right _ _))
        simpa [fScaled, abs_div, abs_of_pos hR_pos] using (div_le_one hR_pos).mpr hfxR
      have hfS_lip : LipschitzWith 1 fScaled := by
        refine LipschitzWith.mk_one fun x y ↦ ?_
        rw [Real.dist_eq]
        have hsub : f x / R - f y / R = (f x - f y) / R := (sub_div _ _ _).symm
        rw [hsub, abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
        have hLR : (L : ℝ) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
        have hLxy : |f x - f y| ≤ (L : ℝ) * dist x y := by
          simpa [Real.dist_eq] using hL.dist_le_mul x y
        exact hLxy.trans ((mul_le_mul_of_nonneg_right hLR dist_nonneg).trans_eq (mul_comm _ _))
      have heq_scaled := h1lip_eq fScaled hfS_bdd hfS_lip
      have hresc : ∀ μ : Measure M, ∫ x, f x ∂μ = R * ∫ x, fScaled x ∂μ := fun μ ↦ by
        have hpt : f = fun x ↦ R * fScaled x := by
          ext x
          exact (mul_div_cancel₀ (f x) hR_pos.ne').symm
        conv_lhs => rw [hpt]
        exact integral_const_mul R fScaled
      rw [hresc (Q₁ : Measure M), hresc (Q₂ : Measure M), heq_scaled]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds htend

variable (M) in
/-- Universal countable bounded-Lipschitz criterion on a Polish metric space `M`: there exists a
countable family `𝒜` of `1`-bounded `1`-Lipschitz functions `M → ℝ`, depending only on `M`, that
separates Borel probability measures and characterizes weak convergence of every tight sequence
`P : ℕ → ProbabilityMeasure M`. -/
theorem exists_universal_countable_boundedLipschitz :
    ∃ 𝒜 : Set (M → ℝ),
      𝒜.Countable ∧
      (∀ f ∈ 𝒜, (∀ x : M, |f x| ≤ 1) ∧ LipschitzWith 1 f) ∧
      (∀ Q₁ Q₂ : ProbabilityMeasure M,
        (∀ f ∈ 𝒜, ∫ x, f x ∂(Q₁ : Measure M) = ∫ x, f x ∂(Q₂ : Measure M)) → Q₁ = Q₂) ∧
      (∀ P : ℕ → ProbabilityMeasure M,
        IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) →
        ((∀ f ∈ 𝒜, ∃ c : ℝ,
            Filter.Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M)) Filter.atTop (nhds c)) →
          ∃! Q : ProbabilityMeasure M, Filter.Tendsto P Filter.atTop (nhds Q)) ∧
        (∀ Q : ProbabilityMeasure M,
          Filter.Tendsto P Filter.atTop (nhds Q) ↔
            ∀ f ∈ 𝒜, Filter.Tendsto
              (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M))
              Filter.atTop (nhds (∫ x, f x ∂(Q : Measure M))))) := by
  obtain ⟨𝒜, hcount, hlip, happrox⟩ := exists_countable_net_uniform_on_compacts (M := M)
  have huniq : ∀ Q₁ Q₂ : ProbabilityMeasure M,
      (∀ f ∈ 𝒜, ∫ x, f x ∂(Q₁ : Measure M) = ∫ x, f x ∂(Q₂ : Measure M)) → Q₁ = Q₂ :=
    fun Q₁ Q₂ h ↦ probabilityMeasure_eq_of_forall_integral_eq hlip happrox h
  have hforward : ∀ {P' : ℕ → ProbabilityMeasure M} {Q : ProbabilityMeasure M},
      Tendsto P' atTop (𝓝 Q) → ∀ f ∈ 𝒜,
        Tendsto (fun i : ℕ ↦ ∫ x, f x ∂(P' i : Measure M)) atTop
          (𝓝 (∫ x, f x ∂(Q : Measure M))) := by
    intro P' Q hPQ f hf
    refine tendsto_iff_forall_lipschitz_integral_tendsto.mp hPQ f ⟨2, fun x y ↦ ?_⟩
      ⟨1, (hlip f hf).2⟩
    rw [Real.dist_eq]
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add ((hlip f hf).1 x) ((hlip f hf).1 y)
      _ = 2 := by norm_num
  refine ⟨𝒜, hcount, hlip, huniq, fun P hTight ↦ ?_⟩
  have hmain : (∀ f ∈ 𝒜, ∃ c : ℝ,
      Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M)) atTop (𝓝 c)) →
      ∃! Q : ProbabilityMeasure M, Tendsto P atTop (𝓝 Q) := by
    intro hconv
    have hTightSet : IsTightMeasureSet
        {((μ : ProbabilityMeasure M) : Measure M) | μ ∈ Set.range P} := by
      refine hTight.subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    have hcomp : IsCompact (closure (Set.range P)) :=
      isCompact_closure_of_isTightMeasureSet hTightSet
    obtain ⟨Q, _, φ, hφ, hPφ⟩ :=
      hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
    have hPQ : Tendsto P atTop (𝓝 Q) := by
      by_contra hnot
      obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
      obtain ⟨ψ, hψ, hnotU⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨Q'', _, θ, hθ, hPψθ⟩ :=
        hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self (ψ k))
      have hQ''_eq : Q'' = Q := by
        refine huniq Q'' Q fun f hf ↦ ?_
        obtain ⟨c, hc⟩ := hconv f hf
        have hc₁ := hforward hPψθ f hf
        have hc₂ : Tendsto (fun k : ℕ ↦ ∫ x, f x ∂(P (ψ (θ k)) : Measure M)) atTop (𝓝 c) :=
          hc.comp (hψ.comp hθ).tendsto_atTop
        have hc₃ := hforward hPφ f hf
        have hc₄ : Tendsto (fun k : ℕ ↦ ∫ x, f x ∂(P (φ k) : Measure M)) atTop (𝓝 c) :=
          hc.comp hφ.tendsto_atTop
        exact (tendsto_nhds_unique hc₁ hc₂).trans (tendsto_nhds_unique hc₄ hc₃)
      rw [hQ''_eq] at hPψθ
      obtain ⟨k, hk⟩ := (hPψθ.eventually hU).exists
      exact hnotU (θ k) hk
    exact ⟨Q, hPQ, fun Q' hPQ' ↦ tendsto_nhds_unique hPQ' hPQ⟩
  refine ⟨hmain, fun Q ↦ ⟨fun hPQ ↦ hforward hPQ, fun hQ_int ↦ ?_⟩⟩
  obtain ⟨Q', hPQ', _⟩ := hmain fun f hf ↦ ⟨∫ x, f x ∂(Q : Measure M), hQ_int f hf⟩
  have hQ'_eq : Q' = Q := huniq Q' Q fun f hf ↦
    tendsto_nhds_unique (hforward hPQ' f hf) (hQ_int f hf)
  exact hQ'_eq ▸ hPQ'

/-- Countable bounded-Lipschitz convergence criterion relative to a sequence of compact sets
`K : ℕ → Set M` on a Polish metric space `M`: there exists a countable family `𝒜` of `1`-bounded
`1`-Lipschitz functions `M → ℝ` separating Borel probability measures such that for every sequence
`P : ℕ → ProbabilityMeasure M` satisfying `lim_{k → ∞} liminf_{n → ∞} P_n(K_k) = 1`, existence of
`lim_{n → ∞} ∫ f dP_n` for all `f ∈ 𝒜` yields weak convergence of `P` to a unique probability
measure `Q` characterized by `∫ f dQ = lim_{n → ∞} ∫ f dP_n` for all `f ∈ 𝒜`. -/
theorem exists_countable_boundedLipschitz_convergence_criterion
    {K : ℕ → Set M} (hK : ∀ k : ℕ, IsCompact (K k)) :
    ∃ 𝒜 : Set (M → ℝ),
      𝒜.Countable ∧
      (∀ f ∈ 𝒜, (∀ x : M, |f x| ≤ 1) ∧ LipschitzWith 1 f) ∧
      (∀ Q₁ Q₂ : ProbabilityMeasure M,
        (∀ f ∈ 𝒜, ∫ x, f x ∂(Q₁ : Measure M) = ∫ x, f x ∂(Q₂ : Measure M)) → Q₁ = Q₂) ∧
      (∀ P : ℕ → ProbabilityMeasure M,
        Filter.Tendsto
          (fun k : ℕ ↦ Filter.liminf (fun n : ℕ ↦ (P n : Measure M).real (K k)) Filter.atTop)
          Filter.atTop (nhds 1) →
        ((∀ f ∈ 𝒜, ∃ c : ℝ,
            Filter.Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M)) Filter.atTop (nhds c)) →
          ∃! Q : ProbabilityMeasure M, Filter.Tendsto P Filter.atTop (nhds Q)) ∧
        (∀ Q : ProbabilityMeasure M,
          Filter.Tendsto P Filter.atTop (nhds Q) ↔
            ∀ f ∈ 𝒜, Filter.Tendsto
              (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M))
              Filter.atTop (nhds (∫ x, f x ∂(Q : Measure M))))) := by
  obtain ⟨𝒜, hcount, hlip, huniq, htight_conv⟩ := exists_universal_countable_boundedLipschitz M
  refine ⟨𝒜, hcount, hlip, huniq, fun P hlim ↦ ?_⟩
  exact htight_conv P (isTightMeasureSet_range_of_tendsto_liminf_isCompact hK hlim)

variable (M) in
/-- Unconditional weak-convergence equivalence on a Polish metric space `M`: there exists a
countable family `𝒜` of `1`-bounded `1`-Lipschitz functions `M → ℝ` such that a sequence
`P : ℕ → ProbabilityMeasure M` converges weakly to `Q : ProbabilityMeasure M` if and only if `{P_n}`
is tight and `∫ f dP_n → ∫ f dQ` for every `f ∈ 𝒜`. -/
theorem exists_countable_boundedLipschitz_tendsto_iff :
    ∃ 𝒜 : Set (M → ℝ),
      𝒜.Countable ∧
      (∀ f ∈ 𝒜, (∀ x : M, |f x| ≤ 1) ∧ LipschitzWith 1 f) ∧
      ∀ (P : ℕ → ProbabilityMeasure M) (Q : ProbabilityMeasure M),
        Filter.Tendsto P Filter.atTop (nhds Q) ↔
          IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) ∧
            ∀ f ∈ 𝒜, Filter.Tendsto
              (fun n : ℕ ↦ ∫ x, f x ∂(P n : Measure M))
              Filter.atTop (nhds (∫ x, f x ∂(Q : Measure M))) := by
  obtain ⟨𝒜, hcount, hlip, _, htight_conv⟩ := exists_universal_countable_boundedLipschitz M
  refine ⟨𝒜, hcount, hlip, fun P Q ↦ ?_⟩
  constructor
  · intro hPQ
    have hTight : IsTightMeasureSet (Set.range (fun n : ℕ ↦ (P n : Measure M))) :=
      TauCeti.isTightMeasureSet_range_of_tendsto hPQ
    exact ⟨hTight, (htight_conv P hTight).2 Q |>.mp hPQ⟩
  · rintro ⟨hTight, hInt⟩
    exact (htight_conv P hTight).2 Q |>.mpr hInt

end ConvergenceCriterion

/-! ### Concrete Non-Vacuity Verification on `ℝ` -/

section RealNonVacuity

private noncomputable def diracInvSucc (n : ℕ) : ProbabilityMeasure ℝ :=
  (Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1))).toProbabilityMeasure

private lemma real_diracInvSucc_mem_Icc (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc (-(k : ℝ)) (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
  exact ⟨by linarith [div_nonneg zero_le_one hpos.le], hle1.trans hk1⟩

private lemma tendsto_liminf_diracInvSucc_Icc :
    Tendsto
      (fun k : ℕ ↦ liminf
        (fun n : ℕ ↦ (diracInvSucc n : Measure ℝ).real (Set.Icc (-(k : ℝ)) (k : ℝ))) atTop)
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hconst : (fun n : ℕ ↦ (diracInvSucc n : Measure ℝ).real (Set.Icc (-(k : ℝ)) (k : ℝ))) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext n
    change (Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1)) (Set.Icc (-(k : ℝ)) (k : ℝ))).toReal = 1
    rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet,
      Set.indicator_of_mem (real_diracInvSucc_mem_Icc n hk) 1]
    simp
  rw [hconst, liminf_const]

/-- Concrete non-vacuity check on `M = ℝ` for `isTightMeasureSet_of_doubleIndex`: the sequence of
Dirac probability measures at `1 / (n + 1)` satisfies all hypotheses of the doubly-indexed closed
exhaustion criterion with `F r k = [-(k + r - 1), k + r - 1]` for `r ≥ 1`, hence is tight. -/
theorem isTightMeasureSet_real_dirac_inv_succ :
    IsTightMeasureSet
      (Set.range (fun n : ℕ ↦
        ((Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1))).toProbabilityMeasure : Measure ℝ))) := by
  let F : ℕ → ℕ → Set ℝ := fun r k ↦ Set.Icc (-(k : ℝ) - ((r - 1 : ℕ) : ℝ))
    ((k : ℝ) + ((r - 1 : ℕ) : ℝ))
  refine isTightMeasureSet_of_doubleIndex (F := F) (P := diracInvSucc)
    (fun _ _ _ ↦ isClosed_Icc)
    (fun r _ a b hab ↦ ?_)
    (fun r _ ↦ ?_)
    (fun kSeq ↦ ?_)
    (fun r _ ↦ ?_)
  · have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge |x|
    refine ⟨k, ?_, ?_⟩
    · linarith [(abs_le.mp hk).1, Nat.cast_nonneg (α := ℝ) (r - 1)]
    · linarith [(abs_le.mp hk).2, Nat.cast_nonneg (α := ℝ) (r - 1)]
  · refine IsCompact.of_isClosed_subset
      (isCompact_Icc (a := -(kSeq 1 : ℝ) - ((1 - 1 : ℕ) : ℝ))
        (b := (kSeq 1 : ℝ) + ((1 - 1 : ℕ) : ℝ)))
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_Icc) ?_
    intro x hx
    exact mem_iInter₂.mp hx 1 le_rfl
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hconst : (fun n : ℕ ↦ (diracInvSucc n : Measure ℝ).real (F r k)) =
        fun _ : ℕ ↦ (1 : ℝ) := by
      ext n
      have hmem : (1 : ℝ) / ((n : ℝ) + 1) ∈ F r k := by
        have hbase := real_diracInvSucc_mem_Icc n hk
        exact ⟨by linarith [hbase.1, Nat.cast_nonneg (α := ℝ) (r - 1)],
          by linarith [hbase.2, Nat.cast_nonneg (α := ℝ) (r - 1)]⟩
      change (Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1)) (F r k)).toReal = 1
      rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet, Set.indicator_of_mem hmem 1]
      simp
    rw [hconst, liminf_const]

/-- Concrete non-vacuity check on `M = ℝ` for
`exists_countable_boundedLipschitz_convergence_criterion`: the non-constant sequence of Dirac
probability measures at `1 / (n + 1)` satisfies the compact-exhaustion and countable
bounded-Lipschitz integral convergence hypotheses and converges weakly to a unique limiting
probability measure. -/
theorem existsUnique_tendsto_real_dirac_inv_succ :
    ∃! Q : ProbabilityMeasure ℝ,
      Filter.Tendsto
        (fun n : ℕ ↦ (Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1))).toProbabilityMeasure)
        Filter.atTop (nhds Q) := by
  obtain ⟨𝒜, _, hlip, _, hconv⟩ :=
    exists_countable_boundedLipschitz_convergence_criterion
      (M := ℝ) (K := fun k : ℕ ↦ Set.Icc (-(k : ℝ)) (k : ℝ)) (fun _ ↦ isCompact_Icc)
  refine (hconv diracInvSucc tendsto_liminf_diracInvSucc_Icc).1 fun f hf ↦ ⟨f 0, ?_⟩
  have hpt : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont := ((hlip f hf).2.continuous.tendsto 0).comp hpt
  refine hcont.congr fun n ↦ ?_
  symm
  change ∫ x, f x ∂Measure.dirac ((1 : ℝ) / ((n : ℝ) + 1)) = f ((1 : ℝ) / ((n : ℝ) + 1))
  exact integral_dirac _ _

end RealNonVacuity

end Papers.arxiv_1709_10506
