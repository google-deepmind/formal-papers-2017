module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1702_06301.Basic
public import Papers.arxiv_1702_06301.DiscreteAtoms
public import Papers.arxiv_1702_06301.FiniteAtomsGtN
public import Papers.arxiv_1702_06301.HyperplanePartition
public import Papers.arxiv_1702_06301.NonAtomic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Repulsive Multi-Marginal Optimal Transport: Countably Many Atoms

This module formalizes Section 6 ("Marginals with countably many atoms") of Ugo Bindini,
*Marginals with finite repulsive cost* (`arXiv:1702.06301v5`).

Given a Borel probability measure $\rho = \sigma + \sum_{j=1}^\infty b_j \delta_{x_j}$ on
$\mathbb{R}^d$ ($d \ge 1$) with countably many distinct atoms and concentration $\mu(\rho) < 1/N$,
we partition $\mathbb{R}^d = E_2 \sqcup \dotsb \sqcup E_{N+1}$ so that each $x_j$
($2 \le j \le N + 1$) lies in $\mathring{E}_j$ and no atom lies on $\partial E_j$, couple the
far-tail atoms in each $A_j = \{i \in \mathbb{N} \mid x_i \in E_j\}$ against the remaining
$N - 1$ distinguished atoms $x_2, \dots, \hat{x}_j, \dots, x_{N+1}$ via symmetrized product plans
$P_j$, and apply the finite-atom construction to the remaining finitely supported atomic weights
$\tilde{b}_i$ together with $\sigma$.

## Main declarations

* `exists_atom_separating_partition`: Lemma 6.1, measurable partition of
  `ℝ^d` into `N` pieces separating the atoms `x 1, ..., x N` into their interiors while avoiding
  all sequence atoms on their boundaries.
* `exists_countable_tail_symmetric_plan`: tail symmetrized product transport plan `P_∞` supported
  outside `offDiagonalRegion N d α_∞` (`α_∞ > 0`) absorbing the tail atomic mass above thresholds
  `n : Fin N → ℕ`.
* `exists_symmetric_plan_of_countable_atoms`: finiteness of `symMultiTransportCost` for every
  repulsive modulus `ω` when `ρ = σ + ∑' j, ENNReal.ofReal (b j) • Measure.dirac (x j)` has
  countably infinitely many atoms and `concentration ρ < (N : ℝ≥0∞)⁻¹`.

## Source correspondence

`arXiv:1702.06301v5`, Section 6 ("Marginals with countably many atoms"):
* Lemma 6.1: `exists_atom_separating_partition`.
* Tail coupling (Equation (12)) and residual finite-atom reduction:
  `exists_countable_tail_symmetric_plan`, `exists_symmetric_plan_of_countable_atoms`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1702_06301

/-! ### Lemma 6.1: Atom-separating partition of `ℝ^d` -/

private lemma frontier_ball_subset_sphere_aux {X : Type*} [PseudoMetricSpace X]
    (c : X) (r : ℝ) :
    frontier (Metric.ball c r) ⊆ Metric.sphere c r := by
  calc
    frontier (Metric.ball c r) = closure (Metric.ball c r) \ interior (Metric.ball c r) := rfl
    _ ⊆ Metric.closedBall c r \ Metric.ball c r :=
          Set.sdiff_subset_sdiff Metric.closure_ball_subset_closedBall
            (Metric.isOpen_ball.interior_eq.symm.subset)
    _ = Metric.sphere c r := Metric.closedBall_sdiff_ball

private lemma frontier_biUnion_finset_subset {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (E : ι → Set X) :
    frontier (⋃ i ∈ s, E i) ⊆ ⋃ i ∈ s, frontier (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      simp only [Finset.set_biUnion_insert]
      exact (frontier_union_subset (E a) (⋃ i ∈ s, E i)).trans
        ((Set.union_subset_union Set.inter_subset_left Set.inter_subset_right).trans
          (Set.union_subset_union_right (frontier (E a)) ih))

private lemma exists_radius_avoiding_seq {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) r, ∀ i : ℕ, f i ≠ t := by
  by_contra hnot
  push Not at hnot
  have hsub : Set.Ioo (0 : ℝ) r ⊆ Set.range f := by
    intro t ht
    obtain ⟨i, hi⟩ := hnot t ht
    exact ⟨i, hi⟩
  have hcnt_ioo : (Set.Ioo (0 : ℝ) r).Countable := (Set.countable_range f).mono hsub
  have : Countable (Set.Ioo (0 : ℝ) r) := hcnt_ioo.to_subtype
  let g : ℝ → ℝ := fun y ↦ r / 2 + (r / 4) * (y / (1 + |y|))
  have hg_maps : ∀ y : ℝ, g y ∈ Set.Ioo (0 : ℝ) r := by
    intro y
    have hden : 0 < 1 + |y| := by positivity
    have habs : |y| < 1 + |y| := by linarith
    have hdiv_lt : y / (1 + |y|) < 1 := by
      rw [div_lt_one hden]
      exact (le_abs_self y).trans_lt habs
    have hdiv_gt : -1 < y / (1 + |y|) := by
      rw [lt_div_iff₀ hden, neg_one_mul]
      linarith [neg_abs_le y]
    simp only [g, Set.mem_Ioo]
    constructor <;> nlinarith
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ heq
    have hq : y₁ / (1 + |y₁|) = y₂ / (1 + |y₂|) := by
      dsimp only [g] at heq
      have hr4 : r / 4 ≠ 0 := by positivity
      exact mul_left_cancel₀ hr4 (by linarith)
    have hd1 : 0 < 1 + |y₁| := by positivity
    have hd2 : 0 < 1 + |y₂| := by positivity
    have hcross : y₁ * (1 + |y₂|) = y₂ * (1 + |y₁|) :=
      (div_eq_div_iff hd1.ne' hd2.ne').mp hq
    rcases le_total 0 y₁ with hy1 | hy1 <;> rcases le_total 0 y₂ with hy2 | hy2
    · rw [abs_of_nonneg hy1, abs_of_nonneg hy2] at hcross
      linarith
    · rw [abs_of_nonneg hy1, abs_of_nonpos hy2] at hcross
      nlinarith
    · rw [abs_of_nonpos hy1, abs_of_nonneg hy2] at hcross
      nlinarith
    · rw [abs_of_nonpos hy1, abs_of_nonpos hy2] at hcross
      linarith
  have : Countable ℝ :=
    Function.Injective.countable (f := fun y : ℝ ↦ (⟨g y, hg_maps y⟩ : Set.Ioo (0 : ℝ) r))
      fun y₁ y₂ h ↦ hg_inj (Subtype.ext_iff.mp h)
  exact Cardinal.not_countable_real Set.countable_univ

/-- Lemma 6.1: for `N ≥ 2`, `d ≥ 1`, and an injective sequence
`x : ℕ → ℝ^d`, there exists a measurable partition `E : Fin N → Set ℝ^d` of `ℝ^d` such that
`x (m.1 + 1) ∈ interior (E m)` for every `m : Fin N` and `x i ∉ frontier (E m)` for every
`m : Fin N` and `i : ℕ`. -/
theorem exists_atom_separating_partition {N d : ℕ} (hN : 2 ≤ N)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x) :
    ∃ E : Fin N → Set (EuclideanSpace ℝ (Fin d)),
      (∀ m : Fin N, MeasurableSet (E m)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ m : Fin N, E m) = Set.univ ∧
      (∀ m : Fin N, x (m.1 + 1) ∈ interior (E m)) ∧
      (∀ m : Fin N, ∀ i : ℕ, x i ∉ frontier (E m)) := by
  classical
  have hmin_pos : ∀ (m : Fin N), 0 < m.1 →
      ∃ d_m > 0, ∀ i ∈ Finset.range (N + 1), i ≠ m.1 + 1 → d_m ≤ dist (x i) (x (m.1 + 1)) := by
    intro m hm
    let S := (Finset.range (N + 1)).erase (m.1 + 1)
    have hne : S.Nonempty := ⟨0, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    refine ⟨S.inf' hne (fun i ↦ dist (x i) (x (m.1 + 1))), ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro i hi
      rw [Finset.mem_erase] at hi
      exact dist_pos.mpr (hx_inj.ne hi.1)
    · intro i hi hne_i
      exact Finset.inf'_le (fun i ↦ dist (x i) (x (m.1 + 1)))
        (Finset.mem_erase.mpr ⟨hne_i, hi⟩)
  let d_sep : (m : Fin N) → 0 < m.1 → ℝ := fun m hm ↦ Classical.choose (hmin_pos m hm)
  have hd_sep_pos : ∀ (m : Fin N) (hm : 0 < m.1), 0 < d_sep m hm :=
    fun m hm ↦ (Classical.choose_spec (hmin_pos m hm)).1
  have hd_sep_le : ∀ (m : Fin N) (hm : 0 < m.1),
      ∀ i ∈ Finset.range (N + 1), i ≠ m.1 + 1 → d_sep m hm ≤ dist (x i) (x (m.1 + 1)) :=
    fun m hm ↦ (Classical.choose_spec (hmin_pos m hm)).2
  have hrad_ex : ∀ (m : Fin N) (hm : 0 < m.1),
      ∃ t ∈ Set.Ioo (0 : ℝ) (d_sep m hm / 2), ∀ i : ℕ, dist (x i) (x (m.1 + 1)) ≠ t :=
    fun m hm ↦ exists_radius_avoiding_seq (half_pos (hd_sep_pos m hm))
      (fun i ↦ dist (x i) (x (m.1 + 1)))
  let rad : (m : Fin N) → 0 < m.1 → ℝ := fun m hm ↦ Classical.choose (hrad_ex m hm)
  have hrad_mem : ∀ (m : Fin N) (hm : 0 < m.1), rad m hm ∈ Set.Ioo (0 : ℝ) (d_sep m hm / 2) :=
    fun m hm ↦ (Classical.choose_spec (hrad_ex m hm)).1
  have hrad_avoid : ∀ (m : Fin N) (hm : 0 < m.1) (i : ℕ),
      dist (x i) (x (m.1 + 1)) ≠ rad m hm :=
    fun m hm ↦ (Classical.choose_spec (hrad_ex m hm)).2
  let rad0 : Fin N → ℝ := fun r ↦ if hr0 : 0 < r.1 then rad r hr0 else 1
  let posIdx : Finset (Fin N) := Finset.univ.filter (fun m : Fin N ↦ 0 < m.1)
  let E : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦
    if 0 < m.1 then Metric.ball (x (m.1 + 1)) (rad0 m)
    else (⋃ r ∈ posIdx, Metric.ball (x (r.1 + 1)) (rad0 r))ᶜ
  have hE_meas : ∀ m : Fin N, MeasurableSet (E m) := by
    intro m
    dsimp only [E]
    split_ifs with hm
    · exact Metric.isOpen_ball.measurableSet
    · refine MeasurableSet.compl (Finset.measurableSet_biUnion posIdx fun r _ ↦ ?_)
      exact Metric.isOpen_ball.measurableSet
  have hball_disj : ∀ (m₁ m₂ : Fin N), 0 < m₁.1 → 0 < m₂.1 →
      m₁ ≠ m₂ → Disjoint (Metric.ball (x (m₁.1 + 1)) (rad0 m₁))
        (Metric.ball (x (m₂.1 + 1)) (rad0 m₂)) := by
    intro m₁ m₂ hm₁ hm₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rw [Metric.mem_ball] at hz₁ hz₂
    have hrad1_eq : rad0 m₁ = rad m₁ hm₁ := dite_eq_left hm₁
    have hrad2_eq : rad0 m₂ = rad m₂ hm₂ := dite_eq_left hm₂
    rw [hrad1_eq] at hz₁
    rw [hrad2_eq] at hz₂
    have hne_val : m₁.1 + 1 ≠ m₂.1 + 1 := fun h ↦ hne (Fin.ext (by omega))
    have hd1 : d_sep m₁ hm₁ ≤ dist (x (m₂.1 + 1)) (x (m₁.1 + 1)) :=
      hd_sep_le m₁ hm₁ (m₂.1 + 1) (Finset.mem_range.mpr (by omega)) hne_val.symm
    have hd2 : d_sep m₂ hm₂ ≤ dist (x (m₁.1 + 1)) (x (m₂.1 + 1)) :=
      hd_sep_le m₂ hm₂ (m₁.1 + 1) (Finset.mem_range.mpr (by omega)) hne_val
    have hr1 : rad m₁ hm₁ < d_sep m₁ hm₁ / 2 := (hrad_mem m₁ hm₁).2
    have hr2 : rad m₂ hm₂ < d_sep m₂ hm₂ / 2 := (hrad_mem m₂ hm₂).2
    have htri : dist (x (m₁.1 + 1)) (x (m₂.1 + 1)) ≤
        dist z (x (m₁.1 + 1)) + dist z (x (m₂.1 + 1)) := dist_triangle_left _ _ _
    rw [dist_comm] at hd1
    linarith
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m₁ m₂ hne
    change Disjoint (E m₁) (E m₂)
    dsimp only [E]
    split_ifs with hm₁ hm₂ hm₂
    · exact hball_disj m₁ m₂ hm₁ hm₂ hne
    · rw [Set.disjoint_left]
      intro z hz₁ hz₂
      apply hz₂
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, hm₁⟩) hz₁
    · rw [Set.disjoint_right]
      intro z hz₂ hz₁
      apply hz₁
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, hm₂⟩) hz₂
    · exfalso
      apply hne
      ext
      omega
  have hE_union : (⋃ m : Fin N, E m) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hex : ∃ r ∈ posIdx, z ∈ Metric.ball (x (r.1 + 1)) (rad0 r)
    · rcases hex with ⟨r, hr, hzr⟩
      have hr0 : 0 < r.1 := (Finset.mem_filter.mp hr).2
      refine ⟨r, ?_⟩
      dsimp only [E]
      rw [ite_eq_left hr0]
      exact hzr
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [E]
      rw [ite_eq_right (show ¬ (0 : ℕ) < 0 by omega)]
      simpa [Set.mem_iUnion] using hex
  have hE_int : ∀ m : Fin N, x (m.1 + 1) ∈ interior (E m) := by
    intro m
    dsimp only [E]
    split_ifs with hm
    · rw [Metric.isOpen_ball.interior_eq]
      dsimp only [rad0]
      rw [dite_eq_left hm]
      exact Metric.mem_ball_self (hrad_mem m hm).1
    · have hm0 : m.1 = 0 := by omega
      rw [hm0, Nat.zero_add]
      let C : Set (EuclideanSpace ℝ (Fin d)) :=
        ⋃ r ∈ posIdx, Metric.closedBall (x (r.1 + 1)) (rad0 r)
      have hC_closed : IsClosed C :=
        isClosed_biUnion_finset fun r _ ↦ Metric.isClosed_closedBall
      have hsub : Cᶜ ⊆ (⋃ r ∈ posIdx, Metric.ball (x (r.1 + 1)) (rad0 r))ᶜ := by
        refine compl_subset_compl.mpr (iUnion₂_mono fun r _ ↦ ?_)
        exact Metric.ball_subset_closedBall
      have hx1_notC : x 1 ∈ Cᶜ := by
        simp only [C, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
          Metric.mem_closedBall, not_le]
        intro r hr
        have hr0 : 0 < r.1 := (Finset.mem_filter.mp hr).2
        have hrad_eq : rad0 r = rad r hr0 := dite_eq_left hr0
        rw [hrad_eq]
        have hd : d_sep r hr0 ≤ dist (x 1) (x (r.1 + 1)) :=
          hd_sep_le r hr0 1 (Finset.mem_range.mpr (by omega)) (by omega)
        have hrad_lt : rad r hr0 < d_sep r hr0 / 2 := (hrad_mem r hr0).2
        have hd_pos : 0 < d_sep r hr0 := hd_sep_pos r hr0
        linarith
      exact interior_maximal hsub hC_closed.isOpen_compl hx1_notC
  have hE_front : ∀ m : Fin N, ∀ i : ℕ, x i ∉ frontier (E m) := by
    intro m i hmem
    dsimp only [E] at hmem
    split_ifs at hmem with hm
    · dsimp only [rad0] at hmem
      rw [dite_eq_left hm] at hmem
      have hsphere := frontier_ball_subset_sphere_aux (x (m.1 + 1)) (rad m hm) hmem
      rw [Metric.mem_sphere] at hsphere
      exact hrad_avoid m hm i hsphere
    · rw [frontier_compl] at hmem
      have hsub := frontier_biUnion_finset_subset posIdx
        (fun r : Fin N ↦ Metric.ball (x (r.1 + 1)) (rad0 r)) hmem
      simp only [Set.mem_iUnion, exists_prop] at hsub
      rcases hsub with ⟨r, hr, hfr⟩
      have hr0 : 0 < r.1 := (Finset.mem_filter.mp hr).2
      dsimp only [rad0] at hfr
      rw [dite_eq_left hr0] at hfr
      have hsphere := frontier_ball_subset_sphere_aux (x (r.1 + 1)) (rad r hr0) hfr
      rw [Metric.mem_sphere] at hsphere
      exact hrad_avoid r hr0 i hsphere
  exact ⟨E, hE_meas, hE_disj, hE_union, hE_int, hE_front⟩

/-! ### Tail coupling plan `P_∞` (Section 6, lines 868–905) -/

private lemma finset_sum_measure_apply_cnt {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_tail_threshold_lt {b : ℕ → ℝ} (hb_nonneg : ∀ i, 0 ≤ b i)
    (hb_sum : Summable b) (A : Set ℕ) (M : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, M ≤ n ∧
      (∑' i : ℕ, Set.indicator {i : ℕ | n ≤ i ∧ i ∈ A} b i) < δ := by
  classical
  have htend0 :
      Tendsto (fun n : ℕ ↦ (∑' i : ℕ, b i) - ∑ i ∈ Finset.range n, b i) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∑' i : ℕ, b i)).sub hb_sum.tendsto_sum_tsum_nat
    rwa [sub_self] at hsub
  have htend : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, b (k + n)) atTop (𝓝 0) := by
    refine htend0.congr fun n ↦ ?_
    have hsplit := Summable.sum_add_tsum_nat_add n hb_sum
    linarith
  obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp htend).2 δ hδ).exists
  refine ⟨max n₀ M, le_max_right _ _, ?_⟩
  have hle_shift :
      (∑' i : ℕ, Set.indicator {i : ℕ | max n₀ M ≤ i ∧ i ∈ A} b i) ≤
        ∑' k : ℕ, b (k + n₀) := by
    have h1 :
        (∑' i : ℕ, Set.indicator {i : ℕ | max n₀ M ≤ i ∧ i ∈ A} b i) ≤
          ∑' i : ℕ, if n₀ ≤ i then b i else 0 := by
      refine Summable.tsum_le_tsum (fun i ↦ ?_) ?_ ?_
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          exact h2 ((le_max_left n₀ M).trans h1.1)
        · exact hb_nonneg i
        · exact le_rfl
      · refine hb_sum.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
        · exact Set.indicator_nonneg (fun j _ ↦ hb_nonneg j) i
        · rw [Set.indicator_apply]
          split_ifs <;> [exact le_rfl; exact hb_nonneg i]
      · refine hb_sum.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
        · split_ifs <;> [exact hb_nonneg i; exact le_rfl]
        · split_ifs <;> [exact le_rfl; exact hb_nonneg i]
    have h2 : (∑' i : ℕ, if n₀ ≤ i then b i else 0) = ∑' k : ℕ, b (k + n₀) := by
      have hsplit1 : (∑ i ∈ Finset.range n₀, b i) + ∑' k : ℕ, b (k + n₀) = ∑' i : ℕ, b i :=
        Summable.sum_add_tsum_nat_add n₀ hb_sum
      have hsumm_lt : Summable (fun i : ℕ ↦ if i < n₀ then b i else 0) :=
        hb_sum.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hb_nonneg i; exact le_rfl])
          (fun i ↦ by split_ifs <;> [exact le_rfl; exact hb_nonneg i])
      have hsumm_ge : Summable (fun i : ℕ ↦ if n₀ ≤ i then b i else 0) :=
        hb_sum.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hb_nonneg i; exact le_rfl])
          (fun i ↦ by split_ifs <;> [exact le_rfl; exact hb_nonneg i])
      have hsplit2 :
          (∑' i : ℕ, if i < n₀ then b i else 0) + ∑' i : ℕ, (if n₀ ≤ i then b i else 0) =
            ∑' i : ℕ, b i := by
        rw [← hsumm_lt.tsum_add hsumm_ge]
        refine tsum_congr fun i ↦ ?_
        by_cases hi : i < n₀
        · have hnot : ¬ n₀ ≤ i := by omega
          simp [hi, hnot]
        · have hge : n₀ ≤ i := by omega
          simp [hi, hge]
      have hrange_eq : (∑' i : ℕ, if i < n₀ then b i else 0) = ∑ i ∈ Finset.range n₀, b i := by
        rw [tsum_eq_sum (s := Finset.range n₀)]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ite_eq_left (Finset.mem_range.mp hi)]
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [ite_eq_right hi]
      linarith
    linarith
  exact lt_of_le_of_lt hle_shift hn₀

/-- Construction of the tail transport plan `P_∞ = ∑_{m : Fin N} P_m` (Section 6, lines 868–905)
absorbing the tail atomic mass above thresholds `n m ≥ N + 1` with total tail mass `< η`. -/
theorem exists_countable_tail_symmetric_plan {N d : ℕ} (hN : 2 ≤ N)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : ℕ → ℝ) (hb_pos : ∀ i, 0 < b i) (hb_sum : Summable b)
    (E : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hE_meas : ∀ m : Fin N, MeasurableSet (E m))
    (hE_disj : Pairwise (Disjoint on E))
    (hE_int : ∀ m : Fin N, x (m.1 + 1) ∈ interior (E m))
    {η : ℝ} (hη : 0 < η) :
    ∃ (n : Fin N → ℕ) (P_inf : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α_inf : ℝ),
      (∀ m : Fin N, N + 1 ≤ n m) ∧
      0 < α_inf ∧
      IsFiniteMeasure P_inf ∧
      IsSymmetricMeasure P_inf ∧
      P_inf (offDiagonalRegion N d α_inf) = 0 ∧
      let ε : Fin N → ℝ := fun m ↦ ∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i
      (∀ m : Fin N, 0 ≤ ε m) ∧
      (∑ m : Fin N, ε m < η) ∧
      ∀ j : Fin N, P_inf.map (Function.eval j) =
        (∑ r : Fin N,
          (∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) +
        ∑ m : Fin N, Measure.sum fun i : ℕ ↦
          Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m}
            (fun i ↦ ENNReal.ofReal (b i) • Measure.dirac (x i)) i := by
  classical
  have hN_ne : NeZero N := ⟨by omega⟩
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hball_sub : ∀ (m r : Fin N), m ≠ r →
      ∃ δ > 0, ∀ z ∈ E m, δ ≤ dist z (x (r.1 + 1)) := by
    intro m r hmr
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x (r.1 + 1)) (hE_int r)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem_int : z ∈ interior (E r) := hball (Metric.mem_ball.mpr hlt)
    exact Set.disjoint_left.mp (hE_disj hmr) hz (interior_subset hmem_int)
  let δ_mr : Fin N → Fin N → ℝ := fun m r ↦
    if hmr : m ≠ r then Classical.choose (hball_sub m r hmr) else 1
  have hδ_mr_pos : ∀ m r : Fin N, 0 < δ_mr m r := by
    intro m r
    dsimp only [δ_mr]
    split_ifs with hmr
    · exact (Classical.choose_spec (hball_sub m r hmr)).1
    · exact zero_lt_one
  have hδ_mr_le : ∀ {m r : Fin N} (hmr : m ≠ r) {z : EuclideanSpace ℝ (Fin d)},
      z ∈ E m → δ_mr m r ≤ dist z (x (r.1 + 1)) := by
    intro m r hmr z hz
    dsimp only [δ_mr]
    rw [dite_eq_left hmr]
    exact (Classical.choose_spec (hball_sub m r hmr)).2 z hz
  let δ_atoms : Fin N → Fin N → ℝ := fun r₁ r₂ ↦
    if hr : r₁ ≠ r₂ then dist (x (r₁.1 + 1)) (x (r₂.1 + 1)) else 1
  have hδ_atoms_pos : ∀ r₁ r₂ : Fin N, 0 < δ_atoms r₁ r₂ := by
    intro r₁ r₂
    dsimp only [δ_atoms]
    split_ifs with hr
    · exact dist_pos.mpr (hx_inj.ne (by intro h; apply hr; ext; omega))
    · exact zero_lt_one
  let allPairs := (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))
  have hall_ne : allPairs.Nonempty := ⟨(⟨0, hN_pos⟩, ⟨0, hN_pos⟩), Finset.mem_univ _⟩
  let α₁ : ℝ := allPairs.inf' hall_ne (fun p ↦ δ_mr p.1 p.2)
  let α₂ : ℝ := allPairs.inf' hall_ne (fun p ↦ δ_atoms p.1 p.2)
  let α_inf : ℝ := min α₁ α₂
  have hα₁_pos : 0 < α₁ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hδ_mr_pos p.1 p.2
  have hα₂_pos : 0 < α₂ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hδ_atoms_pos p.1 p.2
  have hα_pos : 0 < α_inf := lt_min hα₁_pos hα₂_pos
  have hthresh : ∀ m : Fin N, ∃ nm : ℕ, N + 1 ≤ nm ∧
      (∑' i : ℕ, Set.indicator {i : ℕ | nm ≤ i ∧ i ∈ {i : ℕ | x i ∈ E m}} b i) < η / (N : ℝ) :=
    fun m ↦ exists_tail_threshold_lt (fun i ↦ (hb_pos i).le) hb_sum
      {i : ℕ | x i ∈ E m} (N + 1) (div_pos hη hN_real_pos)
  let n : Fin N → ℕ := fun m ↦ Classical.choose (hthresh m)
  have hn_ge : ∀ m : Fin N, N + 1 ≤ n m := fun m ↦ (Classical.choose_spec (hthresh m)).1
  have hn_lt : ∀ m : Fin N,
      (∑' i : ℕ, if n m ≤ i ∧ x i ∈ E m then b i else 0) < η / (N : ℝ) := by
    intro m
    dsimp only [n]
    have h0 := (Classical.choose_spec (hthresh m)).2
    convert h0 using 2
    ext i
    simp [Set.indicator_apply]
  let ε : Fin N → ℝ := fun m ↦ ∑' i : ℕ, if n m ≤ i ∧ x i ∈ E m then b i else 0
  have hε_nonneg : ∀ m : Fin N, 0 ≤ ε m := by
    intro m
    dsimp only [ε]
    refine tsum_nonneg fun i ↦ ?_
    split_ifs
    · exact (hb_pos i).le
    · exact le_rfl
  have hε_sum_lt : ∑ m : Fin N, ε m < η := by
    calc
      ∑ m : Fin N, ε m < ∑ _m : Fin N, (η / (N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩ (fun m _ ↦ hn_lt m)
      _ = (N : ℝ) * (η / (N : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = η := mul_div_cancel₀ η hN_real_pos.ne'
  let ν : Fin N → Measure (EuclideanSpace ℝ (Fin d)) := fun m ↦
    Measure.sum fun i : ℕ ↦
      if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0
  have hν_univ : ∀ m : Fin N, ν m Set.univ = ENNReal.ofReal (ε m) := by
    intro m
    dsimp only [ν, ε]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm :
        (fun i : ℕ ↦ (if n m ≤ i ∧ x i ∈ E m then
          ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) Set.univ) =
        (fun i : ℕ ↦ ENNReal.ofReal (if n m ≤ i ∧ x i ∈ E m then b i else 0)) := by
      ext i
      split_ifs <;> simp
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg]
    · intro i
      split_ifs
      · exact (hb_pos i).le
      · exact le_rfl
    · refine hb_sum.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
      · split_ifs <;> [exact (hb_pos i).le; exact le_rfl]
      · split_ifs <;> [exact le_rfl; exact (hb_pos i).le]
  have hν_fin : ∀ m : Fin N, IsFiniteMeasure (ν m) :=
    fun m ↦ ⟨by rw [hν_univ m]; exact ENNReal.ofReal_lt_top⟩
  have hν_compl : ∀ m : Fin N, ν m (E m)ᶜ = 0 := by
    intro m
    dsimp only [ν]
    rw [Measure.sum_apply _ (hE_meas m).compl]
    have hterm :
        (fun i : ℕ ↦ (if n m ≤ i ∧ x i ∈ E m then
          ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) (E m)ᶜ) = fun _ ↦ 0 := by
      ext i
      split_ifs with h
      · simp [h.2]
      · simp
    rw [hterm, tsum_zero]
  let Q : Fin N → Measure (Fin N → EuclideanSpace ℝ (Fin d)) := fun m ↦
    Measure.pi (fun j : Fin N ↦ if j = m then ν m else Measure.dirac (x (j.1 + 1)))
  have hQ_fin : ∀ m : Fin N, IsFiniteMeasure (Q m) := by
    intro m
    have : ∀ j : Fin N, IsFiniteMeasure (if j = m then ν m else Measure.dirac (x (j.1 + 1))) := by
      intro j
      split_ifs
      · exact hν_fin m
      · infer_instance
    infer_instance
  have hQ_marg_same : ∀ m : Fin N, (Q m).map (Function.eval m) = ν m := by
    intro m
    have : ∀ j : Fin N, SigmaFinite (if j = m then ν m else Measure.dirac (x (j.1 + 1))) := by
      intro j
      split_ifs
      · exact (hν_fin m).toSigmaFinite
      · infer_instance
    rw [Measure.pi_map_eval]
    have hprod :
        (∏ j ∈ Finset.univ.erase m,
          (if j = m then ν m else Measure.dirac (x (j.1 + 1))) Set.univ) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ m := Finset.ne_of_mem_erase hj
      simp [hne]
    simp [hprod]
  have hQ_marg_ne : ∀ {m r : Fin N}, r ≠ m →
      (Q m).map (Function.eval r) = ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1)) := by
    intro m r hrm
    have : ∀ j : Fin N, SigmaFinite (if j = m then ν m else Measure.dirac (x (j.1 + 1))) := by
      intro j
      split_ifs
      · exact (hν_fin m).toSigmaFinite
      · infer_instance
    rw [Measure.pi_map_eval]
    have hprod :
        (∏ j ∈ Finset.univ.erase r,
          (if j = m then ν m else Measure.dirac (x (j.1 + 1))) Set.univ) =
          ENNReal.ofReal (ε m) := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase r) _
        (Finset.mem_erase.mpr ⟨hrm.symm, Finset.mem_univ m⟩)]
      have hother :
          (∏ j ∈ (Finset.univ.erase r).erase m,
            (if j = m then ν m else Measure.dirac (x (j.1 + 1))) Set.univ) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hne : j ≠ m := Finset.ne_of_mem_erase hj
        simp [hne]
      simp [hother, hν_univ m]
    simp [hrm, hprod]
  have hQ_diag : ∀ m : Fin N, Q m (offDiagonalRegion N d α_inf) = 0 := by
    intro m
    let Box : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
      Set.pi Set.univ (fun j : Fin N ↦ if j = m then E m else {x (j.1 + 1)})
    have hbox_compl : Q m Boxᶜ = 0 := by
      have hsub : Boxᶜ ⊆ ⋃ j : Fin N,
          (Function.eval j) ⁻¹' (if j = m then (E m)ᶜ else ({x (j.1 + 1)} : Set _)ᶜ) := by
        intro z hz
        simp only [Box, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
          not_forall, Set.mem_iUnion, Set.mem_preimage] at hz ⊢
        rcases hz with ⟨j, hj⟩
        refine ⟨j, ?_⟩
        split_ifs at hj ⊢ <;> exact hj
      refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
      have hmeas_j : MeasurableSet (if j = m then (E m)ᶜ else ({x (j.1 + 1)} : Set _)ᶜ) := by
        split_ifs
        · exact (hE_meas m).compl
        · exact (measurableSet_singleton _).compl
      rw [← Measure.map_apply (measurable_pi_apply j) hmeas_j]
      by_cases hjm : j = m
      · rw [ite_eq_left hjm, hjm, hQ_marg_same m, hν_compl m]
      · rw [ite_eq_right hjm, hQ_marg_ne hjm]
        simp
    have hdisj : offDiagonalRegion N d α_inf ⊆ Boxᶜ := by
      intro z hz hbox
      rw [mem_offDiagonalRegion_iff] at hz
      rcases hz with ⟨a, c, hac, hlt⟩
      simp only [Box, Set.mem_pi, Set.mem_univ, forall_true_left] at hbox
      have hza := hbox a
      have hzc := hbox c
      have hge : α_inf ≤ dist (z a) (z c) := by
        split_ifs at hza hzc with ham hcm hcm
        · exfalso
          exact hac (ham.trans hcm.symm)
        · rw [Set.mem_singleton_iff] at hzc
          rw [hzc]
          have hle1 : α_inf ≤ δ_mr m c :=
            (min_le_left _ _).trans (Finset.inf'_le (fun p : Fin N × Fin N ↦ δ_mr p.1 p.2)
              (Finset.mem_univ (m, c)))
          exact hle1.trans (hδ_mr_le (Ne.symm hcm) hza)
        · rw [Set.mem_singleton_iff] at hza
          rw [hza, dist_comm]
          have hle1 : α_inf ≤ δ_mr m a :=
            (min_le_left _ _).trans (Finset.inf'_le (fun p : Fin N × Fin N ↦ δ_mr p.1 p.2)
              (Finset.mem_univ (m, a)))
          exact hle1.trans (hδ_mr_le (Ne.symm ham) hzc)
        · rw [Set.mem_singleton_iff] at hza hzc
          rw [hza, hzc]
          have hle2 : α_inf ≤ δ_atoms a c :=
            (min_le_right _ _).trans (Finset.inf'_le (fun p : Fin N × Fin N ↦ δ_atoms p.1 p.2)
              (Finset.mem_univ (a, c)))
          dsimp only [δ_atoms] at hle2
          rwa [dite_eq_left hac] at hle2
      linarith
    exact measure_mono_null hdisj hbox_compl
  let P_m : Fin N → Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ (N : ℝ≥0∞) • symmetrizeMeasure (Q m)
  let P_inf : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := ∑ m : Fin N, P_m m
  have hP_m_fin : ∀ m : Fin N, IsFiniteMeasure (P_m m) := by
    intro m
    have : IsFiniteMeasure (Q m) := hQ_fin m
    refine ⟨?_⟩
    simp only [P_m, smul_apply, symmetrizeMeasure_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (measure_lt_top (Q m) Set.univ)
  have hP_inf_fin : IsFiniteMeasure P_inf := by
    refine ⟨?_⟩
    dsimp only [P_inf]
    rw [finset_sum_measure_apply_cnt]
    exact ENNReal.sum_lt_top.mpr fun m _ ↦ by
      have : IsFiniteMeasure (P_m m) := hP_m_fin m
      exact measure_lt_top (P_m m) Set.univ
  have hP_inf_sym : IsSymmetricMeasure P_inf :=
    IsSymmetricMeasure.finset_sum Finset.univ fun m _ ↦
      (isSymmetricMeasure_symmetrizeMeasure (Q m)).smul _
  have hP_inf_diag : P_inf (offDiagonalRegion N d α_inf) = 0 := by
    dsimp only [P_inf]
    rw [finset_sum_measure_apply_cnt]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    dsimp only [P_m]
    rw [smul_apply, symmetrizeMeasure_measure_of_perm_invariant (Q m)
      (measurableSet_offDiagonalRegion N d α_inf) (preimage_perm_offDiagonalRegion N d α_inf),
      hQ_diag m, smul_zero]
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_netop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hP_inf_marg : ∀ j : Fin N, P_inf.map (Function.eval j) =
      (∑ r : Fin N,
        (∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) +
      ∑ m : Fin N, ν m := by
    intro j
    dsimp only [P_inf]
    have hmap_sum :
        (∑ m : Fin N, P_m m).map (Function.eval j) =
          ∑ m : Fin N, (P_m m).map (Function.eval j) := by
      refine Finset.induction_on Finset.univ (by simp) fun u s hu ih ↦ ?_
      rw [Finset.sum_insert hu, Measure.map_add _ _ (measurable_pi_apply j), ih,
        Finset.sum_insert hu]
    rw [hmap_sum]
    have hterm_m : ∀ m : Fin N, (P_m m).map (Function.eval j) =
        (∑ r ∈ Finset.univ.erase m, ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1))) + ν m := by
      intro m
      dsimp only [P_m]
      rw [Measure.map_smul, map_eval_symmetrizeMeasure (Q m) j, smul_smul,
        ENNReal.mul_inv_cancel hN_ne0 hN_netop, one_smul,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), hQ_marg_same m, add_comm]
      · congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        exact hQ_marg_ne (Finset.ne_of_mem_erase hr)
      · exact (measurable_pi_apply j).aemeasurable
    simp_rw [hterm_m, Finset.sum_add_distrib]
    congr 1
    have hswap :
        (∑ m : Fin N, ∑ r ∈ Finset.univ.erase m,
          ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1))) =
        ∑ r : Fin N, ∑ m ∈ Finset.univ.erase r,
          ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1)) := by
      have hlhs :
          (∑ m : Fin N, ∑ r ∈ Finset.univ.erase m,
            ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1))) =
          ∑ m : Fin N, ∑ r : Fin N,
            if r ≠ m then ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1)) else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext r
        simp
      have hrhs :
          (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r,
            ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1))) =
          ∑ r : Fin N, ∑ m : Fin N,
            if r ≠ m then ENNReal.ofReal (ε m) • Measure.dirac (x (r.1 + 1)) else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext m
        simp [ne_comm]
      rw [hlhs, hrhs, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_smul]
  have hε_ind : ∀ m : Fin N,
      ε m = ∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i := by
    intro m
    dsimp only [ε]
    refine tsum_congr fun i ↦ ?_
    simp [Set.indicator_apply]
  have hε_nonneg' : ∀ m : Fin N,
      0 ≤ ∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i :=
    fun m ↦ hε_ind m ▸ hε_nonneg m
  have hε_sum_lt' :
      ∑ m : Fin N, ∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i < η := by
    convert hε_sum_lt using 1
    refine Finset.sum_congr rfl fun m _ ↦ (hε_ind m).symm
  have hP_inf_marg' : ∀ j : Fin N, P_inf.map (Function.eval j) =
      (∑ r : Fin N,
        (∑ m ∈ Finset.univ.erase r,
          ENNReal.ofReal (∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i)) •
          Measure.dirac (x (r.1 + 1))) +
      ∑ m : Fin N, Measure.sum fun i : ℕ ↦
        Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m}
          (fun i ↦ ENNReal.ofReal (b i) • Measure.dirac (x i)) i := by
    intro j
    convert hP_inf_marg j using 2
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hε_ind m]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [ν]
      congr 1
      ext i
      simp [Set.indicator_apply]
  exact ⟨n, P_inf, α_inf, hn_ge, hα_pos, hP_inf_fin, hP_inf_sym, hP_inf_diag,
    hε_nonneg', hε_sum_lt', hP_inf_marg'⟩

/-! ### Sorting finite weight sequences -/

theorem exists_antitone_perm_fin :
    ∀ (M : ℕ) (w : Fin M → ℝ), ∃ τ : Equiv.Perm (Fin M), Antitone (w ∘ τ)
  | 0, _ => ⟨Equiv.refl _, fun i _ _ ↦ Fin.elim0 i⟩
  | m + 1, w => by
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
      let sw : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
      let w' : Fin m → ℝ := fun r ↦ w (sw r.succ)
      obtain ⟨τ', hτ'_anti⟩ := exists_antitone_perm_fin m w'
      let liftPerm : Equiv.Perm (Fin (m + 1)) :=
        { toFun := Fin.cases 0 (fun r ↦ (τ' r).succ)
          invFun := Fin.cases 0 (fun r ↦ (τ'.symm r).succ)
          left_inv := fun i ↦ by
            refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp
          right_inv := fun i ↦ by
            refine Fin.cases ?_ (fun r ↦ ?_) i <;> simp }
      refine ⟨sw * liftPerm, fun i j hij ↦ ?_⟩
      revert hij
      refine Fin.cases ?_ (fun r₁ ↦ ?_) i <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) j <;> intro hij
      · exact le_rfl
      · simp only [Function.comp_apply, Equiv.Perm.coe_mul, liftPerm, Equiv.coe_fn_mk,
          Fin.cases_zero, Fin.cases_succ]
        exact hi₀_max _ (Finset.mem_univ _)
      · exfalso
        have hlt : 0 < (r₁.succ : ℕ) := Nat.succ_pos r₁.1
        have hle : (r₁.succ : ℕ) ≤ 0 := hij
        omega
      · simp only [Function.comp_apply, Equiv.Perm.coe_mul, liftPerm, Equiv.coe_fn_mk,
          Fin.cases_succ]
        have hle : r₁.1 + 1 ≤ r₂.1 + 1 := hij
        exact hτ'_anti (show r₁ ≤ r₂ by change r₁.1 ≤ r₂.1; omega)

/-! ### Main result of Section 6: Countably many atoms -/

private lemma ennreal_summable (g : ℕ → ℝ≥0∞) : Summable g := CompleteLattice.summable

private lemma ennreal_sum_add_tsum_nat_add (M : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range M, g i) + ∑' k : ℕ, g (k + M) = ∑' i : ℕ, g i := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun K ↦ ?_) (iSup_le fun N ↦ ?_)
  · simp_rw [Nat.add_comm _ M]
    rw [← Finset.sum_range_add]
    exact le_iSup (fun n ↦ ∑ i ∈ Finset.range n, g i) (M + K)
  · rcases le_or_gt N M with hNM | hMN
    · exact le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hNM))
        (le_iSup_of_le 0 (by simp))
    · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_lt hMN
      rw [Nat.add_assoc M K 1, Finset.sum_range_add]
      simp_rw [Nat.add_comm M _]
      exact le_iSup (fun k ↦ (∑ i ∈ Finset.range M, g i) + ∑ j ∈ Finset.range k, g (j + M))
        (K + 1)

private lemma countable_atom_measure_split {N d : ℕ} (hN : 2 ≤ N)
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (b : ℕ → ℝ) (hb_anti : Antitone b)
    (E : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (hE_disj : Pairwise (Disjoint on E)) (hE_union : (⋃ m : Fin N, E m) = Set.univ)
    (n : Fin N → ℕ) (hn_ge : ∀ m : Fin N, N + 1 ≤ n m)
    (ε : Fin N → ℝ) (hε_nonneg : ∀ m : Fin N, 0 ≤ ε m)
    (hε_sum_lt_bN : ∑ m : Fin N, ε m < b N)
    (M : ℕ) (hM_ge : ∀ m : Fin N, max (N + 1) (n m + 1) ≤ M)
    (bTilde : ℕ → ℝ)
    [∀ i : ℕ, Decidable (∃ m : Fin N, n m ≤ i ∧ x i ∈ E m)]
    [∀ (m : Fin N) (i : ℕ), Decidable (n m ≤ i ∧ x i ∈ E m)]
    (hbTilde_def : ∀ i : ℕ, bTilde i =
      if i = 0 then b 0
      else if hi : 1 ≤ i ∧ i ≤ N then b i - ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m
      else if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then 0
      else b i) :
    (Measure.sum fun i : ℕ ↦ ENNReal.ofReal (b i) • Measure.dirac (x i)) =
      (∑ r : Fin N,
        (∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) +
      (∑ m : Fin N, Measure.sum fun i : ℕ ↦
        if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) +
      ∑ i ∈ Finset.range M, ENNReal.ofReal (bTilde i) • Measure.dirac (x i) := by
  classical
  have hN_ne : NeZero N := ⟨by omega⟩
  ext s hs
  simp only [add_apply, finset_sum_measure_apply_cnt, Measure.sum_apply _ hs]
  have hterm_s : ∀ i : ℕ, (ENNReal.ofReal (b i) • Measure.dirac (x i)) s =
      if x i ∈ s then ENNReal.ofReal (b i) else 0 := by
    intro i
    simp [Measure.dirac_apply' _ hs, Set.indicator_apply]
  have htsum_M :
      (∑' i : ℕ, (ENNReal.ofReal (b i) • Measure.dirac (x i)) s) =
        (∑ i ∈ Finset.range M, (ENNReal.ofReal (b i) • Measure.dirac (x i)) s) +
        ∑' k : ℕ, (ENNReal.ofReal (b (k + M)) • Measure.dirac (x (k + M))) s := by
    simp_rw [hterm_s]
    exact (ennreal_sum_add_tsum_nat_add M
      (fun i : ℕ ↦ if x i ∈ s then ENNReal.ofReal (b i) else 0)).symm
  have htail_part :
      (∑ m : Fin N, ∑' i : ℕ,
        (if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s) =
      (∑ i ∈ Finset.range M,
        (if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then
          ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s) +
      ∑' k : ℕ, (ENNReal.ofReal (b (k + M)) • Measure.dirac (x (k + M))) s := by
    have hsum_comm :
        (∑ m : Fin N, ∑' i : ℕ,
          (if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s) =
        ∑' i : ℕ, ∑ m : Fin N,
          (if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          rw [Finset.sum_insert ha, ih,
            ← (ennreal_summable _).tsum_add (ennreal_summable _)]
          refine tsum_congr fun i ↦ ?_
          rw [Finset.sum_insert ha]
    rw [hsum_comm]
    have hpoint :
        (fun i : ℕ ↦ ∑ m : Fin N,
          (if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s) =
        fun i : ℕ ↦ if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then
          (if x i ∈ s then ENNReal.ofReal (b i) else 0) else 0 := by
      ext i
      by_cases hex : ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m
      · rcases hex with ⟨m₀, hnm₀, hxm₀⟩
        rw [ite_eq_left ⟨m₀, hnm₀, hxm₀⟩, Finset.sum_eq_single m₀]
        · rw [ite_eq_left ⟨hnm₀, hxm₀⟩, hterm_s]
        · intro m _ hne
          have hnot : ¬ (n m ≤ i ∧ x i ∈ E m) := fun h ↦
            Set.disjoint_left.mp (hE_disj hne) h.2 hxm₀
          rw [ite_eq_right hnot, FunLike.coe_zero, Pi.zero_apply]
        · intro hnot; exact absurd (Finset.mem_univ m₀) hnot
      · rw [ite_eq_right hex]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : ¬ (n m ≤ i ∧ x i ∈ E m) := fun h ↦ hex ⟨m, h⟩
        rw [ite_eq_right hnot, FunLike.coe_zero, Pi.zero_apply]
    rw [hpoint]
    refine (ennreal_sum_add_tsum_nat_add M
      (fun i : ℕ ↦ if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then
        (if x i ∈ s then ENNReal.ofReal (b i) else 0) else 0)).symm.trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hex : ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m
      · rw [ite_eq_left hex, ite_eq_left hex, hterm_s]
      · rw [ite_eq_right hex, ite_eq_right hex, FunLike.coe_zero, Pi.zero_apply]
    · refine tsum_congr fun k ↦ ?_
      have hx_mem : x (k + M) ∈ ⋃ m : Fin N, E m := hE_union.symm ▸ Set.mem_univ _
      rcases Set.mem_iUnion.mp hx_mem with ⟨m, hxm⟩
      have hnm_le : n m + 1 ≤ M := le_trans (le_max_right _ _) (hM_ge m)
      have hex : ∃ m : Fin N, n m ≤ k + M ∧ x (k + M) ∈ E m := ⟨m, by omega, hxm⟩
      rw [ite_eq_left hex, hterm_s]
  rw [htsum_M, htail_part]
  have hrange_eq :
      (∑ i ∈ Finset.range M, (ENNReal.ofReal (b i) • Measure.dirac (x i)) s) =
      (∑ r : Fin N,
        ((∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) s) +
      (∑ i ∈ Finset.range M,
        (if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then
          ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) s) +
      ∑ i ∈ Finset.range M, (ENNReal.ofReal (bTilde i) • Measure.dirac (x i)) s := by
    have hlift_r :
        (∑ r : Fin N,
          ((∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) s) =
        ∑ i ∈ Finset.range M,
          if hi : 1 ≤ i ∧ i ≤ N then
            ((∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ENNReal.ofReal (ε m)) •
              Measure.dirac (x i)) s
          else 0 := by
      have hconv :
          (∑ i ∈ Finset.range M,
            if hi : 1 ≤ i ∧ i ≤ N then
              ((∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ENNReal.ofReal (ε m)) •
                Measure.dirac (x i)) s
            else 0) =
          ∑ i ∈ Finset.range M,
            if 1 ≤ i ∧ i ≤ N then
              ((∑ m ∈ Finset.univ.erase ⟨(i - 1) % N, Nat.mod_lt _ (by omega)⟩,
                ENNReal.ofReal (ε m)) • Measure.dirac (x i)) s
            else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 1 ≤ i ∧ i ≤ N
        · rw [dite_eq_left hi, ite_eq_left hi]
          have hmod : (i - 1) % N = i - 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod]
        · rw [dite_eq_right hi, ite_eq_right hi]
      rw [hconv, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (i : ℕ) _ ↦
          (⟨(i - 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N)) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        have hval := congrArg Fin.val heq
        dsimp at hval
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · intro r _
        have hM_N : N + 1 ≤ M := le_trans (le_max_left _ _) (hM_ge r)
        refine ⟨r.1 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          ⟨by omega, by omega⟩⟩, ?_⟩
        ext
        dsimp
        rw [Nat.mod_eq_of_lt r.2]
      · intro i hi
        have hiN := (Finset.mem_filter.mp hi).2
        have hmod : (i - 1) % N = i - 1 := Nat.mod_eq_of_lt (by omega)
        have hsub_add : i - 1 + 1 = i := by omega
        simp only [hmod, hsub_add]
    rw [hlift_r, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hnotN : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ N) := by omega
      have hnot_tail : ¬ ∃ m : Fin N, n m ≤ 0 ∧ x 0 ∈ E m := by
        rintro ⟨m, hnm, _⟩
        have := hn_ge m
        omega
      have hb0_tilde : bTilde 0 = b 0 := (hbTilde_def 0).trans (ite_eq_left rfl)
      rw [dite_eq_right hnotN, ite_eq_right hnot_tail, hb0_tilde]
      simp
    · by_cases hiN : 1 ≤ i ∧ i ≤ N
      · have hnot_tail : ¬ ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m := by
          rintro ⟨m, hnm, _⟩
          have := hn_ge m
          omega
        have hbi_tilde :
            bTilde i = b i - ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m :=
          (hbTilde_def i).trans (by rw [ite_eq_right hi0, dite_eq_left hiN])
        rw [dite_eq_left hiN, ite_eq_right hnot_tail, hbi_tilde]
        simp only [FunLike.coe_zero, Pi.zero_apply, add_zero, smul_apply, smul_eq_mul]
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m :=
          Finset.sum_nonneg fun m _ ↦ hε_nonneg m
        have hbi_nonneg : 0 ≤ b i - ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m := by
          have hbN_le : b N ≤ b i := hb_anti hiN.2
          have hle_all :
              (∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m) ≤ ∑ m : Fin N, ε m :=
            Finset.sum_le_univ_sum_of_nonneg hε_nonneg
          linarith
        have hsum_enn :
            (∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ENNReal.ofReal (ε m)) =
              ENNReal.ofReal (∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m) :=
          (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hε_nonneg m).symm
        rw [hsum_enn, ← add_mul, ← ENNReal.ofReal_add hsum_nonneg hbi_nonneg,
          add_sub_cancel]
      · have hbi_tilde : bTilde i = if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then 0 else b i :=
          (hbTilde_def i).trans (by rw [ite_eq_right hi0, dite_eq_right hiN])
        rw [dite_eq_right hiN, hbi_tilde]
        by_cases htail : ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m
        · simp [htail]
        · simp [htail]
  rw [hrange_eq]
  ac_rfl

/-- Main result of Section 6 ("Marginals with countably many atoms"): if `N ≥ 1`, `d ≥ 1`, and a
Borel probability measure `ρ` on `ℝ^d` decomposes as
`ρ = σ + ∑' j : ℕ, ENNReal.ofReal (b j) • Measure.dirac (x j)` with `σ` atomless, `x` injective,
`b` positive, antitone, and summable, and `concentration ρ < (N : ℝ≥0∞)⁻¹`, then
`symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤` for every repulsive modulus `ω`. -/
theorem exists_symmetric_plan_of_countable_atoms {N d : ℕ} [NeZero N] [NeZero d]
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : ℕ → ℝ) (hb_pos : ∀ j, 0 < b j) (hb_anti : Antitone b) (hb_sum : Summable b)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_eq : ρ = σ + Measure.sum fun j : ℕ ↦ ENNReal.ofReal (b j) • Measure.dirac (x j))
    (hconc : concentration ρ < (N : ℝ≥0∞)⁻¹)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ := by
  classical
  have hsum_univ : σ.real Set.univ + ∑' j : ℕ, b j = 1 := by
    have h1 : ρ Set.univ = 1 := measure_univ
    rw [hρ_eq, add_apply, Measure.sum_apply _ MeasurableSet.univ] at h1
    have hterm :
        (fun j : ℕ ↦ (ENNReal.ofReal (b j) • Measure.dirac (x j)) Set.univ) =
          fun j ↦ ENNReal.ofReal (b j) := by
      ext j; simp
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (hb_pos j).le) hb_sum] at h1
    have h1_real := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top σ Set.univ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ (hb_pos j).le), ENNReal.toReal_one] at h1_real
    exact h1_real
  have hb0_le : ENNReal.ofReal (b 0) ≤ ρ {x 0} := by
    rw [hρ_eq, add_apply, Measure.sum_apply _ (measurableSet_singleton _)]
    have hσ0 : σ {x 0} = 0 := measure_singleton _
    rw [hσ0, zero_add]
    have hsumm :
        Summable (fun j : ℕ ↦ (ENNReal.ofReal (b j) • Measure.dirac (x j)) {x 0}) :=
      CompleteLattice.summable
    have hle := hsumm.le_tsum 0 (fun _ _ ↦ zero_le)
    simpa using hle
  have hb0_lt : ENNReal.ofReal (b 0) < (N : ℝ≥0∞)⁻¹ :=
    lt_of_le_of_lt (hb0_le.trans (le_concentration ρ (x 0))) hconc
  have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_ne_top : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN_ne0
  have hb0_real : b 0 < (N : ℝ)⁻¹ := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinv_ne_top).mpr hb0_lt
    rw [ENNReal.toReal_ofReal (hb_pos 0).le, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hlt
    exact hlt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNb0 : (N : ℝ) * b 0 < 1 := by
    calc
      (N : ℝ) * b 0 < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hb0_real hN_pos
      _ = 1 := mul_inv_cancel₀ hN_pos.ne'
  rcases eq_or_lt_of_le (NeZero.one_le (n := N)) with hN1 | hN2
  · subst hN1
    let f1 : EuclideanSpace ℝ (Fin d) → (Fin 1 → EuclideanSpace ℝ (Fin d)) := fun z _ ↦ z
    have hf1_meas : Measurable f1 := measurable_pi_iff.mpr fun _ ↦ measurable_id
    let P : Measure (Fin 1 → EuclideanSpace ℝ (Fin d)) := ρ.map f1
    have hP_prob : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      dsimp only [P]
      rw [Measure.map_apply hf1_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hP_coup : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ) := by
      refine ⟨fun j ↦ ?_⟩
      dsimp only [P]
      rw [Measure.map_map (measurable_pi_apply j) hf1_meas]
      exact Measure.map_id
    have hP_sym : IsSymmetricMeasure P := by
      intro τ
      dsimp only [P]
      rw [Measure.map_map (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i)) hf1_meas]
      rfl
    have hP_off : P (offDiagonalRegion 1 d 1) = 0 := by
      have hemp : offDiagonalRegion 1 d 1 = ∅ := by
        ext z
        simp only [mem_offDiagonalRegion_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro i j hij
        exfalso
        exact hij (Fin.ext (by omega))
      rw [hemp, measure_empty]
    exact lt_of_le_of_lt (symMultiTransportCost_le_of_isSymmetricMeasure hP_coup hP_sym)
      (lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω zero_lt_one hP_off)
  · have hN2' : 2 ≤ N := Nat.succ_le_of_lt hN2
    obtain ⟨E, hE_meas, hE_disj, hE_union, hE_int, _⟩ :=
      exists_atom_separating_partition hN2' x hx_inj
    let η : ℝ := min (b N) (((N : ℝ)⁻¹ - b 0) / (N : ℝ))
    have hη_pos : 0 < η := lt_min (hb_pos N) (div_pos (sub_pos.mpr hb0_real) hN_pos)
    obtain ⟨n, P_inf, α_inf, hn_ge, hα_inf_pos, hP_inf_fin, hP_inf_sym, hP_inf_diag,
      hε_nonneg_raw, hε_sum_lt_raw, hP_inf_marg_raw⟩ :=
      exists_countable_tail_symmetric_plan hN2' x hx_inj b hb_pos hb_sum E hE_meas hE_disj hE_int
        hη_pos
    let ε : Fin N → ℝ := fun m ↦ ∑' i : ℕ, if n m ≤ i ∧ x i ∈ E m then b i else 0
    have hε_eq : ∀ m : Fin N,
        (∑' i : ℕ, Set.indicator {i : ℕ | n m ≤ i ∧ x i ∈ E m} b i) = ε m := by
      intro m
      dsimp only [ε]
      refine tsum_congr fun i ↦ ?_
      simp [Set.indicator_apply]
    have hε_nonneg : ∀ m : Fin N, 0 ≤ ε m := fun m ↦ hε_eq m ▸ hε_nonneg_raw m
    have hε_sum_lt : ∑ m : Fin N, ε m < η := by
      convert hε_sum_lt_raw using 1
      refine Finset.sum_congr rfl fun m _ ↦ (hε_eq m).symm
    have hP_inf_marg : ∀ j : Fin N, P_inf.map (Function.eval j) =
        (∑ r : Fin N,
          (∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) +
        ∑ m : Fin N, Measure.sum fun i : ℕ ↦
          if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0 := by
      intro j
      convert hP_inf_marg_raw j using 2
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only
        rw [hε_eq m]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1
        ext i
        simp [Set.indicator_apply]
    have hε_sum_lt_bN : ∑ m : Fin N, ε m < b N := lt_of_lt_of_le hε_sum_lt (min_le_left _ _)
    have hNε_lt : (N : ℝ) * ∑ m : Fin N, ε m < (N : ℝ)⁻¹ - b 0 := by
      have h1 := lt_of_lt_of_le hε_sum_lt (min_le_right _ _)
      rw [lt_div_iff₀ hN_pos, mul_comm] at h1
      exact h1
    obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = max (N + 1) (Finset.univ.sup n + 1) := ⟨_, rfl⟩
    have hM_ge : ∀ m : Fin N, max (N + 1) (n m + 1) ≤ M := by
      intro m
      have hnm_le : n m ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ m)
      omega
    have hM_pos : 0 < M := by
      have := hM_ge ⟨0, NeZero.pos N⟩
      omega
    obtain ⟨bTilde, hbTilde_def⟩ : ∃ bTilde : ℕ → ℝ, ∀ i : ℕ, bTilde i =
        if i = 0 then b 0
        else if hi : 1 ≤ i ∧ i ≤ N then b i - ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m
        else if ∃ m : Fin N, n m ≤ i ∧ x i ∈ E m then 0
        else b i := ⟨_, fun _ ↦ rfl⟩
    have hbTilde_nonneg : ∀ i : ℕ, 0 ≤ bTilde i := by
      intro i
      rw [hbTilde_def]
      split_ifs with hi0 hiN htail
      · exact (hb_pos 0).le
      · have hle_sum : (∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m) ≤ ∑ m : Fin N, ε m :=
          Finset.sum_le_univ_sum_of_nonneg hε_nonneg
        have hbN_le : b N ≤ b i := hb_anti hiN.2
        linarith
      · exact le_rfl
      · exact (hb_pos i).le
    have hbTilde_le_b0 : ∀ i : ℕ, bTilde i ≤ b 0 := by
      intro i
      rw [hbTilde_def]
      split_ifs with hi0 hiN htail
      · exact le_rfl
      · have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.univ.erase ⟨i - 1, by omega⟩, ε m :=
          Finset.sum_nonneg fun m _ ↦ hε_nonneg m
        have hbi_le : b i ≤ b 0 := hb_anti (Nat.zero_le i)
        linarith
      · exact (hb_pos 0).le
      · exact hb_anti (Nat.zero_le i)
    have h_atom_split :
        (Measure.sum fun i : ℕ ↦ ENNReal.ofReal (b i) • Measure.dirac (x i)) =
          (∑ r : Fin N,
            (∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1))) +
          (∑ m : Fin N, Measure.sum fun i : ℕ ↦
            if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) +
          ∑ i ∈ Finset.range M, ENNReal.ofReal (bTilde i) • Measure.dirac (x i) :=
      countable_atom_measure_split hN2' x b hb_anti E hE_disj hE_union n hn_ge
        ε hε_nonneg hε_sum_lt_bN M hM_ge bTilde hbTilde_def
    obtain ⟨τ_fin, hτ_fin_anti⟩ := exists_antitone_perm_fin M (fun r : Fin M ↦ bTilde r.1)
    let x_fin : Fin M → EuclideanSpace ℝ (Fin d) := fun r ↦ x (τ_fin r).1
    let b_fin : Fin M → ℝ := fun r ↦ bTilde (τ_fin r).1
    have hx_fin_inj : Function.Injective x_fin := by
      intro r₁ r₂ heq
      have hval := hx_inj heq
      exact τ_fin.injective (Fin.ext hval)
    have hb_fin_nonneg : ∀ r : Fin M, 0 ≤ b_fin r := fun r ↦ hbTilde_nonneg (τ_fin r).1
    have hb_fin_anti : Antitone b_fin := hτ_fin_anti
    have hfin_meas_eq :
        (∑ r : Fin M, ENNReal.ofReal (b_fin r) • Measure.dirac (x_fin r)) =
          ∑ i ∈ Finset.range M, ENNReal.ofReal (bTilde i) • Measure.dirac (x i) := by
      calc
        (∑ r : Fin M, ENNReal.ofReal (b_fin r) • Measure.dirac (x_fin r)) =
            ∑ r : Fin M, ENNReal.ofReal (bTilde r.1) • Measure.dirac (x r.1) :=
          Equiv.sum_comp τ_fin (fun r : Fin M ↦ ENNReal.ofReal (bTilde r.1) • Measure.dirac (x r.1))
        _ = ∑ i ∈ Finset.range M, ENNReal.ofReal (bTilde i) • Measure.dirac (x i) := by
          refine Finset.sum_bij (fun (r : Fin M) _ ↦ r.1) ?_ ?_ ?_ ?_
          · intro r _; exact Finset.mem_range.mpr r.2
          · intro r₁ _ r₂ _ heq; exact Fin.ext heq
          · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
    have hfin_real_sum :
        (∑ r : Fin M, b_fin r) = (∑' i : ℕ, b i) - (N : ℝ) * ∑ m : Fin N, ε m := by
      have huniv_eq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ (μ Set.univ).toReal)
        h_atom_split
      rw [Measure.sum_apply _ MeasurableSet.univ, add_apply, add_apply,
        finset_sum_measure_apply_cnt, finset_sum_measure_apply_cnt,
        finset_sum_measure_apply_cnt] at huniv_eq
      have hlhs_term :
          (fun i : ℕ ↦ (ENNReal.ofReal (b i) • Measure.dirac (x i)) Set.univ) =
            fun i ↦ ENNReal.ofReal (b i) := by
        ext i; simp
      rw [hlhs_term, ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hb_pos i).le) hb_sum,
        ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ (hb_pos i).le)] at huniv_eq
      have hterm1 :
          (∑ r : Fin N,
            ((∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) • Measure.dirac (x (r.1 + 1)))
              Set.univ) =
          ENNReal.ofReal (((N - 1 : ℕ) : ℝ) * ∑ m : Fin N, ε m) := by
        simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
        have h1 :
            (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) =
              ENNReal.ofReal (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ε m) := by
          calc
            (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ENNReal.ofReal (ε m)) =
                ∑ r : Fin N, ENNReal.ofReal (∑ m ∈ Finset.univ.erase r, ε m) :=
              Finset.sum_congr rfl fun r _ ↦
                (ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hε_nonneg m).symm
            _ = ENNReal.ofReal (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ε m) :=
              (ENNReal.ofReal_sum_of_nonneg fun r _ ↦ Finset.sum_nonneg fun m _ ↦ hε_nonneg m).symm
        rw [h1]
        congr 1
        have hswap :
            (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ε m) =
              ∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, ε m := by
          have hl : (∑ r : Fin N, ∑ m ∈ Finset.univ.erase r, ε m) =
              ∑ r : Fin N, ∑ m : Fin N, if r ≠ m then ε m else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext m
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
            exact ne_comm
          have hr : (∑ m : Fin N, ∑ r ∈ Finset.univ.erase m, ε m) =
              ∑ m : Fin N, ∑ r : Fin N, if r ≠ m then ε m else 0 := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext r
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
          rw [hl, hr, Finset.sum_comm]
        rw [hswap]
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
      have hterm2 :
          (∑ m : Fin N,
            (Measure.sum fun i : ℕ ↦ if n m ≤ i ∧ x i ∈ E m then
              ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) Set.univ) =
          ENNReal.ofReal (∑ m : Fin N, ε m) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hε_nonneg m]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsum_m :
            (Measure.sum fun i : ℕ ↦ if n m ≤ i ∧ x i ∈ E m then
              ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) Set.univ =
            ∑' i : ℕ, (if n m ≤ i ∧ x i ∈ E m then
              ENNReal.ofReal (b i) • Measure.dirac (x i) else 0) Set.univ :=
          Measure.sum_apply _ MeasurableSet.univ
        rw [hsum_m]
        have hpoint :
            (fun i : ℕ ↦ (if n m ≤ i ∧ x i ∈ E m then ENNReal.ofReal (b i) • Measure.dirac (x i)
              else 0) Set.univ) =
            fun i ↦ ENNReal.ofReal (if n m ≤ i ∧ x i ∈ E m then b i else 0) := by
          ext i
          split_ifs <;> simp
        rw [hpoint, ← ENNReal.ofReal_tsum_of_nonneg]
        · intro i
          split_ifs
          · exact (hb_pos i).le
          · exact le_rfl
        · refine hb_sum.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
          · split_ifs
            · exact (hb_pos i).le
            · exact le_rfl
          · split_ifs
            · exact le_rfl
            · exact (hb_pos i).le
      have hterm3 :
          (∑ i ∈ Finset.range M, (ENNReal.ofReal (bTilde i) • Measure.dirac (x i)) Set.univ) =
            ENNReal.ofReal (∑ r : Fin M, b_fin r) := by
        have h3 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ) hfin_meas_eq
        rw [finset_sum_measure_apply_cnt, finset_sum_measure_apply_cnt] at h3
        rw [← h3]
        simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact (ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hb_fin_nonneg r).symm
      rw [hterm1, hterm2, hterm3,
        ← ENNReal.ofReal_add
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ ↦ hε_nonneg m))
          (Finset.sum_nonneg fun m _ ↦ hε_nonneg m),
        ← ENNReal.ofReal_add (add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ ↦ hε_nonneg m))
          (Finset.sum_nonneg fun m _ ↦ hε_nonneg m))
          (Finset.sum_nonneg fun r _ ↦ hb_fin_nonneg r),
        ENNReal.toReal_ofReal] at huniv_eq
      · have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
          have : N - 1 + 1 = N := by omega
          exact_mod_cast this
        have hN_sum :
            ((N - 1 : ℕ) : ℝ) * (∑ m : Fin N, ε m) + ∑ m : Fin N, ε m =
              (N : ℝ) * ∑ m : Fin N, ε m := by
          calc
            ((N - 1 : ℕ) : ℝ) * (∑ m : Fin N, ε m) + ∑ m : Fin N, ε m =
                (((N - 1 : ℕ) : ℝ) + 1) * ∑ m : Fin N, ε m := by ring
            _ = (N : ℝ) * ∑ m : Fin N, ε m := by rw [hN_cast]
        linarith [hN_sum]
      · exact add_nonneg (add_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ ↦ hε_nonneg m))
          (Finset.sum_nonneg fun m _ ↦ hε_nonneg m))
          (Finset.sum_nonneg fun r _ ↦ hb_fin_nonneg r)
    have hcond_fin :
        (if hM0 : 0 < M then (N : ℝ) * b_fin ⟨0, hM0⟩ - ∑ r : Fin M, b_fin r else 0) <
          σ.real Set.univ := by
      rw [dite_eq_left hM_pos]
      have hb_fin0_le : b_fin ⟨0, hM_pos⟩ ≤ b 0 := hbTilde_le_b0 _
      have hNb_fin : (N : ℝ) * b_fin ⟨0, hM_pos⟩ ≤ (N : ℝ) * b 0 :=
        mul_le_mul_of_nonneg_left hb_fin0_le hN_pos.le
      have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hsub_pos : 0 < (N : ℝ)⁻¹ - b 0 := sub_pos.mpr hb0_real
      have hNε_lt_1 : (N : ℝ) * ∑ m : Fin N, ε m < 1 - (N : ℝ) * b 0 := by
        calc
          (N : ℝ) * ∑ m : Fin N, ε m < (N : ℝ)⁻¹ - b 0 := hNε_lt
          _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ - b 0) := le_mul_of_one_le_left hsub_pos.le hN_ge_one
          _ = 1 - (N : ℝ) * b 0 := by
            rw [mul_sub, mul_inv_cancel₀ hN_pos.ne']
      linarith [hsum_univ, hNb_fin]
    obtain ⟨P_fin, α_fin, hα_fin_pos, hP_fin_fin, hP_fin_sym, _, hP_fin_marg, hP_fin_diag, _⟩ :=
      exists_symmetric_plan_of_finite_atoms x_fin hx_fin_inj b_fin hb_fin_nonneg hb_fin_anti σ
        hcond_fin
    let P : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := P_inf + P_fin
    let α : ℝ := min α_inf α_fin
    have hα_pos : 0 < α := lt_min hα_inf_pos hα_fin_pos
    have hP_sym : IsSymmetricMeasure P := hP_inf_sym.add hP_fin_sym
    have hP_marg : ∀ j : Fin N, P.map (Function.eval j) = ρ := by
      intro j
      dsimp only [P]
      rw [Measure.map_add _ _ (measurable_pi_apply j), hP_inf_marg j, hP_fin_marg j,
        hfin_meas_eq, hρ_eq, h_atom_split]
      ac_rfl
    have hP_univ : P Set.univ = 1 := by
      let j0 : Fin N := ⟨0, NeZero.pos N⟩
      have h0 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ) (hP_marg j0)
      rw [Measure.map_apply (measurable_pi_apply j0) MeasurableSet.univ,
        Set.preimage_univ] at h0
      exact h0.trans measure_univ
    have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
    have hP_coup : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ) :=
      { marginal_eq := hP_marg }
    have hP_diag : P (offDiagonalRegion N d α) = 0 := by
      dsimp only [P]
      rw [add_apply]
      have h1 : P_inf (offDiagonalRegion N d α) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hP_inf_diag
        rw [mem_offDiagonalRegion_iff] at hz ⊢
        rcases hz with ⟨a, c, hac, hlt⟩
        exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_left _ _)⟩
      have h2 : P_fin (offDiagonalRegion N d α) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hP_fin_diag
        rw [mem_offDiagonalRegion_iff] at hz ⊢
        rcases hz with ⟨a, c, hac, hlt⟩
        exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_right _ _)⟩
      simp [h1, h2]
    exact lt_of_le_of_lt (symMultiTransportCost_le_of_isSymmetricMeasure hP_coup hP_sym)
      (lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hα_pos hP_diag)

end Papers.arxiv_1702_06301

end
