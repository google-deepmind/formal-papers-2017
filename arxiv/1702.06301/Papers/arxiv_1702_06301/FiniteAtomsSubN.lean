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
public import Papers.arxiv_1702_06301.HyperplanePartition
public import Papers.arxiv_1702_06301.NonAtomic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support

/-!
# Repulsive Multi-Marginal Optimal Transport: At Most `N` Atoms

This module formalizes Subsection 5.1 ("The number of atoms is less than or equal to $N$") of Ugo
Bindini, *Marginals with finite repulsive cost* (`arXiv:1702.06301v5`).
When a Borel marginal $\rho = \sigma + \sum_{i=1}^k b_i \delta_{x_i}$ on $\mathbb{R}^d$ ($d \ge 1$)
has $k \le N$ distinct atoms with $b_1 \ge \dotsb \ge b_k > 0$ and satisfies
$\abs{\sigma} > N b_1 - \sum_{j=1}^k b_j$ (in particular whenever $\rho$ is a probability measure
with concentration $\mu(\rho) < 1/N$), the non-atomic part $\sigma$ admits a subordinate separated
decomposition into pieces $\sigma^i_h$ ($1 \le i < h \le N$) of masses $b_i - b_{i+1}$, from which a
symmetric transport plan of finite repulsive cost is assembled by symmetrizing mixed Dirac–piece
product measures.

## Main declarations

* `Papers.arxiv_1702_06301.SubordinateAtomPartition`: Definition 3, a subordinate decomposition
  $\sigma = \tau + \sum_{i < h} \sigma^i_h$ into atomless pieces of prescribed masses with uniform
  positive separation between supports of distinct $\sigma^i_{h_1}, \sigma^i_{h_2}$ and between
  atoms $x_j$ ($j \le i$) and $\mathrm{supp}\,\sigma^i_h$.
* `Papers.arxiv_1702_06301.exists_subordinateAtomPartition`: Lemma 5.1, existence of a subordinate
  atom partition whenever $\sum_{i} (N - i) b_i < \abs{\sigma}$.
* `Papers.arxiv_1702_06301.exists_symmetric_plan_of_subordinate_mass`: Proposition 5.2,
  construction of a symmetric plan of finite repulsive cost with marginals
  $\sigma + \sum_{j=1}^k b_j \delta_{x_j}$ whenever $N b_1 - \sum_{j=1}^k b_j < \abs{\sigma}$.
* `Papers.arxiv_1702_06301.exists_symmetric_plan_of_le_N_atoms`: Theorem 5.3, finiteness of
  `symMultiTransportCost` for every repulsive modulus when $\rho$ is a probability measure with
  $k \le N$ atoms and $\mu(\rho) < 1/N$.

## Source correspondence

`arXiv:1702.06301v5`, Section 5, Subsection 5.1 ("The number of atoms is less than or equal to
$N$"):
* Definition 3: `SubordinateAtomPartition`.
* Lemma 5.1: `exists_subordinateAtomPartition`.
* Proposition 5.2: `exists_symmetric_plan_of_subordinate_mass`.
* Theorem 5.3: `exists_symmetric_plan_of_le_N_atoms`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1702_06301

/-! ### Definition 3: Subordinate atom partition -/

/-- A partition of a Borel measure `σ` on `ℝ^d` of level `k ≤ N` subordinate to atoms
`(x_0, ..., x_{k-1})` with weights `(b_0, ..., b_{k-1})`: a decomposition
`σ = tau + ∑_{i < h} piece i h` into finite atomless pieces with `piece i h = 0` for `h ≤ i`,
uniform positive separation between supports of distinct `piece i h₁`, `piece i h₂`, uniform
positive separation between `x j` (`j ≤ i`) and `Measure.support (piece i h)`, `piece i h Set.univ =
ENNReal.ofReal (b i)` for `i < h`, and `0 < tau Set.univ`. -/
structure SubordinateAtomPartition (N d k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin d))
    (b : Fin k → ℝ) (σ : Measure (EuclideanSpace ℝ (Fin d))) where
  /-- The residual non-atomic measure `τ`. -/
  tau : Measure (EuclideanSpace ℝ (Fin d))
  /-- The component measures `σ^i_h` (vanishing when `h ≤ i`). -/
  piece : (i : Fin k) → (h : Fin N) → Measure (EuclideanSpace ℝ (Fin d))
  /-- Pieces with `h.1 ≤ i.1` are zero. -/
  piece_eq_zero_of_le : ∀ (i : Fin k) (h : Fin N), h.1 ≤ i.1 → piece i h = 0
  /-- Finiteness of the residual measure `tau`. -/
  tau_fin : IsFiniteMeasure tau
  /-- Atomlessness of the residual measure `tau`. -/
  tau_atomless : NullSingletonClass tau
  /-- Finiteness of each piece `piece i h`. -/
  piece_fin : ∀ i h, IsFiniteMeasure (piece i h)
  /-- Atomlessness of each piece `piece i h`. -/
  piece_atomless : ∀ i h, NullSingletonClass (piece i h)
  /-- Decomposition identity `tau + ∑_{i < h} piece i h = σ`. -/
  sum_eq :
    tau + ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h = σ
  /-- Uniform positive separation between supports of distinct pieces with the same `i`. -/
  piece_sep : ∃ δ > 0, ∀ (i : Fin k) (h₁ h₂ : Fin N),
    i.1 < h₁.1 → i.1 < h₂.1 → h₁ ≠ h₂ →
    ∀ y ∈ Measure.support (piece i h₁), ∀ z ∈ Measure.support (piece i h₂), δ ≤ dist y z
  /-- Uniform positive separation between atoms `x j` (`j ≤ i`) and
  `Measure.support (piece i h)`. -/
  atom_sep : ∃ δ > 0, ∀ (i : Fin k) (h : Fin N),
    i.1 < h.1 → ∀ (j : Fin k), j.1 ≤ i.1 →
    ∀ z ∈ Measure.support (piece i h), δ ≤ dist (x j) z
  /-- Each active piece `piece i h` (`i < h`) has total mass `ENNReal.ofReal (b i)`. -/
  piece_mass : ∀ (i : Fin k) (h : Fin N), i.1 < h.1 → piece i h Set.univ = ENNReal.ofReal (b i)
  /-- The residual measure `tau` has strictly positive total mass. -/
  tau_pos : 0 < tau Set.univ

/-- The residual measure `part.tau` of a subordinate atom partition is finite. -/
instance {N d k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (part : SubordinateAtomPartition N d k x b σ) :
    IsFiniteMeasure part.tau :=
  part.tau_fin

/-- The residual measure `part.tau` of a subordinate atom partition is atomless. -/
instance {N d k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (part : SubordinateAtomPartition N d k x b σ) :
    NullSingletonClass part.tau :=
  part.tau_atomless

/-- Each component measure `part.piece i h` of a subordinate atom partition is finite. -/
instance {N d k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) (h : Fin N) :
    IsFiniteMeasure (part.piece i h) :=
  part.piece_fin i h

/-- Each component measure `part.piece i h` of a subordinate atom partition is atomless. -/
instance {N d k : ℕ} {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) (h : Fin N) :
    NullSingletonClass (part.piece i h) :=
  part.piece_atomless i h

/-! ### Lemma 5.1: Existence of subordinate atom partitions -/

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma support_restrict_subset_closure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) (S : Set X) :
    Measure.support (μ.restrict S) ⊆ closure S := by
  refine Measure.support_subset_of_isClosed isClosed_closure ?_
  rw [mem_ae_iff, Measure.restrict_apply isClosed_closure.isOpen_compl.measurableSet]
  have hinter : (closure S)ᶜ ∩ S = ∅ :=
    (disjoint_compl_left.mono_right subset_closure).inter_eq
  rw [hinter, measure_empty]

private lemma dist_ge_of_closure_of_forall_dist_ge {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} {δ : ℝ} (hsep : ∀ u ∈ A, ∀ v ∈ B, δ ≤ dist u v)
    {y z : X} (hy : y ∈ closure A) (hz : z ∈ closure B) :
    δ ≤ dist y z := by
  rw [mem_closure_iff_seq_limit] at hy hz
  rcases hy with ⟨u, huA, hu_lim⟩
  rcases hz with ⟨v, hvB, hv_lim⟩
  exact ge_of_tendsto' (hu_lim.dist hv_lim) fun n ↦ hsep (u n) (huA n) (v n) (hvB n)

private lemma card_filter_lt_of_le {N k : ℕ} (hk : k ≤ N) (i : Fin k) :
    (Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1)).card = N - (i.1 + 1) := by
  have hiN : i.1 + 1 ≤ N := Nat.le_trans (Nat.succ_le_of_lt i.2) hk
  have hsub_add : i.1 + 1 + (N - (i.1 + 1)) = N := Nat.add_sub_of_le hiN
  rw [← Fintype.card_fin (N - (i.1 + 1)), ← Finset.card_univ]
  refine Finset.card_bij
    (fun (h : Fin N) (hh : h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1)) ↦
      (⟨h.1 - (i.1 + 1), by
        rw [Finset.mem_filter] at hh
        omega⟩ : Fin (N - (i.1 + 1)))) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.mem_filter] at hh₁ hh₂
    have hv : h₁.1 - (i.1 + 1) = h₂.1 - (i.1 + 1) := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro m _
    refine ⟨⟨i.1 + 1 + m.1, by have := m.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext
    dsimp
    omega

private lemma card_filter_le_nat (k i : ℕ) (hi : i < k) :
    (Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i)).card = i + 1 := by
  rw [← Fintype.card_fin (i + 1), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin k) (hj : j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 ≤ i)) ↦
      (⟨j.1, by
        rw [Finset.mem_filter] at hj
        omega⟩ : Fin (i + 1))) ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro j₁ _ j₂ _ heq
    cases j₁
    cases j₂
    simp only [Fin.mk.injEq] at heq
    subst heq
    rfl
  · intro m _
    refine ⟨⟨m.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
    ext
    rfl

private lemma iInter_ball_union_eq_range {d k : ℕ} (x : Fin k → EuclideanSpace ℝ (Fin d)) :
    (⋂ n : ℕ, ⋃ j : Fin k, Metric.ball (x j) (1 / ((n : ℝ) + 1))) = Set.range x := by
  ext y
  simp only [mem_iInter, mem_iUnion, Metric.mem_ball, mem_range]
  constructor
  · intro hy
    by_contra hnot
    push Not at hnot
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · obtain ⟨j, _⟩ := hy 0
      exact Fin.elim0 j
    · have hne_k : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩
      let δ := Finset.univ.inf' hne_k (fun j : Fin k ↦ dist y (x j))
      have hδ : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro j _
        exact dist_pos.mpr (hnot j).symm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      obtain ⟨j, hj⟩ := hy n
      have hle : δ ≤ dist y (x j) := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
  · rintro ⟨j, rfl⟩ n
    refine ⟨j, ?_⟩
    rw [dist_self]
    positivity

private lemma exists_radius_compl_ball_union_gt {d k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin d))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    {c : ℝ} (hc : c < σ.real Set.univ) :
    ∃ ε > 0, c < (σ.restrict (⋃ j : Fin k, Metric.ball (x j) ε)ᶜ).real Set.univ := by
  let r : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ j : Fin k, Metric.ball (x j) (r n)
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (isOpen_iUnion fun j ↦ Metric.isOpen_ball).measurableSet
  have hA_anti : Antitone A := by
    intro m n hmn
    refine iUnion_mono fun j ↦ Metric.ball_subset_ball ?_
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm1 hle
  have hrange_null : σ (Set.range x) = 0 := by
    rw [Set.range_eq_iUnion]
    exact measure_iUnion_null fun j ↦ measure_singleton _
  have htend_zero : Tendsto (fun n ↦ σ (A n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := σ)
      (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti ⟨0, measure_ne_top σ _⟩
    rwa [iInter_ball_union_eq_range x, hrange_null] at hlim
  have htend_real :
      Tendsto (fun n ↦ (σ.restrict (A n)ᶜ).real Set.univ) atTop (𝓝 (σ.real Set.univ)) := by
    have hreal0 : Tendsto (fun n ↦ σ.real (A n)) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_zero
    rw [ENNReal.toReal_zero] at hreal0
    have hsub : ∀ n, (σ.restrict (A n)ᶜ).real Set.univ = σ.real Set.univ - σ.real (A n) := by
      intro n
      have hrest : (σ.restrict (A n)ᶜ).real Set.univ = σ.real (A n)ᶜ := by
        simp [Measure.real]
      rw [hrest, ← measureReal_add_measureReal_compl (hA_meas n)]
      ring
    simp_rw [hsub]
    simpa using tendsto_const_nhds.sub hreal0
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend_real).1 c hc).exists
  exact ⟨r n, by positivity, hn⟩

/-- Lemma 5.1: for `d ≥ 1`, `k ≤ N`, atoms `x : Fin k → ℝ^d`,
nonnegative weights `b : Fin k → ℝ`, and a finite atomless Borel measure `σ` on `ℝ^d` satisfying
`∑ i : Fin k, (N - (i + 1)) * b i < σ.real Set.univ`, there exists a subordinate atom partition of
`σ` relative to `(x, b)`. -/
theorem exists_subordinateAtomPartition {N d k : ℕ} [NeZero d] (hk : k ≤ N)
    (x : Fin k → EuclideanSpace ℝ (Fin d))
    (b : Fin k → ℝ) (hb_nonneg : ∀ i, 0 ≤ b i)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hcond : ∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * b i < σ.real Set.univ) :
    Nonempty (SubordinateAtomPartition N d k x b σ) := by
  classical
  obtain ⟨ε, hε_pos, hε_mass⟩ := exists_radius_compl_ball_union_gt x σ hcond
  let B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin k, Metric.ball (x j) ε
  have hB_open : IsOpen B := isOpen_iUnion fun j ↦ Metric.isOpen_ball
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  let σ' : Measure (EuclideanSpace ℝ (Fin d)) := σ.restrict Bᶜ
  let Idx := {p : Fin k × Fin N // p.1.1 < p.2.1}
  obtain ⟨e⟩ : Nonempty (Fin (Fintype.card Idx) ≃ Idx) := ⟨(Fintype.equivFin Idx).symm⟩
  let w : Fin (Fintype.card Idx) → ℝ := fun q ↦ b (e q).1.1
  have hw_nonneg : ∀ q, 0 ≤ w q := fun q ↦ hb_nonneg _
  have hw_sum_eq : ∑ q : Fin (Fintype.card Idx), w q =
      ∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * b i := by
    rw [Equiv.sum_comp e (fun p : Idx ↦ b p.1.1)]
    have hsub : ∑ p : Idx, b p.1.1 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin N ↦ p.1.1 < p.2.1), b p.1 := by
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub, ← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin k × Fin N ↦ p.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfib :
        ∑ p ∈ (Finset.univ.filter (fun p : Fin k × Fin N ↦ p.1.1 < p.2.1)).filter
          (fun p : Fin k × Fin N ↦ p.1 = i), b p.1 =
          ∑ _h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), b i := by
      refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [← hp.2]
        exact hp.1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        exact ⟨(i, h), by simp [hh], rfl⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp.2]
    rw [hfib, Finset.sum_const, card_filter_lt_of_le hk i, nsmul_eq_mul]
  obtain ⟨E₀, E', δ₁, hδ₁_pos, hE₀_meas, hE'_meas, hE₀_disj, hE'_disj, hunion, hE'_mass,
      hE'_sep⟩ :=
    exists_separated_measurable_partition_of_isAtomless σ' w hw_nonneg (hw_sum_eq ▸ hε_mass)
  let E : Idx → Set (EuclideanSpace ℝ (Fin d)) := fun p ↦ E' (e.symm p)
  have hE_meas : ∀ p, MeasurableSet (E p) := fun p ↦ hE'_meas (e.symm p)
  have hE_disj : Pairwise (Disjoint on E) := fun p₁ p₂ hne ↦
    hE'_disj (e.symm.injective.ne hne)
  let piece : (i : Fin k) → (h : Fin N) → Measure (EuclideanSpace ℝ (Fin d)) := fun i h ↦
    if hlt : i.1 < h.1 then σ'.restrict (E ⟨(i, h), hlt⟩) else 0
  let tau : Measure (EuclideanSpace ℝ (Fin d)) := σ.restrict B + σ'.restrict E₀
  have htau_atomless : NullSingletonClass tau := ⟨fun x ↦ by simp [tau]⟩
  have hpiece_sum_eq :
      ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h =
        σ'.restrict (⋃ p : Idx, E p) := by
    have hflat :
        ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h =
          ∑ p : Idx, σ'.restrict (E p) := by
      have hconv :
          ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h =
            ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin N ↦ p.1.1 < p.2.1),
              if hlt : p.1.1 < p.2.1 then σ'.restrict (E ⟨p, hlt⟩) else 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin k × Fin N ↦ p.1)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_bij (fun h _ ↦ (i, h)) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
          exact ⟨hh, trivial⟩
        · intro h₁ _ h₂ _ heq
          exact congrArg Prod.snd heq
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩, ?_⟩
          exact Prod.ext hp.2.symm rfl
        · intro h _
          rfl
      rw [hconv]
      refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : Idx))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun p _ ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, Subtype.eta p _⟩)
        (fun p hp ↦ dite_eq_left (Finset.mem_filter.mp hp).2)
    rw [hflat]
    ext S hS
    rw [finset_sum_measure_apply, Measure.restrict_apply hS, inter_iUnion]
    have hbiU : (⋃ p : Idx, S ∩ E p) = ⋃ p ∈ (Finset.univ : Finset Idx), S ∩ E p := by
      ext z
      simp
    have hdisj_fin : ((Finset.univ : Finset Idx) : Set Idx).PairwiseDisjoint (fun p ↦ S ∩ E p) :=
      fun p₁ _ p₂ _ hne ↦ (hE_disj hne).mono inter_subset_right inter_subset_right
    rw [hbiU, measure_biUnion_finset hdisj_fin (fun p _ ↦ hS.inter (hE_meas p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Measure.restrict_apply hS]
  have hsum_eq :
      tau + ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h = σ := by
    rw [hpiece_sum_eq]
    dsimp [tau]
    rw [add_assoc, ← Measure.restrict_union]
    · have hunion' : E₀ ∪ (⋃ p : Idx, E p) = Set.univ := by
        have hiU : (⋃ p : Idx, E p) = ⋃ q : Fin (Fintype.card Idx), E' q := by
          ext z
          simp only [E, mem_iUnion]
          exact ⟨fun ⟨p, hp⟩ ↦ ⟨e.symm p, hp⟩, fun ⟨q, hq⟩ ↦ ⟨e q, by simpa using hq⟩⟩
        rw [hiU, hunion]
      rw [hunion', Measure.restrict_univ]
      dsimp [σ']
      rw [← Measure.restrict_union disjoint_compl_right hB_meas.compl, union_compl_self,
        Measure.restrict_univ]
    · rw [Set.disjoint_iUnion_right]
      intro p
      exact hE₀_disj (e.symm p)
    · exact MeasurableSet.iUnion hE_meas
  have hpiece_mass : ∀ (i : Fin k) (h : Fin N), i.1 < h.1 →
      piece i h Set.univ = ENNReal.ofReal (b i) := by
    intro i h hlt
    have hpiece_eq : piece i h = σ'.restrict (E ⟨(i, h), hlt⟩) := dite_eq_left hlt
    rw [hpiece_eq, Measure.restrict_apply_univ]
    simp only [E, hE'_mass, w, Equiv.apply_symm_apply]
  have htau_pos : 0 < tau Set.univ := by
    by_contra hnot
    have htau0 : tau Set.univ = 0 := le_antisymm (not_lt.mp hnot) zero_le
    have hsum_univ := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ Set.univ) hsum_eq
    rw [add_apply, htau0, zero_add, finset_sum_measure_apply] at hsum_univ
    simp_rw [finset_sum_measure_apply] at hsum_univ
    have hsum_rhs :
        ∑ i : Fin k, ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h Set.univ =
          ENNReal.ofReal (∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * b i) := by
      have hterm : ∀ i : Fin k,
          ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h Set.univ =
            ENNReal.ofReal (((N - (i.1 + 1) : ℕ) : ℝ) * b i) := by
        intro i
        have h1 :
            ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), piece i h Set.univ =
              ∑ _h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), ENNReal.ofReal (b i) := by
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          rw [Finset.mem_filter] at hh
          exact hpiece_mass i h hh.2
        rw [h1, Finset.sum_const, card_filter_lt_of_le hk i, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hb_nonneg i))]
    rw [hsum_rhs] at hsum_univ
    have hlt_enn :
        ENNReal.ofReal (∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * b i) <
          ENNReal.ofReal (σ.real Set.univ) :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
        (by
          have hnonneg : 0 ≤ ∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * b i :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hb_nonneg i)
          have hpos : 0 < σ.real Set.univ := lt_of_le_of_lt hnonneg hcond
          intro h0
          simp [Measure.real, h0] at hpos)
        (measure_ne_top σ Set.univ))).mpr hcond
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top σ Set.univ), ← hsum_univ] at hlt_enn
    exact lt_irrefl _ hlt_enn
  refine ⟨{
    tau := tau
    piece := piece
    piece_eq_zero_of_le := fun i h hle ↦ dite_eq_right (not_lt_of_ge hle)
    tau_fin := inferInstance
    tau_atomless := htau_atomless
    piece_fin := fun i h ↦ by
      dsimp [piece]
      split_ifs <;> infer_instance
    piece_atomless := fun i h ↦ by
      dsimp [piece]
      split_ifs
      · infer_instance
      · exact ⟨fun _ ↦ by simp⟩
    sum_eq := hsum_eq
    piece_sep := ?_
    atom_sep := ?_
    piece_mass := hpiece_mass
    tau_pos := htau_pos
  }⟩
  · refine ⟨δ₁, hδ₁_pos, fun i h₁ h₂ hlt₁ hlt₂ hne y hy z hz ↦ ?_⟩
    have hpiece₁ : piece i h₁ = σ'.restrict (E ⟨(i, h₁), hlt₁⟩) := dite_eq_left hlt₁
    have hpiece₂ : piece i h₂ = σ'.restrict (E ⟨(i, h₂), hlt₂⟩) := dite_eq_left hlt₂
    have hy' : y ∈ closure (E ⟨(i, h₁), hlt₁⟩) :=
      support_restrict_subset_closure σ' (E ⟨(i, h₁), hlt₁⟩) (hpiece₁ ▸ hy)
    have hz' : z ∈ closure (E ⟨(i, h₂), hlt₂⟩) :=
      support_restrict_subset_closure σ' (E ⟨(i, h₂), hlt₂⟩) (hpiece₂ ▸ hz)
    have hpne : (⟨(i, h₁), hlt₁⟩ : Idx) ≠ ⟨(i, h₂), hlt₂⟩ := fun h ↦
      hne (congrArg (fun p : Idx ↦ p.1.2) h)
    exact dist_ge_of_closure_of_forall_dist_ge
      (fun u hu v hv ↦ hE'_sep _ _ (e.symm.injective.ne hpne) u hu v hv) hy' hz'
  · refine ⟨ε, hε_pos, fun i h hlt j _ z hz ↦ ?_⟩
    have hpiece_eq : piece i h = σ.restrict (E ⟨(i, h), hlt⟩ ∩ Bᶜ) := by
      have hp : piece i h = σ'.restrict (E ⟨(i, h), hlt⟩) := dite_eq_left hlt
      rw [hp]
      exact Measure.restrict_restrict (hE_meas _)
    have hz_compl : z ∈ Bᶜ := by
      have hsup := support_restrict_subset_closure σ (E ⟨(i, h), hlt⟩ ∩ Bᶜ)
      have hz' : z ∈ closure (E ⟨(i, h), hlt⟩ ∩ Bᶜ) := hsup (hpiece_eq ▸ hz)
      have hcl : closure (E ⟨(i, h), hlt⟩ ∩ Bᶜ) ⊆ Bᶜ :=
        (isClosed_compl_iff.mpr hB_open).closure_subset_iff.mpr inter_subset_right
      exact hcl hz'
    simp only [B, mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hz_compl
    simpa [dist_comm] using hz_compl j

/-! ### Proposition 5.2: Symmetric plan from subordinate mass condition -/

private lemma sum_filter_le_comm {M : Type*} [AddCommMonoid M] (k : ℕ) (f : Fin k → Fin k → M) :
    ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ i.1), f r i =
      ∑ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), f r i := by
  have h1 :
      ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ i.1), f r i =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1.1 ≤ p.2.1), f p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin k × Fin k ↦ p.2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_bij (fun r _ ↦ (r, i))
      (fun _ hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun p hp ↦ by
        obtain ⟨hp_in, hp2⟩ := Finset.mem_filter.mp hp
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp_in).2
        exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2 ▸ hle⟩,
          Prod.ext rfl hp2.symm⟩)
      (fun _ _ ↦ rfl)
  have h2 :
      ∑ r : Fin k, ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), f r i =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1.1 ≤ p.2.1), f p.1 p.2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin k × Fin k ↦ p.1)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_bij (fun i _ ↦ (r, i))
      (fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.snd h)
      (fun p hp ↦ by
        obtain ⟨hp_in, hp1⟩ := Finset.mem_filter.mp hp
        have hle : p.1.1 ≤ p.2.1 := (Finset.mem_filter.mp hp_in).2
        exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1 ▸ hle⟩,
          Prod.ext hp1.symm rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2]

private lemma exists_min_dist_injective {d k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x) :
    ∃ δ > 0, ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → δ ≤ dist (x r₁) (x r₂) := by
  let s := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
  by_cases hoff_ne : s.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      Finset.exists_min_image s (fun p : Fin k × Fin k ↦ dist (x p.1) (x p.2)) hoff_ne
    have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
    refine ⟨dist (x p₀.1) (x p₀.2), dist_pos.mpr (hx_inj.ne hp₀_ne), fun r₁ r₂ hne ↦ ?_⟩
    exact hmin (r₁, r₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  · rw [Finset.not_nonempty_iff_eq_empty] at hoff_ne
    refine ⟨1, zero_lt_one, fun r₁ r₂ hne ↦ ?_⟩
    have hmem : (r₁, r₂) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hoff_ne] at hmem
    exact (Finset.notMem_empty _ hmem).elim

private def stepDiff {k : ℕ} (b : Fin k → ℝ) (i : Fin k) : ℝ :=
  b i - if h : i.1 + 1 < k then b ⟨i.1 + 1, h⟩ else 0

private lemma stepDiff_nonneg {k : ℕ} {b : Fin k → ℝ}
    (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b) (i : Fin k) :
    0 ≤ stepDiff b i := by
  dsimp [stepDiff]
  split_ifs with h
  · exact sub_nonneg.mpr (hb_anti (Fin.mk_le_mk.mpr (Nat.le_succ i.1)))
  · simpa using hb_nonneg i

private lemma sum_stepDiff_ge {k : ℕ} (b : Fin k → ℝ) (r : Fin k) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), stepDiff b i = b r := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k - 1 - r.1 = m := ⟨_, rfl⟩
  induction m generalizing r with
  | zero =>
      have hr1 : r.1 + 1 = k := by omega
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1) = {r} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      simp [stepDiff, hr1]
  | succ m ih =>
      have hlt : r.1 + 1 < k := by omega
      let r' : Fin k := ⟨r.1 + 1, hlt⟩
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1) =
          insert r (Finset.univ.filter (fun i : Fin k ↦ r'.1 ≤ i.1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r']
        omega
      have hnotmem : r ∉ Finset.univ.filter (fun i : Fin k ↦ r'.1 ≤ i.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, r']
        omega
      rw [hfilt, Finset.sum_insert hnotmem, ih r' (by dsimp [r']; omega)]
      simp [stepDiff, hlt, r']

private lemma sum_weighted_stepDiff {N k : ℕ} (hk : k ≤ N) (hk0 : 0 < k) (b : Fin k → ℝ) :
    ∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * stepDiff b i =
      (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j := by
  have hb0 : b ⟨0, hk0⟩ = ∑ i : Fin k, stepDiff b i := by
    have h := (sum_stepDiff_ge b ⟨0, hk0⟩).symm
    have huniv : Finset.univ.filter (fun i : Fin k ↦ (0 : ℕ) ≤ i.1) = Finset.univ := by
      ext i
      simp
    rwa [huniv] at h
  have hsum_b : ∑ j : Fin k, b j = ∑ i : Fin k, ((i.1 + 1 : ℕ) : ℝ) * stepDiff b i := by
    simp_rw [← sum_stepDiff_ge b]
    refine (sum_filter_le_comm k (fun _ i ↦ stepDiff b i)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, card_filter_le_nat k i.1 i.2, nsmul_eq_mul]
  rw [hb0, hsum_b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ((N - (i.1 + 1) : ℕ) : ℝ) = (N : ℝ) - ((i.1 + 1 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  rw [hsub]
  ring

private def layerFactor {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) (h : Fin N) : Measure (EuclideanSpace ℝ (Fin d)) :=
  if hlt : h.1 ≤ i.1 then Measure.dirac (x ⟨h.1, by omega⟩) else part.piece i h

private instance {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) (h : Fin N) : IsFiniteMeasure (layerFactor part i h) := by
  dsimp [layerFactor]
  split_ifs <;> infer_instance

private def layerProduct {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi (layerFactor part i)

private def layerSymPlan {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  if 0 < b i then
    ENNReal.ofReal ((N : ℝ) / ((b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1))) •
      symmetrizeMeasure (layerProduct part i)
  else 0

private lemma isSymmetricMeasure_layerSymPlan {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ) (i : Fin k) :
    IsSymmetricMeasure (layerSymPlan part i) := by
  dsimp [layerSymPlan]
  split_ifs
  · exact (isSymmetricMeasure_symmetrizeMeasure _).smul _
  · intro σ'
    simp

private lemma map_eval_layerProduct_le {N d k : ℕ} (hk : k ≤ N)
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) {j : Fin N} (hj : j.1 ≤ i.1) :
    (layerProduct part i).map (Function.eval j) =
      (ENNReal.ofReal (b i)) ^ (N - (i.1 + 1)) • Measure.dirac (x ⟨j.1, by omega⟩) := by
  rw [layerProduct, Measure.pi_map_eval]
  have hfac_j : layerFactor part i j = Measure.dirac (x ⟨j.1, by omega⟩) := dite_eq_left hj
  rw [hfac_j]
  congr 1
  have hprod :
      ∏ h ∈ Finset.univ.erase j, layerFactor part i h Set.univ =
        ∏ h ∈ Finset.univ.erase j, if i.1 < h.1 then ENNReal.ofReal (b i) else 1 := by
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    dsimp [layerFactor]
    split_ifs with hle hlt
    · omega
    · simp
    · exact part.piece_mass i h (by omega)
    · omega
  rw [hprod, ← Finset.prod_filter]
  have hfilt : (Finset.univ.erase j).filter (fun h : Fin N ↦ i.1 < h.1) =
      Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, true_and]
    refine ⟨fun h' ↦ h'.2, fun h' ↦ ⟨fun heq ↦ by subst heq; omega, h'⟩⟩
  rw [hfilt, Finset.prod_const, card_filter_lt_of_le hk i]

private lemma map_eval_layerProduct_gt {N d k : ℕ} (hk : k ≤ N)
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ}
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    (i : Fin k) {j : Fin N} (hj : i.1 < j.1) :
    (layerProduct part i).map (Function.eval j) =
      (ENNReal.ofReal (b i)) ^ (N - (i.1 + 2)) • part.piece i j := by
  rw [layerProduct, Measure.pi_map_eval]
  have hfac_j : layerFactor part i j = part.piece i j := dite_eq_right (not_le_of_gt hj)
  rw [hfac_j]
  congr 1
  have hprod :
      ∏ h ∈ Finset.univ.erase j, layerFactor part i h Set.univ =
        ∏ h ∈ Finset.univ.erase j, if i.1 < h.1 then ENNReal.ofReal (b i) else 1 := by
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    dsimp [layerFactor]
    split_ifs with hle hlt
    · omega
    · simp
    · exact part.piece_mass i h (by omega)
    · omega
  rw [hprod, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hfilt : Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1) =
      insert j ((Finset.univ.erase j).filter (fun h : Fin N ↦ i.1 < h.1)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      ne_eq]
    by_cases heq : h = j
    · subst heq; simp [hj]
    · simp [heq]
  have hnotmem : j ∉ (Finset.univ.erase j).filter (fun h : Fin N ↦ i.1 < h.1) := by
    simp
  have hcard := congrArg Finset.card hfilt
  rw [Finset.card_insert_of_notMem hnotmem, card_filter_lt_of_le hk i] at hcard
  omega

private lemma map_eval_layerSymPlan {N d k : ℕ} [NeZero N] (hk : k ≤ N)
    {x : Fin k → EuclideanSpace ℝ (Fin d)} {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j)
    {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ) (i : Fin k) (m : Fin N) :
    (layerSymPlan part i).map (Function.eval m) =
      (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ i.1),
        ENNReal.ofReal (b i) • Measure.dirac (x r)) +
      ∑ h ∈ Finset.univ.filter (fun h : Fin N ↦ i.1 < h.1), part.piece i h := by
  by_cases hbi : 0 < b i
  · have hplan :
        layerSymPlan part i =
          ENNReal.ofReal ((N : ℝ) / ((b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1))) •
            symmetrizeMeasure (layerProduct part i) := ite_eq_left hbi
    rw [hplan, Measure.map_smul, map_eval_symmetrizeMeasure, smul_smul]
    swap
    · exact (measurable_pi_apply m).aemeasurable
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hpow_pos : (0 : ℝ) < (b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1) := zpow_pos hbi _
    have hscale :
        ENNReal.ofReal ((N : ℝ) / ((b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1))) * (N : ℝ≥0∞)⁻¹ =
          ENNReal.ofReal (((b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1))⁻¹) := by
      have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN_pos]
      rw [hNinv, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hN_pos.ne']
    rw [hscale]
    have hsplit :
        ∑ j : Fin N, (layerProduct part i).map (Function.eval j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1),
            (layerProduct part i).map (Function.eval j)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.1 < j.1),
            (layerProduct part i).map (Function.eval j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 ≤ i.1)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext j
      simp [not_le]
    rw [hsplit, smul_add, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_bij
          (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1)) ↦
            (⟨j.1, by rw [Finset.mem_filter] at hj; omega⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
      · intro j₁ _ j₂ _ heq
        cases j₁
        cases j₂
        simp only [Fin.mk.injEq] at heq
        subst heq
        rfl
      · intro r hr
        rw [Finset.mem_filter] at hr
        exact ⟨⟨r.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, Fin.ext rfl⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [map_eval_layerProduct_le hk part i hj.2, smul_smul,
          ← ENNReal.ofReal_pow (le_of_lt hbi), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hpow_eq : (b i) ^ (N - (i.1 + 1)) = (b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ)) := by
          rw [← zpow_natCast, Nat.cast_sub (by omega)]
          push_cast
          rfl
        rw [hpow_eq, ← zpow_neg, ← zpow_add₀ hbi.ne']
        have hexp : -((N : ℤ) - (i.1 + 1 : ℤ) - 1) + ((N : ℤ) - (i.1 + 1 : ℤ)) = 1 := by ring
        rw [hexp, zpow_one]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hjlt : i.1 < j.1 := hj.2
      rw [map_eval_layerProduct_gt hk part i hjlt, smul_smul,
        ← ENNReal.ofReal_pow (le_of_lt hbi), ← ENNReal.ofReal_mul (by positivity)]
      have hpow_eq : (b i) ^ (N - (i.1 + 2)) = (b i) ^ ((N : ℤ) - (i.1 + 1 : ℤ) - 1) := by
        rw [← zpow_natCast, Nat.cast_sub (by omega)]
        push_cast
        congr 1
        ring
      rw [hpow_eq, inv_mul_cancel₀ hpow_pos.ne', ENNReal.ofReal_one, one_smul]
  · have hbi0 : b i = 0 := le_antisymm (not_lt.mp hbi) (hb_nonneg i)
    have hplan : layerSymPlan part i = 0 := ite_eq_right hbi
    rw [hplan, Measure.map_zero]
    simp only [hbi0, ENNReal.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add]
    symm
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    rw [Finset.mem_filter] at hh
    rw [← Measure.measure_univ_eq_zero, part.piece_mass i h hh.2, hbi0, ENNReal.ofReal_zero]

private lemma layerSymPlan_offDiagonalRegion_eq_zero {N d k : ℕ}
    {x : Fin k → EuclideanSpace ℝ (Fin d)}
    {b : Fin k → ℝ} {σ : Measure (EuclideanSpace ℝ (Fin d))}
    (part : SubordinateAtomPartition N d k x b σ)
    {δ_piece δ_atom α : ℝ}
    (hpiece_sep : ∀ (i : Fin k) (h₁ h₂ : Fin N), i.1 < h₁.1 → i.1 < h₂.1 → h₁ ≠ h₂ →
      ∀ y ∈ Measure.support (part.piece i h₁), ∀ z ∈ Measure.support (part.piece i h₂),
        δ_piece ≤ dist y z)
    (hatom_sep : ∀ (i : Fin k) (h : Fin N), i.1 < h.1 → ∀ (j : Fin k), j.1 ≤ i.1 →
      ∀ z ∈ Measure.support (part.piece i h), δ_atom ≤ dist (x j) z)
    (hα_piece : α ≤ δ_piece) (hα_atom : α ≤ δ_atom)
    (hα_atoms : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → α ≤ dist (x r₁) (x r₂))
    (i : Fin k) :
    layerSymPlan part i (offDiagonalRegion N d α) = 0 := by
  dsimp [layerSymPlan]
  split_ifs with hbi
  · rw [smul_apply, smul_eq_mul,
      symmetrizeMeasure_measure_of_perm_invariant _ (measurableSet_offDiagonalRegion N d α)
        (preimage_perm_offDiagonalRegion N d α)]
    suffices hprod_zero : layerProduct part i (offDiagonalRegion N d α) = 0 by
      rw [hprod_zero, mul_zero]
    let S : Fin N → Set (EuclideanSpace ℝ (Fin d)) := fun h ↦
      if hlt : h.1 ≤ i.1 then {x ⟨h.1, by omega⟩} else Measure.support (part.piece i h)
    let Box : Set (Fin N → EuclideanSpace ℝ (Fin d)) := Set.univ.pi S
    have hbox_compl : layerProduct part i Boxᶜ = 0 := by
      have hsub : Boxᶜ ⊆ ⋃ h : Fin N, (Function.eval h) ⁻¹' (S h)ᶜ := by
        intro z hz
        simp only [Box, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, not_forall,
          mem_iUnion, mem_preimage] at hz ⊢
        exact hz
      refine measure_mono_null hsub (measure_iUnion_null fun h ↦ ?_)
      refine Measure.pi_eval_preimage_null _ ?_
      dsimp [layerFactor, S]
      split_ifs with hlt
      · simp
      · exact Measure.measure_compl_support_of_innerRegular
    have hdisj : offDiagonalRegion N d α ⊆ Boxᶜ := by
      intro z hz hbox
      rw [mem_offDiagonalRegion_iff] at hz
      rcases hz with ⟨h₁, h₂, hne, hlt_dist⟩
      simp only [Box, Set.mem_pi, Set.mem_univ, forall_true_left, S] at hbox
      have hz₁ := hbox h₁
      have hz₂ := hbox h₂
      have hge : α ≤ dist (z h₁) (z h₂) := by
        split_ifs at hz₁ hz₂ with h1 h2 h2
        · rw [mem_singleton_iff] at hz₁ hz₂
          rw [hz₁, hz₂]
          refine hα_atoms _ _ fun heq ↦ hne ?_
          cases h₁
          cases h₂
          simp only [Fin.mk.injEq] at heq
          subst heq
          rfl
        · rw [mem_singleton_iff] at hz₁
          rw [hz₁]
          exact hα_atom.trans (hatom_sep i h₂ (by omega) ⟨h₁.1, by omega⟩ h1 (z h₂) hz₂)
        · rw [mem_singleton_iff] at hz₂
          rw [hz₂, dist_comm]
          exact hα_atom.trans (hatom_sep i h₁ (by omega) ⟨h₂.1, by omega⟩ h2 (z h₁) hz₁)
        · exact hα_piece.trans (hpiece_sep i h₁ h₂ (by omega) (by omega) hne (z h₁) hz₁ (z h₂) hz₂)
      linarith
    exact measure_mono_null hdisj hbox_compl
  · simp

/-- Proposition 5.2: given `N ≥ 1`, `d ≥ 1`, `k ≤ N`, injective
atoms `x : Fin k → ℝ^d`, nonnegative antitone weights `b : Fin k → ℝ`, and a finite atomless Borel
measure `σ` on `ℝ^d` satisfying `N * b 0 - ∑ j, b j < σ.real Set.univ` (or `0 < σ.real Set.univ`
when `k = 0`), there exists a symmetric transport plan `P` on `(ℝ^d)^N` with marginals
`σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)`, supported outside an
`α`-diagonal neighborhood (`α > 0`), and having finite repulsive cost for every repulsive
modulus. -/
theorem exists_symmetric_plan_of_subordinate_mass {N d k : ℕ} [NeZero N] [NeZero d] (hk : k ≤ N)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hcond : (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) <
      σ.real Set.univ) :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧
      IsSymmetricMeasure P ∧
      P Set.univ = (σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) Set.univ ∧
      (∀ j : Fin N, P.map (Function.eval j) =
        σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) ∧
      P (offDiagonalRegion N d α) = 0 ∧
      ∀ {ω : ℝ → ℝ}, IsRepulsiveModulus ω → ∫⁻ z, repulsiveCost ω z ∂P < ⊤ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨P, γ, hγ, hsym, huniv, hmarg, hoff, hcost⟩ :=
      exists_symmetric_plan_of_isAtomless (N := N) σ
    refine ⟨P, γ, hγ, hsym, ?_, ?_, hoff, fun hω ↦ hcost hω⟩
    · simpa using huniv
    · intro j
      simpa using hmarg j
  · have hcond' : (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j < σ.real Set.univ := by
      have hdif :
          (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) =
            (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j := dite_eq_left hk0
      rwa [hdif] at hcond
    let diff : Fin k → ℝ := stepDiff b
    have hdiff_nonneg : ∀ i, 0 ≤ diff i := stepDiff_nonneg hb_nonneg hb_anti
    have hdiff_cond : ∑ i : Fin k, ((N - (i.1 + 1) : ℕ) : ℝ) * diff i < σ.real Set.univ := by
      rwa [sum_weighted_stepDiff hk hk0 b]
    obtain ⟨part⟩ := exists_subordinateAtomPartition hk x diff hdiff_nonneg σ hdiff_cond
    obtain ⟨δ_piece, hδ_piece, hpiece_sep⟩ := part.piece_sep
    obtain ⟨δ_atom, hδ_atom, hatom_sep⟩ := part.atom_sep
    obtain ⟨P_tau, γ_tau, hγ_tau, hP_tau_sym, _, hP_tau_marg, hP_tau_off, _⟩ :=
      exists_symmetric_plan_of_isAtomless (N := N) part.tau
    let P_layer : Fin k → Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ layerSymPlan part i
    let P : Measure (Fin N → EuclideanSpace ℝ (Fin d)) := P_tau + ∑ i : Fin k, P_layer i
    have hP_sym : IsSymmetricMeasure P :=
      hP_tau_sym.add (IsSymmetricMeasure.finset_sum Finset.univ fun i _ ↦
        isSymmetricMeasure_layerSymPlan part i)
    have hP_marg : ∀ j : Fin N, P.map (Function.eval j) =
        σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
      intro j
      have hmap_sum :
          (∑ i : Fin k, P_layer i).map (Function.eval j) =
            ∑ i : Fin k, (P_layer i).map (Function.eval j) := by
        refine Finset.induction_on Finset.univ (by simp) fun a s ha ih ↦ ?_
        rw [Finset.sum_insert ha, Measure.map_add _ _ (measurable_pi_apply j), ih,
          Finset.sum_insert ha]
      rw [Measure.map_add _ _ (measurable_pi_apply j), hP_tau_marg j, hmap_sum]
      simp_rw [P_layer, map_eval_layerSymPlan hk hdiff_nonneg part _ j]
      rw [Finset.sum_add_distrib]
      have hatom_sum :
          ∑ i : Fin k, ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 ≤ i.1),
            ENNReal.ofReal (diff i) • Measure.dirac (x r) =
          ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
        rw [sum_filter_le_comm k (fun r i ↦ ENNReal.ofReal (diff i) • Measure.dirac (x r))]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul,
          ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hdiff_nonneg i), sum_stepDiff_ge b r]
      rw [hatom_sum, ← add_assoc, add_right_comm, part.sum_eq]
    have hP_univ :
        P Set.univ = (σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) Set.univ := by
      let j₀ : Fin N := ⟨0, NeZero.pos N⟩
      have h1 : (P.map (Function.eval j₀)) Set.univ = P Set.univ := by
        rw [Measure.map_apply (measurable_pi_apply j₀) MeasurableSet.univ, Set.preimage_univ]
      rw [← h1, hP_marg j₀]
    obtain ⟨δ_atoms, hδ_atoms, hdist_atoms⟩ := exists_min_dist_injective x hx_inj
    let α : ℝ := min (min δ_piece δ_atom) (min γ_tau δ_atoms)
    have hα_pos : 0 < α := lt_min (lt_min hδ_piece hδ_atom) (lt_min hγ_tau hδ_atoms)
    have hP_off : P (offDiagonalRegion N d α) = 0 := by
      dsimp [P]
      rw [add_apply, finset_sum_measure_apply]
      have htau_le : P_tau (offDiagonalRegion N d α) = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) hP_tau_off
        rw [mem_offDiagonalRegion_iff] at hz ⊢
        rcases hz with ⟨a, c, hac, hlt⟩
        exact ⟨a, c, hac, lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hlayer_zero : ∀ i : Fin k, P_layer i (offDiagonalRegion N d α) = 0 := fun i ↦
        layerSymPlan_offDiagonalRegion_eq_zero part hpiece_sep hatom_sep
          ((min_le_left _ _).trans (min_le_left _ _))
          ((min_le_left _ _).trans (min_le_right _ _))
          (fun r₁ r₂ hne ↦ ((min_le_right _ _).trans (min_le_right _ _)).trans
            (hdist_atoms r₁ r₂ hne))
          i
      simp [htau_le, hlayer_zero]
    have hP_fin : IsFiniteMeasure P := by
      refine ⟨?_⟩
      rw [hP_univ, add_apply, finset_sum_measure_apply]
      refine ENNReal.add_lt_top.mpr ⟨measure_lt_top σ Set.univ,
        ENNReal.sum_lt_top.mpr fun r _ ↦ ?_⟩
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    refine ⟨P, α, hα_pos, hP_sym, hP_univ, hP_marg, hP_off, fun hω ↦ ?_⟩
    exact lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hα_pos hP_off

/-! ### Theorem 5.3: Finiteness of repulsive transport cost with at most `N` atoms -/

/-- Theorem 5.3: if `N ≥ 1`, `d ≥ 1`, `k ≤ N`, and a Borel
probability measure `ρ` on `ℝ^d` decomposes as `ρ = σ + ∑ j : Fin k, ENNReal.ofReal (b j) •
Measure.dirac (x j)` with `σ` atomless, `x` injective, `b` positive and antitone, and
`concentration ρ < (N : ℝ≥0∞)⁻¹`, then `symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤`
for every repulsive modulus `ω`. -/
theorem exists_symmetric_plan_of_le_N_atoms {N d k : ℕ} [NeZero N] [NeZero d] (hk : k ≤ N)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_pos : ∀ j, 0 < b j) (hb_anti : Antitone b)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_eq : ρ = σ + ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j))
    (hconc : concentration ρ < (N : ℝ≥0∞)⁻¹)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ := by
  have hsum_univ : σ.real Set.univ + ∑ j : Fin k, b j = 1 := by
    have h1 : ρ Set.univ = 1 := measure_univ
    rw [hρ_eq, add_apply, finset_sum_measure_apply] at h1
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hb_pos j).le)] at h1
    have h1_real := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top σ Set.univ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ (hb_pos j).le),
      ENNReal.toReal_one] at h1_real
    exact h1_real
  have hcond :
      (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) <
        σ.real Set.univ := by
    split_ifs with hk0
    · have hb0_le : ENNReal.ofReal (b ⟨0, hk0⟩) ≤ ρ {x ⟨0, hk0⟩} := by
        rw [hρ_eq, add_apply, finset_sum_measure_apply]
        have hσ0 : σ {x ⟨0, hk0⟩} = 0 := measure_singleton _
        rw [hσ0, zero_add]
        have hterm :
            ENNReal.ofReal (b ⟨0, hk0⟩) =
              (ENNReal.ofReal (b ⟨0, hk0⟩) • Measure.dirac (x ⟨0, hk0⟩)) {x ⟨0, hk0⟩} := by
          simp
        rw [hterm]
        exact Finset.single_le_sum
          (f := fun j : Fin k ↦ (ENNReal.ofReal (b j) • Measure.dirac (x j)) {x ⟨0, hk0⟩})
          (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨0, hk0⟩ : Fin k))
      have hb0_lt : ENNReal.ofReal (b ⟨0, hk0⟩) < (N : ℝ≥0∞)⁻¹ :=
        lt_of_le_of_lt (hb0_le.trans (le_concentration ρ (x ⟨0, hk0⟩))) hconc
      have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hinv_ne_top : (N : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN_ne0
      have hb0_real : b ⟨0, hk0⟩ < (N : ℝ)⁻¹ := by
        have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinv_ne_top).mpr hb0_lt
        rw [ENNReal.toReal_ofReal (hb_pos _).le, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hlt
        exact hlt
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
      have hNb0 : (N : ℝ) * b ⟨0, hk0⟩ < 1 := by
        calc
          (N : ℝ) * b ⟨0, hk0⟩ < (N : ℝ) * (N : ℝ)⁻¹ := mul_lt_mul_of_pos_left hb0_real hN_pos
          _ = 1 := mul_inv_cancel₀ hN_pos.ne'
      linarith
    · have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk_eq
      simp at hsum_univ
      linarith
  obtain ⟨P, _, _, hP_sym, hP_univ, hP_marg, _, hP_cost⟩ :=
    exists_symmetric_plan_of_subordinate_mass hk x hx_inj b (fun j ↦ (hb_pos j).le) hb_anti
      σ hcond
  have hP_prob : IsProbabilityMeasure P :=
    ({ measure_univ := by rw [hP_univ, ← hρ_eq, measure_univ] } : IsProbabilityMeasure P)
  have hP_coup : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ) :=
    { marginal_eq := fun j ↦ (hP_marg j).trans hρ_eq.symm }
  exact lt_of_le_of_lt (symMultiTransportCost_le_of_isSymmetricMeasure hP_coup hP_sym) (hP_cost hω)

end Papers.arxiv_1702_06301

end
