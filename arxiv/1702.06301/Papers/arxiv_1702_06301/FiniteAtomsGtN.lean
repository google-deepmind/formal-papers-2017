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
public import Papers.arxiv_1702_06301.FiniteAtomsSubN

/-!
# Repulsive Multi-Marginal Optimal Transport: More Than `N` Atoms

This module formalizes the remainder of Subsection 5.2 (Definition 4, Remark 1, and Theorem 5.6)
of Ugo Bindini, *Marginals with finite repulsive cost* (`arXiv:1702.06301v5`).

Given $k > N$ atoms $x_1, \dots, x_k \in \mathbb{R}^d$ ($d \ge 1$) with antitone non-negative
weights $b_1 \ge \dots \ge b_k \ge 0$ and a finite atomless Borel measure $\sigma$ on $\mathbb{R}^d$
satisfying $N b_1 - \sum_{j=1}^k b_j < \lvert\sigma\rvert$, we extract the maximal fast-decreasing
initial prefix $(b_1, \dots, b_\ell)$ ($0 \le \ell < N$), apply the discrete construction on
$(b_{\ell+1}, \dots, b_k)$ in dimension $N - \ell$, lift iteratively to $(\mathbb{R}^d)^N$ via
symmetrized single-coordinate Dirac insertions, and combine with the subordinate partition plan for
$\sigma + \sum_{i=1}^\ell (b_i - q_\ell) \delta_{x_i}$.

## Main declarations

* `IsFastDecreasingPrefix`: fast-decreasing prefix predicate
  `(N - (j + 1)) * b j > ∑_{i > j} b i` for all `j < ℓ` (Definition 4 / Remark 1).
* `maximalFastDecreasingLength`: the maximal fast-decreasing prefix length `ℓ < N` when
  `k > N` and `(N - 1) * b 0 > ∑_{j ≥ 1} b j`, together with its boundary inequalities.
* `exists_symmetric_plan_of_finite_atoms`: unified existence of a symmetric transport plan `P`
  supported outside `offDiagonalRegion N d α` (`α > 0`) with marginals
  `σ + ∑_{j : Fin k} b j δ_{x j}` for any finite `k ≥ 0` whenever
  `N * b 0 - ∑_{j : Fin k} b j < σ.real Set.univ`.
* `exists_symmetric_plan_of_gt_N_atoms`: Theorem 5.6, finiteness of `symMultiTransportCost` for
  every repulsive modulus `ω` when a Borel probability measure `ρ` has `k > N` atoms and
  `concentration ρ < (N : ℝ≥0∞)⁻¹`.

## Source correspondence

`arXiv:1702.06301v5`, Section 5, Subsection 5.2 ("The number of atoms is greater than $N$"):
* Definition 4 & Remark 1: `IsFastDecreasingPrefix`, `maximalFastDecreasingLength`,
  `maximalFastDecreasingLength_lt`, `maximalFastDecreasingLength_tail_le`,
  `maximalFastDecreasingLength_prev_gt`.
* Theorem 5.6: `exists_symmetric_plan_of_finite_atoms`, `exists_symmetric_plan_of_gt_N_atoms`.

## Implementation notes

In `arXiv:1702.06301v5` (Definition 4 and Remark 1), the fast-decreasing condition on
$(b_1, \dots, b_\ell)$ is stated for $j = 1, \dots, \ell - 1$ rather than $j = 1, \dots, \ell$.
Requiring $(N - j) b_j > \sum_{i > j} b_i$ for all $j = 1, \dots, \ell$ (`j < ℓ` in 0-based
indexing) ensures $\ell < N$, $(N - \ell - 1) b_{\ell+1} \le \sum_{i > \ell+1} b_i$, and
$b_\ell > q_\ell$, completing the proof of Theorem 5.6. See `README.md` for details.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1702_06301

/-! ### Fast-decreasing prefixes (Definition 4 & Remark 1) -/

/-- A prefix of length `ℓ ≤ k` of a weight vector `b : Fin k → ℝ` is *fast decreasing* for
dimension `N` if `(N - (j + 1)) * b j > ∑_{i = j + 1}^{k - 1} b i` for every `0 ≤ j < ℓ`. -/
def IsFastDecreasingPrefix (N : ℕ) {k : ℕ} (b : Fin k → ℝ) (ℓ : ℕ) : Prop :=
  ∃ hℓk : ℓ ≤ k, ∀ (j : ℕ) (hj : j < ℓ),
    ((N - (j + 1) : ℕ) : ℝ) * b ⟨j, Nat.lt_of_lt_of_le hj hℓk⟩ >
      ∑ i ∈ Finset.Ico (j + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0

theorem isFastDecreasingPrefix_def (N : ℕ) {k : ℕ} (b : Fin k → ℝ) (ℓ : ℕ) :
    IsFastDecreasingPrefix N b ℓ ↔
      ∃ hℓk : ℓ ≤ k, ∀ (j : ℕ) (hj : j < ℓ),
        ((N - (j + 1) : ℕ) : ℝ) * b ⟨j, Nat.lt_of_lt_of_le hj hℓk⟩ >
          ∑ i ∈ Finset.Ico (j + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0 :=
  Iff.rfl

private theorem isFastDecreasingPrefix_lt_N {N k : ℕ} (hN : 1 ≤ N) {b : Fin k → ℝ}
    (hb_nonneg : ∀ j, 0 ≤ b j) {ℓ : ℕ} (hfd : IsFastDecreasingPrefix N b ℓ) :
    ℓ < N := by
  have hℓk : ℓ ≤ k := hfd.1
  by_contra hge
  push Not at hge
  have hlt : N - 1 < ℓ := by omega
  have hN1 := hfd.2 (N - 1) hlt
  have hsub : N - (N - 1 + 1) = 0 := by omega
  rw [hsub, Nat.cast_zero, zero_mul] at hN1
  have hsum_nonneg :
      0 ≤ ∑ i ∈ Finset.Ico (N - 1 + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact hb_nonneg _
    · exact le_rfl
  linarith

/-- When `2 ≤ N < k`, weights `b : Fin k → ℝ` are non-negative, and
`∑_{j ≥ 1} b j < (N - 1) * b 0`, the maximal length `ℓ` of a fast-decreasing initial prefix. -/
def maximalFastDecreasingLength {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    (b : Fin k → ℝ)
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun ℓ ↦ IsFastDecreasingPrefix N b ℓ)).max'
    ⟨1, by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, fun j hj ↦ ?_⟩⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hgt⟩

private theorem maximalFastDecreasingLength_mem {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    {b : Fin k → ℝ}
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) :
    let ℓ := maximalFastDecreasingLength hN hk b hgt
    1 ≤ ℓ ∧ ℓ ≤ N ∧ IsFastDecreasingPrefix N b ℓ := by
  intro ℓ
  classical
  have h1 : 1 ∈ (Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, by omega⟩, ⟨by omega, fun j hj ↦ ?_⟩⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hgt
  have hmem :
      ((Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m)).max' ⟨1, h1⟩ ∈
        (Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m) :=
    Finset.max'_mem _ ⟨1, h1⟩
  have heq : ℓ = ((Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m)).max' ⟨1, h1⟩ := by
    dsimp only [ℓ, maximalFastDecreasingLength]
  rw [heq]
  rw [Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

theorem one_le_maximalFastDecreasingLength {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    {b : Fin k → ℝ}
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) :
    1 ≤ maximalFastDecreasingLength hN hk b hgt :=
  (maximalFastDecreasingLength_mem hN hk hgt).1

theorem maximalFastDecreasingLength_lt {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j)
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) :
    maximalFastDecreasingLength hN hk b hgt < N :=
  isFastDecreasingPrefix_lt_N (by omega) hb_nonneg
    (maximalFastDecreasingLength_mem hN hk hgt).2.2

theorem maximalFastDecreasingLength_prev_gt {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j)
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) :
    let ℓ := maximalFastDecreasingLength hN hk b hgt
    (∑ i ∈ Finset.Ico ℓ k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - ℓ : ℕ) : ℝ) * b ⟨ℓ - 1, by
        have hlt := maximalFastDecreasingLength_lt hN hk hb_nonneg hgt
        omega⟩ := by
  intro ℓ
  obtain ⟨h1, _, hfd⟩ := maximalFastDecreasingLength_mem hN hk hgt
  have hlt : ℓ < N := maximalFastDecreasingLength_lt hN hk hb_nonneg hgt
  have hprev := hfd.2 (ℓ - 1) (by omega)
  have heq_idx : ℓ - 1 + 1 = ℓ := by omega
  simpa only [heq_idx] using hprev

theorem maximalFastDecreasingLength_tail_le {N k : ℕ} (hN : 2 ≤ N) (hk : N < k)
    {b : Fin k → ℝ} (hb_nonneg : ∀ j, 0 ≤ b j)
    (hgt : (∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0) <
      ((N - 1 : ℕ) : ℝ) * b ⟨0, by omega⟩) :
    let ℓ := maximalFastDecreasingLength hN hk b hgt
    ((N - (ℓ + 1) : ℕ) : ℝ) * b ⟨ℓ, by
      have hlt := maximalFastDecreasingLength_lt hN hk hb_nonneg hgt
      omega⟩ ≤
      ∑ i ∈ Finset.Ico (ℓ + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
  intro ℓ
  classical
  obtain ⟨h1, _, hfd⟩ := maximalFastDecreasingLength_mem hN hk hgt
  have hlt : ℓ < N := maximalFastDecreasingLength_lt hN hk hb_nonneg hgt
  by_contra hnot
  push Not at hnot
  have hfd_succ : IsFastDecreasingPrefix N b (ℓ + 1) := by
    refine ⟨by omega, fun j hj ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | rfl
    · exact hfd.2 j hjlt
    · exact hnot
  have hmem_succ :
      ℓ + 1 ∈ (Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m) := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hfd_succ⟩
  have hle_max : ℓ + 1 ≤ ℓ := by
    have hle := Finset.le_max'
      ((Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m)) (ℓ + 1) hmem_succ
    have heq :
        ((Finset.Icc 1 N).filter (fun m ↦ IsFastDecreasingPrefix N b m)).max'
          ⟨ℓ + 1, hmem_succ⟩ = ℓ := by
      dsimp only [ℓ, maximalFastDecreasingLength]
    exact heq ▸ hle
  omega

/-! ### Lifting a purely atomic plan across fast-decreasing top atoms -/

private lemma finset_sum_measure_apply_gtN {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma exists_min_dist_injective_gtN {d k : ℕ}
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x) :
    ∃ δ > 0, ∀ i j : Fin k, i ≠ j → δ ≤ dist (x i) (x j) := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin k × Fin k ↦ p.1 ≠ p.2)
  by_cases hne : pairs.Nonempty
  · refine ⟨pairs.inf' hne (fun p ↦ dist (x p.1) (x p.2)), ?_, ?_⟩
    · rw [gt_iff_lt, Finset.lt_inf'_iff]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact dist_pos.mpr (hx_inj.ne hp.2)
    · intro i j hij
      exact Finset.inf'_le (fun p : Fin k × Fin k ↦ dist (x p.1) (x p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  · refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
    exfalso
    exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩⟩

private lemma lift_purely_atomic_one_step {M d : ℕ} (hM : 1 ≤ M)
    (R : Measure (Fin M → EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure R]
    (hR_sym : IsSymmetricMeasure R)
    (y : EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (hyS : y ∉ S)
    {α : ℝ}
    (hR_diag : R (offDiagonalRegion M d α) = 0)
    (hR_supp : R (Set.pi Set.univ fun _ ↦ S)ᶜ = 0)
    (hdist_y : ∀ z ∈ S, α ≤ dist y z)
    (q : ℝ)
    (hR_univ : R Set.univ = ENNReal.ofReal ((M : ℝ) * q))
    (μ_rest : Measure (EuclideanSpace ℝ (Fin d)))
    (hR_marg : ∀ i : Fin M, R.map (Function.eval i) = μ_rest) :
    let R' : Measure (Fin (M + 1) → EuclideanSpace ℝ (Fin d)) :=
      ((M : ℝ≥0∞))⁻¹ • ∑ j : Fin (M + 1), insertCoordMeasure R j (Measure.dirac y)
    IsFiniteMeasure R' ∧
    IsSymmetricMeasure R' ∧
    R' Set.univ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * q) ∧
    (∀ i : Fin (M + 1), R'.map (Function.eval i) =
      ENNReal.ofReal q • Measure.dirac y + μ_rest) ∧
    R' (offDiagonalRegion (M + 1) d α) = 0 ∧
    R' (Set.pi Set.univ fun _ ↦ insert y S)ᶜ = 0 := by
  intro R'
  have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_netop : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hR'_univ : R' Set.univ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * q) := by
    simp only [R', smul_apply, finset_sum_measure_apply_gtN, insertCoordMeasure_univ, measure_univ,
      mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    rw [hR_univ, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    calc
      (M : ℝ≥0∞)⁻¹ * (((M + 1 : ℕ) : ℝ≥0∞) * ((M : ℝ≥0∞) * ENNReal.ofReal q))
          = ((M + 1 : ℕ) : ℝ≥0∞) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)) * ENNReal.ofReal q := by ring
      _ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * q) := by
            rw [ENNReal.inv_mul_cancel hM_ne0 hM_netop, mul_one,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hR'_fin : IsFiniteMeasure R' :=
    ⟨by rw [hR'_univ]; exact ENNReal.ofReal_lt_top⟩
  have hR'_sym : IsSymmetricMeasure R' :=
    (isSymmetricMeasure_sum_insertCoordMeasure hR_sym (Measure.dirac y)).smul _
  have hR'_marg : ∀ i : Fin (M + 1), R'.map (Function.eval i) =
      ENNReal.ofReal q • Measure.dirac y + μ_rest := by
    intro i
    rw [Measure.map_smul]
    swap
    · exact (measurable_pi_apply i).aemeasurable
    have hmap_sum :
        (∑ j : Fin (M + 1), insertCoordMeasure R j (Measure.dirac y)).map (Function.eval i) =
          ∑ j : Fin (M + 1),
            (insertCoordMeasure R j (Measure.dirac y)).map (Function.eval i) := by
      refine Finset.induction_on Finset.univ (by simp) fun u s hu ih ↦ ?_
      rw [Finset.sum_insert hu, Measure.map_add _ _ (measurable_pi_apply i), ih,
        Finset.sum_insert hu]
    rw [hmap_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      map_eval_insertCoordMeasure_same, hR_univ,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_smul]
    have herase_sum :
        (∑ j ∈ Finset.univ.erase i,
          (insertCoordMeasure R j (Measure.dirac y)).map (Function.eval i)) =
        (M : ℝ≥0∞) • μ_rest := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          (insertCoordMeasure R j (Measure.dirac y)).map (Function.eval i) = μ_rest := by
        intro j hj
        rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1.symm with ⟨r, rfl⟩
        rw [map_eval_insertCoordMeasure_succAbove, measure_univ, one_smul, hR_marg r]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
        ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
    simp only [herase_sum, smul_add, smul_smul, ← mul_assoc,
      ENNReal.inv_mul_cancel hM_ne0 hM_netop, one_mul, one_smul]
  have hR'_diag : R' (offDiagonalRegion (M + 1) d α) = 0 := by
    simp only [R', smul_apply, finset_sum_measure_apply_gtN, smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    let A : Set (Fin M → EuclideanSpace ℝ (Fin d)) :=
      (offDiagonalRegion M d α)ᶜ ∩ (Set.pi Set.univ fun _ ↦ S)
    refine insertCoordMeasure_measure_eq_zero_of_forall R j (Measure.dirac y)
      (A := A) (B := {y}) ?_ (by simp) ?_
    · have hAc : Aᶜ = offDiagonalRegion M d α ∪ (Set.pi Set.univ fun _ ↦ S)ᶜ := by
        dsimp only [A]
        rw [Set.compl_inter, compl_compl]
      rw [hAc]
      exact measure_union_null hR_diag hR_supp
    · intro z hz w hw hmem
      rw [Set.mem_singleton_iff] at hw
      subst hw
      rw [mem_offDiagonalRegion_iff] at hmem
      rcases hmem with ⟨u, v, huv, hlt⟩
      by_cases huj : u = j
      · subst huj
        rcases Fin.exists_succAbove_eq huv.symm with ⟨r, rfl⟩
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt
        exact not_lt_of_ge (hdist_y (z r) (hz.2 r (Set.mem_univ r))) hlt
      · by_cases hvj : v = j
        · subst hvj
          rcases Fin.exists_succAbove_eq huv with ⟨r, rfl⟩
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hlt
          rw [dist_comm] at hlt
          exact not_lt_of_ge (hdist_y (z r) (hz.2 r (Set.mem_univ r))) hlt
        · rcases Fin.exists_succAbove_eq huj with ⟨r₁, rfl⟩
          rcases Fin.exists_succAbove_eq hvj with ⟨r₂, rfl⟩
          simp only [Fin.insertNth_apply_succAbove] at hlt
          have hr : r₁ ≠ r₂ := fun h ↦ huv (congrArg j.succAbove h)
          have hge : α ≤ dist (z r₁) (z r₂) := by
            by_contra hlt₁
            exact hz.1 ⟨r₁, r₂, hr, lt_of_not_ge hlt₁⟩
          exact not_lt_of_ge hge hlt
  have hR'_supp : R' (Set.pi Set.univ fun _ ↦ insert y S)ᶜ = 0 := by
    simp only [R', smul_apply, finset_sum_measure_apply_gtN, smul_eq_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    refine insertCoordMeasure_measure_eq_zero_of_forall R j (Measure.dirac y)
      (A := Set.pi Set.univ fun _ ↦ S) (B := {y}) hR_supp (by simp) ?_
    intro z hz w hw hmem
    rw [Set.mem_singleton_iff] at hw
    subst w
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left] at hmem
    apply hmem
    intro u
    by_cases huj : u = j
    · subst u
      simp only [Fin.insertNth_apply_same]
      exact Set.mem_insert y S
    · rcases Fin.exists_succAbove_eq huj with ⟨r, rfl⟩
      simp only [Fin.insertNth_apply_succAbove]
      exact Set.mem_insert_of_mem y (hz r (Set.mem_univ r))
  exact ⟨hR'_fin, hR'_sym, hR'_univ, hR'_marg, hR'_diag, hR'_supp⟩

private lemma exists_lifted_atomic_plan {N k d ℓ : ℕ} (hℓN : ℓ < N) (hk : N < k)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (htail_le : ((N - (ℓ + 1) : ℕ) : ℝ) * b ⟨ℓ, by omega⟩ ≤
      ∑ i ∈ Finset.Ico (ℓ + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0) :
    let p_ℓ : ℝ := ∑ i ∈ Finset.Ico ℓ k, if hi : i < k then b ⟨i, hi⟩ else 0
    let q_ℓ : ℝ := p_ℓ / ((N - ℓ : ℕ) : ℝ)
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧
      IsFiniteMeasure P ∧
      IsSymmetricMeasure P ∧
      (∀ i : Fin N, P.map (Function.eval i) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < ℓ),
          ENNReal.ofReal q_ℓ • Measure.dirac (x r)) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ℓ ≤ r.1),
          ENNReal.ofReal (b r) • Measure.dirac (x r))) ∧
      P (offDiagonalRegion N d α) = 0 := by
  intro p_ℓ q_ℓ
  have hNℓ_pos : 0 < N - ℓ := by omega
  have hNℓ_real_pos : (0 : ℝ) < ((N - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr hNℓ_pos
  have hp_nonneg : 0 ≤ p_ℓ := by
    dsimp only [p_ℓ]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact hb_nonneg _
    · exact le_rfl
  have hq_nonneg : 0 ≤ q_ℓ := div_nonneg hp_nonneg hNℓ_real_pos.le
  obtain ⟨δ_atoms, hδ_atoms, hdist_atoms⟩ := exists_min_dist_injective_gtN x hx_inj
  let k₀ : ℕ := k - ℓ
  let x₀ : Fin k₀ → EuclideanSpace ℝ (Fin d) := fun m ↦ x ⟨ℓ + m.1, by omega⟩
  let b₀ : Fin k₀ → ℝ := fun m ↦ b ⟨ℓ + m.1, by omega⟩
  have hx₀_inj : Function.Injective x₀ := by
    intro m₁ m₂ heq
    have hfin := hx_inj heq
    ext
    have := congrArg Fin.val hfin
    dsimp at this
    omega
  have hb₀_nonneg : ∀ m, 0 ≤ b₀ m := fun m ↦ hb_nonneg _
  have hb₀_anti : Antitone b₀ := fun m₁ m₂ hm ↦
    hb_anti (show (⟨ℓ + m₁.1, by omega⟩ : Fin k) ≤ ⟨ℓ + m₂.1, by omega⟩ by
      change ℓ + m₁.1 ≤ ℓ + m₂.1; omega)
  have hcond₀ : (((N - ℓ) - 1 : ℕ) : ℝ) * b₀ ⟨0, by omega⟩ ≤
      ∑ j ∈ Finset.Ico 1 k₀, if hj : j < k₀ then b₀ ⟨j, hj⟩ else 0 := by
    have hsub : (N - ℓ) - 1 = N - (ℓ + 1) := by omega
    have hb₀0 : b₀ ⟨0, by omega⟩ = b ⟨ℓ, by omega⟩ := rfl
    have hsum_eq : (∑ j ∈ Finset.Ico 1 k₀, if hj : j < k₀ then b₀ ⟨j, hj⟩ else 0) =
        ∑ i ∈ Finset.Ico (ℓ + 1) k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
      refine Finset.sum_bij (fun j _ ↦ ℓ + j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        exact ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨i - ℓ, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have hjk₀ : j < k₀ := hj.2
        have hℓjk : ℓ + j < k := by omega
        simp [b₀, hjk₀, hℓjk]
    rw [hsub, hb₀0, hsum_eq]
    exact htail_le
  obtain ⟨P₀, α₀, hα₀_pos, hP₀_fin, hP₀_sym, hP₀_marg, hP₀_diag, hP₀_supp⟩ :=
    exists_purely_atomic_symmetric_plan hNℓ_pos (show N - ℓ < k₀ by omega)
      x₀ hx₀_inj b₀ hb₀_nonneg hb₀_anti hcond₀
  let α : ℝ := min α₀ δ_atoms
  have hα_pos : 0 < α := lt_min hα₀_pos hδ_atoms
  let tailMeas : Measure (EuclideanSpace ℝ (Fin d)) :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ℓ ≤ r.1),
      ENNReal.ofReal (b r) • Measure.dirac (x r)
  have hP₀_marg' : ∀ i : Fin (N - ℓ), P₀.map (Function.eval i) = tailMeas := by
    intro i
    rw [hP₀_marg i]
    dsimp only [tailMeas]
    refine Finset.sum_bij (fun (m : Fin k₀) _ ↦ (⟨ℓ + m.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro m _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro m₁ _ m₂ _ heq
      ext
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · intro r hr
      rw [Finset.mem_filter] at hr
      refine ⟨⟨r.1 - ℓ, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp
      omega
    · intro _ _
      rfl
  have hP₀_univ : P₀ Set.univ = ENNReal.ofReal (((N - ℓ : ℕ) : ℝ) * q_ℓ) := by
    let i₀ : Fin (N - ℓ) := ⟨0, hNℓ_pos⟩
    have h1 : (P₀.map (Function.eval i₀)) Set.univ = P₀ Set.univ := by
      rw [Measure.map_apply (measurable_pi_apply i₀) MeasurableSet.univ, Set.preimage_univ]
    rw [← h1, hP₀_marg' i₀]
    dsimp only [tailMeas]
    rw [finset_sum_measure_apply_gtN]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ hb_nonneg r)]
    congr 1
    have hsum_p : (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ℓ ≤ r.1), b r) = p_ℓ := by
      dsimp only [p_ℓ]
      refine Finset.sum_bij (fun (r : Fin k) _ ↦ r.1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_Ico]
        exact ⟨hr.2, r.2⟩
      · intro r₁ _ r₂ _ heq
        exact Fin.ext heq
      · intro i hi
        rw [Finset.mem_Ico] at hi
        exact ⟨⟨i, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, rfl⟩
      · intro r _
        simp
    rw [hsum_p]
    dsimp only [q_ℓ]
    exact (mul_div_cancel₀ p_ℓ hNℓ_real_pos.ne').symm
  have hP₀_diag' : P₀ (offDiagonalRegion (N - ℓ) d α) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) hP₀_diag
    rw [mem_offDiagonalRegion_iff] at hz ⊢
    rcases hz with ⟨a, c, hac, hlt⟩
    exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_left _ _)⟩
  have hP₀_supp' :
      P₀ (Set.pi Set.univ fun _ ↦ {z | ∃ r : Fin k, ℓ ≤ r.1 ∧ x r = z})ᶜ = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) hP₀_supp
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_range] at hz ⊢
    intro hall
    apply hz
    intro u
    obtain ⟨m, hm⟩ := hall u
    exact ⟨⟨ℓ + m.1, by omega⟩, by dsimp; omega, hm⟩
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ ℓ),
      ∃ R : Measure (Fin (N - ℓ + s) → EuclideanSpace ℝ (Fin d)),
        IsFiniteMeasure R ∧
        IsSymmetricMeasure R ∧
        R Set.univ = ENNReal.ofReal (((N - ℓ + s : ℕ) : ℝ) * q_ℓ) ∧
        (∀ i : Fin (N - ℓ + s), R.map (Function.eval i) =
          (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ℓ - s ≤ r.1 ∧ r.1 < ℓ),
            ENNReal.ofReal q_ℓ • Measure.dirac (x r)) + tailMeas) ∧
        R (offDiagonalRegion (N - ℓ + s) d α) = 0 ∧
        R (Set.pi Set.univ fun _ ↦ {z | ∃ r : Fin k, ℓ - s ≤ r.1 ∧ x r = z})ᶜ = 0 by
    obtain ⟨R, hR_fin, hR_sym, _, hR_marg, hR_diag, _⟩ := hstep ℓ le_rfl
    have hdim : N - ℓ + ℓ = N := Nat.sub_add_cancel (le_of_lt hℓN)
    rw [← hdim]
    refine ⟨R, α, hα_pos, hR_fin, hR_sym, fun i ↦ ?_, hR_diag⟩
    rw [hR_marg i]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext r
    simp
  intro s
  induction s with
  | zero =>
      intro _
      rw [Nat.add_zero]
      refine ⟨P₀, hP₀_fin, hP₀_sym, hP₀_univ, fun i ↦ ?_, hP₀_diag', hP₀_supp'⟩
      rw [hP₀_marg' i]
      have hemp : Finset.univ.filter (fun r : Fin k ↦ ℓ - 0 ≤ r.1 ∧ r.1 < ℓ) = ∅ := by
        ext r
        simp
      rw [hemp, Finset.sum_empty, zero_add]
  | succ s ih =>
      intro hs
      obtain ⟨R, hR_fin, hR_sym, hR_univ, hR_marg, hR_diag, hR_supp⟩ := ih (by omega)
      let idx : Fin k := ⟨ℓ - (s + 1), by omega⟩
      let S : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ r : Fin k, ℓ - s ≤ r.1 ∧ x r = z}
      have hyS : x idx ∉ S := by
        rintro ⟨r, hr, heq⟩
        have hfin := hx_inj heq
        have hval := congrArg Fin.val hfin
        dsimp [idx] at hval
        omega
      have hdist_y : ∀ z ∈ S, α ≤ dist (x idx) z := by
        rintro z ⟨r, hr, rfl⟩
        refine le_trans (min_le_right _ _) (hdist_atoms idx r fun heq ↦ ?_)
        have hval := congrArg Fin.val heq
        dsimp [idx] at hval
        omega
      have hM : 1 ≤ N - ℓ + s := by omega
      let R' : Measure (Fin (N - ℓ + s + 1) → EuclideanSpace ℝ (Fin d)) :=
        (((N - ℓ + s : ℕ) : ℝ≥0∞))⁻¹ •
          ∑ j : Fin (N - ℓ + s + 1), insertCoordMeasure R j (Measure.dirac (x idx))
      have hstep1 := lift_purely_atomic_one_step hM R hR_sym (x idx) S hyS
        hR_diag hR_supp hdist_y q_ℓ hR_univ
        ((∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ ℓ - s ≤ r.1 ∧ r.1 < ℓ),
          ENNReal.ofReal q_ℓ • Measure.dirac (x r)) + tailMeas)
        hR_marg
      rcases hstep1 with ⟨hR'_fin, hR'_sym, hR'_univ, hR'_marg, hR'_diag, hR'_supp⟩
      rw [← Nat.add_assoc]
      refine ⟨R', hR'_fin, hR'_sym, hR'_univ, fun i ↦ ?_, hR'_diag, ?_⟩
      · rw [hR'_marg i, ← add_assoc]
        congr 1
        have hfilter_eq :
            Finset.univ.filter (fun r : Fin k ↦ ℓ - (s + 1) ≤ r.1 ∧ r.1 < ℓ) =
              insert idx (Finset.univ.filter (fun r : Fin k ↦ ℓ - s ≤ r.1 ∧ r.1 < ℓ)) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, idx]
          omega
        have hnotmem :
            idx ∉ Finset.univ.filter (fun r : Fin k ↦ ℓ - s ≤ r.1 ∧ r.1 < ℓ) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]
          omega
        rw [hfilter_eq, Finset.sum_insert hnotmem]
      · have hins_eq :
            insert (x idx) S = {z | ∃ r : Fin k, ℓ - (s + 1) ≤ r.1 ∧ x r = z} := by
          ext z
          simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, S, idx]
          constructor
          · rintro (rfl | ⟨r, hr, rfl⟩)
            · exact ⟨idx, by dsimp [idx]; omega, rfl⟩
            · exact ⟨r, by omega, rfl⟩
          · rintro ⟨r, hr, rfl⟩
            rcases eq_or_lt_of_le hr with heq | hlt
            · left
              congr 1
              ext
              dsimp [idx]
              omega
            · right
              exact ⟨r, by omega, rfl⟩
        rwa [← hins_eq]

/-! ### Unified finite-atom transport plan and Theorem 5.6 -/

/-- Unified finite-atom construction: for `N ≥ 1`, `d ≥ 1`, any `k ≥ 0`, distinct points
`x : Fin k → ℝ^d`, non-negative antitone weights `b : Fin k → ℝ`, and a finite atomless Borel
measure `σ` on `ℝ^d` satisfying `N * b 0 - ∑ j, b j < σ.real Set.univ` (or `0 < σ.real Set.univ`
when `k = 0`), there exist `α > 0` and a finite symmetric measure `P` on `(ℝ^d)^N` with marginals
`σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)`, giving zero mass to
`offDiagonalRegion N d α`, and having finite repulsive cost for every repulsive modulus `ω`. -/
theorem exists_symmetric_plan_of_finite_atoms {N d k : ℕ} [NeZero N] [NeZero d]
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_nonneg : ∀ j, 0 ≤ b j) (hb_anti : Antitone b)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hcond : (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) <
      σ.real Set.univ) :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (α : ℝ),
      0 < α ∧
      IsFiniteMeasure P ∧
      IsSymmetricMeasure P ∧
      P Set.univ = (σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) Set.univ ∧
      (∀ j : Fin N, P.map (Function.eval j) =
        σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) ∧
      P (offDiagonalRegion N d α) = 0 ∧
      ∀ {ω : ℝ → ℝ}, IsRepulsiveModulus ω → ∫⁻ z, repulsiveCost ω z ∂P < ⊤ := by
  by_cases hkN : k ≤ N
  · obtain ⟨P, α, hα, hsym, huniv, hmarg, hoff, hcost⟩ :=
      exists_symmetric_plan_of_subordinate_mass hkN x hx_inj b hb_nonneg hb_anti σ hcond
    have hP_fin : IsFiniteMeasure P := by
      refine ⟨?_⟩
      rw [huniv, add_apply, finset_sum_measure_apply_gtN]
      refine ENNReal.add_lt_top.mpr ⟨measure_lt_top σ Set.univ,
        ENNReal.sum_lt_top.mpr fun r _ ↦ ?_⟩
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    exact ⟨P, α, hα, hP_fin, hsym, huniv, hmarg, hoff, fun hω ↦ hcost hω⟩
  · push Not at hkN
    have hk0 : 0 < k := by omega
    have hcond' : (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j < σ.real Set.univ := by
      have hdif :
          (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) =
            (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j := dite_eq_left hk0
      rwa [hdif] at hcond
    have hsum_split : (∑ j : Fin k, b j) =
        b ⟨0, hk0⟩ + ∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_bij (fun (m : Fin k') _ ↦ (m : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro m _
        rw [Finset.mem_Ico]
        exact ⟨by omega, Nat.succ_lt_succ m.2⟩
      · intro m₁ _ m₂ _ heq
        ext
        omega
      · intro i hi
        rw [Finset.mem_Ico] at hi
        refine ⟨⟨i - 1, Nat.sub_lt_right_of_lt_add hi.1 hi.2⟩, Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro m _
        have hm1 : (m : ℕ) + 1 < k' + 1 := Nat.succ_lt_succ m.2
        rw [dite_eq_left hm1]
        rfl
    by_cases hbranch :
        ((N - 1 : ℕ) : ℝ) * b ⟨0, hk0⟩ ≤
          ∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0
    · obtain ⟨P_atom, α₁, hα₁, hatom_fin, hatom_sym, hatom_marg, hatom_diag, _⟩ :=
        exists_purely_atomic_symmetric_plan (NeZero.one_le (n := N)) hkN x hx_inj
          b hb_nonneg hb_anti hbranch
      obtain ⟨P_σ, α₂, hα₂, hσ_sym, hσ_univ, hσ_marg, hσ_diag, _⟩ :=
        exists_symmetric_plan_of_isAtomless (N := N) σ
      let P := P_σ + P_atom
      let α := min α₁ α₂
      have hα : 0 < α := lt_min hα₁ hα₂
      have hP_marg : ∀ j : Fin N, P.map (Function.eval j) =
          σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
        intro j
        rw [Measure.map_add _ _ (measurable_pi_apply j), hσ_marg j, hatom_marg j]
      have hP_univ :
          P Set.univ = (σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) Set.univ := by
        let j₀ : Fin N := ⟨0, NeZero.pos N⟩
        have h1 : (P.map (Function.eval j₀)) Set.univ = P Set.univ := by
          rw [Measure.map_apply (measurable_pi_apply j₀) MeasurableSet.univ, Set.preimage_univ]
        rw [← h1, hP_marg j₀]
      have hP_fin : IsFiniteMeasure P := by
        refine ⟨?_⟩
        rw [add_apply]
        exact ENNReal.add_lt_top.mpr ⟨by rw [hσ_univ]; exact measure_lt_top σ Set.univ,
          measure_lt_top P_atom Set.univ⟩
      have hP_off : P (offDiagonalRegion N d α) = 0 := by
        dsimp [P]
        rw [add_apply]
        have h1 : P_σ (offDiagonalRegion N d α) = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hσ_diag
          rw [mem_offDiagonalRegion_iff] at hz ⊢
          rcases hz with ⟨a, c, hac, hlt⟩
          exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_right _ _)⟩
        have h2 : P_atom (offDiagonalRegion N d α) = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hatom_diag
          rw [mem_offDiagonalRegion_iff] at hz ⊢
          rcases hz with ⟨a, c, hac, hlt⟩
          exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        simp [h1, h2]
      exact ⟨P, α, hα, hP_fin, hσ_sym.add hatom_sym, hP_univ, hP_marg, hP_off,
        fun hω ↦ lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hα hP_off⟩
    · push Not at hbranch
      have hN2 : 2 ≤ N := by
        by_contra hlt2
        have hN1 : N = 1 := by have := NeZero.one_le (n := N); omega
        subst hN1
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at hbranch
        have hsum_nonneg :
            0 ≤ ∑ i ∈ Finset.Ico 1 k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
          refine Finset.sum_nonneg fun i _ ↦ ?_
          split_ifs
          · exact hb_nonneg _
          · exact le_rfl
        linarith
      let ℓ := maximalFastDecreasingLength hN2 hkN b hbranch
      have hℓ1 : 1 ≤ ℓ := one_le_maximalFastDecreasingLength hN2 hkN hbranch
      have hℓN : ℓ < N := maximalFastDecreasingLength_lt hN2 hkN hb_nonneg hbranch
      have hprev := maximalFastDecreasingLength_prev_gt hN2 hkN hb_nonneg hbranch
      have htail := maximalFastDecreasingLength_tail_le hN2 hkN hb_nonneg hbranch
      let p_ℓ : ℝ := ∑ i ∈ Finset.Ico ℓ k, if hi : i < k then b ⟨i, hi⟩ else 0
      let q_ℓ : ℝ := p_ℓ / ((N - ℓ : ℕ) : ℝ)
      have hNℓ_pos : (0 : ℝ) < ((N - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_lt_prev : q_ℓ < b ⟨ℓ - 1, by omega⟩ := by
        dsimp only [q_ℓ]
        rw [div_lt_iff₀ hNℓ_pos, mul_comm]
        exact hprev
      obtain ⟨P_lift, α₁, hα₁, hlift_fin, hlift_sym, hlift_marg, hlift_diag⟩ :=
        exists_lifted_atomic_plan hℓN hkN x hx_inj b hb_nonneg hb_anti htail
      let x_pref : Fin ℓ → EuclideanSpace ℝ (Fin d) := fun r ↦ x ⟨r.1, by omega⟩
      have hx_pref_inj : Function.Injective x_pref := by
        intro r₁ r₂ heq
        have hfin := hx_inj heq
        ext
        have := congrArg Fin.val hfin
        dsimp at this
        omega
      let b_pref : Fin ℓ → ℝ := fun r ↦ b ⟨r.1, by omega⟩ - q_ℓ
      have hb_pref_nonneg : ∀ r : Fin ℓ, 0 ≤ b_pref r := by
        intro r
        dsimp only [b_pref]
        have hle : b ⟨ℓ - 1, by omega⟩ ≤ b ⟨r.1, by omega⟩ :=
          hb_anti (show (⟨r.1, by omega⟩ : Fin k) ≤ ⟨ℓ - 1, by omega⟩ by
            change r.1 ≤ ℓ - 1; omega)
        linarith
      have hb_pref_anti : Antitone b_pref := by
        intro r₁ r₂ hr
        dsimp only [b_pref]
        have hle : b ⟨r₂.1, by omega⟩ ≤ b ⟨r₁.1, by omega⟩ :=
          hb_anti (show (⟨r₁.1, by omega⟩ : Fin k) ≤ ⟨r₂.1, by omega⟩ by
            change r₁.1 ≤ r₂.1; exact hr)
        linarith
      have hcond_pref :
          (if hℓ0 : 0 < ℓ then (N : ℝ) * b_pref ⟨0, hℓ0⟩ - ∑ r : Fin ℓ, b_pref r else 0) <
            σ.real Set.univ := by
        rw [dite_eq_left (show 0 < ℓ by omega)]
        have hsum_pref : (∑ r : Fin ℓ, b_pref r) =
            (∑ r ∈ Finset.Ico 0 ℓ, if hr : r < k then b ⟨r, hr⟩ else 0) -
              (ℓ : ℝ) * q_ℓ := by
          dsimp only [b_pref]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 1
          refine Finset.sum_bij (fun (r : Fin ℓ) _ ↦ r.1) ?_ ?_ ?_ ?_
          · intro r _
            rw [Finset.mem_Ico]
            exact ⟨Nat.zero_le _, r.2⟩
          · intro r₁ _ r₂ _ heq
            exact Fin.ext heq
          · intro i hi
            rw [Finset.mem_Ico] at hi
            exact ⟨⟨i, hi.2⟩, Finset.mem_univ _, rfl⟩
          · intro r _
            simp [show r.1 < k by omega]
        have hsum_all : (∑ j : Fin k, b j) =
            (∑ r ∈ Finset.Ico 0 ℓ, if hr : r < k then b ⟨r, hr⟩ else 0) + p_ℓ := by
          have h0k : (∑ j : Fin k, b j) =
              ∑ i ∈ Finset.Ico 0 k, if hi : i < k then b ⟨i, hi⟩ else 0 := by
            refine Finset.sum_bij (fun (j : Fin k) _ ↦ j.1) ?_ ?_ ?_ ?_
            · intro j _
              rw [Finset.mem_Ico]
              exact ⟨Nat.zero_le _, j.2⟩
            · intro j₁ _ j₂ _ heq
              exact Fin.ext heq
            · intro i hi
              rw [Finset.mem_Ico] at hi
              exact ⟨⟨i, hi.2⟩, Finset.mem_univ _, rfl⟩
            · intro j _
              simp [j.2]
          rw [h0k]
          exact (Finset.sum_Ico_consecutive
            (fun i ↦ if hi : i < k then b ⟨i, hi⟩ else 0) (Nat.zero_le ℓ) (by omega)).symm
        have hNℓ_cast : (N : ℝ) - (ℓ : ℝ) = ((N - ℓ : ℕ) : ℝ) := by
          have h1 : ((N - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (N : ℝ) := by
            exact_mod_cast (show N - ℓ + ℓ = N by omega)
          linarith
        have hNq : ((N - ℓ : ℕ) : ℝ) * q_ℓ = p_ℓ :=
          mul_div_cancel₀ p_ℓ hNℓ_pos.ne'
        have hmul_sub : ((N : ℝ) - (ℓ : ℝ)) * q_ℓ = (N : ℝ) * q_ℓ - (ℓ : ℝ) * q_ℓ :=
          sub_mul _ _ _
        have hmul_sub2 : (N : ℝ) * (b ⟨0, hk0⟩ - q_ℓ) = (N : ℝ) * b ⟨0, hk0⟩ - (N : ℝ) * q_ℓ :=
          mul_sub _ _ _
        have hNq2 : (N : ℝ) * q_ℓ - (ℓ : ℝ) * q_ℓ = p_ℓ := by
          rw [← hmul_sub, hNℓ_cast, hNq]
        have hb0_eq : b_pref ⟨0, by omega⟩ = b ⟨0, hk0⟩ - q_ℓ := rfl
        rw [hb0_eq, hsum_pref, hmul_sub2]
        linarith
      obtain ⟨P_sub, α₂, hα₂, hsub_sym, _, hsub_marg, hsub_diag, _⟩ :=
        exists_symmetric_plan_of_subordinate_mass (le_of_lt hℓN) x_pref hx_pref_inj
          b_pref hb_pref_nonneg hb_pref_anti σ hcond_pref
      let P := P_sub + P_lift
      let α := min α₁ α₂
      have hα : 0 < α := lt_min hα₁ hα₂
      have hP_marg : ∀ j : Fin N, P.map (Function.eval j) =
          σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r) := by
        intro j
        rw [Measure.map_add _ _ (measurable_pi_apply j), hsub_marg j, hlift_marg j, add_assoc]
        congr 1
        have hsub_sum :
            (∑ r : Fin ℓ, ENNReal.ofReal (b_pref r) • Measure.dirac (x_pref r)) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < ℓ),
                ENNReal.ofReal (b r - q_ℓ) • Measure.dirac (x r) := by
          refine Finset.sum_bij (fun (r : Fin ℓ) _ ↦ (⟨r.1, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro r _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
          · intro r₁ _ r₂ _ heq
            ext
            have := congrArg Fin.val heq
            dsimp at this
            omega
          · intro r hr
            rw [Finset.mem_filter] at hr
            exact ⟨⟨r.1, hr.2⟩, Finset.mem_univ _, by ext; rfl⟩
          · intro _ _
            rfl
        rw [hsub_sum, ← add_assoc, ← Finset.sum_add_distrib]
        have hcombine :
            (∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < ℓ),
              (ENNReal.ofReal (b r - q_ℓ) • Measure.dirac (x r) +
                ENNReal.ofReal q_ℓ • Measure.dirac (x r))) =
              ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.1 < ℓ),
                ENNReal.ofReal (b r) • Measure.dirac (x r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_filter] at hr
          have hbr_nonneg : 0 ≤ b r - q_ℓ :=
            hb_pref_nonneg ⟨r.1, hr.2⟩
          have hp_nonneg : 0 ≤ p_ℓ := by
            dsimp only [p_ℓ]
            refine Finset.sum_nonneg fun i _ ↦ ?_
            split_ifs
            · exact hb_nonneg _
            · exact le_rfl
          have hq_nonneg : 0 ≤ q_ℓ := div_nonneg hp_nonneg hNℓ_pos.le
          rw [← add_smul, ← ENNReal.ofReal_add hbr_nonneg hq_nonneg, sub_add_cancel]
        rw [hcombine]
        have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ r.1 < ℓ)
          (fun r : Fin k ↦ ENNReal.ofReal (b r) • Measure.dirac (x r))
        simp_rw [not_lt] at hpart
        exact hpart
      have hP_univ :
          P Set.univ = (σ + ∑ r : Fin k, ENNReal.ofReal (b r) • Measure.dirac (x r)) Set.univ := by
        let j₀ : Fin N := ⟨0, NeZero.pos N⟩
        have h1 : (P.map (Function.eval j₀)) Set.univ = P Set.univ := by
          rw [Measure.map_apply (measurable_pi_apply j₀) MeasurableSet.univ, Set.preimage_univ]
        rw [← h1, hP_marg j₀]
      have hP_fin : IsFiniteMeasure P := by
        refine ⟨?_⟩
        rw [hP_univ, add_apply, finset_sum_measure_apply_gtN]
        refine ENNReal.add_lt_top.mpr ⟨measure_lt_top σ Set.univ,
          ENNReal.sum_lt_top.mpr fun r _ ↦ ?_⟩
        simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact ENNReal.ofReal_lt_top
      have hP_off : P (offDiagonalRegion N d α) = 0 := by
        dsimp [P]
        rw [add_apply]
        have h1 : P_sub (offDiagonalRegion N d α) = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hsub_diag
          rw [mem_offDiagonalRegion_iff] at hz ⊢
          rcases hz with ⟨a, c, hac, hlt⟩
          exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_right _ _)⟩
        have h2 : P_lift (offDiagonalRegion N d α) = 0 := by
          refine measure_mono_null (fun z hz ↦ ?_) hlift_diag
          rw [mem_offDiagonalRegion_iff] at hz ⊢
          rcases hz with ⟨a, c, hac, hlt⟩
          exact ⟨a, c, hac, lt_of_lt_of_le hlt (min_le_left _ _)⟩
        simp [h1, h2]
      exact ⟨P, α, hα, hP_fin, hsub_sym.add hlift_sym, hP_univ, hP_marg, hP_off,
        fun hω ↦ lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hα hP_off⟩

/-! ### Theorem 5.6: Finiteness of repulsive transport cost with more than `N` atoms -/

/-- Theorem 5.6: if `N ≥ 1`, `d ≥ 1`, `k > N`, and a Borel probability
measure `ρ` on `ℝ^d` decomposes as `ρ = σ + ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j)`
with `σ` atomless, `x` injective, `b` positive and antitone, and `concentration ρ < (N : ℝ≥0∞)⁻¹`,
then `symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤` for every repulsive modulus `ω`. -/
theorem exists_symmetric_plan_of_gt_N_atoms {N d k : ℕ} [NeZero N] [NeZero d] (hk : N < k)
    (x : Fin k → EuclideanSpace ℝ (Fin d)) (hx_inj : Function.Injective x)
    (b : Fin k → ℝ) (hb_pos : ∀ j, 0 < b j) (hb_anti : Antitone b)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_eq : ρ = σ + ∑ j : Fin k, ENNReal.ofReal (b j) • Measure.dirac (x j))
    (hconc : concentration ρ < (N : ℝ≥0∞)⁻¹)
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ := by
  have hk0 : 0 < k := by omega
  have hsum_univ : σ.real Set.univ + ∑ j : Fin k, b j = 1 := by
    have h1 : ρ Set.univ = 1 := measure_univ
    rw [hρ_eq, add_apply, finset_sum_measure_apply_gtN] at h1
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ (hb_pos j).le)] at h1
    have h1_real := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top σ Set.univ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ (hb_pos j).le),
      ENNReal.toReal_one] at h1_real
    exact h1_real
  have hb0_le : ENNReal.ofReal (b ⟨0, hk0⟩) ≤ ρ {x ⟨0, hk0⟩} := by
    rw [hρ_eq, add_apply, finset_sum_measure_apply_gtN]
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
  have hcond :
      (if hk0 : 0 < k then (N : ℝ) * b ⟨0, hk0⟩ - ∑ j : Fin k, b j else 0) <
        σ.real Set.univ := by
    rw [dite_eq_left hk0]
    linarith
  obtain ⟨P, _, _, _, hP_sym, hP_univ, hP_marg, _, hP_cost⟩ :=
    exists_symmetric_plan_of_finite_atoms x hx_inj b (fun j ↦ (hb_pos j).le) hb_anti σ hcond
  have hP_prob : IsProbabilityMeasure P :=
    ({ measure_univ := by rw [hP_univ, ← hρ_eq, measure_univ] } : IsProbabilityMeasure P)
  have hP_coup : TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ) :=
    { marginal_eq := fun j ↦ (hP_marg j).trans hρ_eq.symm }
  exact lt_of_le_of_lt (symMultiTransportCost_le_of_isSymmetricMeasure hP_coup hP_sym) (hP_cost hω)

end Papers.arxiv_1702_06301

end
