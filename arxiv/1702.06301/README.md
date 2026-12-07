# Marginals with Finite Repulsive Cost (`arXiv:1702.06301v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ugo Bindini, *"Marginals with finite repulsive cost"*, `arXiv:1702.06301v5` (*Canad. J. Math.* 72 (2020), 373–391, DOI `10.4153/S0008414X18000664`).

## Scope

All definitions, lemmas, propositions, remarks, and theorems of `arXiv:1702.06301v5` (Sections 1–6) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sharpness at $\mu(\rho) = 1/N$** (Section 3): for every $N \ge 2$, $d \ge 1$, and repulsive modulus $\omega$, there exists an explicit radial Borel probability measure $\rho$ on $\mathbb{R}^d$ with $\mu(\rho) = 1/N$ whose symmetric and unconstrained multi-marginal transport costs equal $+\infty$.
- **Universal finiteness for $\mu(\rho) < 1/N$** (Theorem 1.1, proved via Sections 2, 4, 5, and 6): for every $N \ge 1$, $d \ge 1$, every repulsive modulus $\omega$, and every Borel probability measure $\rho$ on $\mathbb{R}^d$ with $\mu(\rho) < 1/N$, there exists a symmetric $N$-transport plan $P$ supported outside an $\alpha$-diagonal neighborhood $D_\alpha$ ($\alpha > 0$), so both `symMultiTransportCost` and `multiTransportCost` are finite.

## Module Map

| Paper Section & Results | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 1–2 (Definitions 1–2, Equations (2)–(3), (5), Lemma 2.1) | [`Basic.lean`](Papers/arxiv_1702_06301/Basic.lean) | `IsRepulsiveModulus`, `repulsiveCost`, `concentration`, `IsSymmetricMeasure`, `symmetrizeMeasure`, `map_eval_symmetrizeMeasure`, `multiTransportCost`, `symMultiTransportCost`, `symMultiTransportCost_eq_multiTransportCost`, `insertCoordMeasure`, `isSymmetricMeasure_sum_insertCoordMeasure` |
| Subsec. 2.1 (Proposition 2.2, Lemmas 2.3–2.4, Corollaries 2.5–2.6) | [`HyperplanePartition.lean`](Papers/arxiv_1702_06301/HyperplanePartition.lean) | `countable_of_pos_of_pairwise_null`, `exists_subspace_forall_coset_null`, `exists_dir_forall_hyperplane_measure_eq_zero`, `exists_measurable_partition_of_isAtomless`, `exists_separated_measurable_partition_of_isAtomless` |
| Sec. 3 (Equation (6), Lemma 3.1) | [`Sharpness.lean`](Papers/arxiv_1702_06301/Sharpness.lean) | `sharpnessMarginal`, `concentration_sharpnessMarginal`, `measure_iUnion_hyperplane_zero_eq_one`, `sharpnessSliceMeasure`, `symMultiTransportCost_sharpnessMarginal_eq_top`, `multiTransportCost_sharpnessMarginal_eq_top`, `exists_marginal_concentration_eq_inv_multiTransportCost_eq_top` |
| Sec. 4 (Non-atomic marginals) | [`NonAtomic.lean`](Papers/arxiv_1702_06301/NonAtomic.lean) | `mongePlan`, `exists_measurePreserving_orbit_dist_ge`, `exists_monge_plan_of_isAtomless`, `exists_symmetric_plan_of_isAtomless`, `symMultiTransportCost_lt_top_of_isAtomless` |
| Subsec. 5.1 (Definition 3, Equations (7)–(9), Lemma 5.1, Proposition 5.2, Theorem 5.3) | [`FiniteAtomsSubN.lean`](Papers/arxiv_1702_06301/FiniteAtomsSubN.lean) | `SubordinateAtomPartition`, `exists_subordinateAtomPartition`, `exists_symmetric_plan_of_subordinate_mass`, `exists_symmetric_plan_of_le_N_atoms` |
| Subsec. 5.2 (Equations (10)–(11), Lemma 5.4, Proposition 5.5) | [`DiscreteAtoms.lean`](Papers/arxiv_1702_06301/DiscreteAtoms.lean) | `exists_splitting_weights_t_lemma`, `exists_purely_atomic_symmetric_plan`, `exists_purely_atomic_symmetric_plan_finite_cost` |
| Subsec. 5.2 (Definition 4, Remark 1, Theorem 5.6) | [`FiniteAtomsGtN.lean`](Papers/arxiv_1702_06301/FiniteAtomsGtN.lean) | `IsFastDecreasingPrefix`, `maximalFastDecreasingLength`, `maximalFastDecreasingLength_lt`, `maximalFastDecreasingLength_prev_gt`, `maximalFastDecreasingLength_tail_le`, `exists_symmetric_plan_of_finite_atoms`, `exists_symmetric_plan_of_gt_N_atoms` |
| Sec. 6 (Lemma 6.1, Equation (12)) | [`CountableAtoms.lean`](Papers/arxiv_1702_06301/CountableAtoms.lean) | `exists_atom_separating_partition`, `exists_countable_tail_symmetric_plan`, `exists_symmetric_plan_of_countable_atoms` |
| Sec. 1 (Theorem 1.1, Equation (4)) | [`MainTheorem.lean`](Papers/arxiv_1702_06301/MainTheorem.lean) | `symMultiTransportCost_lt_top_of_concentration_lt_inv`, `multiTransportCost_lt_top_of_concentration_lt_inv` |

## Formalization Notes

### 1. Index upper bound in the definition of fast-decreasing tuples (Section 5, Definition 4 & Remark 1)

- **Source location**: `main.tex`, lines 780–787 (`arXiv:1702.06301v5`, Section 5, Definition 4 and Remark 1).
- **Note**: Definition 4 states that $(b_1, \dots, b_\ell)$ is *fast decreasing* (with respect to $N$) if
  $$(N - j) b_j > \sum_{i > j} b_i \qquad \forall j = 1, \dots, \ell - 1.$$
  Remark 1 then asserts that any fast-decreasing tuple necessarily satisfies $\ell < N$, and the proof of Theorem 5.6 (`main.tex`, lines 817–827) uses the inequality at $j = \ell$, namely $(N - \ell) b_\ell > \sum_{i > \ell} b_i = p_\ell$, i.e., $b_\ell > q_\ell = p_\ell / (N - \ell)$, to ensure $b_\ell - q_\ell > 0$.
  With the upper bound $j \le \ell - 1$, the condition at $j = \ell$ is omitted:
  1. For $N = 2$ and $(b_1, b_2) = (2, 1)$, the only index $j \le \ell - 1 = 1$ is $j = 1$, where $(2 - 1) \cdot 2 = 2 > 1 = b_2$ holds, so $(b_1, b_2)$ satisfies Definition 4 as written yet has $\ell = 2 = N$ (contradicting $\ell < N$).
  2. For $N = 3$, $k = 4$, and $(b_1, b_2, b_3, b_4) = (0.30, 0.18, 0.10, 0.10)$, the condition holds for $j = 1$ ($2 \cdot 0.30 = 0.60 > 0.38$) and fails at $j = 2$ ($1 \cdot 0.18 = 0.18 \le 0.20$), so under Definition 4 as written $(b_1, b_2)$ has $\ell = 2$ with $b_2 = 0.18 < 0.20 = q_2$, violating $b_\ell > q_\ell$.
- **Lean counterexample**:
  ```lean
  import Mathlib.Algebra.BigOperators.Fin
  import Mathlib.Data.Real.Basic
  import Mathlib.Data.Fin.VecNotation
  import Mathlib.Tactic.FinCases

  -- For N = 2 and b = (2, 1), the condition ∀ j < ℓ - 1, (N - (j + 1)) * b j > ∑ i > j, b i
  -- holds for ℓ = 2, even though ℓ = N (so ¬ (ℓ < N)).
  example :
      let N : ℕ := 2
      let ℓ : ℕ := 2
      let b : Fin 2 → ℝ := ![2, 1]
      (∀ j : Fin 2, j.1 < ℓ - 1 →
        ((N - (j.1 + 1) : ℕ) : ℝ) * b j >
          ∑ i : Fin 2, if j.1 < i.1 then b i else 0) ∧
      ¬ (ℓ < N) := by
    refine ⟨fun j hj ↦ ?_, by decide⟩
    fin_cases j <;> simp at hj ⊢
  ```
- **Repair formalized**: Requiring the fast-decreasing inequality for all $j = 1, \dots, \ell$ (`j < ℓ` in 0-based indexing, `Papers.arxiv_1702_06301.IsFastDecreasingPrefix` in [`FiniteAtomsGtN.lean`](Papers/arxiv_1702_06301/FiniteAtomsGtN.lean)) makes $j = N$ impossible (since $0 \cdot b_N = 0 \le \sum_{i > N} b_i$), guarantees $\ell < N$ (`maximalFastDecreasingLength_lt`), and yields $b_\ell > q_\ell$ (`maximalFastDecreasingLength_prev_gt`), completing the proof of Theorem 5.6 (`exists_symmetric_plan_of_gt_N_atoms`).

*(Note: in the displayed equation on line 812 of `main.tex` inside the proof of Theorem 5.6, $\pi(P_j) = \sum_{i=j}^k q_\ell \delta_{x_i} + \sum_{i=\ell+1}^k b_i \delta_{x_i}$ has a typographical upper limit $k$ instead of $\ell$ in the first sum; the subsequent subtraction $b_i - q_\ell$ for $i = 1, \dots, \ell$ on line 822 uses the intended limit $\ell$.)*

## Source & Attribution

- **Title**: *Marginals with finite repulsive cost*
- **Author(s)**: Ugo Bindini
- **Copyright**: Copyright © 2017 Ugo Bindini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1702.06301v5 (`arXiv:1702.06301v5`); DOI: https://doi.org/10.4153/S0008414X18000664; Can. J. Math.-J. Can. Math. 72 (2020) 373-391
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
