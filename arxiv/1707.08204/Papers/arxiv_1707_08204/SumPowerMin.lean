module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin
   Pan, Ming Chen, Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal
   Multiple Access", arXiv:1707.08204 (v2), https://arxiv.org/abs/1707.08204. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.StandardInterference
public import Papers.arxiv_1707_08204.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum Power Minimization for Multi-Cell NOMA Networks

Formalization of Section III and Appendices A–B of Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan,
Ming Chen, and Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal
Multiple Access" (`arXiv:1707.08204v2`), covering closed-form minimum user power allocations,
the master-to-reduced linear program equivalence, standard interference properties of the reduced
subchannel power operator, convergence and global optimality of the distributed power control
algorithm (DPC-SPM), and strict power ordering under equal rate demands.

## Main declarations

- `partialMinPower`, `closedFormMinPower`, `reducedPowerOp`: cumulative tail powers `b_{ijm}`,
  closed-form minimum user powers `p_{ijm}`, and reduced subchannel power operator `f_{im}(q)`.
- `partialMinPower_eq`, `closedFormMinPower_eq_mul_add`, `sum_tail_closedFormMinPower_eq`,
  `sum_closedFormMinPower_eq_reducedPowerOp`, `closedFormMinPower_pos`,
  `partialMinPower_le_sum_of_rate_ge`, `reducedPowerOp_le_sum_of_rate_ge`: backward recurrences,
  positivity, and minimum sum-power dominance for rate-feasible allocations.
- `sumPowerObj`, `IsReducedPowerFeasible`, `theorem1_feasible_iff`,
  `theorem1_sumPowerMin_of_reduced_opt`, `theorem1_sumPowerMin_of_master_opt`,
  `theorem1_sumPowerMin_opt`, `MultiCellNOMA.theorem1_sumPowerMin_opt`: equivalence between the
  master multi-cell sum-power minimization problem and the reduced subchannel power problem.
- `theorem2_reducedPowerOp_isStandardInterference`,
  `MultiCellNOMA.reducedPowerOp_isStandardInterference`,
  `MIMOMultiCellNOMA.reducedPowerOp_isStandardInterference`: Yates standard interference function
  property for the flattened reduced subchannel power operator.
- `dpcSpmIterate`, `corollary1_dpcSpm_converges`, `corollary1_dpcSpm_converges_from_equalSplit`,
  `corollary2_componentwise_min`, `corollary3_feasible_iff_fixedPoint`,
  `corollary3_unique_optimal`: convergence of Algorithm 1 (DPC-SPM) from any nonnegative initial
  point, componentwise minimality, and fixed-point feasibility characterization.
- `equalRateDemand_strictAnti_power`, `MultiCellNOMA.equalRateDemand_strictAnti_power`: strict
  antitonicity of closed-form user powers with respect to sorted channel gains under equal rate
  demands.

## Source correspondence

- Section III-A and Appendix A (eqs. (9)–(11), Algorithm 1, eqs. (A.1)–(A.7)):
  - Tail sum power `b_{ijm}`, closed-form user power `p_{ijm}`, and operator `f_{im}(q)`:
    `partialMinPower`, `closedFormMinPower`, `reducedPowerOp`, `partialMinPower_eq`,
    `closedFormMinPower_eq_mul_add`, `sum_tail_closedFormMinPower_eq`,
    `sum_closedFormMinPower_eq_reducedPowerOp`, `reducedPowerOp_le_sum_of_rate_ge`.
  - Theorem 1 (`\label{power_mini1}`): `sumPowerObj`, `IsReducedPowerFeasible`,
    `theorem1_feasible_iff`, `theorem1_sumPowerMin_of_reduced_opt`,
    `theorem1_sumPowerMin_of_master_opt`, `theorem1_sumPowerMin_opt`,
    `MultiCellNOMA.theorem1_sumPowerMin_opt`.
  - Algorithm 1 (DPC-SPM): `dpcSpmIterate`.
- Section III-B and Appendix B (eqs. (B.1)–(B.2)):
  - Theorem 2 (`\label{theorempower1}`): `theorem2_reducedPowerOp_isStandardInterference`,
    `MultiCellNOMA.reducedPowerOp_isStandardInterference`.
  - Corollaries 1–3: `corollary1_dpcSpm_converges`,
    `corollary1_dpcSpm_converges_from_equalSplit`, `corollary2_componentwise_min`,
    `corollary3_feasible_iff_fixedPoint`, `corollary3_unique_optimal`.
- Section III-C (eq. (12) and the unnumbered display at lines 370–407):
  - Equal-rate strict power ordering: `equalRateDemand_strictAnti_power`,
    `MultiCellNOMA.equalRateDemand_strictAnti_power`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1707_08204

/-! ### Auxiliary `Fin` Filter Identities -/

private lemma filter_ge_eq_insert_filter_gt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun m : Fin n ↦ j ≤ m) =
      insert j (Finset.univ.filter (fun m : Fin n ↦ j < m)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)

private lemma not_mem_filter_gt {n : ℕ} (j : Fin n) :
    j ∉ Finset.univ.filter (fun m : Fin n ↦ j < m) := by
  simp

private lemma filter_gt_eq_filter_ge_succ {n : ℕ} (j : Fin n) (hj : j.val + 1 < n) :
    Finset.univ.filter (fun m : Fin n ↦ j < m) =
      Finset.univ.filter (fun m : Fin n ↦ (⟨j.val + 1, hj⟩ : Fin n) ≤ m) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private lemma filter_gt_eq_empty_of_not_lt {n : ℕ} (j : Fin n) (hj : ¬ (j.val + 1 < n)) :
    Finset.univ.filter (fun m : Fin n ↦ j < m) = ∅ := by
  ext m
  have hm : m.val < n := m.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    Fin.lt_def]
  omega

private lemma filter_ge_and_lt_eq_insert {n : ℕ} {j m : Fin n} (hjm : j < m) :
    Finset.univ.filter (fun s : Fin n ↦ j ≤ s ∧ s < m) =
      insert j (Finset.univ.filter (fun s : Fin n ↦ j < s ∧ s < m)) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨hjs, hsm⟩
    rcases eq_or_lt_of_le hjs with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hlt, hsm⟩
  · rintro (rfl | ⟨hlt, hsm⟩)
    · exact ⟨le_rfl, hjm⟩
    · exact ⟨hlt.le, hsm⟩

private lemma not_mem_filter_gt_and_lt {n : ℕ} (j m : Fin n) :
    j ∉ Finset.univ.filter (fun s : Fin n ↦ j < s ∧ s < m) := by
  simp

private lemma filter_gt_and_lt_eq_succ {n : ℕ} (j m : Fin n) (hj : j.val + 1 < n) :
    Finset.univ.filter (fun s : Fin n ↦ j < s ∧ s < m) =
      Finset.univ.filter (fun s : Fin n ↦ (⟨j.val + 1, hj⟩ : Fin n) ≤ s ∧ s < m) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

/-! ### Partial Tail Powers, Closed-Form User Powers, and Reduced Power Operator -/

/-- Cumulative tail minimum power `b_{ijm}` required for users `n ≥ j` served by BS `i` on
subchannel or cluster `m` under subchannel power vector `q`. -/
def partialMinPower {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) : ℝ :=
  ∑ n ∈ Finset.univ.filter (fun n ↦ j ≤ n),
    (2 ^ (R i m n / B) - 1) *
      2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j ≤ s ∧ s < n), R i m s / B) * H q i m n

/-- Definitional unfolding of `partialMinPower`. -/
theorem partialMinPower_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    partialMinPower N B R H = fun q i m j ↦
      ∑ n ∈ Finset.univ.filter (fun n ↦ j ≤ n),
        (2 ^ (R i m n / B) - 1) *
          2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j ≤ s ∧ s < n), R i m s / B) * H q i m n :=
  rfl

/-- Componentwise evaluation of `partialMinPower`. -/
@[simp, grind =]
theorem partialMinPower_apply {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) :
    partialMinPower N B R H q i m j =
      ∑ n ∈ Finset.univ.filter (fun n ↦ j ≤ n),
        (2 ^ (R i m n / B) - 1) *
          2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j ≤ s ∧ s < n), R i m s / B) * H q i m n :=
  rfl

/-- Closed-form minimum transmit power `p_{ijm}` for user `j` served by BS `i` on subchannel or
cluster `m` given subchannel power vector `q`, obtained by differencing consecutive cumulative tail
powers. -/
def closedFormMinPower {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) : ℝ :=
  partialMinPower N B R H q i m j -
    ∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
      (2 ^ (R i m n / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j < s ∧ s < n), R i m s / B) * H q i m n

/-- Definitional unfolding of `closedFormMinPower`. -/
theorem closedFormMinPower_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    closedFormMinPower N B R H = fun q i m j ↦
      partialMinPower N B R H q i m j -
        ∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
          (2 ^ (R i m n / B) - 1) *
            2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j < s ∧ s < n), R i m s / B) * H q i m n :=
  rfl

/-- Componentwise evaluation of `closedFormMinPower`. -/
@[simp, grind =]
theorem closedFormMinPower_apply {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) :
    closedFormMinPower N B R H q i m j =
      partialMinPower N B R H q i m j -
        ∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
          (2 ^ (R i m n / B) - 1) *
            2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j < s ∧ s < n), R i m s / B) * H q i m n :=
  rfl

/-- Reduced subchannel power operator `f_{im}(q)` giving the minimum total transmit power required
by BS `i` on subchannel or cluster `m` to meet all user rate demands under interference `H q`. -/
def reducedPowerOp {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) : ℝ :=
  ∑ j, (2 ^ (R i m j / B) - 1) *
    2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) * H q i m j

/-- Definitional unfolding of `reducedPowerOp`. -/
theorem reducedPowerOp_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    reducedPowerOp N B R H = fun q i m ↦
      ∑ j, (2 ^ (R i m j / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) * H q i m j :=
  rfl

/-- Componentwise evaluation of `reducedPowerOp`. -/
@[simp, grind =]
theorem reducedPowerOp_apply {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) :
    reducedPowerOp N B R H q i m =
      ∑ j, (2 ^ (R i m j / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) * H q i m j :=
  rfl

private lemma partialMinPower_split_tail {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) :
    let tail := ∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
      (2 ^ (R i m n / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j < s ∧ s < n), R i m s / B) * H q i m n
    partialMinPower N B R H q i m j =
      (2 ^ (R i m j / B) - 1) * (tail + H q i m j) + tail := by
  intro tail
  rw [partialMinPower_apply, filter_ge_eq_insert_filter_gt,
    Finset.sum_insert (not_mem_filter_gt j)]
  have hempty : Finset.univ.filter (fun s : Fin (N i m) ↦ j ≤ s ∧ s < j) = ∅ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
  have hhead :
      (2 ^ (R i m j / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j ≤ s ∧ s < j), R i m s / B) * H q i m j =
      (2 ^ (R i m j / B) - 1) * H q i m j := by
    rw [hempty, Finset.sum_empty, Real.rpow_zero, mul_one]
  have htail_sum :
      (∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
        (2 ^ (R i m n / B) - 1) *
          2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j ≤ s ∧ s < n), R i m s / B) * H q i m n) =
      2 ^ (R i m j / B) * tail := by
    dsimp only [tail]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn ↦ ?_)
    have hjn : j < n := (Finset.mem_filter.mp hn).2
    rw [filter_ge_and_lt_eq_insert hjn, Finset.sum_insert (not_mem_filter_gt_and_lt j n),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hhead, htail_sum]
  ring

private lemma strict_tail_eq_partialMinPower_succ {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m))
    (hj : j.val + 1 < N i m) :
    (∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
      (2 ^ (R i m n / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j < s ∧ s < n), R i m s / B) * H q i m n) =
      partialMinPower N B R H q i m ⟨j.val + 1, hj⟩ := by
  rw [partialMinPower_apply, filter_gt_eq_filter_ge_succ j hj]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [filter_gt_and_lt_eq_succ j n hj]

/-- Backward recurrence satisfied by cumulative tail powers `b_{ijm}` for any non-final user
index `j`. -/
theorem partialMinPower_eq {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m))
    (hj : j.val + 1 < N i m) :
    partialMinPower N B R H q i m j =
      (2 ^ (R i m j / B) - 1) *
        (partialMinPower N B R H q i m ⟨j.val + 1, hj⟩ + H q i m j) +
      partialMinPower N B R H q i m ⟨j.val + 1, hj⟩ := by
  have h := partialMinPower_split_tail N B R H q i m j
  dsimp only at h
  rwa [strict_tail_eq_partialMinPower_succ N B R H q i m j hj] at h

/-- Boundary value of `partialMinPower` at the strongest user `j` with `j.val + 1 = N i m`. -/
theorem partialMinPower_eq_last {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m))
    (hj : ¬ (j.val + 1 < N i m)) :
    partialMinPower N B R H q i m j = (2 ^ (R i m j / B) - 1) * H q i m j := by
  have h := partialMinPower_split_tail N B R H q i m j
  dsimp only at h
  rw [filter_gt_eq_empty_of_not_lt j hj, Finset.sum_empty] at h
  linarith

/-- Difference identity `p_{ijm} = b_{ijm} - b_{i(j+1)m}` for any non-final user `j`. -/
theorem closedFormMinPower_eq_sub_succ {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m))
    (hj : j.val + 1 < N i m) :
    closedFormMinPower N B R H q i m j =
      partialMinPower N B R H q i m j - partialMinPower N B R H q i m ⟨j.val + 1, hj⟩ := by
  rw [closedFormMinPower_apply, strict_tail_eq_partialMinPower_succ N B R H q i m j hj]

/-- Boundary identity `p_{ijm} = b_{ijm}` at the strongest user `j`. -/
theorem closedFormMinPower_eq_last {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m))
    (hj : ¬ (j.val + 1 < N i m)) :
    closedFormMinPower N B R H q i m j = partialMinPower N B R H q i m j := by
  rw [closedFormMinPower_apply, filter_gt_eq_empty_of_not_lt j hj, Finset.sum_empty, sub_zero]

/-- Telescoping tail-sum identity: the sum of `closedFormMinPower` over all users `n ≥ j` equals
`partialMinPower N B R H q i m j`. -/
theorem sum_tail_closedFormMinPower_eq {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) :
    ∑ n ∈ Finset.univ.filter (fun n ↦ j ≤ n), closedFormMinPower N B R H q i m n =
      partialMinPower N B R H q i m j := by
  obtain ⟨jval, hjlt⟩ := j
  have haux : ∀ k (jval : ℕ) (hjlt : jval < N i m), N i m - jval = k →
      ∑ n ∈ Finset.univ.filter (fun n : Fin (N i m) ↦ (⟨jval, hjlt⟩ : Fin (N i m)) ≤ n),
        closedFormMinPower N B R H q i m n =
      partialMinPower N B R H q i m ⟨jval, hjlt⟩ := by
    intro k
    induction k with
    | zero =>
      intro jval hjlt hk
      omega
    | succ k ih =>
      intro jval hjlt hk
      let j : Fin (N i m) := ⟨jval, hjlt⟩
      rw [filter_ge_eq_insert_filter_gt j, Finset.sum_insert (not_mem_filter_gt j)]
      by_cases hsucc : jval + 1 < N i m
      · rw [filter_gt_eq_filter_ge_succ j hsucc,
          ih (jval + 1) hsucc (by omega),
          closedFormMinPower_eq_sub_succ N B R H q i m j hsucc]
        ring
      · rw [filter_gt_eq_empty_of_not_lt j hsucc, Finset.sum_empty, add_zero,
          closedFormMinPower_eq_last N B R H q i m j hsucc]
  exact haux (N i m - jval) jval hjlt rfl

/-- Exact rate-equality recurrence satisfied by `closedFormMinPower` for every user `j`. -/
theorem closedFormMinPower_eq_mul_add {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) (j : Fin (N i m)) :
    closedFormMinPower N B R H q i m j =
      (2 ^ (R i m j / B) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
            closedFormMinPower N B R H q i m n) + H q i m j) := by
  by_cases hj : j.val + 1 < N i m
  · rw [closedFormMinPower_eq_sub_succ N B R H q i m j hj,
      partialMinPower_eq N B R H q i m j hj,
      filter_gt_eq_filter_ge_succ j hj,
      sum_tail_closedFormMinPower_eq N B R H q i m ⟨j.val + 1, hj⟩]
    ring
  · rw [closedFormMinPower_eq_last N B R H q i m j hj,
      partialMinPower_eq_last N B R H q i m j hj,
      filter_gt_eq_empty_of_not_lt j hj, Finset.sum_empty, zero_add]

/-- The sum of `closedFormMinPower` across all users on subchannel or cluster `m` equals
`reducedPowerOp N B R H q i m`. -/
theorem sum_closedFormMinPower_eq_reducedPowerOp {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M) :
    ∑ j, closedFormMinPower N B R H q i m j = reducedPowerOp N B R H q i m := by
  by_cases hN : 0 < N i m
  · let j₀ : Fin (N i m) := ⟨0, hN⟩
    have huniv : (Finset.univ : Finset (Fin (N i m))) =
        Finset.univ.filter (fun n ↦ j₀ ≤ n) := by
      ext n
      simp [j₀, Fin.le_def]
    rw [huniv, sum_tail_closedFormMinPower_eq, partialMinPower_apply, reducedPowerOp_apply]
    have huniv' : Finset.univ.filter (fun n : Fin (N i m) ↦ j₀ ≤ n) = Finset.univ := huniv.symm
    rw [huniv']
    refine Finset.sum_congr rfl (fun n _ ↦ ?_)
    have hs : Finset.univ.filter (fun s : Fin (N i m) ↦ j₀ ≤ s ∧ s < n) =
        Finset.univ.filter (fun s : Fin (N i m) ↦ s < n) := by
      ext s
      simp [j₀, Fin.le_def]
    rw [hs]
  · have hN0 : N i m = 0 := Nat.eq_zero_of_not_pos hN
    have hemp : (Finset.univ : Finset (Fin (N i m))) = ∅ := by
      ext j
      have hjlt := j.isLt
      omega
    simp [hemp, reducedPowerOp]

/-- Strict positivity of `closedFormMinPower` when `0 < B`, all rate demands are strictly
positive, and `H q i m` is strictly positive for all users. -/
theorem closedFormMinPower_pos {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M)
    (hB : 0 < B) (hR : ∀ j, 0 < R i m j) (hH : ∀ j, 0 < H q i m j)
    (j : Fin (N i m)) :
    0 < closedFormMinPower N B R H q i m j := by
  obtain ⟨jval, hjlt⟩ := j
  have haux : ∀ k (jval : ℕ) (hjlt : jval < N i m), N i m - jval = k →
      0 < closedFormMinPower N B R H q i m ⟨jval, hjlt⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro jval hjlt hk
      let j : Fin (N i m) := ⟨jval, hjlt⟩
      rw [closedFormMinPower_eq_mul_add]
      have htwo : (1 : ℝ) < 2 := by norm_num
      have hpow : 1 < (2 : ℝ) ^ (R i m j / B) :=
        Real.one_lt_rpow htwo (div_pos (hR j) hB)
      have hfac : (0 : ℝ) < (2 : ℝ) ^ (R i m j / B) - 1 := sub_pos.mpr hpow
      have hsum_nonneg :
          0 ≤ ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), closedFormMinPower N B R H q i m n := by
        refine Finset.sum_nonneg (fun n hn ↦ ?_)
        obtain ⟨nval, hnlt⟩ := n
        have hjn : jval < nval := (Finset.mem_filter.mp hn).2
        exact (ih (N i m - nval) (by omega) nval hnlt rfl).le
      exact mul_pos hfac (add_pos_of_nonneg_of_pos hsum_nonneg (hH j))
  exact haux (N i m - jval) jval hjlt rfl

/-- Minimal tail-sum dominance: any user power vector `p i m` satisfying the linear rate
constraints dominates `partialMinPower` from every user index `j` onward. -/
theorem partialMinPower_le_sum_of_rate_ge {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M)
    (p : Fin (N i m) → ℝ)
    (hrate : ∀ j,
      (2 ^ (R i m j / B) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n) + H q i m j) ≤ p j)
    (j : Fin (N i m)) :
    partialMinPower N B R H q i m j ≤ ∑ n ∈ Finset.univ.filter (fun n ↦ j ≤ n), p n := by
  obtain ⟨jval, hjlt⟩ := j
  have haux : ∀ k (jval : ℕ) (hjlt : jval < N i m), N i m - jval = k →
      partialMinPower N B R H q i m ⟨jval, hjlt⟩ ≤
        ∑ n ∈ Finset.univ.filter (fun n : Fin (N i m) ↦ (⟨jval, hjlt⟩ : Fin (N i m)) ≤ n), p n := by
    intro k
    induction k with
    | zero =>
      intro jval hjlt hk
      omega
    | succ k ih =>
      intro jval hjlt hk
      let j : Fin (N i m) := ⟨jval, hjlt⟩
      rw [filter_ge_eq_insert_filter_gt j, Finset.sum_insert (not_mem_filter_gt j)]
      have hstep :
          (2 : ℝ) ^ (R i m j / B) * (∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n) +
            ((2 : ℝ) ^ (R i m j / B) - 1) * H q i m j ≤
          p j + ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n := by
        have hr := hrate j
        linarith
      by_cases hsucc : jval + 1 < N i m
      · rw [partialMinPower_eq N B R H q i m j hsucc]
        have htail_le :
            partialMinPower N B R H q i m ⟨jval + 1, hsucc⟩ ≤
              ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n := by
          rw [filter_gt_eq_filter_ge_succ j hsucc]
          exact ih (jval + 1) hsucc (by omega)
        have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (R i m j / B) := Real.rpow_nonneg (by norm_num) _
        have hmul :
            (2 : ℝ) ^ (R i m j / B) * partialMinPower N B R H q i m ⟨jval + 1, hsucc⟩ ≤
              (2 : ℝ) ^ (R i m j / B) * ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n :=
          mul_le_mul_of_nonneg_left htail_le hpow_nonneg
        linarith
      · rw [partialMinPower_eq_last N B R H q i m j hsucc]
        rw [filter_gt_eq_empty_of_not_lt j hsucc, Finset.sum_empty] at hstep ⊢
        linarith
  exact haux (N i m - jval) jval hjlt rfl

/-- Minimal subchannel power dominance: `reducedPowerOp N B R H q i m` is a lower bound on the
total subchannel power `∑ j, p j` for every rate-feasible user power allocation `p`. -/
theorem reducedPowerOp_le_sum_of_rate_ge {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) (i : Fin I) (m : Fin M)
    (p : Fin (N i m) → ℝ)
    (hrate : ∀ j,
      (2 ^ (R i m j / B) - 1) *
        ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p n) + H q i m j) ≤ p j) :
    reducedPowerOp N B R H q i m ≤ ∑ j, p j := by
  by_cases hN : 0 < N i m
  · let j₀ : Fin (N i m) := ⟨0, hN⟩
    have huniv : (Finset.univ : Finset (Fin (N i m))) =
        Finset.univ.filter (fun n ↦ j₀ ≤ n) := by
      ext n
      simp [j₀, Fin.le_def]
    have hdom := partialMinPower_le_sum_of_rate_ge N B R H q i m p hrate j₀
    rw [← huniv, partialMinPower_apply] at hdom
    have hs_eq :
        (∑ n ∈ Finset.univ.filter (fun n : Fin (N i m) ↦ j₀ ≤ n),
          (2 ^ (R i m n / B) - 1) *
            2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ j₀ ≤ s ∧ s < n), R i m s / B) * H q i m n) =
        reducedPowerOp N B R H q i m := by
      rw [← huniv, reducedPowerOp_apply]
      refine Finset.sum_congr rfl (fun n _ ↦ ?_)
      have hs : Finset.univ.filter (fun s : Fin (N i m) ↦ j₀ ≤ s ∧ s < n) =
          Finset.univ.filter (fun s : Fin (N i m) ↦ s < n) := by
        ext s
        simp [j₀, Fin.le_def]
      rw [hs]
    rwa [hs_eq] at hdom
  · have hN0 : N i m = 0 := Nat.eq_zero_of_not_pos hN
    have hemp : (Finset.univ : Finset (Fin (N i m))) = ∅ := by
      ext j
      have hjlt := j.isLt
      omega
    simp [hemp, reducedPowerOp]

/-! ### Theorem 1: Master-to-Reduced Linear Program Equivalence -/

/-- Total network transmit power objective `∑ i, ∑ m, q_{im}`. -/
def sumPowerObj {I M : ℕ} (q : Fin I → Fin M → ℝ) : ℝ :=
  ∑ i, ∑ m, q i m

/-- Definitional unfolding of `sumPowerObj`. -/
theorem sumPowerObj_def {I M : ℕ} :
    (sumPowerObj : (Fin I → Fin M → ℝ) → ℝ) = fun q ↦ ∑ i, ∑ m, q i m :=
  rfl

/-- Componentwise evaluation of `sumPowerObj`. -/
@[simp, grind =]
theorem sumPowerObj_apply {I M : ℕ} (q : Fin I → Fin M → ℝ) :
    sumPowerObj q = ∑ i, ∑ m, q i m :=
  rfl

/-- Feasibility predicate for the reduced multi-cell power-control problem: `q ≥ 0`,
`reducedPowerOp N B R H q i m ≤ q i m` for all `(i, m)`, and `∑ m, q i m ≤ Q i` for all `i`. -/
def IsReducedPowerFeasible {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) : Prop :=
  (∀ i m, 0 ≤ q i m) ∧
  (∀ i m, reducedPowerOp N B R H q i m ≤ q i m) ∧
  (∀ i, ∑ m, q i m ≤ Q i)

/-- Definitional unfolding of `IsReducedPowerFeasible`. -/
theorem isReducedPowerFeasible_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    IsReducedPowerFeasible N B R Q H = fun q ↦
      (∀ i m, 0 ≤ q i m) ∧
      (∀ i m, reducedPowerOp N B R H q i m ≤ q i m) ∧
      (∀ i, ∑ m, q i m ≤ Q i) :=
  rfl

/-- Componentwise characterization of `IsReducedPowerFeasible`. -/
@[simp, grind =]
theorem isReducedPowerFeasible_iff {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (Q : Fin I → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q : Fin I → Fin M → ℝ) :
    IsReducedPowerFeasible N B R Q H q ↔
      (∀ i m, 0 ≤ q i m) ∧
      (∀ i m, reducedPowerOp N B R H q i m ≤ q i m) ∧
      (∀ i, ∑ m, q i m ≤ Q i) :=
  Iff.rfl

/-- Feasibility projection equivalence: a subchannel power matrix `q` extends to a master-feasible
pair `(p, q)` if and only if `q` is feasible for the reduced problem. -/
theorem theorem1_feasible_iff {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (q : Fin I → Fin M → ℝ) :
    (∃ p, IsMasterFeasible N B R Q H p q) ↔ IsReducedPowerFeasible N B R Q H q := by
  constructor
  · rintro ⟨p, _, hq, hsum, hrate, hpow⟩
    refine ⟨hq, fun i m ↦ ?_, hpow⟩
    calc
      reducedPowerOp N B R H q i m ≤ ∑ j, p i m j :=
        reducedPowerOp_le_sum_of_rate_ge N B R H q i m (p i m) (hrate i m)
      _ = q i m := (hsum i m).symm
  · rintro ⟨hq, hred, hpow⟩
    have hposN : ∀ i m, 0 < N i m := fun i m ↦ Nat.zero_lt_two.trans_le (hN i m)
    let p : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ := fun i m j ↦
      closedFormMinPower N B R H q i m j +
        if j = ⟨0, hposN i m⟩ then q i m - reducedPowerOp N B R H q i m else 0
    refine ⟨p, ?_, hq, ?_, ?_, hpow⟩
    · intro i m j
      have hcf_pos : 0 < closedFormMinPower N B R H q i m j :=
        closedFormMinPower_pos N B R H q i m hB (hR i m) (hH.pos q hq i m) j
      have hslack_nonneg : 0 ≤ q i m - reducedPowerOp N B R H q i m :=
        sub_nonneg.mpr (hred i m)
      dsimp only [p]
      split_ifs <;> linarith
    · intro i m
      let j₀ : Fin (N i m) := ⟨0, hposN i m⟩
      have hsum_ite :
          (∑ j : Fin (N i m),
            if j = j₀ then q i m - reducedPowerOp N B R H q i m else 0) =
          q i m - reducedPowerOp N B R H q i m := by
        simp [j₀]
      dsimp only [p]
      rw [Finset.sum_add_distrib, sum_closedFormMinPower_eq_reducedPowerOp, hsum_ite]
      ring
    · intro i m j
      have htail_eq :
          (∑ n ∈ Finset.univ.filter (fun n ↦ j < n), p i m n) =
            ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), closedFormMinPower N B R H q i m n := by
        refine Finset.sum_congr rfl (fun n hn ↦ ?_)
        have hjn : j < n := (Finset.mem_filter.mp hn).2
        have hne : n ≠ ⟨0, hposN i m⟩ := by
          intro heq
          rw [heq, Fin.lt_def] at hjn
          exact Nat.not_lt_zero _ hjn
        simp [p, hne]
      rw [htail_eq, ← closedFormMinPower_eq_mul_add]
      have hslack_nonneg :
          0 ≤ if j = ⟨0, hposN i m⟩ then q i m - reducedPowerOp N B R H q i m else 0 := by
        split_ifs
        · exact sub_nonneg.mpr (hred i m)
        · exact le_rfl
      dsimp only [p]
      linarith

private lemma reducedPowerOp_mono {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    {q₁ q₂ : Fin I → Fin M → ℝ} (hq₂ : ∀ i m, 0 ≤ q₂ i m) (hle : q₂ ≤ q₁)
    (i : Fin I) (m : Fin M) :
    reducedPowerOp N B R H q₂ i m ≤ reducedPowerOp N B R H q₁ i m := by
  simp only [reducedPowerOp_apply]
  refine Finset.sum_le_sum (fun j _ ↦ ?_)
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ (R i m j / B) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow htwo (div_pos (hR i m j) hB))
  have hexp_nonneg :
      0 ≤ (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) :=
    Real.rpow_nonneg (by norm_num) _
  have hw_nonneg :
      (0 : ℝ) ≤ ((2 : ℝ) ^ (R i m j / B) - 1) *
        (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) :=
    mul_nonneg hfac_pos.le hexp_nonneg
  exact mul_le_mul_of_nonneg_left (hH.mono q₁ q₂ hq₂ hle i m j) hw_nonneg

private lemma reducedPowerOp_pos {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    {q : Fin I → Fin M → ℝ} (hq : ∀ i m, 0 ≤ q i m)
    (i : Fin I) (m : Fin M) :
    0 < reducedPowerOp N B R H q i m := by
  rw [← sum_closedFormMinPower_eq_reducedPowerOp]
  have hne : (Finset.univ : Finset (Fin (N i m))).Nonempty :=
    ⟨⟨0, Nat.zero_lt_two.trans_le (hN i m)⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos
    (fun j _ ↦ closedFormMinPower_pos N B R H q i m hB (hR i m) (hH.pos q hq i m) j) hne

/-- Forward optimality transfer: any optimal solution `qStar` to the reduced sum-power problem
attains equality `reducedPowerOp N B R H qStar = qStar`, lifts via `closedFormMinPower` to a
master-feasible allocation `(closedFormMinPower N B R H qStar, qStar)`, and globally minimizes
`sumPowerObj` over the master feasible set. -/
theorem theorem1_sumPowerMin_of_reduced_opt {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    {qStar : Fin I → Fin M → ℝ}
    (hfeas : IsReducedPowerFeasible N B R Q H qStar)
    (hopt : ∀ q', IsReducedPowerFeasible N B R Q H q' → sumPowerObj qStar ≤ sumPowerObj q') :
    (∀ i m, reducedPowerOp N B R H qStar i m = qStar i m) ∧
    IsMasterFeasible N B R Q H (closedFormMinPower N B R H qStar) qStar ∧
    (∀ p q, IsMasterFeasible N B R Q H p q → sumPowerObj qStar ≤ sumPowerObj q) := by
  rcases hfeas with ⟨hqStar, hred, hpow⟩
  let q' : Fin I → Fin M → ℝ := reducedPowerOp N B R H qStar
  have hq'_nonneg : ∀ i m, 0 ≤ q' i m :=
    fun i m ↦ (reducedPowerOp_pos hH hN hB hR hqStar i m).le
  have hq'_le : q' ≤ qStar := fun i m ↦ hred i m
  have hfeas' : IsReducedPowerFeasible N B R Q H q' := by
    refine ⟨hq'_nonneg, fun i m ↦ ?_, fun i ↦ ?_⟩
    · exact reducedPowerOp_mono hH hB hR hq'_nonneg hq'_le i m
    · calc
        ∑ m, q' i m ≤ ∑ m, qStar i m := Finset.sum_le_sum (fun m _ ↦ hred i m)
        _ ≤ Q i := hpow i
  have hsum_le : sumPowerObj qStar ≤ sumPowerObj q' := hopt q' hfeas'
  have hsum_i_eq : ∀ i ∈ (Finset.univ : Finset (Fin I)), ∑ m, q' i m = ∑ m, qStar i m := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Finset.sum_le_sum (fun m _ ↦ hred i m))]
    exact le_antisymm
      (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun m _ ↦ hred i m))) hsum_le
  have hfix : ∀ i m, reducedPowerOp N B R H qStar i m = qStar i m := by
    intro i m
    have hm_eq : ∀ m ∈ (Finset.univ : Finset (Fin M)), q' i m = qStar i m := by
      rw [← Finset.sum_eq_sum_iff_of_le (fun m' _ ↦ hred i m')]
      exact hsum_i_eq i (Finset.mem_univ i)
    exact hm_eq m (Finset.mem_univ m)
  refine ⟨hfix, ?_, ?_⟩
  · refine ⟨?_, hqStar, ?_, ?_, hpow⟩
    · intro i m j
      exact (closedFormMinPower_pos N B R H qStar i m hB (hR i m) (hH.pos qStar hqStar i m) j).le
    · intro i m
      rw [sum_closedFormMinPower_eq_reducedPowerOp, hfix i m]
    · intro i m j
      exact (closedFormMinPower_eq_mul_add N B R H qStar i m j).ge
  · intro p q hpq
    exact hopt q ((theorem1_feasible_iff hH hN hB hR q).mp ⟨p, hpq⟩)

/-- Converse optimality transfer: any globally optimal solution `(pStar, qStar)` to the master
sum-power minimization problem projects to a globally optimal solution `qStar` of the reduced
problem with `pStar = closedFormMinPower N B R H qStar`. -/
theorem theorem1_sumPowerMin_of_master_opt {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    {pStar : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {qStar : Fin I → Fin M → ℝ}
    (hfeas : IsMasterFeasible N B R Q H pStar qStar)
    (hopt : ∀ p q, IsMasterFeasible N B R Q H p q → sumPowerObj qStar ≤ sumPowerObj q) :
    IsReducedPowerFeasible N B R Q H qStar ∧
    (∀ q', IsReducedPowerFeasible N B R Q H q' → sumPowerObj qStar ≤ sumPowerObj q') ∧
    (∀ i m, reducedPowerOp N B R H qStar i m = qStar i m) ∧
    pStar = closedFormMinPower N B R H qStar := by
  have hred_feas : IsReducedPowerFeasible N B R Q H qStar :=
    (theorem1_feasible_iff hH hN hB hR qStar).mp ⟨pStar, hfeas⟩
  have hred_opt :
      ∀ q', IsReducedPowerFeasible N B R Q H q' → sumPowerObj qStar ≤ sumPowerObj q' := by
    intro q' hq'
    obtain ⟨p', hp'⟩ := (theorem1_feasible_iff hH hN hB hR q').mpr hq'
    exact hopt p' q' hp'
  obtain ⟨hfix, -, -⟩ := theorem1_sumPowerMin_of_reduced_opt hH hN hB hR hred_feas hred_opt
  rcases hfeas with ⟨_, _, hsum, hrate, _⟩
  refine ⟨hred_feas, hred_opt, hfix, ?_⟩
  funext i m
  have hcf_le : ∀ j, closedFormMinPower N B R H qStar i m j ≤ pStar i m j := by
    intro j
    rw [closedFormMinPower_eq_mul_add]
    have htail_le :
        (∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
            closedFormMinPower N B R H qStar i m n) ≤
          ∑ n ∈ Finset.univ.filter (fun n ↦ j < n), pStar i m n := by
      by_cases hsucc : j.val + 1 < N i m
      · rw [filter_gt_eq_filter_ge_succ j hsucc, sum_tail_closedFormMinPower_eq]
        exact partialMinPower_le_sum_of_rate_ge N B R H qStar i m (pStar i m) (hrate i m)
          ⟨j.val + 1, hsucc⟩
      · rw [filter_gt_eq_empty_of_not_lt j hsucc, Finset.sum_empty, Finset.sum_empty]
    have htwo : (1 : ℝ) < 2 := by norm_num
    have hfac_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (R i m j / B) - 1 :=
      (sub_pos.mpr (Real.one_lt_rpow htwo (div_pos (hR i m j) hB))).le
    calc
      ((2 : ℝ) ^ (R i m j / B) - 1) *
          ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n),
              closedFormMinPower N B R H qStar i m n) + H qStar i m j)
        ≤ ((2 : ℝ) ^ (R i m j / B) - 1) *
            ((∑ n ∈ Finset.univ.filter (fun n ↦ j < n), pStar i m n) + H qStar i m j) := by
          gcongr
      _ ≤ pStar i m j := hrate i m j
  have hsum_eq :
      ∑ j, closedFormMinPower N B R H qStar i m j = ∑ j, pStar i m j := by
    rw [sum_closedFormMinPower_eq_reducedPowerOp, hfix i m, hsum i m]
  have hj_eq :
      ∀ j ∈ (Finset.univ : Finset (Fin (N i m))),
        closedFormMinPower N B R H qStar i m j = pStar i m j := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hcf_le j)]
    exact hsum_eq
  funext j
  exact (hj_eq j (Finset.mem_univ j)).symm

/-- Master-to-reduced global optimality equivalence for sum-power minimization: `(pStar, qStar)`
is globally optimal for the master problem if and only if `qStar` is globally optimal for the
reduced problem and `pStar = closedFormMinPower N B R H qStar`. -/
theorem theorem1_sumPowerMin_opt {I M : ℕ} {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (pStar : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (qStar : Fin I → Fin M → ℝ) :
    (IsMasterFeasible N B R Q H pStar qStar ∧
      ∀ p q, IsMasterFeasible N B R Q H p q → sumPowerObj qStar ≤ sumPowerObj q) ↔
    (IsReducedPowerFeasible N B R Q H qStar ∧
      (∀ q', IsReducedPowerFeasible N B R Q H q' → sumPowerObj qStar ≤ sumPowerObj q') ∧
      pStar = closedFormMinPower N B R H qStar) := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨hred_feas, hred_opt, -, hpStar⟩ :=
      theorem1_sumPowerMin_of_master_opt hH hN hB hR hfeas hopt
    exact ⟨hred_feas, hred_opt, hpStar⟩
  · rintro ⟨hred_feas, hred_opt, rfl⟩
    obtain ⟨-, hm_feas, hm_opt⟩ :=
      theorem1_sumPowerMin_of_reduced_opt hH hN hB hR hred_feas hred_opt
    exact ⟨hm_feas, hm_opt⟩

/-- SISO multi-cell NOMA specialization of the master-to-reduced sum-power optimality
equivalence. -/
theorem MultiCellNOMA.theorem1_sumPowerMin_opt (net : MultiCellNOMA)
    (pStar : net.UserPower) (qStar : net.SubchannelPower) :
    (net.IsMasterFeasible pStar qStar ∧
      ∀ p q, net.IsMasterFeasible p q → sumPowerObj qStar ≤ sumPowerObj q) ↔
    (IsReducedPowerFeasible net.usersPerSubchannel net.subchannelBandwidth
        net.rateDemand net.maxPower net.interferenceTerm qStar ∧
      (∀ q',
        IsReducedPowerFeasible net.usersPerSubchannel net.subchannelBandwidth
          net.rateDemand net.maxPower net.interferenceTerm q' →
        sumPowerObj qStar ≤ sumPowerObj q') ∧
      pStar =
        closedFormMinPower net.usersPerSubchannel net.subchannelBandwidth
          net.rateDemand net.interferenceTerm qStar) :=
  Papers.arxiv_1707_08204.theorem1_sumPowerMin_opt
    net.isNOMAInterferenceKernel net.two_le_users
    net.subchannelBandwidth_pos net.rateDemand_pos pStar qStar

/-! ### Theorem 2: Standard Interference Function Property of `reducedPowerOp` -/

/-- The flattened reduced subchannel power operator
`q ↦ Function.uncurry (reducedPowerOp N B R H (Function.curry q))` on `Fin I × Fin M → ℝ` is a
Yates standard interference function whenever `0 < I`, `0 < M`, `∀ i m, 2 ≤ N i m`, `0 < B`,
`∀ i m j, 0 < R i m j`, and `H` is a NOMA interference kernel. -/
theorem theorem2_reducedPowerOp_isStandardInterference {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H) :
    let _ : Nonempty (Fin I × Fin M) := ⟨(⟨0, hI⟩, ⟨0, hM⟩)⟩
    Optimization.IsStandardInterference
      (fun q : Fin I × Fin M → ℝ ↦
        Function.uncurry (reducedPowerOp N B R H (Function.curry q))) := by
  let _ : Nonempty (Fin I × Fin M) := ⟨(⟨0, hI⟩, ⟨0, hM⟩)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq ⟨i, m⟩
    have hq_curry : ∀ i' m', 0 ≤ Function.curry q i' m' := fun i' m' ↦ hq (i', m')
    exact reducedPowerOp_pos hH hN hB hR hq_curry i m
  · intro q₁ q₂ hq₂ hle ⟨i, m⟩
    have hq₂_curry : ∀ i' m', 0 ≤ Function.curry q₂ i' m' := fun i' m' ↦ hq₂ (i', m')
    have hle_curry : Function.curry q₂ ≤ Function.curry q₁ := fun i' m' ↦ hle (i', m')
    exact reducedPowerOp_mono hH hB hR hq₂_curry hle_curry i m
  · intro q c hq hc ⟨i, m⟩
    have hq_curry : ∀ i' m', 0 ≤ Function.curry q i' m' := fun i' m' ↦ hq (i', m')
    have hcurry_smul : Function.curry (c • q) = c • Function.curry q := rfl
    simp only [Function.uncurry_apply_pair, hcurry_smul, reducedPowerOp_apply, Finset.mul_sum]
    have hne : (Finset.univ : Finset (Fin (N i m))).Nonempty :=
      ⟨⟨0, Nat.zero_lt_two.trans_le (hN i m)⟩, Finset.mem_univ _⟩
    refine Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ ?_)
    have htwo : (1 : ℝ) < 2 := by norm_num
    have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ (R i m j / B) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow htwo (div_pos (hR i m j) hB))
    have hexp_pos :
        (0 : ℝ) < (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hw_pos :
        (0 : ℝ) < ((2 : ℝ) ^ (R i m j / B) - 1) *
          (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) :=
      mul_pos hfac_pos hexp_pos
    have hsc := hH.scalable (Function.curry q) c hq_curry hc i m j
    calc
      ((2 : ℝ) ^ (R i m j / B) - 1) *
          (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) *
          H (c • Function.curry q) i m j
        < ((2 : ℝ) ^ (R i m j / B) - 1) *
            (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) *
            (c * H (Function.curry q) i m j) :=
          mul_lt_mul_of_pos_left hsc hw_pos
      _ = c * (((2 : ℝ) ^ (R i m j / B) - 1) *
            (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R i m s / B) *
            H (Function.curry q) i m j) := by
          ring

/-- SISO multi-cell NOMA specialization establishing that the reduced subchannel power operator is
a standard interference function. -/
theorem MultiCellNOMA.reducedPowerOp_isStandardInterference (net : MultiCellNOMA) :
    let _ : Nonempty (Fin net.numBS × Fin net.numSubchannels) :=
      ⟨(⟨0, net.numBS_pos⟩, ⟨0, net.numSubchannels_pos⟩)⟩
    Optimization.IsStandardInterference
      (fun q : Fin net.numBS × Fin net.numSubchannels → ℝ ↦
        Function.uncurry
          (reducedPowerOp net.usersPerSubchannel net.subchannelBandwidth
            net.rateDemand net.interferenceTerm (Function.curry q))) :=
  theorem2_reducedPowerOp_isStandardInterference
    net.numBS_pos net.numSubchannels_pos net.two_le_users
    net.subchannelBandwidth_pos net.rateDemand_pos net.isNOMAInterferenceKernel

/-- MIMO-NOMA multi-cell specialization establishing that the reduced cluster power operator is a
standard interference function. -/
theorem MIMOMultiCellNOMA.reducedPowerOp_isStandardInterference (net : MIMOMultiCellNOMA) :
    let _ : Nonempty (Fin net.numBS × Fin net.numClusters) :=
      ⟨(⟨0, net.numBS_pos⟩, ⟨0, net.numClusters_pos⟩)⟩
    Optimization.IsStandardInterference
      (fun q : Fin net.numBS × Fin net.numClusters → ℝ ↦
        Function.uncurry
          (reducedPowerOp net.usersPerCluster net.subchannelBandwidth
            net.rateDemand net.interferenceTerm (Function.curry q))) :=
  theorem2_reducedPowerOp_isStandardInterference
    net.numBS_pos net.numClusters_pos net.two_le_users
    net.subchannelBandwidth_pos net.rateDemand_pos net.isNOMAInterferenceKernel

/-! ### Algorithm 1 (DPC-SPM) and Corollaries 1–3 -/

/-- Iterative fixed-point update `q^{(t)} = (reducedPowerOp N B R H)^[t] q₀` of the Distributed
Power Control for Sum Power Minimization (DPC-SPM) algorithm. -/
def dpcSpmIterate {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (t : ℕ) (q₀ : Fin I → Fin M → ℝ) : Fin I → Fin M → ℝ :=
  (reducedPowerOp N B R H)^[t] q₀

/-- Definitional unfolding of `dpcSpmIterate`. -/
theorem dpcSpmIterate_def {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ) :
    dpcSpmIterate N B R H = fun t q₀ ↦ (reducedPowerOp N B R H)^[t] q₀ :=
  rfl

/-- Zero-step evaluation of `dpcSpmIterate`. -/
@[simp, grind =]
theorem dpcSpmIterate_zero {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (q₀ : Fin I → Fin M → ℝ) :
    dpcSpmIterate N B R H 0 q₀ = q₀ :=
  rfl

/-- Step recurrence
`dpcSpmIterate N B R H (t + 1) q₀ = reducedPowerOp N B R H (dpcSpmIterate N B R H t q₀)`. -/
@[simp, grind =]
theorem dpcSpmIterate_succ {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (t : ℕ) (q₀ : Fin I → Fin M → ℝ) :
    dpcSpmIterate N B R H (t + 1) q₀ =
      reducedPowerOp N B R H (dpcSpmIterate N B R H t q₀) :=
  Function.iterate_succ_apply' (reducedPowerOp N B R H) t q₀

private lemma dpcSpmIterate_eq_curry_iterate {I M : ℕ} (N : Fin I → Fin M → ℕ) (B : ℝ)
    (R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ)
    (t : ℕ) (q₀ : Fin I → Fin M → ℝ) :
    dpcSpmIterate N B R H t q₀ =
      Function.curry
        ((fun q : Fin I × Fin M → ℝ ↦
          Function.uncurry (reducedPowerOp N B R H (Function.curry q)))^[t]
            (Function.uncurry q₀)) := by
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    rw [dpcSpmIterate_succ, Function.iterate_succ_apply', ih]
    rfl

private lemma tendsto_curry_of_tendsto_pi {I M : ℕ}
    {u : ℕ → Fin I × Fin M → ℝ} {uStar : Fin I × Fin M → ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds uStar)) :
    Filter.Tendsto (fun t ↦ Function.curry (u t)) Filter.atTop (nhds (Function.curry uStar)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro m
  exact (tendsto_pi_nhds.mp hu) (i, m)

/-- Global iterative convergence of DPC-SPM: if there exists a nonnegative subinvariant vector
`qBar` with `reducedPowerOp N B R H qBar i m ≤ qBar i m`, then `reducedPowerOp N B R H` admits a
unique nonnegative fixed point `qStar` (which is strictly positive), and
`dpcSpmIterate N B R H t q₀` converges to `qStar` as `t → ∞` from every nonnegative initial
matrix `q₀`. -/
theorem corollary1_dpcSpm_converges {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H)
    (hfeas : ∃ qBar, (∀ i m, 0 ≤ qBar i m) ∧
      (∀ i m, reducedPowerOp N B R H qBar i m ≤ qBar i m)) :
    ∃ qStar, (∀ i m, 0 < qStar i m) ∧
      reducedPowerOp N B R H qStar = qStar ∧
      (∀ q', (∀ i m, 0 ≤ q' i m) → reducedPowerOp N B R H q' = q' → q' = qStar) ∧
      ∀ q₀, (∀ i m, 0 ≤ q₀ i m) →
        Filter.Tendsto (fun t ↦ dpcSpmIterate N B R H t q₀) Filter.atTop (nhds qStar) := by
  let _ : Nonempty (Fin I × Fin M) := ⟨(⟨0, hI⟩, ⟨0, hM⟩)⟩
  have hD := theorem2_reducedPowerOp_isStandardInterference hI hM hN hB hR hH
  obtain ⟨qBar, hqBar, hsub⟩ := hfeas
  have hfeas_flat :
      ∃ uBar : Fin I × Fin M → ℝ, (∀ p, 0 ≤ uBar p) ∧
        Function.uncurry (reducedPowerOp N B R H (Function.curry uBar)) ≤ uBar :=
    ⟨Function.uncurry qBar, fun ⟨i, m⟩ ↦ hqBar i m, fun ⟨i, m⟩ ↦ hsub i m⟩
  obtain ⟨uStar, huStar_pos, huStar_fix, -⟩ :=
    hD.exists_fixedPoint_le_of_subinvariant hfeas_flat
  let qStar : Fin I → Fin M → ℝ := Function.curry uStar
  have hqStar_pos : ∀ i m, 0 < qStar i m := fun i m ↦ huStar_pos (i, m)
  have hqStar_fix : reducedPowerOp N B R H qStar = qStar := by
    ext i m
    exact congr_fun huStar_fix (i, m)
  refine ⟨qStar, hqStar_pos, hqStar_fix, ?_, ?_⟩
  · intro q' hq' hfix'
    have hu'_fix :
        Function.uncurry (reducedPowerOp N B R H (Function.curry (Function.uncurry q'))) =
          Function.uncurry q' := by
      ext ⟨i, m⟩
      exact congr_fun (congr_fun hfix' i) m
    have hu'_eq : Function.uncurry q' = uStar :=
      hD.fixedPoint_unique (fun ⟨i, m⟩ ↦ hq' i m) (fun p ↦ (huStar_pos p).le) hu'_fix huStar_fix
    ext i m
    exact congr_fun hu'_eq (i, m)
  · intro q₀ hq₀
    obtain ⟨u', hu'_pos, hu'_fix, htendsto⟩ :=
      hD.iterate_tendsto hfeas_flat (q₀ := Function.uncurry q₀) (fun ⟨i, m⟩ ↦ hq₀ i m)
    have hu'_eq : u' = uStar :=
      hD.fixedPoint_unique (fun p ↦ (hu'_pos p).le) (fun p ↦ (huStar_pos p).le) hu'_fix huStar_fix
    rw [hu'_eq] at htendsto
    have htendsto_curry := tendsto_curry_of_tendsto_pi htendsto
    simpa only [dpcSpmIterate_eq_curry_iterate] using htendsto_curry

/-- Convergence of DPC-SPM from the equal power split initialization `q₀ i m = Q i / M` when
`0 ≤ Q i` for all BSs `i`. -/
theorem corollary1_dpcSpm_converges_from_equalSplit {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H)
    (hQ : ∀ i, 0 ≤ Q i)
    (hfeas : ∃ qBar, (∀ i m, 0 ≤ qBar i m) ∧
      (∀ i m, reducedPowerOp N B R H qBar i m ≤ qBar i m)) :
    ∃ qStar, (∀ i m, 0 < qStar i m) ∧
      reducedPowerOp N B R H qStar = qStar ∧
      Filter.Tendsto
        (fun t ↦ dpcSpmIterate N B R H t (fun i _ ↦ Q i / M)) Filter.atTop (nhds qStar) := by
  obtain ⟨qStar, hpos, hfix, -, hconv⟩ :=
    corollary1_dpcSpm_converges hI hM hN hB hR hH hfeas
  refine ⟨qStar, hpos, hfix, hconv (fun i _ ↦ Q i / M) ?_⟩
  intro i _
  exact div_nonneg (hQ i) (Nat.cast_nonneg M)

/-- Componentwise minimality and unique global optimality: if `qStar` is reduced-feasible and
satisfies the fixed-point equation `reducedPowerOp N B R H qStar = qStar`, then `qStar i m ≤ q' i m`
for every reduced-feasible `q'`, and `qStar` uniquely minimizes `sumPowerObj` over the reduced
feasible set. -/
theorem corollary2_componentwise_min {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H)
    {qStar q' : Fin I → Fin M → ℝ}
    (hfeas : IsReducedPowerFeasible N B R Q H qStar)
    (hfix : reducedPowerOp N B R H qStar = qStar)
    (hfeas' : IsReducedPowerFeasible N B R Q H q') :
    (∀ i m, qStar i m ≤ q' i m) ∧
    sumPowerObj qStar ≤ sumPowerObj q' ∧
    (sumPowerObj q' ≤ sumPowerObj qStar → q' = qStar) := by
  let _ : Nonempty (Fin I × Fin M) := ⟨(⟨0, hI⟩, ⟨0, hM⟩)⟩
  have hD := theorem2_reducedPowerOp_isStandardInterference hI hM hN hB hR hH
  rcases hfeas with ⟨hqStar, -, -⟩
  rcases hfeas' with ⟨hq', hred', -⟩
  obtain ⟨uMin, huMin_pos, huMin_fix, huMin_le⟩ :=
    hD.exists_fixedPoint_le_of_subinvariant
      ⟨Function.uncurry q', fun ⟨i, m⟩ ↦ hq' i m, fun ⟨i, m⟩ ↦ hred' i m⟩
  have huStar_fix :
      Function.uncurry (reducedPowerOp N B R H (Function.curry (Function.uncurry qStar))) =
        Function.uncurry qStar := by
    ext ⟨i, m⟩
    exact congr_fun (congr_fun hfix i) m
  have huStar_eq : Function.uncurry qStar = uMin :=
    hD.fixedPoint_unique (fun ⟨i, m⟩ ↦ hqStar i m) (fun p ↦ (huMin_pos p).le)
      huStar_fix huMin_fix
  have hle : ∀ i m, qStar i m ≤ q' i m := by
    intro i m
    have h :=
      huMin_le (Function.uncurry q') (fun ⟨i', m'⟩ ↦ hq' i' m')
        (fun ⟨i', m'⟩ ↦ hred' i' m') (i, m)
    rw [← huStar_eq] at h
    exact h
  have hsum_le : sumPowerObj qStar ≤ sumPowerObj q' :=
    Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun m _ ↦ hle i m))
  refine ⟨hle, hsum_le, fun hsum_ge ↦ ?_⟩
  have hsum_i_eq : ∀ i ∈ (Finset.univ : Finset (Fin I)), ∑ m, qStar i m = ∑ m, q' i m := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Finset.sum_le_sum (fun m _ ↦ hle i m))]
    exact le_antisymm hsum_le hsum_ge
  ext i m
  have hm_eq : ∀ m ∈ (Finset.univ : Finset (Fin M)), qStar i m = q' i m := by
    rw [← Finset.sum_eq_sum_iff_of_le (fun m' _ ↦ hle i m')]
    exact hsum_i_eq i (Finset.mem_univ i)
  exact (hm_eq m (Finset.mem_univ m)).symm

/-- Fixed-point characterization of reduced feasibility: the reduced multi-cell power-control
problem is feasible if and only if there exists a nonnegative fixed point `qStar` of
`reducedPowerOp N B R H` satisfying the per-BS power budgets `∑ m, qStar i m ≤ Q i`. -/
theorem corollary3_feasible_iff_fixedPoint {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H) :
    (∃ q, IsReducedPowerFeasible N B R Q H q) ↔
      ∃ qStar, (∀ i m, 0 ≤ qStar i m) ∧
        reducedPowerOp N B R H qStar = qStar ∧
        (∀ i, ∑ m, qStar i m ≤ Q i) := by
  let _ : Nonempty (Fin I × Fin M) := ⟨(⟨0, hI⟩, ⟨0, hM⟩)⟩
  have hD := theorem2_reducedPowerOp_isStandardInterference hI hM hN hB hR hH
  constructor
  · rintro ⟨q, hq, hred, hpow⟩
    obtain ⟨uStar, huStar_pos, huStar_fix, huStar_le⟩ :=
      hD.exists_fixedPoint_le_of_subinvariant
        ⟨Function.uncurry q, fun ⟨i, m⟩ ↦ hq i m, fun ⟨i, m⟩ ↦ hred i m⟩
    have huStar_le_q : uStar ≤ Function.uncurry q :=
      huStar_le (Function.uncurry q) (fun ⟨i, m⟩ ↦ hq i m) (fun ⟨i, m⟩ ↦ hred i m)
    let qStar : Fin I → Fin M → ℝ := Function.curry uStar
    refine ⟨qStar, fun i m ↦ (huStar_pos (i, m)).le, ?_, fun i ↦ ?_⟩
    · ext i m
      exact congr_fun huStar_fix (i, m)
    · calc
        ∑ m, qStar i m ≤ ∑ m, q i m := Finset.sum_le_sum (fun m _ ↦ huStar_le_q (i, m))
        _ ≤ Q i := hpow i
  · rintro ⟨qStar, hqStar, hfix, hpow⟩
    exact ⟨qStar, hqStar, fun i m ↦ (congr_fun (congr_fun hfix i) m).le, hpow⟩

/-- Uniqueness of the optimal solution to the reduced sum-power minimization problem whenever
the feasible region is nonempty, together with the fixed-point identity
`reducedPowerOp N B R H qStar = qStar`. -/
theorem corollary3_unique_optimal {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {Q : Fin I → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hI : 0 < I) (hM : 0 < M) (hN : ∀ i m, 2 ≤ N i m)
    (hB : 0 < B) (hR : ∀ i m j, 0 < R i m j)
    (hH : IsNOMAInterferenceKernel N H)
    (hfeas : ∃ q, IsReducedPowerFeasible N B R Q H q) :
    ∃! qStar, IsReducedPowerFeasible N B R Q H qStar ∧
      (∀ q', IsReducedPowerFeasible N B R Q H q' → sumPowerObj qStar ≤ sumPowerObj q') ∧
      reducedPowerOp N B R H qStar = qStar := by
  obtain ⟨qStar, hqStar, hfix, hpow⟩ :=
    (corollary3_feasible_iff_fixedPoint hI hM hN hB hR hH).mp hfeas
  have hfeas_star : IsReducedPowerFeasible N B R Q H qStar :=
    ⟨hqStar, fun i m ↦ (congr_fun (congr_fun hfix i) m).le, hpow⟩
  refine ⟨qStar, ⟨hfeas_star, fun q' hq' ↦ ?_, hfix⟩, ?_⟩
  · exact (corollary2_componentwise_min hI hM hN hB hR hH hfeas_star hfix hq').2.1
  · rintro q' ⟨hq', hopt', -⟩
    have hle := corollary2_componentwise_min hI hM hN hB hR hH hfeas_star hfix hq'
    exact hle.2.2 (hopt' qStar hfeas_star)

/-! ### Section III-C: Equal-Rate Strict Power Ordering -/

/-- Under equal rate demands `R i m j = R₀ > 0` on subchannel or cluster `(i, m)` and a NOMA
interference kernel `H`, the closed-form minimum user powers
`j ↦ closedFormMinPower N B R H q i m j` are strictly antitone in the sorted user index `j`:
weaker-channel users strictly receive more transmit power than stronger-channel users. -/
theorem equalRateDemand_strictAnti_power {I M : ℕ}
    {N : Fin I → Fin M → ℕ} {B : ℝ}
    {R : (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    {H : (Fin I → Fin M → ℝ) → (i : Fin I) → (m : Fin M) → Fin (N i m) → ℝ}
    (hH : IsNOMAInterferenceKernel N H)
    {q : Fin I → Fin M → ℝ} (hq : ∀ i m, 0 ≤ q i m)
    (hB : 0 < B) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (i : Fin I) (m : Fin M) (hReq : ∀ j, R i m j = R₀) :
    StrictAnti (fun j ↦ closedFormMinPower N B R H q i m j) := by
  have hadj : ∀ (k : ℕ) (hk : k + 1 < N i m),
      closedFormMinPower N B R H q i m ⟨k + 1, hk⟩ <
        closedFormMinPower N B R H q i m ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    intro k hk
    let j₀ : Fin (N i m) := ⟨k, Nat.lt_of_succ_lt hk⟩
    let j₁ : Fin (N i m) := ⟨k + 1, hk⟩
    have hR : ∀ j, 0 < R i m j := fun j ↦ (hReq j).symm ▸ hR₀
    have hp₁_pos : 0 < closedFormMinPower N B R H q i m j₁ :=
      closedFormMinPower_pos N B R H q i m hB hR (hH.pos q hq i m) j₁
    have htwo : (1 : ℝ) < 2 := by norm_num
    have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ (R₀ / B) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow htwo (div_pos hR₀ hB))
    have hH_le : H q i m j₁ ≤ H q i m j₀ :=
      hH.antitone_user q hq i m (Nat.le_succ k)
    let tail₁ : ℝ :=
      ∑ n ∈ Finset.univ.filter (fun n ↦ j₁ < n), closedFormMinPower N B R H q i m n
    have hp₁_eq :
        closedFormMinPower N B R H q i m j₁ =
          ((2 : ℝ) ^ (R₀ / B) - 1) * (tail₁ + H q i m j₁) := by
      rw [closedFormMinPower_eq_mul_add, hReq j₁]
    have hp₀_eq :
        closedFormMinPower N B R H q i m j₀ =
          ((2 : ℝ) ^ (R₀ / B) - 1) *
            (closedFormMinPower N B R H q i m j₁ + tail₁ + H q i m j₀) := by
      rw [closedFormMinPower_eq_mul_add, hReq j₀,
        filter_gt_eq_filter_ge_succ j₀ hk,
        filter_ge_eq_insert_filter_gt j₁,
        Finset.sum_insert (not_mem_filter_gt j₁)]
    have hdiff :
        closedFormMinPower N B R H q i m j₀ - closedFormMinPower N B R H q i m j₁ =
          ((2 : ℝ) ^ (R₀ / B) - 1) * closedFormMinPower N B R H q i m j₁ +
            ((2 : ℝ) ^ (R₀ / B) - 1) * (H q i m j₀ - H q i m j₁) := by
      rw [hp₀_eq, hp₁_eq]
      ring
    have hterm1 : (0 : ℝ) < ((2 : ℝ) ^ (R₀ / B) - 1) * closedFormMinPower N B R H q i m j₁ :=
      mul_pos hfac_pos hp₁_pos
    have hterm2 : (0 : ℝ) ≤ ((2 : ℝ) ^ (R₀ / B) - 1) * (H q i m j₀ - H q i m j₁) :=
      mul_nonneg hfac_pos.le (sub_nonneg.mpr hH_le)
    linarith
  intro a b hab
  obtain ⟨aval, halt⟩ := a
  obtain ⟨bval, hblt⟩ := b
  have hlt : aval < bval := hab
  have hsteps : ∀ d, 0 < d → ∀ (a₀ : ℕ) (ha₀ : a₀ < N i m) (hb : a₀ + d < N i m),
      closedFormMinPower N B R H q i m ⟨a₀ + d, hb⟩ <
        closedFormMinPower N B R H q i m ⟨a₀, ha₀⟩ := by
    intro d
    induction d with
    | zero =>
      intro hd
      omega
    | succ d ih =>
      intro _ a₀ ha₀ hb
      rcases d with _ | d
      · exact hadj a₀ hb
      · have hmid : a₀ + (d + 1) < N i m := by omega
        calc
          closedFormMinPower N B R H q i m ⟨a₀ + (d + 1 + 1), hb⟩
            < closedFormMinPower N B R H q i m ⟨a₀ + (d + 1), hmid⟩ :=
              hadj (a₀ + (d + 1)) hb
          _ < closedFormMinPower N B R H q i m ⟨a₀, ha₀⟩ :=
              ih (Nat.zero_lt_succ d) a₀ ha₀ hmid
  have hsub : aval + (bval - aval) = bval := Nat.add_sub_of_le hlt.le
  have hb' : aval + (bval - aval) < N i m := hsub.symm ▸ hblt
  have hres := hsteps (bval - aval) (by omega) aval halt hb'
  have hfin_eq : (⟨aval + (bval - aval), hb'⟩ : Fin (N i m)) = ⟨bval, hblt⟩ := by
    ext
    exact hsub
  rwa [hfin_eq] at hres

/-- SISO multi-cell NOMA specialization of the equal-rate strict power ordering. -/
theorem MultiCellNOMA.equalRateDemand_strictAnti_power (net : MultiCellNOMA)
    {q : net.SubchannelPower} (hq : ∀ i m, 0 ≤ q i m)
    {R₀ : ℝ} (hR₀ : 0 < R₀)
    (i : Fin net.numBS) (m : Fin net.numSubchannels)
    (hReq : ∀ j, net.rateDemand i m j = R₀) :
    StrictAnti
      (fun j ↦
        closedFormMinPower net.usersPerSubchannel net.subchannelBandwidth
          net.rateDemand net.interferenceTerm q i m j) :=
  Papers.arxiv_1707_08204.equalRateDemand_strictAnti_power
    net.isNOMAInterferenceKernel hq net.subchannelBandwidth_pos hR₀ i m hReq

end Papers.arxiv_1707_08204
