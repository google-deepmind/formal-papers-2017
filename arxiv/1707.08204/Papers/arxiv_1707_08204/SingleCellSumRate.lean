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

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_1707_08204.SingleCellConvexity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cell Subchannel Feasibility and Closed-Form Power Allocation (Theorems 3–4)

Formalization of Section IV-A (Theorem 3 feasibility characterization, Theorem 4, eqs. (17)–(18))
and Appendix D of Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan, Ming Chen, and Maged Elkashlan,
"Power Control for Multi-Cell Networks with Non-Orthogonal Multiple Access" (`arXiv:1707.08204v2`).

## Main declarations

- `singleCellOptPower`, `singleCellOptPower_def`, `singleCellOptVal`, `singleCellOptVal_def`:
  closed-form optimal per-user power allocation and optimal negative sum rate.
- `singleCellOptPower_tail_sum`, `singleCellOptPower_sum_eq`, `singleCellOptPower_rate_eq_of_lt`,
  `singleCellOptPower_isSingleCellFeasible`: tail-sum identity, total power conservation, active
  rate equality for non-strongest users, and primal feasibility.
- `theorem3_singleCell_feasible_iff`: necessary and sufficient feasibility condition
  `singleCellMinPowerThreshold B R H ≤ q`.
- `IsSingleCellKKT`, `isSingleCellKKT_def`, `theorem4_singleCell_kkt`,
  `theorem4_singleCell_isMinOn`, `theorem4_singleCell_optVal`: explicit KKT Lagrange multipliers
  `(α, β, γ)`, verification of KKT optimality, global optimality (`IsMinOn`) for any antitone
  positive `H` (including ties), and exact optimal objective value.
- `sampleTwoUser_singleCell_benchmark`: concrete two-user benchmark verification.

## Source correspondence

- Section IV-A (Theorem 3, eq. (16), Theorem 4, eqs. (17)–(18)):
  - Feasibility threshold characterization: `theorem3_singleCell_feasible_iff`.
  - Closed-form optimal power allocation and optimal value: `singleCellOptPower`,
    `singleCellOptVal`, `theorem4_singleCell_isMinOn`, `theorem4_singleCell_optVal`.
- Appendix D (Proof of Theorem 4):
  - KKT system and explicit multipliers: `IsSingleCellKKT`, `isSingleCellKKT_def`,
    `theorem4_singleCell_kkt`.
  - Tail-sum closed form: `singleCellOptPower_tail_sum`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1707_08204

/-! ### Private Finset and Exponential Helpers -/

private lemma two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x :=
  Real.rpow_pos_of_pos two_pos x

private lemma two_rpow_ne_zero (x : ℝ) : (2 : ℝ) ^ x ≠ 0 :=
  (two_rpow_pos x).ne'

private lemma two_rpow_sub_one_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (2 : ℝ) ^ x - 1 := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow one_le_two hx
  linarith

private lemma filter_le_eq_insert_lt' {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun l : Fin n ↦ j ≤ l) =
      insert j (Finset.univ.filter (fun l : Fin n ↦ j < l)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_left Eq.symm, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩

private lemma sum_ge_eq_self_add_gt' {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), f l) =
      f j + ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f l := by
  rw [filter_le_eq_insert_lt', Finset.sum_insert]
  simp

private lemma filter_gt_eq_ge_next {n : ℕ} {j : Fin n} (hj : j.val + 1 < n) :
    Finset.univ.filter (fun l : Fin n ↦ j < l) =
      Finset.univ.filter (fun l : Fin n ↦ (⟨j.val + 1, hj⟩ : Fin n) ≤ l) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
  omega

private lemma filter_lt_next_eq_insert {n : ℕ} {j : Fin n} (hj : j.val + 1 < n) :
    Finset.univ.filter (fun m : Fin n ↦ m < (⟨j.val + 1, hj⟩ : Fin n)) =
      insert j (Finset.univ.filter (fun m : Fin n ↦ m < j)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
    Fin.ext_iff]
  omega

private lemma filter_Icc_eq_insert_Ico {n : ℕ} {m j : Fin n} (hmj : m < j) :
    Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l ≤ j) =
      insert j (Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l < j)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
    Fin.lt_def, Fin.ext_iff]
  have : m.val < j.val := hmj
  omega

private lemma filter_Ico_next_eq_singleton {n : ℕ} {j : Fin n} (hj : j.val + 1 < n) :
    Finset.univ.filter (fun l : Fin n ↦ j ≤ l ∧ l < (⟨j.val + 1, hj⟩ : Fin n)) = {j} := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
    Fin.lt_def, Fin.ext_iff]
  omega

private lemma filter_gt_last_eq_empty {n : ℕ} (hn : 0 < n) :
    Finset.univ.filter (fun l : Fin n ↦ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) < l) = ∅ := by
  ext l
  have hl : l.val < n := l.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    Fin.lt_def]
  omega

private lemma filter_lt_last_eq_lt_pred {n : ℕ} (hn : 0 < n) :
    Finset.univ.filter (fun m : Fin n ↦ m < (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)) =
      Finset.univ.filter (fun m : Fin n ↦ m.val + 1 < n) := by
  ext m
  have hm : m.val < n := m.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

private lemma filter_Ico_last_eq {n : ℕ} (hn : 0 < n) (m : Fin n) :
    Finset.univ.filter
        (fun l : Fin n ↦ m ≤ l ∧ l < (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n)) =
      Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l.val + 1 < n) := by
  ext l
  have hl : l.val < n := l.isLt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

private lemma filter_ge_zero_eq_univ {n : ℕ} (hn : 0 < n) :
    Finset.univ.filter (fun l : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ l) = Finset.univ := by
  ext l
  simp [Fin.le_def]

private lemma filter_lt_zero_eq_empty {n : ℕ} (hn : 0 < n) :
    Finset.univ.filter (fun m : Fin n ↦ m < (⟨0, hn⟩ : Fin n)) = ∅ := by
  ext m
  simp [Fin.lt_def]

private lemma sum_univ_split_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    ∑ j : Fin n, f j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < n), f j) +
        f ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val + 1 < n)]
  congr 1
  have hsing :
      Finset.univ.filter (fun j : Fin n ↦ ¬ (j.val + 1 < n)) =
        {⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
    ext j
    have hj : j.val < n := j.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hsing, Finset.sum_singleton]

private lemma fin_succ_lt_of_rem_eq_succ {n k : ℕ} (j : Fin n) (hj : n - 1 - j.val = k + 1) :
    ∃ (hjlt : j.val + 1 < n), n - 1 - (⟨j.val + 1, hjlt⟩ : Fin n).val = k := by
  have hlt : j.val < n := j.isLt
  refine ⟨by omega, ?_⟩
  dsimp only
  omega

/-! ### Closed-Form Optimal Power Allocation and Optimal Value -/

/-- Closed-form optimal per-user power allocation `p*_{ijm}` for the single-cell subchannel sum-rate
maximization problem: users `j` with `j.val + 1 < n` receive minimal power to satisfy their rate
demands with equality, and the strongest user `j.val + 1 = n` receives all remaining power. -/
def singleCellOptPower {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (j : Fin n) : ℝ :=
  if j.val + 1 < n then
    q * (2 ^ (R j / B) - 1) /
        2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l ≤ j), R l / B) +
      (2 ^ (R j / B) - 1) * H j / 2 ^ (R j / B) -
      ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
        (2 ^ (R j / B) - 1) * (2 ^ (R m / B) - 1) * H m /
          2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l ≤ j), R l / B)
  else
    q / 2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l < j), R l / B) -
      ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
        (2 ^ (R m / B) - 1) * H m /
          2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B)

/-- Definitional unfolding of `singleCellOptPower`. -/
theorem singleCellOptPower_def {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) :
    singleCellOptPower B R H q = fun j : Fin n ↦
      if j.val + 1 < n then
        q * (2 ^ (R j / B) - 1) /
            2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l ≤ j), R l / B) +
          (2 ^ (R j / B) - 1) * H j / 2 ^ (R j / B) -
          ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
            (2 ^ (R j / B) - 1) * (2 ^ (R m / B) - 1) * H m /
              2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l ≤ j), R l / B)
      else
        q / 2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l < j), R l / B) -
          ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
            (2 ^ (R m / B) - 1) * H m /
              2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B) :=
  rfl

/-- Closed-form optimal negative sum rate of the single-cell subchannel power allocation
problem. -/
def singleCellOptVal {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) : ℝ :=
  if hn : 0 < n then
    -B * Real.logb 2
      (1 + q / (2 ^ (∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n), R j / B) *
            H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) -
        ∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n),
          (2 ^ (R j / B) - 1) * H j /
            (2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l ∧ l.val + 1 < n), R l / B) *
              H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) -
      ∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n), R j
  else
    0

/-- Definitional unfolding of `singleCellOptVal`. -/
theorem singleCellOptVal_def {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) :
    singleCellOptVal B R H q =
      if hn : 0 < n then
        -B * Real.logb 2
          (1 + q / (2 ^ (∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n), R j / B) *
                H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) -
            ∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n),
              (2 ^ (R j / B) - 1) * H j /
                (2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l ∧ l.val + 1 < n), R l / B) *
                  H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) -
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n), R j
      else
        0 :=
  rfl

private def optTailSum {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (j : Fin n) : ℝ :=
  q / 2 ^ (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), R m / B) -
    ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
      (2 ^ (R m / B) - 1) * H m /
        2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B)

private lemma optTailSum_recurrence {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ)
    {j : Fin n} (hj : j.val + 1 < n) :
    optTailSum B R H q ⟨j.val + 1, hj⟩ =
      optTailSum B R H q j / 2 ^ (R j / B) -
        (2 ^ (R j / B) - 1) * H j / 2 ^ (R j / B) := by
  let j' : Fin n := ⟨j.val + 1, hj⟩
  have h2R : (2 : ℝ) ^ (R j / B) ≠ 0 := two_rpow_ne_zero _
  have hlt_j' : Finset.univ.filter (fun m : Fin n ↦ m < j') =
      insert j (Finset.univ.filter (fun m : Fin n ↦ m < j)) :=
    filter_lt_next_eq_insert hj
  have hj_notin : j ∉ Finset.univ.filter (fun m : Fin n ↦ m < j) := by simp
  have hexp_q :
      (2 : ℝ) ^ (∑ m ∈ Finset.univ.filter (fun m ↦ m < j'), R m / B) =
        (2 : ℝ) ^ (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), R m / B) *
          (2 : ℝ) ^ (R j / B) := by
    rw [hlt_j', Finset.sum_insert hj_notin, add_comm, Real.rpow_add two_pos]
  have hsum_split :
      (∑ m ∈ Finset.univ.filter (fun m ↦ m < j'),
          (2 ^ (R m / B) - 1) * H m /
            2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j'), R l / B)) =
        (2 ^ (R j / B) - 1) * H j / 2 ^ (R j / B) +
          ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
            ((2 ^ (R m / B) - 1) * H m /
              2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B)) /
                2 ^ (R j / B) := by
    rw [hlt_j', Finset.sum_insert hj_notin]
    congr 1
    · rw [filter_Ico_next_eq_singleton hj, Finset.sum_singleton]
    · refine Finset.sum_congr rfl (fun m hm ↦ ?_)
      have hmj : m < j := (Finset.mem_filter.mp hm).2
      have hj_notin_Ico : j ∉ Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l < j) := by simp
      have hIco :
          Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l < j') =
            insert j (Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l < j)) := by
        convert filter_Icc_eq_insert_Ico hmj using 2
        simp only [Fin.lt_def, Fin.le_def, j']
        omega
      rw [hIco, Finset.sum_insert hj_notin_Ico, add_comm, Real.rpow_add two_pos, ← div_div]
  dsimp only [optTailSum]
  rw [hexp_q, hsum_split, ← div_div, sub_div, Finset.sum_div]
  ring

private lemma singleCellOptPower_eq_sub_optTailSum {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ)
    {j : Fin n} (hj : j.val + 1 < n) :
    singleCellOptPower B R H q j =
      optTailSum B R H q j - optTailSum B R H q ⟨j.val + 1, hj⟩ := by
  have h2R : (2 : ℝ) ^ (R j / B) ≠ 0 := two_rpow_ne_zero _
  have hle_j :
      Finset.univ.filter (fun l : Fin n ↦ l ≤ j) =
        insert j (Finset.univ.filter (fun l : Fin n ↦ l < j)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_left id, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  have hj_notin : j ∉ Finset.univ.filter (fun l : Fin n ↦ l < j) := by simp
  have hexp_le :
      (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l ≤ j), R l / B) =
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l ↦ l < j), R l / B) *
          (2 : ℝ) ^ (R j / B) := by
    rw [hle_j, Finset.sum_insert hj_notin, add_comm, Real.rpow_add two_pos]
  have hsum_m :
      (∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
          (2 ^ (R j / B) - 1) * (2 ^ (R m / B) - 1) * H m /
            2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l ≤ j), R l / B)) =
        (2 ^ (R j / B) - 1) / 2 ^ (R j / B) *
          ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
            (2 ^ (R m / B) - 1) * H m /
              2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    have hmj : m < j := (Finset.mem_filter.mp hm).2
    have hj_notin_Ico : j ∉ Finset.univ.filter (fun l : Fin n ↦ m ≤ l ∧ l < j) := by simp
    rw [filter_Icc_eq_insert_Ico hmj, Finset.sum_insert hj_notin_Ico, add_comm,
      Real.rpow_add two_pos]
    field_simp [h2R]
  rw [singleCellOptPower]
  simp only [hj, ↓reduceIte]
  rw [optTailSum_recurrence B R H q hj, hexp_le, hsum_m]
  dsimp only [optTailSum]
  field_simp [h2R]
  ring

/-- Tail-sum identity (eq. (D.8) in Appendix D): for every user `j`, the cumulative power
`∑ l ≥ j, singleCellOptPower B R H q l` equals
`q / 2 ^ (∑ m < j, R m / B) - ∑ m < j, (2 ^ (R m / B) - 1) * H m / 2 ^ (∑ m ≤ l < j, R l / B)`. -/
theorem singleCellOptPower_tail_sum {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (j : Fin n) :
    (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), singleCellOptPower B R H q l) =
      q / 2 ^ (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), R m / B) -
        ∑ m ∈ Finset.univ.filter (fun m ↦ m < j),
          (2 ^ (R m / B) - 1) * H m /
            2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j), R l / B) := by
  change (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), singleCellOptPower B R H q l) =
    optTailSum B R H q j
  have hind : ∀ k : ℕ, ∀ (i : Fin n), n - 1 - i.val = k →
      (∑ l ∈ Finset.univ.filter (fun l ↦ i ≤ l), singleCellOptPower B R H q l) =
        optTailSum B R H q i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hlast : i.val + 1 = n := by
        have : i.val < n := i.isLt
        omega
      have hnotlt : ¬ (i.val + 1 < n) := by omega
      have hsing : Finset.univ.filter (fun l : Fin n ↦ i ≤ l) = {i} := by
        ext l
        have hl : l.val < n := l.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
          Fin.ext_iff]
        omega
      rw [hsing, Finset.sum_singleton, singleCellOptPower]
      simp only [hnotlt, ↓reduceIte]
      rfl
    | succ k ih =>
      intro i hi
      obtain ⟨hilt, hi'⟩ := fin_succ_lt_of_rem_eq_succ i hi
      rw [sum_ge_eq_self_add_gt', filter_gt_eq_ge_next hilt, ih ⟨i.val + 1, hilt⟩ hi',
        singleCellOptPower_eq_sub_optTailSum B R H q hilt]
      ring
  exact hind (n - 1 - j.val) j rfl

/-- Total power conservation: `∑ j, singleCellOptPower B R H q j = q` whenever `0 < n`. -/
theorem singleCellOptPower_sum_eq {n : ℕ} (hn : 0 < n) (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) :
    ∑ j : Fin n, singleCellOptPower B R H q j = q := by
  have h0 := singleCellOptPower_tail_sum B R H q ⟨0, hn⟩
  rw [filter_ge_zero_eq_univ hn, filter_lt_zero_eq_empty hn, Finset.sum_empty, Finset.sum_empty,
    Real.rpow_zero, div_one, sub_zero] at h0
  exact h0

/-- For every non-strongest user (`j.val + 1 < n`), `singleCellOptPower B R H q` satisfies the
individual rate constraint with exact equality. -/
theorem singleCellOptPower_rate_eq_of_lt {n : ℕ} (B : ℝ)
    (R H : Fin n → ℝ) (q : ℝ) {j : Fin n} (hj : j.val + 1 < n) :
    singleCellOptPower B R H q j =
      (2 ^ (R j / B) - 1) *
        ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), singleCellOptPower B R H q l) + H j) := by
  let j' : Fin n := ⟨j.val + 1, hj⟩
  have h2R : (2 : ℝ) ^ (R j / B) ≠ 0 := two_rpow_ne_zero _
  have hgt :
      (∑ l ∈ Finset.univ.filter (fun l ↦ j < l), singleCellOptPower B R H q l) =
        optTailSum B R H q j' := by
    rw [filter_gt_eq_ge_next hj]
    exact singleCellOptPower_tail_sum B R H q j'
  rw [hgt, singleCellOptPower_eq_sub_optTailSum B R H q hj, optTailSum_recurrence B R H q hj]
  field_simp [h2R]
  ring

private lemma optTailSum_last_ge_rate_demand {n : ℕ} (hn : 0 < n) {B q : ℝ} {R H : Fin n → ℝ}
    (hq : singleCellMinPowerThreshold B R H ≤ q) :
    (2 ^ (R ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ / B) - 1) *
        H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      optTailSum B R H q ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let W : ℝ := (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j_last), R s / B)
  have hW_pos : 0 < W := two_rpow_pos _
  have hW_ne : W ≠ 0 := hW_pos.ne'
  have hthresh_split :
      singleCellMinPowerThreshold B R H =
        (∑ m ∈ Finset.univ.filter (fun m ↦ m < j_last),
          (2 ^ (R m / B) - 1) *
            2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < m), R s / B) * H m) +
        (2 ^ (R j_last / B) - 1) * W * H j_last := by
    rw [singleCellMinPowerThreshold_def, sum_univ_split_last hn]
    dsimp only [W, j_last]
    simp_rw [filter_lt_last_eq_lt_pred hn]
  have hW_mul_tail :
      W * optTailSum B R H q j_last =
        q - ∑ m ∈ Finset.univ.filter (fun m ↦ m < j_last),
          (2 ^ (R m / B) - 1) *
            2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < m), R s / B) * H m := by
    dsimp only [optTailSum, W]
    rw [mul_sub, mul_div_cancel₀ _ hW_ne, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun m hm ↦ ?_)
    have hmj : m < j_last := (Finset.mem_filter.mp hm).2
    have hpart :
        (∑ s ∈ Finset.univ.filter (fun s ↦ s < j_last), R s / B) =
          (∑ s ∈ Finset.univ.filter (fun s ↦ s < m), R s / B) +
            (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j_last), R l / B) := by
      rw [← Finset.sum_union]
      · congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun hlj ↦ (lt_or_ge l m).imp_right (fun hml ↦ ⟨hml, hlj⟩),
          fun h ↦ h.elim (fun hlm ↦ lt_trans hlm hmj) (fun hml ↦ hml.2)⟩
      · rw [Finset.disjoint_filter]
        intro l _ hlm hml
        exact not_lt_of_ge hml.1 hlm
    rw [hpart, Real.rpow_add two_pos]
    have hden_ne :
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l ↦ m ≤ l ∧ l < j_last), R l / B) ≠ 0 :=
      two_rpow_ne_zero _
    field_simp [hden_ne]
  have hW_ineq :
      W * ((2 ^ (R j_last / B) - 1) * H j_last) ≤ W * optTailSum B R H q j_last := by
    rw [hW_mul_tail]
    linarith [hq, hthresh_split]
  exact le_of_mul_le_mul_left hW_ineq hW_pos

/-- Primal feasibility of `singleCellOptPower B R H q` whenever `0 < n`, `0 < B`, `∀ j, 0 ≤ R j`,
`∀ j, 0 < H j`, and `singleCellMinPowerThreshold B R H ≤ q`. -/
theorem singleCellOptPower_isSingleCellFeasible {n : ℕ} (hn : 0 < n) {B q : ℝ} {R H : Fin n → ℝ}
    (hB : 0 < B) (hR : ∀ j, 0 ≤ R j) (hH : ∀ j, 0 < H j)
    (hq : singleCellMinPowerThreshold B R H ≤ q) :
    IsSingleCellFeasible B R H q (singleCellOptPower B R H q) := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hlast_rate :
      (2 ^ (R j_last / B) - 1) *
          ((∑ l ∈ Finset.univ.filter (fun l ↦ j_last < l), singleCellOptPower B R H q l) +
            H j_last) ≤
        singleCellOptPower B R H q j_last := by
    rw [filter_gt_last_eq_empty hn, Finset.sum_empty, zero_add]
    have hnotlt : ¬ (j_last.val + 1 < n) := by
      dsimp only [j_last]
      omega
    rw [singleCellOptPower]
    simp only [hnotlt, ↓reduceIte]
    exact optTailSum_last_ge_rate_demand hn hq
  have hlast_nonneg : 0 ≤ singleCellOptPower B R H q j_last := by
    have h1 : 0 ≤ (2 ^ (R j_last / B) - 1) * H j_last :=
      mul_nonneg (two_rpow_sub_one_nonneg (div_nonneg (hR j_last) hB.le)) (hH j_last).le
    have h2 := hlast_rate
    rw [filter_gt_last_eq_empty hn, Finset.sum_empty, zero_add] at h2
    exact le_trans h1 h2
  have hind : ∀ k : ℕ, ∀ (j : Fin n), n - 1 - j.val = k →
      0 ≤ singleCellOptPower B R H q j ∧ 0 ≤ optTailSum B R H q j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hj_eq : j = j_last := by
        ext
        have : j.val < n := j.isLt
        dsimp only [j_last]
        omega
      subst hj_eq
      have hnotlt : ¬ (j_last.val + 1 < n) := by
        dsimp only [j_last]
        omega
      refine ⟨hlast_nonneg, ?_⟩
      have heq : singleCellOptPower B R H q j_last = optTailSum B R H q j_last := by
        rw [singleCellOptPower]
        simp only [hnotlt, ↓reduceIte]
        rfl
      linarith
    | succ k ih =>
      intro j hj
      obtain ⟨hjlt, hj'⟩ := fin_succ_lt_of_rem_eq_succ j hj
      let j' : Fin n := ⟨j.val + 1, hjlt⟩
      obtain ⟨_, htail'⟩ := ih j' hj'
      have hp_eq := singleCellOptPower_rate_eq_of_lt B R H q hjlt
      have hgt :
          (∑ l ∈ Finset.univ.filter (fun l ↦ j < l), singleCellOptPower B R H q l) =
            optTailSum B R H q j' := by
        rw [filter_gt_eq_ge_next hjlt]
        exact singleCellOptPower_tail_sum B R H q j'
      have hp_nn : 0 ≤ singleCellOptPower B R H q j := by
        rw [hp_eq, hgt]
        exact mul_nonneg (two_rpow_sub_one_nonneg (div_nonneg (hR j) hB.le))
          (add_nonneg htail' (hH j).le)
      have htail : 0 ≤ optTailSum B R H q j := by
        have hsub := singleCellOptPower_eq_sub_optTailSum B R H q hjlt
        linarith
      exact ⟨hp_nn, htail⟩
  refine ⟨fun j ↦ (hind (n - 1 - j.val) j rfl).1, singleCellOptPower_sum_eq hn B R H q, ?_⟩
  intro j
  by_cases hj : j.val + 1 < n
  · exact (singleCellOptPower_rate_eq_of_lt B R H q hj).ge
  · have hj_eq : j = j_last := by
      ext
      have : j.val < n := j.isLt
      dsimp only [j_last]
      omega
    subst hj_eq
    exact hlast_rate

/-- Theorem 3 (feasibility characterization): for `2 ≤ n`, `0 < B`, `∀ j, 0 < R j`, and
`∀ j, 0 < H j`, a feasible single-cell power allocation exists if and only if
`singleCellMinPowerThreshold B R H ≤ q`. -/
theorem theorem3_singleCell_feasible_iff {n : ℕ} {B q : ℝ} {R H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hR : ∀ j, 0 < R j) (hH : ∀ j, 0 < H j) :
    (∃ p, IsSingleCellFeasible B R H q p) ↔ singleCellMinPowerThreshold B R H ≤ q := by
  have hn0 : 0 < n := by omega
  constructor
  · rintro ⟨p, hp_nn, hp_sum, hp_rate⟩
    let b : Fin n → ℝ := fun j ↦ ∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), p l
    let W : Fin n → ℝ := fun j ↦ (2 : ℝ) ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R s / B)
    have hstep : ∀ (j : Fin n) (hj : j.val + 1 < n),
        (2 ^ (R j / B) - 1) * W j * H j + W ⟨j.val + 1, hj⟩ * b ⟨j.val + 1, hj⟩ ≤ W j * b j := by
      intro j hj
      let j' : Fin n := ⟨j.val + 1, hj⟩
      have hW_pos : 0 < W j := two_rpow_pos _
      have hb_eq : b j = p j + b j' := by
        dsimp only [b]
        rw [sum_ge_eq_self_add_gt', filter_gt_eq_ge_next hj]
      have hrate' : (2 ^ (R j / B) - 1) * (b j' + H j) ≤ p j := by
        have h := hp_rate j
        rw [filter_gt_eq_ge_next hj] at h
        exact h
      have hb_ineq : 2 ^ (R j / B) * b j' + (2 ^ (R j / B) - 1) * H j ≤ b j := by
        rw [hb_eq]
        linarith
      have hW_next : W j' = W j * 2 ^ (R j / B) := by
        dsimp only [W, j']
        rw [filter_lt_next_eq_insert hj, Finset.sum_insert (by simp), add_comm,
          Real.rpow_add two_pos]
      calc
        (2 ^ (R j / B) - 1) * W j * H j + W j' * b j' =
            W j * (2 ^ (R j / B) * b j' + (2 ^ (R j / B) - 1) * H j) := by
          rw [hW_next]
          ring
        _ ≤ W j * b j := mul_le_mul_of_nonneg_left hb_ineq hW_pos.le
    have hind : ∀ k : ℕ, ∀ (j : Fin n), n - 1 - j.val = k →
        (∑ m ∈ Finset.univ.filter (fun m ↦ j ≤ m), (2 ^ (R m / B) - 1) * W m * H m) ≤
          W j * b j := by
      intro k
      induction k with
      | zero =>
        intro j hj
        have hlast : j.val + 1 = n := by
          have : j.val < n := j.isLt
          omega
        have hsing : Finset.univ.filter (fun m : Fin n ↦ j ≤ m) = {j} := by
          ext m
          have hm : m.val < n := m.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
            Fin.ext_iff]
          omega
        have hgt_empty : Finset.univ.filter (fun l : Fin n ↦ j < l) = ∅ := by
          ext l
          have hl : l.val < n := l.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            Fin.lt_def]
          omega
        have hb_eq : b j = p j := by
          dsimp only [b]
          rw [hsing, Finset.sum_singleton]
        have hr := hp_rate j
        rw [hgt_empty, Finset.sum_empty, zero_add] at hr
        rw [hsing, Finset.sum_singleton, hb_eq]
        calc
          (2 ^ (R j / B) - 1) * W j * H j = W j * ((2 ^ (R j / B) - 1) * H j) := by ring
          _ ≤ W j * p j := mul_le_mul_of_nonneg_left hr (two_rpow_pos _).le
      | succ k ih =>
        intro j hj
        obtain ⟨hjlt, hj'⟩ := fin_succ_lt_of_rem_eq_succ j hj
        rw [sum_ge_eq_self_add_gt', filter_gt_eq_ge_next hjlt]
        exact le_trans (add_le_add_right (ih ⟨j.val + 1, hjlt⟩ hj') _) (hstep j hjlt)
    have h0 := hind (n - 1) ⟨0, hn0⟩ (by simp)
    rw [filter_ge_zero_eq_univ hn0] at h0
    have hW0 : W ⟨0, hn0⟩ = 1 := by
      dsimp only [W]
      rw [filter_lt_zero_eq_empty hn0, Finset.sum_empty, Real.rpow_zero]
    have hb0 : b ⟨0, hn0⟩ = q := by
      dsimp only [b]
      rw [filter_ge_zero_eq_univ hn0, hp_sum]
    rw [hW0, hb0, one_mul] at h0
    exact h0
  · intro hq
    exact ⟨singleCellOptPower B R H q,
      singleCellOptPower_isSingleCellFeasible hn0 hB (fun j ↦ (hR j).le) hH hq⟩

/-- Theorem 4 (optimal objective value): when `2 ≤ n`, `0 < B`, `∀ j, 0 < R j`, `∀ j, 0 < H j`,
and `singleCellMinPowerThreshold B R H ≤ q`, evaluating `singleCellNegSumRate B H` at
`singleCellOptPower B R H q` yields `singleCellOptVal B R H q`. -/
theorem theorem4_singleCell_optVal {n : ℕ} {B q : ℝ} {R H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hR : ∀ j, 0 < R j) (hH : ∀ j, 0 < H j)
    (hq : singleCellMinPowerThreshold B R H ≤ q) :
    singleCellNegSumRate B H (singleCellOptPower B R H q) = singleCellOptVal B R H q := by
  have hn0 : 0 < n := by omega
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
  let p := singleCellOptPower B R H q
  have hp_feas := singleCellOptPower_isSingleCellFeasible hn0 hB (fun j ↦ (hR j).le) hH hq
  rcases hp_feas with ⟨hp_nn, _, _⟩
  have hterm_lt : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val + 1 < n),
      B * Real.logb 2 (1 + p j / ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j)) =
        R j := by
    intro j hj_mem
    have hj : j.val + 1 < n := (Finset.mem_filter.mp hj_mem).2
    let S : ℝ := ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l
    have hden_pos : 0 < S + H j :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun l _ ↦ hp_nn l)) (hH j)
    have hpj : p j = (2 ^ (R j / B) - 1) * (S + H j) :=
      singleCellOptPower_rate_eq_of_lt B R H q hj
    have harg : 1 + p j / (S + H j) = (2 : ℝ) ^ (R j / B) := by
      rw [hpj]
      field_simp [hden_pos.ne']
      ring
    rw [harg, Real.logb_rpow two_pos (by norm_num), mul_div_cancel₀ _ hB.ne']
  have hterm_last :
      1 + p j_last / ((∑ l ∈ Finset.univ.filter (fun l ↦ j_last < l), p l) + H j_last) =
        1 + q / (2 ^ (∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n), R j / B) * H j_last) -
          ∑ j ∈ Finset.univ.filter (fun j ↦ j.val + 1 < n),
            (2 ^ (R j / B) - 1) * H j /
              (2 ^ (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l ∧ l.val + 1 < n), R l / B) *
                H j_last) := by
    have hnotlt : ¬ (n - 1 + 1 < n) := by omega
    rw [filter_gt_last_eq_empty hn0, Finset.sum_empty, zero_add]
    dsimp only [p, j_last]
    rw [singleCellOptPower]
    simp only [hnotlt, ↓reduceIte]
    rw [filter_lt_last_eq_lt_pred hn0, sub_div, Finset.sum_div]
    simp_rw [filter_Ico_last_eq hn0, div_div]
    ring
  rw [singleCellNegSumRate_def, singleCellOptVal_def]
  simp only [hn0, ↓reduceDIte]
  change -∑ j : Fin n, B * Real.logb 2
    (1 + p j / ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j)) = _
  rw [sum_univ_split_last hn0, Finset.sum_congr rfl hterm_lt, hterm_last]
  ring

/-! ### KKT Conditions and Global Optimality (Theorem 4, Appendix D) -/

/-- Karush–Kuhn–Tucker (KKT) optimality conditions for the single-cell subchannel sum-rate
maximization problem with equality multiplier `α`, rate-demand multipliers `β`, and
nonnegativity multipliers `γ`. -/
def IsSingleCellKKT {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ)
    (p : Fin n → ℝ) (α : ℝ) (β γ : Fin n → ℝ) : Prop :=
  (∀ j : Fin n,
    -B / (Real.log 2 * ((∑ m, p m) + H ⟨0, Fin.pos j⟩)) +
      α +
      (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), (2 ^ (R m / B) - 1) * β m) -
      β j - γ j -
      (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j),
        (1 / Real.log 2) *
          (B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) + H l) -
           B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) +
             H ⟨l.val - 1, by omega⟩))) = 0) ∧
  (∀ j : Fin n,
    β j * ((2 ^ (R j / B) - 1) *
      ((∑ m ∈ Finset.univ.filter (fun m ↦ j < m), p m) + H j) - p j) = 0) ∧
  (∀ j : Fin n, γ j * p j = 0) ∧
  (∑ j : Fin n, p j - q = 0) ∧
  (∀ j : Fin n,
    (2 ^ (R j / B) - 1) *
      ((∑ m ∈ Finset.univ.filter (fun m ↦ j < m), p m) + H j) - p j ≤ 0) ∧
  (∀ j : Fin n, 0 ≤ β j ∧ 0 ≤ γ j ∧ 0 ≤ p j)

/-- Definitional unfolding of `IsSingleCellKKT`. -/
theorem isSingleCellKKT_def {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ)
    (p : Fin n → ℝ) (α : ℝ) (β γ : Fin n → ℝ) :
    IsSingleCellKKT B R H q p α β γ =
      ((∀ j : Fin n,
        -B / (Real.log 2 * ((∑ m, p m) + H ⟨0, Fin.pos j⟩)) +
          α +
          (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), (2 ^ (R m / B) - 1) * β m) -
          β j - γ j -
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j),
            (1 / Real.log 2) *
              (B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) + H l) -
               B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) +
                 H ⟨l.val - 1, by omega⟩))) = 0) ∧
       (∀ j : Fin n,
        β j * ((2 ^ (R j / B) - 1) *
          ((∑ m ∈ Finset.univ.filter (fun m ↦ j < m), p m) + H j) - p j) = 0) ∧
       (∀ j : Fin n, γ j * p j = 0) ∧
       (∑ j : Fin n, p j - q = 0) ∧
       (∀ j : Fin n,
        (2 ^ (R j / B) - 1) *
          ((∑ m ∈ Finset.univ.filter (fun m ↦ j < m), p m) + H j) - p j ≤ 0) ∧
       (∀ j : Fin n, 0 ≤ β j ∧ 0 ≤ γ j ∧ 0 ≤ p j)) :=
  rfl

private def optBetaAux {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    if hk : k + 1 < n then
      let j : Fin n := ⟨n - 1 - (k + 1), by omega⟩
      let j' : Fin n := ⟨n - 1 - k, by omega⟩
      let b' : ℝ := optTailSum B R H q j'
      (optBetaAux B R H q k +
        (1 / Real.log 2) * (B / (b' + H j') - B / (b' + H j))) / 2 ^ (R j / B)
    else
      0

private def optBeta {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (j : Fin n) : ℝ :=
  optBetaAux B R H q (n - 1 - j.val)

private lemma optBeta_last {n : ℕ} (hn : 0 < n) (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) :
    optBeta B R H q ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 := by
  dsimp only [optBeta]
  simp [optBetaAux]

private lemma optBeta_recurrence {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ)
    {j : Fin n} (hj : j.val + 1 < n) :
    optBeta B R H q j =
      (optBeta B R H q ⟨j.val + 1, hj⟩ +
        (1 / Real.log 2) *
          (B / (optTailSum B R H q ⟨j.val + 1, hj⟩ + H ⟨j.val + 1, hj⟩) -
           B / (optTailSum B R H q ⟨j.val + 1, hj⟩ + H j))) /
        2 ^ (R j / B) := by
  let k : ℕ := n - 1 - (j.val + 1)
  have hk1 : n - 1 - j.val = k + 1 := by
    dsimp only [k]
    omega
  have hk_lt : k + 1 < n := by
    have : j.val < n := j.isLt
    dsimp only [k]
    omega
  have hj_eq : (⟨n - 1 - (k + 1), by omega⟩ : Fin n) = j := by
    ext
    dsimp only [k]
    omega
  have hj'_eq : (⟨n - 1 - k, by omega⟩ : Fin n) = ⟨j.val + 1, hj⟩ := by
    ext
    dsimp only [k]
    omega
  dsimp only [optBeta]
  rw [hk1, optBetaAux]
  simp only [hk_lt, ↓reduceDIte, hj_eq, hj'_eq]
  dsimp only [k]

private lemma optBeta_nonneg {n : ℕ} (hn : 0 < n) {B q : ℝ} {R H : Fin n → ℝ}
    (hB : 0 < B) (hR : ∀ j, 0 ≤ R j) (hH : ∀ j, 0 < H j) (hH_anti : Antitone H)
    (hq : singleCellMinPowerThreshold B R H ≤ q) (j : Fin n) :
    0 ≤ optBeta B R H q j := by
  have hp_feas := singleCellOptPower_isSingleCellFeasible hn hB hR hH hq
  rcases hp_feas with ⟨hp_nn, _, _⟩
  have hind : ∀ k : ℕ, ∀ (i : Fin n), n - 1 - i.val = k → 0 ≤ optBeta B R H q i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hi_val : i.val < n := i.isLt
      have hi_eq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
        ext
        dsimp only
        omega
      subst hi_eq
      rw [optBeta_last hn]
    | succ k ih =>
      intro i hi
      obtain ⟨hilt, hi'⟩ := fin_succ_lt_of_rem_eq_succ i hi
      let i' : Fin n := ⟨i.val + 1, hilt⟩
      rw [optBeta_recurrence B R H q hilt]
      refine div_nonneg (add_nonneg (ih i' hi') ?_) (two_rpow_pos _).le
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have htail_nn : 0 ≤ optTailSum B R H q i' := by
        have hts := singleCellOptPower_tail_sum B R H q i'
        change (∑ l ∈ Finset.univ.filter (fun l ↦ i' ≤ l), singleCellOptPower B R H q l) =
          optTailSum B R H q i' at hts
        rw [← hts]
        exact Finset.sum_nonneg (fun l _ ↦ hp_nn l)
      have hden' : 0 < optTailSum B R H q i' + H i' :=
        add_pos_of_nonneg_of_pos htail_nn (hH i')
      have hle_i : i ≤ i' := by
        change i.val ≤ i.val + 1
        omega
      have hH_le : H i' ≤ H i := hH_anti hle_i
      have hden_le : optTailSum B R H q i' + H i' ≤ optTailSum B R H q i' + H i := by linarith
      have hdiv :
          B / (optTailSum B R H q i' + H i) ≤ B / (optTailSum B R H q i' + H i') :=
        div_le_div_of_nonneg_left hB.le hden' hden_le
      exact mul_nonneg (one_div_nonneg.mpr hlog2.le) (sub_nonneg.mpr hdiv)
  exact hind (n - 1 - j.val) j rfl

private def optGrad {n : ℕ} (B : ℝ) (H p : Fin n → ℝ) (j : Fin n) : ℝ :=
  -B / (Real.log 2 * ((∑ m, p m) + H ⟨0, Fin.pos j⟩)) -
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j),
      (1 / Real.log 2) *
        (B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) + H l) -
         B / ((∑ m ∈ Finset.univ.filter (fun m ↦ l ≤ m), p m) + H ⟨l.val - 1, by omega⟩))

private lemma optGrad_succ_sub {n : ℕ} (B : ℝ) (H p : Fin n → ℝ)
    {j : Fin n} (hj : j.val + 1 < n) :
    optGrad B H p ⟨j.val + 1, hj⟩ - optGrad B H p j =
      -(1 / Real.log 2) *
        (B / ((∑ m ∈ Finset.univ.filter (fun m ↦ (⟨j.val + 1, hj⟩ : Fin n) ≤ m), p m) +
            H ⟨j.val + 1, hj⟩) -
         B / ((∑ m ∈ Finset.univ.filter (fun m ↦ (⟨j.val + 1, hj⟩ : Fin n) ≤ m), p m) + H j)) := by
  let j' : Fin n := ⟨j.val + 1, hj⟩
  have h0_eq : (⟨0, Fin.pos j'⟩ : Fin n) = ⟨0, Fin.pos j⟩ := rfl
  have hpred_eq : (⟨j'.val - 1, by omega⟩ : Fin n) = j := by
    ext
    dsimp only [j']
    omega
  have hfilt :
      Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j') =
        insert j' (Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.ext_iff, j']
    omega
  have hj'_notin : j' ∉ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val ∧ l ≤ j) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j']
    omega
  dsimp only [optGrad]
  rw [h0_eq, hfilt, Finset.sum_insert hj'_notin, hpred_eq]
  ring

/-- Theorem 4 (KKT certificate): when `2 ≤ n`, `0 < B`, `∀ j, 0 < R j`, `∀ j, 0 < H j`,
`Antitone H`, and `singleCellMinPowerThreshold B R H ≤ q`, there exist explicit KKT multipliers
`(α, β, γ)` satisfying `IsSingleCellKKT B R H q (singleCellOptPower B R H q) α β γ`. -/
theorem theorem4_singleCell_kkt {n : ℕ} {B q : ℝ} {R H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hR : ∀ j, 0 < R j) (hH : ∀ j, 0 < H j)
    (hH_anti : Antitone H) (hq : singleCellMinPowerThreshold B R H ≤ q) :
    ∃ (α : ℝ) (β γ : Fin n → ℝ),
      IsSingleCellKKT B R H q (singleCellOptPower B R H q) α β γ := by
  have hn0 : 0 < n := by omega
  let p := singleCellOptPower B R H q
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩
  let β : Fin n → ℝ := optBeta B R H q
  let γ : Fin n → ℝ := fun _ ↦ 0
  let α : ℝ := -optGrad B H p j_last -
    ∑ m ∈ Finset.univ.filter (fun m ↦ m < j_last), (2 ^ (R m / B) - 1) * β m
  have hp_feas := singleCellOptPower_isSingleCellFeasible hn0 hB (fun j ↦ (hR j).le) hH hq
  rcases hp_feas with ⟨hp_nn, hp_sum, hp_rate⟩
  have hstat : ∀ j : Fin n,
      optGrad B H p j + α +
        (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), (2 ^ (R m / B) - 1) * β m) -
        β j - γ j = 0 := by
    have hind : ∀ k : ℕ, ∀ (j : Fin n), n - 1 - j.val = k →
        optGrad B H p j + α +
          (∑ m ∈ Finset.univ.filter (fun m ↦ m < j), (2 ^ (R m / B) - 1) * β m) -
          β j - γ j = 0 := by
      intro k
      induction k with
      | zero =>
        intro j hj
        have hj_eq : j = j_last := by
          ext
          have : j.val < n := j.isLt
          dsimp only [j_last]
          omega
        subst hj_eq
        have hβ_last : β j_last = 0 := optBeta_last hn0 B R H q
        dsimp only [α, γ]
        rw [hβ_last]
        ring
      | succ k ih =>
        intro j hj
        obtain ⟨hjlt, hj'⟩ := fin_succ_lt_of_rem_eq_succ j hj
        let j' : Fin n := ⟨j.val + 1, hjlt⟩
        have hih := ih j' hj'
        have hsum_m :
            (∑ m ∈ Finset.univ.filter (fun m ↦ m < j'), (2 ^ (R m / B) - 1) * β m) =
              (2 ^ (R j / B) - 1) * β j +
                ∑ m ∈ Finset.univ.filter (fun m ↦ m < j), (2 ^ (R m / B) - 1) * β m := by
          rw [filter_lt_next_eq_insert hjlt, Finset.sum_insert (by simp)]
        have hts :
            (∑ m ∈ Finset.univ.filter (fun m ↦ j' ≤ m), p m) = optTailSum B R H q j' :=
          singleCellOptPower_tail_sum B R H q j'
        have hβ_rec :
            β j * 2 ^ (R j / B) =
              β j' +
                (1 / Real.log 2) *
                  (B / ((∑ m ∈ Finset.univ.filter (fun m ↦ j' ≤ m), p m) + H j') -
                   B / ((∑ m ∈ Finset.univ.filter (fun m ↦ j' ≤ m), p m) + H j)) := by
          have h2R : (2 : ℝ) ^ (R j / B) ≠ 0 := two_rpow_ne_zero _
          dsimp only [β]
          rw [optBeta_recurrence B R H q hjlt, hts, div_mul_cancel₀ _ h2R]
        have hgrad_diff := optGrad_succ_sub B H p hjlt
        dsimp only [γ] at hih ⊢
        rw [hsum_m] at hih
        linarith
    exact fun j ↦ hind (n - 1 - j.val) j rfl
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hs := hstat j
    dsimp only [optGrad] at hs
    linarith
  · intro j
    by_cases hj : j.val + 1 < n
    · have hrate_eq := singleCellOptPower_rate_eq_of_lt B R H q hj
      have hzero :
          (2 ^ (R j / B) - 1) *
            ((∑ m ∈ Finset.univ.filter (fun m ↦ j < m), p m) + H j) - p j = 0 := by
        linarith
      rw [hzero, mul_zero]
    · have hj_eq : j = j_last := by
        ext
        have : j.val < n := j.isLt
        dsimp only [j_last]
        omega
      subst hj_eq
      have hβ_last : β j_last = 0 := optBeta_last hn0 B R H q
      rw [hβ_last, zero_mul]
  · intro j
    simp [γ]
  · linarith
  · intro j
    linarith [hp_rate j]
  · intro j
    exact ⟨optBeta_nonneg hn0 hB (fun i ↦ (hR i).le) hH hH_anti hq j, le_rfl, hp_nn j⟩

private lemma deriv_le_slope_of_convexOn_Ioi {a : ℝ} (f f' f'' : ℝ → ℝ)
    (hf' : ∀ x ∈ Set.Ioi a, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioi a, HasDerivAt f' (f'' x) x)
    (hf''_nn : ∀ x ∈ Set.Ioi a, 0 ≤ f'' x)
    {x y : ℝ} (hx : x ∈ Set.Ioi a) (hy : y ∈ Set.Ioi a) :
    f' x * (y - x) ≤ f y - f x := by
  have hf'_mono : MonotoneOn f' (Set.Ioi a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a)
      (fun z hz ↦ (hf'' z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hf'' z (interior_subset hz)).hasDerivWithinAt)
      (fun z hz ↦ hf''_nn z (interior_subset hz))
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hIcc : Set.Icc x y ⊆ Set.Ioi a := Set.Icc_subset_Ioi_iff hxy.le |>.mpr hx
    obtain ⟨ξ, ⟨hxξ, hξy⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hxy
        (fun z hz ↦ (hf' z (hIcc hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf' z (hIcc (Set.Ioo_subset_Icc_self hz)))
    have hξ : ξ ∈ Set.Ioi a := hIcc ⟨hxξ.le, hξy.le⟩
    have hle : f' x ≤ (f y - f x) / (y - x) := by
      rw [← hslope]
      exact hf'_mono hx hξ hxξ.le
    exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hle
  · simp
  · have hIcc : Set.Icc y x ⊆ Set.Ioi a := Set.Icc_subset_Ioi_iff hyx.le |>.mpr hy
    obtain ⟨ξ, ⟨hyξ, hξx⟩, hslope⟩ :=
      exists_hasDerivAt_eq_slope f f' hyx
        (fun z hz ↦ (hf' z (hIcc hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hf' z (hIcc (Set.Ioo_subset_Icc_self hz)))
    have hξ : ξ ∈ Set.Ioi a := hIcc ⟨hyξ.le, hξx.le⟩
    have hle : (f x - f y) / (x - y) ≤ f' x := by
      rw [← hslope]
      exact hf'_mono hξ hx hξx.le
    have hmul := (div_le_iff₀ (sub_pos.mpr hyx)).mp hle
    linarith

private lemma hasDerivAt_neg_mul_logb_add' {B c t : ℝ} (hc : 0 < t + c) :
    HasDerivAt (fun x ↦ -B * Real.logb 2 (x + c)) (-B / (Real.log 2 * (t + c))) t := by
  have h1 : HasDerivAt (fun x ↦ x + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 : HasDerivAt (fun x ↦ Real.log (x + c)) (1 / (t + c)) t := h1.log hc.ne'
  have h3 : HasDerivAt (fun x ↦ Real.log (x + c) / Real.log 2)
      ((1 / (t + c)) / Real.log 2) t := h2.div_const (Real.log 2)
  have h4 : HasDerivAt (fun x ↦ -B * (Real.log (x + c) / Real.log 2))
      (-B * ((1 / (t + c)) / Real.log 2)) t := h3.const_mul (-B)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert h4 using 1
  · ext x
    simp [Real.logb]
  · field_simp [hlog2, hc.ne']

private lemma hasDerivAt_neg_mul_logb_add_deriv' {B c t : ℝ} (hc : 0 < t + c) :
    HasDerivAt (fun x ↦ -B / (Real.log 2 * (x + c))) (B / (Real.log 2 * (t + c) ^ 2)) t := by
  have h1 : HasDerivAt (fun x ↦ x + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 : HasDerivAt (fun x ↦ (x + c)⁻¹) (-1 / (t + c) ^ 2) t := h1.inv hc.ne'
  have h3 : HasDerivAt (fun x ↦ (-B / Real.log 2) * (x + c)⁻¹)
      ((-B / Real.log 2) * (-1 / (t + c) ^ 2)) t := h2.const_mul (-B / Real.log 2)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert h3 using 1
  · ext x
    field_simp [hlog2]
  · field_simp [hlog2, hc.ne']

private lemma neg_mul_logb_add_tangent {B c x y : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (-B / (Real.log 2 * (x + c))) * (y - x) ≤
      -B * Real.logb 2 (y + c) - (-B * Real.logb 2 (x + c)) := by
  refine deriv_le_slope_of_convexOn_Ioi (a := -c)
    (fun z ↦ -B * Real.logb 2 (z + c))
    (fun z ↦ -B / (Real.log 2 * (z + c)))
    (fun z ↦ B / (Real.log 2 * (z + c) ^ 2)) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    have h0 : -c < z := hz
    exact hasDerivAt_neg_mul_logb_add' (by linarith)
  · intro z hz
    have h0 : -c < z := hz
    exact hasDerivAt_neg_mul_logb_add_deriv' (by linarith)
  · intro z _
    exact div_nonneg hB.le (mul_nonneg (Real.log_pos one_lt_two).le (sq_nonneg _))
  · simp only [Set.mem_Ioi]; linarith
  · simp only [Set.mem_Ioi]; linarith

private lemma mul_logb_sub_logb_tangent {B c₁ c₂ x y : ℝ}
    (hB : 0 < B) (hc₂ : 0 < c₂) (hle : c₂ ≤ c₁) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (B / (Real.log 2 * (x + c₁)) - B / (Real.log 2 * (x + c₂))) * (y - x) ≤
      B * (Real.logb 2 (y + c₁) - Real.logb 2 (y + c₂)) -
        B * (Real.logb 2 (x + c₁) - Real.logb 2 (x + c₂)) := by
  have hslope := deriv_le_slope_of_convexOn_Ioi (a := -c₂) (x := x) (y := y)
    (fun z ↦ (-B * Real.logb 2 (z + c₂)) - (-B * Real.logb 2 (z + c₁)))
    (fun z ↦ (-B / (Real.log 2 * (z + c₂))) - (-B / (Real.log 2 * (z + c₁))))
    (fun z ↦ B / (Real.log 2 * (z + c₂) ^ 2) - B / (Real.log 2 * (z + c₁) ^ 2)) ?_ ?_ ?_ ?_ ?_
  · convert hslope using 1 <;> ring
  · intro z hz
    have h0 : -c₂ < z := hz
    exact (hasDerivAt_neg_mul_logb_add' (by linarith)).sub
      (hasDerivAt_neg_mul_logb_add' (by linarith))
  · intro z hz
    have h0 : -c₂ < z := hz
    exact (hasDerivAt_neg_mul_logb_add_deriv' (by linarith)).sub
      (hasDerivAt_neg_mul_logb_add_deriv' (by linarith))
  · intro z hz
    have h0 : -c₂ < z := hz
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpos₂ : 0 < z + c₂ := by linarith
    have hle_z : z + c₂ ≤ z + c₁ := by linarith
    have hpos₁ : 0 < z + c₁ := by linarith
    have hsq : (z + c₂) ^ 2 ≤ (z + c₁) ^ 2 := by nlinarith
    have hden₂ : 0 < Real.log 2 * (z + c₂) ^ 2 := by positivity
    have hden₁ : 0 < Real.log 2 * (z + c₁) ^ 2 := by positivity
    have hden_le : Real.log 2 * (z + c₂) ^ 2 ≤ Real.log 2 * (z + c₁) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hlog2.le
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left hB.le hden₂ hden_le)
  · simp only [Set.mem_Ioi]; linarith
  · simp only [Set.mem_Ioi]; linarith

/-- Theorem 4 (global optimality): when `2 ≤ n`, `0 < B`, `∀ j, 0 < R j`, `∀ j, 0 < H j`,
`Antitone H`, and `singleCellMinPowerThreshold B R H ≤ q`, the closed-form power allocation
`singleCellOptPower B R H q` is a global minimizer of `singleCellNegSumRate B H` over
`{p | IsSingleCellFeasible B R H q p}` (both for strictly decreasing `H` and when adjacent `H`
values coincide). -/
theorem theorem4_singleCell_isMinOn {n : ℕ} {B q : ℝ} {R H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hR : ∀ j, 0 < R j) (hH : ∀ j, 0 < H j)
    (hH_anti : Antitone H) (hq : singleCellMinPowerThreshold B R H ≤ q) :
    IsMinOn (singleCellNegSumRate B H)
      {p : Fin n → ℝ | IsSingleCellFeasible B R H q p}
      (singleCellOptPower B R H q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let pStar := singleCellOptPower B R H q
  obtain ⟨α, β, γ, hstat, hcs_β, hcs_γ, hpStar_sum, _, hnonneg⟩ :=
    theorem4_singleCell_kkt hn hB hR hH hH_anti hq
  have hpStar_nn : ∀ j, 0 ≤ pStar j := fun j ↦ (hnonneg j).2.2
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ (hnonneg j).1
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ (hnonneg j).2.1
  intro p hp_feas
  rcases hp_feas with ⟨hp_nn, hp_sum, hp_rate⟩
  let d : Fin (m + 1) → ℝ := fun j ↦ p j - pStar j
  have hsum_d_zero : ∑ j : Fin (m + 1), d j = 0 := by
    simp only [d, Finset.sum_sub_distrib, hp_sum]
    linarith [hpStar_sum]
  have htele_diff :
      singleCellNegSumRate B H p - singleCellNegSumRate B H pStar =
        (-B * Real.logb 2 ((∑ l, p l) + H ⟨0, Nat.zero_lt_succ m⟩) -
          (-B * Real.logb 2 ((∑ l, pStar l) + H ⟨0, Nat.zero_lt_succ m⟩))) +
        ∑ j : Fin m,
          (B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
            Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ)) -
           B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
              H j.castSucc) -
            Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
              H j.succ))) := by
    have hn0 : 0 < m + 1 := Nat.zero_lt_succ m
    have hp_tele := singleCellNegSumRate_telescoping hn0 B hp_nn hH
    have hpStar_tele := singleCellNegSumRate_telescoping hn0 B hpStar_nn hH
    simp only [Fin.cast_refl, id_eq] at hp_tele hpStar_tele
    have hsum_diff :
        (∑ j : Fin m, B *
          (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
           Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ))) -
        (∑ j : Fin m, B *
          (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc) -
           Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
             H j.succ))) =
        ∑ j : Fin m,
          (B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
            Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ)) -
           B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
              H j.castSucc) -
            Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
              H j.succ))) :=
      (Finset.sum_sub_distrib _ _).symm
    change singleCellNegSumRate B H p - singleCellNegSumRate B H pStar = _
    rw [hp_tele, hpStar_tele, ← hsum_diff]
    ring_nf
    rfl
  have htan0 :
      (-B / (Real.log 2 * ((∑ l, pStar l) + H ⟨0, Nat.zero_lt_succ m⟩))) * (∑ l, d l) ≤
        -B * Real.logb 2 ((∑ l, p l) + H ⟨0, Nat.zero_lt_succ m⟩) -
          (-B * Real.logb 2 ((∑ l, pStar l) + H ⟨0, Nat.zero_lt_succ m⟩)) := by
    have hdiff_sum : (∑ l, p l) - (∑ l, pStar l) = ∑ l, d l := by
      simp [d, Finset.sum_sub_distrib]
    rw [← hdiff_sum]
    exact neg_mul_logb_add_tangent hB (hH ⟨0, Nat.zero_lt_succ m⟩)
      (Finset.sum_nonneg (fun l _ ↦ hpStar_nn l))
      (Finset.sum_nonneg (fun l _ ↦ hp_nn l))
  have htan_mid :
      (∑ j : Fin m,
        (-(1 / Real.log 2) *
          (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
           B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc))) *
          (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l)) ≤
      ∑ j : Fin m,
        (B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
          Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ)) -
         B * (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
            H j.castSucc) -
          Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
            H j.succ))) := by
    refine Finset.sum_le_sum (fun j _ ↦ ?_)
    have hle : H j.succ ≤ H j.castSucc := hH_anti (Fin.castSucc_le_succ j)
    have hdiff_tail :
        (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) -
          (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) =
          ∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l := by
      simp [d, Finset.sum_sub_distrib]
    have hden1 :
        Real.log 2 * ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) ≠ 0 := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : 0 < (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun l _ ↦ hpStar_nn l)) (hH j.succ)
      positivity
    have hden2 :
        Real.log 2 *
          ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc) ≠ 0 := by
      have : 0 < Real.log 2 := Real.log_pos one_lt_two
      have : 0 < (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc :=
        add_pos_of_nonneg_of_pos (Finset.sum_nonneg (fun l _ ↦ hpStar_nn l)) (hH j.castSucc)
      positivity
    have hcoeff :
        -(1 / Real.log 2) *
          (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
           B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc)) =
        B / (Real.log 2 * ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
            H j.castSucc)) -
          B / (Real.log 2 * ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) +
            H j.succ)) := by
      field_simp [hden1, hden2]
      ring
    rw [hcoeff, ← hdiff_tail]
    exact mul_logb_sub_logb_tangent hB (hH j.succ) hle
      (Finset.sum_nonneg (fun l _ ↦ hpStar_nn l))
      (Finset.sum_nonneg (fun l _ ↦ hp_nn l))
  have hmid_swap :
      (∑ j : Fin m,
        (-(1 / Real.log 2) *
          (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
           B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc))) *
          (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l)) =
      ∑ r : Fin (m + 1),
        (-(∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ 1 ≤ l.val ∧ l ≤ r),
          (1 / Real.log 2) *
            (B / ((∑ u ∈ Finset.univ.filter (fun u ↦ l ≤ u), pStar u) + H l) -
             B / ((∑ u ∈ Finset.univ.filter (fun u ↦ l ≤ u), pStar u) +
               H ⟨l.val - 1, by omega⟩)))) * d r := by
    let c : Fin (m + 1) → ℝ := fun l ↦
      (1 / Real.log 2) *
        (B / ((∑ u ∈ Finset.univ.filter (fun u ↦ l ≤ u), pStar u) + H l) -
         B / ((∑ u ∈ Finset.univ.filter (fun u ↦ l ≤ u), pStar u) + H ⟨l.val - 1, by omega⟩))
    have hsucc_sum :
        (∑ j : Fin m, (-c j.succ) * (∑ r ∈ Finset.univ.filter (fun r ↦ j.succ ≤ r), d r)) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ 1 ≤ l.val),
            (-c l) * (∑ r ∈ Finset.univ.filter (fun r ↦ l ≤ r), d r) := by
      refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.succ) ?_ ?_ ?_ ?_
      · intro j _
        simp
      · intro j₁ _ j₂ _ h
        exact Fin.succ_injective m h
      · intro l hl
        have hl1 : 1 ≤ l.val := (Finset.mem_filter.mp hl).2
        have hlt : l.val - 1 < m := by
          have : l.val < m + 1 := l.isLt
          omega
        refine ⟨⟨l.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
        ext
        simp only [Fin.val_succ]
        omega
      · intro j _
        rfl
    have hterm_c : ∀ j : Fin m,
        (-(1 / Real.log 2) *
          (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
           B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc))) *
          (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l) =
        (-c j.succ) * (∑ r ∈ Finset.univ.filter (fun r ↦ j.succ ≤ r), d r) := by
      intro j
      dsimp only [c]
      have hpred : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
        ext
        simp [Fin.val_succ]
      rw [hpred]
      ring
    simp_rw [hterm_c]
    rw [hsucc_sum]
    have hlhs_expand :
        (∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ 1 ≤ l.val),
          (-c l) * (∑ r ∈ Finset.univ.filter (fun r ↦ l ≤ r), d r)) =
        ∑ r : Fin (m + 1),
          ∑ l : Fin (m + 1),
            if 1 ≤ l.val then (if l ≤ r then (-c l) * d r else 0) else 0 := by
      rw [Finset.sum_filter]
      have hinner : ∀ l : Fin (m + 1),
          (if 1 ≤ l.val then (-c l) * (∑ r ∈ Finset.univ.filter (fun r ↦ l ≤ r), d r) else 0) =
            ∑ r : Fin (m + 1),
              if 1 ≤ l.val then (if l ≤ r then (-c l) * d r else 0) else 0 := by
        intro l
        by_cases h1 : 1 ≤ l.val
        · simp only [h1, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          simp [mul_ite]
        · simp [h1]
      simp_rw [hinner]
      exact Finset.sum_comm
    rw [hlhs_expand]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    have hfilt_eq :
        (∑ l : Fin (m + 1), if 1 ≤ l.val then (if l ≤ r then (-c l) * d r else 0) else 0) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ 1 ≤ l.val ∧ l ≤ r), (-c l) * d r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun l _ ↦ ?_)
      by_cases h1 : 1 ≤ l.val <;> by_cases h2 : l ≤ r <;> simp [h1, h2]
    rw [hfilt_eq, ← Finset.sum_neg_distrib, Finset.sum_mul]
  have hgrad_sum :
      (-B / (Real.log 2 * ((∑ l, pStar l) + H ⟨0, Nat.zero_lt_succ m⟩))) * (∑ l, d l) +
        ∑ j : Fin m,
          (-(1 / Real.log 2) *
            (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
             B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc))) *
            (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l) =
      ∑ r : Fin (m + 1), optGrad B H pStar r * d r := by
    rw [hmid_swap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ ↦ ?_)
    dsimp only [optGrad]
    have h0_eq : (⟨0, Fin.pos r⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
    rw [h0_eq]
    ring
  have hgrad_eq : ∀ r : Fin (m + 1),
      optGrad B H pStar r =
        -α - (∑ k ∈ Finset.univ.filter (fun k ↦ k < r), (2 ^ (R k / B) - 1) * β k) +
          β r + γ r := by
    intro r
    have hs := hstat r
    dsimp only [optGrad] at hs ⊢
    linarith
  have hkkt_expand :
      (∑ r : Fin (m + 1), optGrad B H pStar r * d r) =
        -α * (∑ r : Fin (m + 1), d r) +
        (∑ r : Fin (m + 1), γ r * d r) +
        ∑ k : Fin (m + 1), β k * (d k - (2 ^ (R k / B) - 1) *
          (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)) := by
    simp_rw [hgrad_eq]
    have hsplit :
        (∑ r : Fin (m + 1),
          (-α - (∑ k ∈ Finset.univ.filter (fun k ↦ k < r), (2 ^ (R k / B) - 1) * β k) +
            β r + γ r) * d r) =
        -α * (∑ r : Fin (m + 1), d r) +
        (∑ r : Fin (m + 1), γ r * d r) +
        (∑ r : Fin (m + 1), β r * d r) -
        ∑ r : Fin (m + 1),
          (∑ k ∈ Finset.univ.filter (fun k ↦ k < r), (2 ^ (R k / B) - 1) * β k) * d r := by
      simp_rw [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit]
    have hswap_β :
        (∑ r : Fin (m + 1),
          (∑ k ∈ Finset.univ.filter (fun k ↦ k < r), (2 ^ (R k / B) - 1) * β k) * d r) =
        ∑ k : Fin (m + 1),
          β k * ((2 ^ (R k / B) - 1) * (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)) := by
      simp_rw [Finset.sum_mul, Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      split_ifs <;> ring
    have hβ_sub := (Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin (m + 1))))
      (fun k : Fin (m + 1) ↦ β k * d k)
      (fun k : Fin (m + 1) ↦ β k * ((2 ^ (R k / B) - 1) *
        (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)))).symm
    have hβ_term :
        (∑ k : Fin (m + 1), (β k * d k - β k * ((2 ^ (R k / B) - 1) *
          (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)))) =
        ∑ k : Fin (m + 1), β k * (d k - (2 ^ (R k / B) - 1) *
          (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)) := by
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      ring
    linarith [hswap_β, hβ_sub, hβ_term]
  have hγ_term_nn : 0 ≤ ∑ r : Fin (m + 1), γ r * d r := by
    refine Finset.sum_nonneg (fun r _ ↦ ?_)
    have h1 : γ r * d r = γ r * p r - γ r * pStar r := by
      dsimp only [d]
      ring
    rw [h1, hcs_γ r, sub_zero]
    exact mul_nonneg (hγ_nn r) (hp_nn r)
  have hβ_term_nn :
      0 ≤ ∑ k : Fin (m + 1), β k * (d k - (2 ^ (R k / B) - 1) *
        (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)) := by
    refine Finset.sum_nonneg (fun k _ ↦ ?_)
    have hdiff_k :
        d k - (2 ^ (R k / B) - 1) * (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r) =
          (p k - (2 ^ (R k / B) - 1) *
            ((∑ r ∈ Finset.univ.filter (fun r ↦ k < r), p r) + H k)) +
          ((2 ^ (R k / B) - 1) *
            ((∑ r ∈ Finset.univ.filter (fun r ↦ k < r), pStar r) + H k) - pStar k) := by
      have htail_d :
          (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r) =
            (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), p r) -
              (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), pStar r) := by
        simp [d, Finset.sum_sub_distrib]
      rw [htail_d]
      dsimp only [d]
      ring
    rw [hdiff_k, mul_add, hcs_β k, add_zero]
    exact mul_nonneg (hβ_nn k) (sub_nonneg.mpr (hp_rate k))
  have hdiff_nn : 0 ≤ singleCellNegSumRate B H p - singleCellNegSumRate B H pStar := by
    calc
      0 ≤ -α * (∑ r : Fin (m + 1), d r) + (∑ r : Fin (m + 1), γ r * d r) +
            ∑ k : Fin (m + 1), β k * (d k - (2 ^ (R k / B) - 1) *
              (∑ r ∈ Finset.univ.filter (fun r ↦ k < r), d r)) := by
        rw [hsum_d_zero, mul_zero, zero_add]
        exact add_nonneg hγ_term_nn hβ_term_nn
      _ = ∑ r : Fin (m + 1), optGrad B H pStar r * d r := hkkt_expand.symm
      _ = (-B / (Real.log 2 * ((∑ l, pStar l) + H ⟨0, Nat.zero_lt_succ m⟩))) * (∑ l, d l) +
            ∑ j : Fin m,
              (-(1 / Real.log 2) *
                (B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.succ) -
                 B / ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), pStar l) + H j.castSucc))) *
                (∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), d l) := hgrad_sum.symm
      _ ≤ singleCellNegSumRate B H p - singleCellNegSumRate B H pStar := by
        rw [htele_diff]
        exact add_le_add htan0 htan_mid
  change singleCellNegSumRate B H pStar ≤ singleCellNegSumRate B H p
  linarith

/-! ### Concrete Two-User Benchmark Witness -/

/-- Benchmark verification on a two-user subchannel (`n = 2`, `B = 1`, `R = ![1, 1]`,
`H = ![2, 1]`, `q = 5`): the minimum power threshold is `4`, the optimal power allocation is
`![7 / 2, 3 / 2]`, and the optimal negative sum rate is `-1 - Real.logb 2 (5 / 2)`. -/
theorem sampleTwoUser_singleCell_benchmark :
    let R : Fin 2 → ℝ := ![1, 1]
    let H : Fin 2 → ℝ := ![2, 1]
    singleCellMinPowerThreshold 1 R H = 4 ∧
      singleCellOptPower 1 R H 5 = ![7 / 2, 3 / 2] ∧
      IsSingleCellFeasible 1 R H 5 ![7 / 2, 3 / 2] ∧
      singleCellOptVal 1 R H 5 = -1 - Real.logb 2 (5 / 2) := by
  dsimp only
  have hfilt_lt0 : Finset.univ.filter (fun s : Fin 2 ↦ s < (0 : Fin 2)) = ∅ := by decide
  have hfilt_lt1 : Finset.univ.filter (fun s : Fin 2 ↦ s < (1 : Fin 2)) = {0} := by decide
  have hfilt_le0 : Finset.univ.filter (fun s : Fin 2 ↦ s ≤ (0 : Fin 2)) = {0} := by decide
  have hfilt_ico1 :
      Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) ≤ l ∧ l < (1 : Fin 2)) = {0} := by decide
  have hfilt_pred : Finset.univ.filter (fun s : Fin 2 ↦ s.val + 1 < 2) = {0} := by decide
  have hfilt_ico :
      Finset.univ.filter (fun l : Fin 2 ↦ (0 : Fin 2) ≤ l ∧ l.val + 1 < 2) = {0} := by decide
  have hthresh : singleCellMinPowerThreshold 1 ![1, 1] ![2, 1] = 4 := by
    rw [singleCellMinPowerThreshold_def, Fin.sum_univ_two]
    simp only [hfilt_lt0, hfilt_lt1, Finset.sum_empty, Finset.sum_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hopt : singleCellOptPower 1 ![1, 1] ![2, 1] 5 = ![7 / 2, 3 / 2] := by
    ext j
    fin_cases j
    · simp only [singleCellOptPower, Fin.zero_eta, Nat.reduceAdd, hfilt_le0, hfilt_lt0,
        Finset.sum_singleton, Finset.sum_empty, Matrix.cons_val_zero]
      norm_num
    · simp only [singleCellOptPower, Fin.mk_one, Nat.reduceAdd, lt_self_iff_false, ↓reduceIte,
        hfilt_lt1, hfilt_ico1, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  have hfeas : IsSingleCellFeasible 1 ![1, 1] ![2, 1] 5 ![7 / 2, 3 / 2] := by
    rw [← hopt]
    refine singleCellOptPower_isSingleCellFeasible Nat.zero_lt_two zero_lt_one ?_ ?_ ?_
    · intro j; fin_cases j <;> norm_num
    · intro j; fin_cases j <;> norm_num
    · linarith
  have hval : singleCellOptVal 1 ![1, 1] ![2, 1] 5 = -1 - Real.logb 2 (5 / 2) := by
    rw [singleCellOptVal_def]
    simp only [Nat.zero_lt_two, ↓reduceDIte, hfilt_pred, hfilt_ico, Finset.sum_singleton,
      Matrix.cons_val_zero]
    norm_num
    ring
  exact ⟨hthresh, hopt, hfeas, hval⟩

end Papers.arxiv_1707_08204
