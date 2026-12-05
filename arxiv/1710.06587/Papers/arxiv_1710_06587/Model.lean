module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu,
   Ming Chen, "Association and Load Optimization with User Priorities in Load-Coupled
   Heterogeneous Networks", arXiv:1710.06587 (v1), https://arxiv.org/abs/1710.06587. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Load-Coupled Heterogeneous Network Model and Utility Maximization Problem

Formalizes the downlink load-coupled heterogeneous network (HetNet) system model, SINR and rate
formulations, logarithmic network utility objective, and both the joint discrete-continuous
problem and the priority-reduced problem from Section II and Section III.A of
Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and Ming Chen,
*Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous Networks*
(`arXiv:1710.06587v1`).

## Main declarations

* `HetNetParams`: physical parameters of a load-coupled HetNet ($K, B, \sigma^2, P_i, g_{ij},
  \omega_j > 0$).
* `JointAllocation`: decision triple $(x, y, p)$ of user association, resource allocation, and
  transmit power.
* `load`, `sinr`, `linkRate`, `userRate`, `networkUtility`: load-coupled SINR, achievable rates,
  and priority-weighted logarithmic network utility.
* `IsFeasible`, `IsPositiveRateFeasible`: feasibility conditions for the joint optimization
  problem.
* `reducedUtility`, `IsReducedFeasible`, `IsBinaryReducedFeasible`: priority-eliminated objective
  and feasibility predicates.
* `exists_isPositiveRateFeasible`: joint satisfiability witness on arbitrary nonempty finite BS and
  user sets.

## Source correspondence

* `SysEq1`, `SysEq2`, `SysEq3`, `SysEq4` (`HetAssociationLong_arxiv_final.tex`, lines 138–188).
* `max1_1` (`HetAssociationLong_arxiv_final.tex`, lines 195–208, 217).
* `max1_2` (`HetAssociationLong_arxiv_final.tex`, lines 273–286).

## Formalization Notes

None.
-/

namespace Papers.arxiv_1710_06587

public section

/-- Physical parameters of a downlink load-coupled heterogeneous network with base stations `ι`
and users `κ`. -/
@[ext]
structure HetNetParams (ι κ : Type*) where
  /-- Total number of orthogonal time-frequency resource blocks per BS (`K > 0`). -/
  numBlocks : ℝ
  /-- Bandwidth of each time-frequency resource block (`B > 0`). -/
  blockBandwidth : ℝ
  /-- Additive white Gaussian noise power on each resource block (`σ² > 0`). -/
  noisePower : ℝ
  /-- Maximal transmit power of BS `i` on each resource block (`P_i > 0`). -/
  maxPower : ι → ℝ
  /-- Channel power gain from BS `i` to user `j` (`g_{ij} > 0`). -/
  gain : ι → κ → ℝ
  /-- Positive priority weight of user `j` (`ω_j > 0`). -/
  priority : κ → ℝ
  /-- Positivity of `numBlocks`. -/
  numBlocks_pos : 0 < numBlocks
  /-- Positivity of `blockBandwidth`. -/
  blockBandwidth_pos : 0 < blockBandwidth
  /-- Positivity of `noisePower`. -/
  noisePower_pos : 0 < noisePower
  /-- Positivity of `maxPower` for every BS. -/
  maxPower_pos : ∀ i, 0 < maxPower i
  /-- Positivity of `gain` for every BS-user pair. -/
  gain_pos : ∀ i j, 0 < gain i j
  /-- Positivity of `priority` for every user. -/
  priority_pos : ∀ j, 0 < priority j

/-- Joint decision variables `(x, y, p)` for user association, resource-block fraction allocation,
and per-block BS transmit power. -/
@[ext]
structure JointAllocation (ι κ : Type*) where
  /-- User association indicator `x_{ij}` (`1` if user `j` is associated with BS `i`). -/
  assoc : ι → κ → ℝ
  /-- Fraction `y_{ij}` of time-frequency resource blocks allocated by BS `i` to user `j`. -/
  alloc : ι → κ → ℝ
  /-- Transmit power `p_i` of BS `i` on each resource block. -/
  power : ι → ℝ

/-- Load `d_i = ∑_{j ∈ κ} y_{ij}` of BS `i` (`SysEq2`). -/
def load {ι κ : Type*} [Fintype κ] (y : ι → κ → ℝ) (i : ι) : ℝ :=
  ∑ j : κ, y i j

theorem load_def {ι κ : Type*} [Fintype κ] (y : ι → κ → ℝ) :
    load y = fun i ↦ ∑ j : κ, y i j := by
  delta load
  rfl

@[simp]
lemma load_apply {ι κ : Type*} [Fintype κ] (y : ι → κ → ℝ) (i : ι) :
    load y i = ∑ j : κ, y i j := by
  delta load
  rfl

/-- Average SINR `η_{ij}` of user `j` associated with BS `i` under load vector `d` and power
vector `p` (`SysEq3`). -/
noncomputable def sinr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (d p : ι → ℝ) (i : ι) (j : κ) : ℝ :=
  p i * params.gain i j /
    ((∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower)

theorem sinr_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (d p : ι → ℝ) (i : ι) (j : κ) :
    sinr params d p i j =
      p i * params.gain i j /
        ((∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower) := by
  delta sinr
  rfl

/-- Achievable rate `r_{ij} = K B y_{ij} log₂(1 + η_{ij})` of user `j` from BS `i` (`SysEq4`). -/
noncomputable def linkRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (d p : ι → ℝ) (i : ι) (j : κ) : ℝ :=
  params.numBlocks * params.blockBandwidth * y i j * Real.logb 2 (1 + sinr params d p i j)

theorem linkRate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (d p : ι → ℝ) (i : ι) (j : κ) :
    linkRate params y d p i j =
      params.numBlocks * params.blockBandwidth * y i j *
        Real.logb 2 (1 + sinr params d p i j) := by
  delta linkRate
  rfl

/-- Total effective achievable rate `r_j = ∑_{i ∈ ι} r_{ij}` of user `j` (`SysEq4`). -/
noncomputable def userRate {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (d p : ι → ℝ) (j : κ) : ℝ :=
  ∑ i : ι, linkRate params y d p i j

theorem userRate_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (d p : ι → ℝ) (j : κ) :
    userRate params y d p j = ∑ i : ι, linkRate params y d p i j := by
  delta userRate
  rfl

/-- Priority-weighted logarithmic network utility `∑_{j ∈ κ} ω_j log₂(r_j)` (`max1_1`). -/
noncomputable def networkUtility {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ j : κ, params.priority j * Real.logb 2 (userRate params y (load y) p j)

theorem networkUtility_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (y : ι → κ → ℝ) (p : ι → ℝ) :
    networkUtility params y p =
      ∑ j : κ, params.priority j * Real.logb 2 (userRate params y (load y) p j) := by
  delta networkUtility
  rfl

/-- Feasibility predicate for the joint optimization problem (`max1_1`). -/
def IsFeasible {ι κ : Type*} [Fintype ι] [Fintype κ]
    (params : HetNetParams ι κ) (sol : JointAllocation ι κ) : Prop :=
  (∀ j, ∑ i : ι, sol.assoc i j = 1) ∧
  (∀ i, 0 ≤ load sol.alloc i ∧ load sol.alloc i ≤ 1) ∧
  (∀ i, 0 ≤ sol.power i ∧ sol.power i ≤ params.maxPower i) ∧
  (∀ i j, 0 ≤ sol.alloc i j ∧ sol.alloc i j ≤ sol.assoc i j) ∧
  (∀ i j, sol.assoc i j = 0 ∨ sol.assoc i j = 1)

theorem isFeasible_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (params : HetNetParams ι κ) (sol : JointAllocation ι κ) :
    IsFeasible params sol =
      ((∀ j, ∑ i : ι, sol.assoc i j = 1) ∧
       (∀ i, 0 ≤ load sol.alloc i ∧ load sol.alloc i ≤ 1) ∧
       (∀ i, 0 ≤ sol.power i ∧ sol.power i ≤ params.maxPower i) ∧
       (∀ i j, 0 ≤ sol.alloc i j ∧ sol.alloc i j ≤ sol.assoc i j) ∧
       (∀ i j, sol.assoc i j = 0 ∨ sol.assoc i j = 1)) := by
  delta IsFeasible
  rfl

/-- Positive-rate feasibility for (`max1_1`), ensuring every user achieves strictly positive rate
so that `log₂(r_j)` is finite (not `-∞`). -/
def IsPositiveRateFeasible {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (sol : JointAllocation ι κ) : Prop :=
  IsFeasible params sol ∧ ∀ j, 0 < userRate params sol.alloc (load sol.alloc) sol.power j

theorem isPositiveRateFeasible_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (sol : JointAllocation ι κ) :
    IsPositiveRateFeasible params sol =
      (IsFeasible params sol ∧
        ∀ j, 0 < userRate params sol.alloc (load sol.alloc) sol.power j) := by
  delta IsPositiveRateFeasible
  rfl

/-- Reduced network utility objective `V̄(x, d, p)` obtained after substituting the optimal
priority-proportional resource allocation (`max1_2`). -/
noncomputable def reducedUtility {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    params.priority j * x i j *
      Real.logb 2
        (params.numBlocks * params.blockBandwidth * params.priority j * d i *
          Real.logb 2 (1 + sinr params d p i j) / (∑ l : κ, params.priority l * x i l))

theorem reducedUtility_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) :
    reducedUtility params x d p =
      ∑ i : ι, ∑ j : κ,
        params.priority j * x i j *
          Real.logb 2
            (params.numBlocks * params.blockBandwidth * params.priority j * d i *
              Real.logb 2 (1 + sinr params d p i j) /
                (∑ l : κ, params.priority l * x i l)) := by
  delta reducedUtility
  rfl

/-- Relaxed feasibility predicate for the reduced problem (`max1_2`). -/
def IsReducedFeasible {ι κ : Type*} [Fintype ι]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) : Prop :=
  (∀ j, ∑ i : ι, x i j = 1) ∧
  (∀ i, 0 ≤ d i ∧ d i ≤ 1) ∧
  (∀ i, 0 ≤ p i ∧ p i ≤ params.maxPower i) ∧
  (∀ i j, 0 ≤ x i j)

theorem isReducedFeasible_def {ι κ : Type*} [Fintype ι]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) :
    IsReducedFeasible params x d p =
      ((∀ j, ∑ i : ι, x i j = 1) ∧
       (∀ i, 0 ≤ d i ∧ d i ≤ 1) ∧
       (∀ i, 0 ≤ p i ∧ p i ≤ params.maxPower i) ∧
       (∀ i j, 0 ≤ x i j)) := by
  delta IsReducedFeasible
  rfl

/-- Binary-association feasibility predicate for the reduced problem (`Aeqmax1_2`). -/
def IsBinaryReducedFeasible {ι κ : Type*} [Fintype ι]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) : Prop :=
  IsReducedFeasible params x d p ∧ ∀ i j, x i j = 0 ∨ x i j = 1

theorem isBinaryReducedFeasible_def {ι κ : Type*} [Fintype ι]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d p : ι → ℝ) :
    IsBinaryReducedFeasible params x d p =
      (IsReducedFeasible params x d p ∧ ∀ i j, x i j = 0 ∨ x i j = 1) := by
  delta IsBinaryReducedFeasible
  rfl

/-- Interference denominator `∑_{k ≠ i} d_k p_k g_{kj} + σ²` is always strictly positive
whenever `0 ≤ d_k` and `0 ≤ p_k`. -/
lemma sinr_denom_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) {d p : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (hp : ∀ k, 0 ≤ p k)
    (i : ι) (j : κ) :
    0 < (∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower := by
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hd k) (hp k)) (le_of_lt (params.gain_pos k j))
  linarith [params.noisePower_pos]

/-- `sinr` is nonnegative whenever `0 ≤ d_k` and `0 ≤ p_k`. -/
lemma sinr_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) {d p : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (hp : ∀ k, 0 ≤ p k)
    (i : ι) (j : κ) :
    0 ≤ sinr params d p i j := by
  rw [sinr_def]
  exact div_nonneg (mul_nonneg (hp i) (le_of_lt (params.gain_pos i j)))
    (le_of_lt (sinr_denom_pos params hd hp i j))

/-- `sinr` is strictly positive whenever `0 < p_i` and `0 ≤ d_k, 0 ≤ p_k`. -/
lemma sinr_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) {d p : ι → ℝ} (hd : ∀ k, 0 ≤ d k) (hp : ∀ k, 0 ≤ p k)
    {i : ι} (hpi : 0 < p i) (j : κ) :
    0 < sinr params d p i j := by
  rw [sinr_def]
  exact div_pos (mul_pos hpi (params.gain_pos i j)) (sinr_denom_pos params hd hp i j)

/-- Joint satisfiability witness: on any nonempty finite BS set `ι` and user set `κ`, associating
all users with a chosen BS `i₀` at full transmit power `P_{i₀}` with priority-proportional
resource shares yields a `IsPositiveRateFeasible` allocation. -/
theorem exists_isPositiveRateFeasible {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (params : HetNetParams ι κ) :
    ∃ sol : JointAllocation ι κ, IsPositiveRateFeasible params sol := by
  rcases ‹Nonempty ι› with ⟨i₀⟩
  let W : ℝ := ∑ l : κ, params.priority l
  have hW : 0 < W := Finset.sum_pos (fun l _ ↦ params.priority_pos l) Finset.univ_nonempty
  refine ⟨{
    assoc := fun i _ ↦ if i = i₀ then 1 else 0
    alloc := fun i j ↦ if i = i₀ then params.priority j / W else 0
    power := fun i ↦ if i = i₀ then params.maxPower i₀ else 0
  }, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp
    · intro i
      by_cases hi : i = i₀
      · rw [hi, load_apply]
        simp only [↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
        rw [mul_inv_cancel₀ (ne_of_gt hW)]
        exact ⟨zero_le_one, le_rfl⟩
      · simp [load_apply, hi]
    · intro i
      by_cases hi : i = i₀
      · simp [hi, le_of_lt (params.maxPower_pos i₀)]
      · simp [hi, le_of_lt (params.maxPower_pos i)]
    · intro i j
      by_cases hi : i = i₀
      · simp only [hi, ↓reduceIte]
        refine ⟨div_nonneg (le_of_lt (params.priority_pos j)) (le_of_lt hW), ?_⟩
        rw [div_le_one hW]
        exact Finset.single_le_sum (fun l _ ↦ le_of_lt (params.priority_pos l)) (Finset.mem_univ j)
      · simp [hi]
    · intro i j
      by_cases hi : i = i₀ <;> simp [hi]
  · intro j
    rw [userRate_def]
    have hload_bound : ∀ k : ι,
        0 ≤ load (fun i j ↦ if i = i₀ then params.priority j / W else 0) k := by
      intro k
      by_cases hk : k = i₀
      · rw [hk, load_apply]
        simp only [↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
        rw [mul_inv_cancel₀ (ne_of_gt hW)]
        exact zero_le_one
      · simp [load_apply, hk]
    have hpow_bound : ∀ k : ι, 0 ≤ (if k = i₀ then params.maxPower i₀ else 0) := by
      intro k
      by_cases hk : k = i₀ <;> simp [hk, le_of_lt (params.maxPower_pos i₀)]
    refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      rw [linkRate_def]
      by_cases hi : i = i₀
      · rw [hi]
        simp only [↓reduceIte]
        refine mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt params.numBlocks_pos)
          (le_of_lt params.blockBandwidth_pos))
          (div_nonneg (le_of_lt (params.priority_pos j)) (le_of_lt hW))) ?_
        refine Real.logb_nonneg one_lt_two ?_
        have hsinr : 0 ≤ sinr params
            (load fun i j ↦ if i = i₀ then params.priority j / W else 0)
            (fun i ↦ if i = i₀ then params.maxPower i₀ else 0) i₀ j :=
          sinr_nonneg params hload_bound hpow_bound i₀ j
        linarith
      · simp [hi]
    · rw [linkRate_def]
      simp only [↓reduceIte]
      refine mul_pos (mul_pos (mul_pos params.numBlocks_pos params.blockBandwidth_pos)
        (div_pos (params.priority_pos j) hW)) ?_
      refine Real.logb_pos one_lt_two ?_
      have hsinr : 0 < sinr params
          (load fun i j ↦ if i = i₀ then params.priority j / W else 0)
          (fun i ↦ if i = i₀ then params.maxPower i₀ else 0) i₀ j :=
        sinr_pos params hload_bound hpow_bound (by simp [params.maxPower_pos i₀]) j
      linarith

end

end Papers.arxiv_1710_06587
