module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Cicek Cavdar, "Device vs
   Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power
   Consumption", arXiv:1711.03771 (v2), https://arxiv.org/abs/1711.03771. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_03771.ProblemFormulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Penalty Reformulation and Partial Lagrangian Duality for J-PAD

Formalizes the fixed-subchannel J-PAD continuous penalty reformulation from Section IV-B.1 and the
valid partial Lagrangian duality properties from Appendix A of Masoudi and Cavdar
(`arXiv:1711.03771v2`).

## Main declarations

- `Papers.arxiv_1711_03771.binary_mul_logb_one_add`: Binary identity
  `s * log₂(1 + γ) = log₂(1 + s * γ)`.
- `Papers.arxiv_1711_03771.MecNetwork.penaltySum`,
  `Papers.arxiv_1711_03771.MecNetwork.mem_R1_R2_iff_isBinary`: Equivalence between the
  continuous region `R_1 ∩ R_2` (`0 ≤ s_{i,j} ≤ 1` and `∑ (s_{i,j} - s_{i,j}^2) ≤ 0`) and
  binary offloading vectors `s_{i,j} ∈ {0, 1}`.
- `Papers.arxiv_1711_03771.MecNetwork.transInterference`,
  `Papers.arxiv_1711_03771.MecNetwork.transSinr`,
  `Papers.arxiv_1711_03771.MecNetwork.transNormRate`: Transformed interference, SINR, and
  normalized rates under the variable change `\tilde{p}_{i,j,n} = s_{i,j} p_{i,j,n}`.
- `Papers.arxiv_1711_03771.MecNetwork.IsContinuousRelaxFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.IsBinaryReformFeasible`: Continuous relaxation (`C1–C3,
  R_1`) and binary-constrained reformulation (`C1–C3, R_1, R_2`) feasibility predicates.
- `Papers.arxiv_1711_03771.MecNetwork.simpleTotalPower`,
  `Papers.arxiv_1711_03771.MecNetwork.reformTotalPower`,
  `Papers.arxiv_1711_03771.MecNetwork.isOfdmaFeasible_iff_binaryReform`: Equivalence between
  the fixed-subchannel MINLP `\eqref{Original_problem}` and `\eqref{main_format_2}`.
- `Papers.arxiv_1711_03771.MecNetwork.partialLagrangian`,
  `Papers.arxiv_1711_03771.MecNetwork.partialLagrangianFull`,
  `Papers.arxiv_1711_03771.MecNetwork.dualValue`,
  `Papers.arxiv_1711_03771.MecNetwork.binaryOptVal`,
  `Papers.arxiv_1711_03771.MecNetwork.dualValue_monotone`,
  `Papers.arxiv_1711_03771.MecNetwork.dualValue_le_binaryOpt`,
  `Papers.arxiv_1711_03771.MecNetwork.exact_of_binary_minimizer`: Partial Lagrangian, weak
  duality, monotonicity, and strong duality under existence of a zero-penalty minimizer.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-B.1 (`\label{JPAD_Prob}`, lines 917–1025):
  - Line 944: `binary_mul_logb_one_add`.
  - Eq. `\eqref{new_regions}` (lines 951–960): `MecNetwork.penaltySum`,
    `MecNetwork.penaltySum_nonneg`, `MecNetwork.mem_R1_R2_iff_isBinary`.
  - Eqs. `\eqref{change_of_variable_power}`, `\eqref{main_format_2}` (lines 947–967):
    `MecNetwork.IsBinaryReformFeasible`, `MecNetwork.reformTotalPower`,
    `MecNetwork.isOfdmaFeasible_iff_binaryReform`.
  - Eqs. `\eqref{penalized}`, `\eqref{DC_joint_main_problem}` (lines 971–979, 999–1025):
    `MecNetwork.transInterference`, `MecNetwork.transSinr`, `MecNetwork.transNormRate`,
    `MecNetwork.IsContinuousRelaxFeasible`, `MecNetwork.simpleTotalPower`,
    `MecNetwork.partialLagrangian`, `MecNetwork.partialLagrangianFull`.
- `MCCFinalTMC_WithoutColor.tex` Appendix A (`Proof of Proposition 2`, lines 1502–1534):
  `MecNetwork.dualValue`, `MecNetwork.binaryOptVal`, `MecNetwork.dualValue_monotone`,
  `MecNetwork.dualValue_le_binaryOpt`, `MecNetwork.exact_of_binary_minimizer`.

## Formalization Notes

- In `\tilde{I}_i^{(n)}` (`\eqref{DC_joint_main_problem}`, line 1025), the inner sum over
  interfering cell `k` writes upper limit `F_i` instead of `F_k`; `MecNetwork.transInterference`
  sums over `Fin (net.numUsers k)` consistently with `MecNetwork.interference`.
- Eq. `\eqref{DC_joint_main_problem}` (line 1001) drops `η` and `p_c` (i.e., `η = 1, p_c = 0`),
  whereas `\eqref{main_format_2}` refers to `P^{Total}` from `\eqref{Offloading_Power_Model}`
  and `\eqref{p_ij}`. Both `simpleTotalPower` and `reformTotalPower` are formalized.
- Appendix A lines 1504–1534 require existence of a zero-penalty minimizer `(pTilde*, s*)` at
  some `λ*` (`exact_of_binary_minimizer`); the final claim at line 1535 is not formalized here.
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

/-- For a binary decision `s ∈ {0, 1}`, pulling `s` inside the logarithm satisfies
`s * log₂(1 + γ) = log₂(1 + s * γ)`. -/
theorem binary_mul_logb_one_add {s : ℝ} (hs : IsBinary s) (γ : ℝ) :
    s * Real.logb 2 (1 + γ) = Real.logb 2 (1 + s * γ) := by
  rcases (isBinary_iff _).mp hs with rfl | rfl <;> simp

namespace MecNetwork

/-! ### Continuous Binary-Relaxation Penalty Equivalence -/

/-- Penalty sum `∑_i ∑_j (s_{i,j} - s_{i,j}^2)` enforcing integrality on `[0, 1]`
(`\eqref{new_regions}`). -/
noncomputable def penaltySum (net : MecNetwork) (s : net.OffloadDec) : ℝ :=
  ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (s i j - s i j ^ 2)

/-- Definitional characterization of `MecNetwork.penaltySum`. -/
theorem penaltySum_def (net : MecNetwork) :
    net.penaltySum = fun s ↦
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (s i j - s i j ^ 2) := by
  unfold penaltySum
  rfl

/-- Evaluation formula for `MecNetwork.penaltySum`. -/
@[simp]
theorem penaltySum_apply (net : MecNetwork) (s : net.OffloadDec) :
    net.penaltySum s =
      ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (s i j - s i j ^ 2) := by
  unfold penaltySum
  rfl

/-- Value of `MecNetwork.penaltySum` at the all-local decision `s = 0`. -/
theorem penaltySum_zero (net : MecNetwork) : net.penaltySum 0 = 0 := by
  simp [penaltySum_apply]

/-- Nonnegativity of `MecNetwork.penaltySum` on the continuous box `s_{i,j} ∈ [0, 1]`
(`\eqref{new_regions}`). -/
theorem penaltySum_nonneg (net : MecNetwork) {s : net.OffloadDec}
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) :
    0 ≤ net.penaltySum s := by
  rw [penaltySum_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have h := hs i j
  have hfac : s i j - s i j ^ 2 = s i j * (1 - s i j) := by ring
  rw [hfac]
  exact mul_nonneg h.1 (sub_nonneg.mpr h.2)

/-- Uniform upper bound on `MecNetwork.penaltySum` over `s_{i,j} ∈ [0, 1]`. -/
theorem penaltySum_le_numUsers (net : MecNetwork) {s : net.OffloadDec}
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) :
    net.penaltySum s ≤ ∑ i : Fin net.numCells, (net.numUsers i : ℝ) := by
  rw [penaltySum_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ∑ j : Fin (net.numUsers i), (s i j - s i j ^ 2)
      ≤ ∑ _j : Fin (net.numUsers i), (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        linarith [(hs i j).2, sq_nonneg (s i j)]
    _ = (net.numUsers i : ℝ) := by simp

/-- On `[0, 1]`, `MecNetwork.penaltySum s = 0` holds iff every `s_{i,j}` is binary. -/
theorem penaltySum_eq_zero_iff_isBinary (net : MecNetwork) {s : net.OffloadDec}
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) :
    net.penaltySum s = 0 ↔ ∀ i j, IsBinary (s i j) := by
  have hterm_nonneg : ∀ i (j : Fin (net.numUsers i)), 0 ≤ s i j - s i j ^ 2 := by
    intro i j
    have hfac : s i j - s i j ^ 2 = s i j * (1 - s i j) := by ring
    rw [hfac]
    exact mul_nonneg (hs i j).1 (sub_nonneg.mpr (hs i j).2)
  have hinner_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin net.numCells)),
      0 ≤ ∑ j : Fin (net.numUsers i), (s i j - s i j ^ 2) := fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j
  rw [penaltySum_apply, Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg]
  constructor
  · intro h i j
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hterm_nonneg i k) |>.mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hmul : s i j * (1 - s i j) = 0 := by linarith
    rw [isBinary_iff]
    rcases mul_eq_zero.mp hmul with hs0 | hs1
    · exact Or.inl hs0
    · exact Or.inr (by linarith)
  · intro hbin i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases (isBinary_iff _).mp (hbin i j) with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Equivalence between the continuous region `R_1 ∩ R_2` (`\eqref{new_regions}`) and binary
offloading decisions `s_{i,j} ∈ {0, 1}`. -/
theorem mem_R1_R2_iff_isBinary (net : MecNetwork) (s : net.OffloadDec) :
    ((∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) ∧ net.penaltySum s ≤ 0) ↔
      ∀ i j, IsBinary (s i j) := by
  constructor
  · rintro ⟨hs, hle⟩
    have heq : net.penaltySum s = 0 := le_antisymm hle (net.penaltySum_nonneg hs)
    exact (net.penaltySum_eq_zero_iff_isBinary hs).mp heq
  · intro hbin
    have hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1 := fun i j ↦
      ⟨(hbin i j).nonneg, (hbin i j).le_one⟩
    exact ⟨hs, ((net.penaltySum_eq_zero_iff_isBinary hs).mpr hbin).le⟩

/-! ### Transformed Interference, SINR, Rate, and Feasible Regions -/

/-- Transformed inter-cell interference `\tilde{I}_{i,n}` (`\eqref{DC_joint_main_problem}`)
for fixed channel assignment `a` and transformed power `\tilde{p}`. -/
noncomputable def transInterference (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (i : Fin net.numCells) (n : Fin net.numSubchannels) : ℝ :=
  ∑ k : Fin net.numCells, if k = i then 0 else
    ∑ m : Fin (net.numUsers k), a k m n * pTilde k m n * net.interfGain k m i n

/-- Definitional characterization of `MecNetwork.transInterference`. -/
theorem transInterference_def (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) :
    net.transInterference a pTilde = fun i n ↦
      ∑ k : Fin net.numCells, if k = i then 0 else
        ∑ m : Fin (net.numUsers k), a k m n * pTilde k m n * net.interfGain k m i n := by
  unfold transInterference
  rfl

/-- Evaluation formula for `MecNetwork.transInterference`. -/
@[simp]
theorem transInterference_apply (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    net.transInterference a pTilde i n =
      ∑ k : Fin net.numCells, if k = i then 0 else
        ∑ m : Fin (net.numUsers k), a k m n * pTilde k m n * net.interfGain k m i n := by
  unfold transInterference
  rfl

/-- Nonnegativity of `MecNetwork.transInterference`. -/
theorem transInterference_nonneg (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} (ha : ∀ i j n, 0 ≤ a i j n)
    (hpTilde : ∀ i j n, 0 ≤ pTilde i j n)
    (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    0 ≤ net.transInterference a pTilde i n := by
  rw [transInterference_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (ha k m n) (hpTilde k m n)) (net.interfGain_nonneg k m i n)

/-- Strict positivity of `σ² + \tilde{I}_{i,n}`. -/
theorem noise_add_transInterference_pos (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} (ha : ∀ i j n, 0 ≤ a i j n)
    (hpTilde : ∀ i j n, 0 ≤ pTilde i j n)
    (i : Fin net.numCells) (n : Fin net.numSubchannels) :
    0 < net.noisePower + net.transInterference a pTilde i n :=
  add_pos_of_pos_of_nonneg net.noisePower_pos (net.transInterference_nonneg ha hpTilde i n)

/-- Transformed uplink SINR `\tilde{γ}_{i,j,n} = \tilde{p}_{i,j,n} h_{i,j,n} /
(σ² + \tilde{I}_{i,n})` (`\eqref{DC_joint_main_problem}`). -/
noncomputable def transSinr (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n : Fin net.numSubchannels) : ℝ :=
  pTilde i j n * net.channelGain i j n /
    (net.noisePower + net.transInterference a pTilde i n)

/-- Definitional characterization of `MecNetwork.transSinr`. -/
theorem transSinr_def (net : MecNetwork) (a : net.ChannelAlloc) (pTilde : net.PowerAlloc) :
    net.transSinr a pTilde = fun i j n ↦
      pTilde i j n * net.channelGain i j n /
        (net.noisePower + net.transInterference a pTilde i n) := by
  unfold transSinr
  rfl

/-- Evaluation formula for `MecNetwork.transSinr`. -/
@[simp]
theorem transSinr_apply (net : MecNetwork) (a : net.ChannelAlloc) (pTilde : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.transSinr a pTilde i j n =
      pTilde i j n * net.channelGain i j n /
        (net.noisePower + net.transInterference a pTilde i n) := by
  unfold transSinr
  rfl

/-- Nonnegativity of `MecNetwork.transSinr`. -/
theorem transSinr_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {pTilde : net.PowerAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (hpTilde : ∀ i j n, 0 ≤ pTilde i j n)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    0 ≤ net.transSinr a pTilde i j n := by
  rw [transSinr_apply]
  exact div_nonneg (mul_nonneg (hpTilde i j n) (net.channelGain_nonneg i j n))
    (net.noise_add_transInterference_pos ha hpTilde i n).le

/-- Transformed normalized uplink rate `∑_n a_{i,j,n} log₂(1 + \tilde{γ}_{i,j,n})`
(`\eqref{DC_joint_main_problem}`). -/
noncomputable def transNormRate (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (i : Fin net.numCells) (j : Fin (net.numUsers i)) : ℝ :=
  ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.transSinr a pTilde i j n)

/-- Definitional characterization of `MecNetwork.transNormRate`. -/
theorem transNormRate_def (net : MecNetwork) (a : net.ChannelAlloc) (pTilde : net.PowerAlloc) :
    net.transNormRate a pTilde = fun i j ↦
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.transSinr a pTilde i j n) := by
  unfold transNormRate
  rfl

/-- Evaluation formula for `MecNetwork.transNormRate`. -/
@[simp]
theorem transNormRate_apply (net : MecNetwork) (a : net.ChannelAlloc) (pTilde : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.transNormRate a pTilde i j =
      ∑ n : Fin net.numSubchannels, a i j n * Real.logb 2 (1 + net.transSinr a pTilde i j n) := by
  unfold transNormRate
  rfl

/-- `MecNetwork.transNormRate` vanishes when `\tilde{p} = 0`. -/
theorem transNormRate_zero (net : MecNetwork) (a : net.ChannelAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.transNormRate a 0 i j = 0 := by
  simp [transNormRate_apply, transSinr_apply]

/-- Nonnegativity of `MecNetwork.transNormRate`. -/
theorem transNormRate_nonneg (net : MecNetwork) {a : net.ChannelAlloc} {pTilde : net.PowerAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (hpTilde : ∀ i j n, 0 ≤ pTilde i j n)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    0 ≤ net.transNormRate a pTilde i j := by
  rw [transNormRate_apply]
  refine Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha i j n) ?_
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (net.transSinr_nonneg ha hpTilde i j n))

/-- Continuous relaxation feasible region `C1–C3, R_1` of `\eqref{penalized}` and
`\eqref{DC_joint_main_problem}` for fixed channel assignment `a`. -/
def IsContinuousRelaxFeasible (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) : Prop :=
  (∀ i j n, 0 ≤ pTilde i j n) ∧
  (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n ≤ s i j * net.maxTxPower) ∧
  (∀ i j, s i j * net.minNormRate i j ≤ net.transNormRate a pTilde i j) ∧
  (∀ i, ∑ j : Fin (net.numUsers i), net.transNormRate a pTilde i j ≤ net.maxProcRate i) ∧
  (∀ i j, 0 ≤ s i j ∧ s i j ≤ 1)

/-- Definitional characterization of `MecNetwork.IsContinuousRelaxFeasible`. -/
theorem isContinuousRelaxFeasible_def (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) :
    net.IsContinuousRelaxFeasible a pTilde s ↔
      (∀ i j n, 0 ≤ pTilde i j n) ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n ≤
        s i j * net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ net.transNormRate a pTilde i j) ∧
      (∀ i, ∑ j : Fin (net.numUsers i), net.transNormRate a pTilde i j ≤
        net.maxProcRate i) ∧
      (∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) := by
  unfold IsContinuousRelaxFeasible
  rfl

/-- Binary-constrained reformulation feasible region (`\eqref{main_format_2}`):
`IsContinuousRelaxFeasible` together with `R_2 : penaltySum s ≤ 0`. -/
def IsBinaryReformFeasible (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) : Prop :=
  net.IsContinuousRelaxFeasible a pTilde s ∧ net.penaltySum s ≤ 0

/-- Definitional characterization of `MecNetwork.IsBinaryReformFeasible`. -/
theorem isBinaryReformFeasible_def (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) :
    net.IsBinaryReformFeasible a pTilde s ↔
      net.IsContinuousRelaxFeasible a pTilde s ∧ net.penaltySum s ≤ 0 := by
  unfold IsBinaryReformFeasible
  rfl

/-- Characterization of `MecNetwork.IsBinaryReformFeasible` in terms of explicit `IsBinary`
decisions `s_{i,j} ∈ {0, 1}`. -/
theorem isBinaryReformFeasible_iff_isBinary (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) :
    net.IsBinaryReformFeasible a pTilde s ↔
      (∀ i j n, 0 ≤ pTilde i j n) ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n ≤
        s i j * net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ net.transNormRate a pTilde i j) ∧
      (∀ i, ∑ j : Fin (net.numUsers i), net.transNormRate a pTilde i j ≤
        net.maxProcRate i) ∧
      (∀ i j, IsBinary (s i j)) := by
  rw [isBinaryReformFeasible_def, isContinuousRelaxFeasible_def]
  constructor
  · rintro ⟨⟨hp, hc1, hc2, hc3, hs⟩, hpen⟩
    exact ⟨hp, hc1, hc2, hc3, (net.mem_R1_R2_iff_isBinary s).mp ⟨hs, hpen⟩⟩
  · rintro ⟨hp, hc1, hc2, hc3, hbin⟩
    have hR := (net.mem_R1_R2_iff_isBinary s).mpr hbin
    exact ⟨⟨hp, hc1, hc2, hc3, hR.1⟩, hR.2⟩

/-- The all-local schedule `(\tilde{p}, s) = (0, 0)` is always feasible for the continuous
relaxation `IsContinuousRelaxFeasible`. -/
theorem continuousRelax_nonempty (net : MecNetwork) (a : net.ChannelAlloc) :
    net.IsContinuousRelaxFeasible a 0 0 := by
  rw [isContinuousRelaxFeasible_def]
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun i ↦ ?_,
    fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  · simp
  · simp
  · simpa using net.maxProcRate_nonneg i

/-- The all-local schedule `(\tilde{p}, s) = (0, 0)` is always feasible for the binary-constrained
reformulation `IsBinaryReformFeasible`. -/
theorem binaryReform_nonempty (net : MecNetwork) (a : net.ChannelAlloc) :
    net.IsBinaryReformFeasible a 0 0 := by
  rw [isBinaryReformFeasible_def]
  exact ⟨net.continuousRelax_nonempty a, by simp⟩

/-! ### Transformed Power Objectives and MINLP Equivalence -/

/-- Simplified transformed total power objective (`\eqref{DC_joint_main_problem}`, with
`η = 1` and `p_c = 0`): `∑_i ∑_j ∑_n a_{i,j,n} \tilde{p}_{i,j,n} + ∑_i ∑_j (1 - s_{i,j})
p^{Local}_{i,j}`. -/
noncomputable def simpleTotalPower (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) : ℝ :=
  (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
      ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n) +
    ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j

/-- Definitional characterization of `MecNetwork.simpleTotalPower`. -/
theorem simpleTotalPower_def (net : MecNetwork) :
    net.simpleTotalPower = fun a pTilde s ↦
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  unfold simpleTotalPower
  rfl

/-- Evaluation formula for `MecNetwork.simpleTotalPower`. -/
@[simp]
theorem simpleTotalPower_apply (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) :
    net.simpleTotalPower a pTilde s =
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  unfold simpleTotalPower
  rfl

/-- Nonnegativity of `MecNetwork.simpleTotalPower` under `0 ≤ a`, `0 ≤ \tilde{p}`, and
`s ≤ 1`. -/
theorem simpleTotalPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n)
    (hpTilde : ∀ i j n, 0 ≤ pTilde i j n) (hs1 : ∀ i j, s i j ≤ 1) :
    0 ≤ net.simpleTotalPower a pTilde s := by
  rw [simpleTotalPower_apply]
  refine add_nonneg ?_ ?_
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha i j n) (hpTilde i j n)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hs1 i j)) (net.localPower_nonneg i j)

/-- Full transformed total power objective matching `\eqref{Offloading_Power_Model}` and
`\eqref{p_ij}` under `\tilde{p}_{i,j,n} = s_{i,j} p_{i,j,n}`. -/
noncomputable def reformTotalPower (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) : ℝ :=
  (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
      (s i j * net.circuitPower +
        (1 / net.ampEfficiency) * ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n)) +
    ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j

/-- Definitional characterization of `MecNetwork.reformTotalPower`. -/
theorem reformTotalPower_def (net : MecNetwork) :
    net.reformTotalPower = fun a pTilde s ↦
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          (s i j * net.circuitPower +
            (1 / net.ampEfficiency) * ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n)) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  unfold reformTotalPower
  rfl

/-- Evaluation formula for `MecNetwork.reformTotalPower`. -/
@[simp]
theorem reformTotalPower_apply (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) :
    net.reformTotalPower a pTilde s =
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          (s i j * net.circuitPower +
            (1 / net.ampEfficiency) * ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n)) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  unfold reformTotalPower
  rfl

/-- Nonnegativity of `MecNetwork.reformTotalPower` under `0 ≤ a`, `0 ≤ \tilde{p}`, and
`s ∈ [0, 1]`. -/
theorem reformTotalPower_nonneg (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n)
    (hpTilde : ∀ i j n, 0 ≤ pTilde i j n) (hs0 : ∀ i j, 0 ≤ s i j) (hs1 : ∀ i j, s i j ≤ 1) :
    0 ≤ net.reformTotalPower a pTilde s := by
  rw [reformTotalPower_apply]
  refine add_nonneg ?_ ?_
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg (hs0 i j) net.circuitPower_nonneg) ?_
    exact mul_nonneg (one_div_nonneg.mpr net.ampEfficiency_pos.le)
      (Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha i j n) (hpTilde i j n))
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sub_nonneg.mpr (hs1 i j)) (net.localPower_nonneg i j)

private theorem totalPower_eq_split (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (s : net.OffloadDec) :
    net.totalPower a p s =
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), s i j * net.offloadPower a p i j) +
        ∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j := by
  rw [totalPower_apply]
  simp only [userPower_apply, Finset.sum_add_distrib]

/-- When `\tilde{p}_{i,j,n} = s_{i,j} p_{i,j,n}` and `s` is binary, `reformTotalPower`
equals `totalPower`. -/
theorem reformTotalPower_eq_totalPower_of_mul (net : MecNetwork) (a : net.ChannelAlloc)
    (p pTilde : net.PowerAlloc) (s : net.OffloadDec)
    (hp : ∀ i j n, pTilde i j n = s i j * p i j n) (hs : ∀ i j, IsBinary (s i j)) :
    net.reformTotalPower a pTilde s = net.totalPower a p s := by
  rw [reformTotalPower_apply, net.totalPower_eq_split a p s]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpij : ∀ n : Fin net.numSubchannels, pTilde i j n = s i j * p i j n := hp i j
  rw [offloadPower_apply, txPower_apply]
  rcases (isBinary_iff _).mp (hs i j) with hs0 | hs1
  · simp [hs0, hpij]
  · simp [hs1, hpij, add_comm]

/-- When `η = 1` and `p_c = 0`, `reformTotalPower` reduces to `simpleTotalPower`. -/
theorem reformTotalPower_eq_simpleTotalPower_when (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec)
    (hη : net.ampEfficiency = 1) (hpc : net.circuitPower = 0) :
    net.reformTotalPower a pTilde s = net.simpleTotalPower a pTilde s := by
  simp [reformTotalPower_apply, simpleTotalPower_apply, hη, hpc]

/-- Forward map from `\eqref{Original_problem}` to `\eqref{main_format_2}` via
`\tilde{p}_{i,j,n} = a_{i,j,n} s_{i,j} p_{i,j,n}`. -/
theorem ofdmaFeasible_to_binaryReform (net : MecNetwork) {a : net.ChannelAlloc}
    {p : net.PowerAlloc} {s : net.OffloadDec} (hfeas : net.IsOfdmaFeasible a p s) :
    let pTilde : net.PowerAlloc := fun i j n ↦ a i j n * s i j * p i j n
    net.IsBinaryReformFeasible a pTilde s ∧
      net.reformTotalPower a pTilde s = net.totalPower a p s := by
  intro pTilde
  rw [isOfdmaFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3, _, ha_bin, hs_bin⟩
  have ha0 : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (ha_bin i j n).nonneg
  have hs0 : ∀ i j, 0 ≤ s i j := fun i j ↦ (hs_bin i j).nonneg
  have htx : ∀ i j, ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n =
      s i j * net.txPower a p i j := by
    intro i j
    rw [txPower_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [pTilde]
    have haa := (ha_bin i j n).mul_self
    calc
      a i j n * (a i j n * s i j * p i j n)
        = s i j * ((a i j n * a i j n) * p i j n) := by ring
      _ = s i j * (a i j n * p i j n) := by rw [haa]
  have hI : ∀ i n, net.transInterference a pTilde i n = net.interference a p s i n := by
    intro i n
    rw [transInterference_apply, interference_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [pTilde]
      have haa := (ha_bin k m n).mul_self
      calc
        a k m n * (a k m n * s k m * p k m n) * net.interfGain k m i n
          = (a k m n * a k m n) * s k m * p k m n * net.interfGain k m i n := by ring
        _ = a k m n * s k m * p k m n * net.interfGain k m i n := by rw [haa]
  have hR : ∀ i j, net.transNormRate a pTilde i j = s i j * net.normTxRate a p s i j := by
    intro i j
    rw [transNormRate_apply, normTxRate_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [transSinr_apply, sinr_apply, hI i n]
    dsimp [pTilde]
    rcases (isBinary_iff _).mp (ha_bin i j n) with ha0' | ha1'
    · simp [ha0']
    · rw [ha1', one_mul, one_mul, one_mul]
      have hmul : s i j * p i j n * net.channelGain i j n /
            (net.noisePower + net.interference a p s i n) =
          s i j * (p i j n * net.channelGain i j n /
            (net.noisePower + net.interference a p s i n)) := by ring
      rw [hmul, ← binary_mul_logb_one_add (hs_bin i j)]
  refine ⟨?_, ?_⟩
  · rw [isBinaryReformFeasible_iff_isBinary]
    refine ⟨?_, ?_, ?_, ?_, hs_bin⟩
    · intro i j n
      exact mul_nonneg (mul_nonneg (ha0 i j n) (hs0 i j)) (hp i j n)
    · intro i j
      rw [htx i j]
      exact mul_le_mul_of_nonneg_left (hc1 i j) (hs0 i j)
    · intro i j
      rw [hR i j]
      exact hc2 i j
    · intro i
      simp_rw [hR]
      exact hc3 i
  · rw [reformTotalPower_apply, net.totalPower_eq_split a p s]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [offloadPower_apply, htx i j]
    ring

/-- Backward map from `\eqref{main_format_2}` to `\eqref{Original_problem}` via
`p_{i,j,n} = a_{i,j,n} \tilde{p}_{i,j,n}` for fixed binary OFDMA assignment `a`. -/
theorem binaryReform_to_ofdmaFeasible (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec}
    (ha_bin : ∀ i j n, IsBinary (a i j n))
    (ha_sum : ∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1)
    (hfeas : net.IsBinaryReformFeasible a pTilde s) :
    let p : net.PowerAlloc := fun i j n ↦ a i j n * pTilde i j n
    net.IsOfdmaFeasible a p s ∧
      net.totalPower a p s = net.reformTotalPower a pTilde s := by
  intro p
  rw [isBinaryReformFeasible_iff_isBinary] at hfeas
  rcases hfeas with ⟨hpTilde, hc1, hc2, hc3, hs_bin⟩
  have ha0 : ∀ i j n, 0 ≤ a i j n := fun i j n ↦ (ha_bin i j n).nonneg
  have hzero : ∀ i j, s i j = 0 → ∀ n, a i j n * pTilde i j n = 0 := by
    intro i j hs0 n
    have hle : ∑ m : Fin net.numSubchannels, a i j m * pTilde i j m ≤ 0 := by
      simpa [hs0] using hc1 i j
    have hnonneg : ∀ m ∈ (Finset.univ : Finset (Fin net.numSubchannels)),
        0 ≤ a i j m * pTilde i j m := fun m _ ↦ mul_nonneg (ha0 i j m) (hpTilde i j m)
    have heq : ∑ m : Fin net.numSubchannels, a i j m * pTilde i j m = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnonneg)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq n (Finset.mem_univ n)
  have hmul_eq : ∀ i j n, a i j n * p i j n = a i j n * pTilde i j n := by
    intro i j n
    dsimp [p]
    rw [← mul_assoc, (ha_bin i j n).mul_self]
  have hs_p : ∀ i j n, s i j * p i j n = a i j n * pTilde i j n := by
    intro i j n
    dsimp [p]
    rcases (isBinary_iff _).mp (hs_bin i j) with hs0 | hs1
    · rw [hs0, zero_mul, hzero i j hs0 n]
    · rw [hs1, one_mul]
  have hI : ∀ i n, net.interference a p s i n = net.transInterference a pTilde i n := by
    intro i n
    rw [interference_apply, transInterference_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_assoc (a k m n) (s k m) (p k m n), hs_p k m n, ← mul_assoc,
        (ha_bin k m n).mul_self]
  have hR : ∀ i j, s i j * net.normTxRate a p s i j = net.transNormRate a pTilde i j := by
    intro i j
    rw [normTxRate_apply, transNormRate_apply]
    rcases (isBinary_iff _).mp (hs_bin i j) with hs0 | hs1
    · rw [hs0, zero_mul]
      refine (Finset.sum_eq_zero fun n _ ↦ ?_).symm
      rcases (isBinary_iff _).mp (ha_bin i j n) with ha0' | ha1'
      · simp [ha0']
      · have hp0 : pTilde i j n = 0 := by simpa [ha1'] using hzero i j hs0 n
        simp [transSinr_apply, hp0]
    · rw [hs1, one_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases (isBinary_iff _).mp (ha_bin i j n) with ha0' | ha1'
      · simp [ha0']
      · have hp1 : p i j n = pTilde i j n := by dsimp [p]; rw [ha1', one_mul]
        rw [sinr_apply, transSinr_apply, hI i n, hp1]
  refine ⟨?_, ?_⟩
  · rw [isOfdmaFeasible_def]
    refine ⟨fun i j n ↦ mul_nonneg (ha0 i j n) (hpTilde i j n), ?_, ?_, ?_, ha_sum,
      ha_bin, hs_bin⟩
    · intro i j
      rw [txPower_apply]
      have hsum : ∑ n : Fin net.numSubchannels, a i j n * p i j n =
          ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n :=
        Finset.sum_congr rfl fun n _ ↦ hmul_eq i j n
      rw [hsum]
      exact (hc1 i j).trans (mul_le_of_le_one_left net.maxTxPower_nonneg (hs_bin i j).le_one)
    · intro i j
      rw [hR i j]
      exact hc2 i j
    · intro i
      simp_rw [hR]
      exact hc3 i
  · rw [net.totalPower_eq_split a p s, reformTotalPower_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : s i j * ∑ n : Fin net.numSubchannels, a i j n * p i j n =
        ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_left_comm, hs_p i j n, ← mul_assoc, (ha_bin i j n).mul_self]
    rw [offloadPower_apply, txPower_apply]
    calc
      s i j * ((1 / net.ampEfficiency) * ∑ n : Fin net.numSubchannels, a i j n * p i j n +
          net.circuitPower)
        = s i j * net.circuitPower +
            (1 / net.ampEfficiency) * (s i j * ∑ n : Fin net.numSubchannels, a i j n * p i j n) :=
          by ring
      _ = s i j * net.circuitPower +
            (1 / net.ampEfficiency) * ∑ n : Fin net.numSubchannels, a i j n * pTilde i j n := by
          rw [hsum]

/-- Equivalence between feasible power values of the fixed-subchannel MINLP
(`\eqref{Original_problem}`) and the binary-constrained reformulation (`\eqref{main_format_2}`). -/
theorem isOfdmaFeasible_iff_binaryReform (net : MecNetwork) (a : net.ChannelAlloc)
    (s : net.OffloadDec) (v : ℝ)
    (ha_bin : ∀ i j n, IsBinary (a i j n))
    (ha_sum : ∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) :
    (∃ p : net.PowerAlloc, net.IsOfdmaFeasible a p s ∧ net.totalPower a p s = v) ↔
      (∃ pTilde : net.PowerAlloc,
        net.IsBinaryReformFeasible a pTilde s ∧ net.reformTotalPower a pTilde s = v) := by
  constructor
  · rintro ⟨p, hfeas, rfl⟩
    obtain ⟨hbr, heq⟩ := net.ofdmaFeasible_to_binaryReform hfeas
    exact ⟨_, hbr, heq⟩
  · rintro ⟨pTilde, hfeas, rfl⟩
    obtain ⟨hof, heq⟩ := net.binaryReform_to_ofdmaFeasible ha_bin ha_sum hfeas
    exact ⟨_, hof, heq⟩

/-! ### Partial Lagrangian and Valid Appendix A Properties -/

/-- Partial Lagrangian `L(\tilde{p}, s, λ) = simpleTotalPower + λ * penaltySum`
(`\eqref{penalized}`, `\eqref{DC_joint_main_problem}`). -/
noncomputable def partialLagrangian (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) (lam : ℝ) : ℝ :=
  net.simpleTotalPower a pTilde s + lam * net.penaltySum s

/-- Definitional characterization of `MecNetwork.partialLagrangian`. -/
theorem partialLagrangian_def (net : MecNetwork) :
    net.partialLagrangian = fun a pTilde s lam ↦
      net.simpleTotalPower a pTilde s + lam * net.penaltySum s := by
  unfold partialLagrangian
  rfl

/-- Evaluation formula for `MecNetwork.partialLagrangian`. -/
@[simp]
theorem partialLagrangian_apply (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) (lam : ℝ) :
    net.partialLagrangian a pTilde s lam =
      net.simpleTotalPower a pTilde s + lam * net.penaltySum s := by
  unfold partialLagrangian
  rfl

/-- Full-power partial Lagrangian `reformTotalPower + λ * penaltySum` (`\eqref{penalized}`). -/
noncomputable def partialLagrangianFull (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) (lam : ℝ) : ℝ :=
  net.reformTotalPower a pTilde s + lam * net.penaltySum s

/-- Definitional characterization of `MecNetwork.partialLagrangianFull`. -/
theorem partialLagrangianFull_def (net : MecNetwork) :
    net.partialLagrangianFull = fun a pTilde s lam ↦
      net.reformTotalPower a pTilde s + lam * net.penaltySum s := by
  unfold partialLagrangianFull
  rfl

/-- Evaluation formula for `MecNetwork.partialLagrangianFull`. -/
@[simp]
theorem partialLagrangianFull_apply (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) (lam : ℝ) :
    net.partialLagrangianFull a pTilde s lam =
      net.reformTotalPower a pTilde s + lam * net.penaltySum s := by
  unfold partialLagrangianFull
  rfl

/-- When `η = 1` and `p_c = 0`, `partialLagrangianFull` equals `partialLagrangian`. -/
theorem partialLagrangianFull_eq_partialLagrangian_when (net : MecNetwork) (a : net.ChannelAlloc)
    (pTilde : net.PowerAlloc) (s : net.OffloadDec) (lam : ℝ)
    (hη : net.ampEfficiency = 1) (hpc : net.circuitPower = 0) :
    net.partialLagrangianFull a pTilde s lam = net.partialLagrangian a pTilde s lam := by
  rw [partialLagrangianFull_apply, partialLagrangian_apply,
    net.reformTotalPower_eq_simpleTotalPower_when a pTilde s hη hpc]

/-- Nonnegativity of `MecNetwork.partialLagrangian` for `0 ≤ a`, `0 ≤ \tilde{p}`, `s ∈ [0, 1]`,
and `0 ≤ λ`. -/
theorem partialLagrangian_nonneg (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec} {lam : ℝ}
    (ha : ∀ i j n, 0 ≤ a i j n) (hpTilde : ∀ i j n, 0 ≤ pTilde i j n)
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) (hlam : 0 ≤ lam) :
    0 ≤ net.partialLagrangian a pTilde s lam := by
  rw [partialLagrangian_apply]
  exact add_nonneg
    (net.simpleTotalPower_nonneg ha hpTilde (fun i j ↦ (hs i j).2))
    (mul_nonneg hlam (net.penaltySum_nonneg hs))

/-- Dual function `φ(λ) = inf {L(\tilde{p}, s, λ) | (\tilde{p}, s) ∈ C1–C3, R_1}`
(`\eqref{varphi_definition}`). -/
noncomputable def dualValue (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ) : ℝ :=
  sInf {v | ∃ pTilde s, net.IsContinuousRelaxFeasible a pTilde s ∧
    v = net.partialLagrangian a pTilde s lam}

/-- Definitional characterization of `MecNetwork.dualValue`. -/
theorem dualValue_def (net : MecNetwork) (a : net.ChannelAlloc) (lam : ℝ) :
    net.dualValue a lam =
      sInf {v | ∃ pTilde s, net.IsContinuousRelaxFeasible a pTilde s ∧
        v = net.partialLagrangian a pTilde s lam} := by
  unfold dualValue
  rfl

/-- Optimal objective value of the binary-constrained reformulation (`\eqref{main_format_2}`)
under the simplified total power objective. -/
noncomputable def binaryOptVal (net : MecNetwork) (a : net.ChannelAlloc) : ℝ :=
  sInf {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
    v = net.simpleTotalPower a pTilde s}

/-- Definitional characterization of `MecNetwork.binaryOptVal`. -/
theorem binaryOptVal_def (net : MecNetwork) (a : net.ChannelAlloc) :
    net.binaryOptVal a =
      sInf {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
        v = net.simpleTotalPower a pTilde s} := by
  unfold binaryOptVal
  rfl

/-- Lower boundedness of the continuous relaxation Lagrangian objective set for any `λ`. -/
theorem dualSet_bddBelow (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (lam : ℝ) :
    BddBelow {v | ∃ pTilde s, net.IsContinuousRelaxFeasible a pTilde s ∧
      v = net.partialLagrangian a pTilde s lam} := by
  refine ⟨min 0 (lam * ∑ i : Fin net.numCells, (net.numUsers i : ℝ)), ?_⟩
  rintro v ⟨pTilde, s, hfeas, rfl⟩
  rw [isContinuousRelaxFeasible_def] at hfeas
  rcases hfeas with ⟨hpTilde, _, _, _, hs⟩
  have hpow : 0 ≤ net.simpleTotalPower a pTilde s :=
    net.simpleTotalPower_nonneg ha hpTilde (fun i j ↦ (hs i j).2)
  have hpen0 : 0 ≤ net.penaltySum s := net.penaltySum_nonneg hs
  have hpen1 : net.penaltySum s ≤ ∑ i : Fin net.numCells, (net.numUsers i : ℝ) :=
    net.penaltySum_le_numUsers hs
  rw [partialLagrangian_apply]
  by_cases hlam : 0 ≤ lam
  · exact (min_le_left _ _).trans (add_nonneg hpow (mul_nonneg hlam hpen0))
  · have hlam_le : lam ≤ 0 := le_of_not_ge hlam
    exact (min_le_right _ _).trans
      (le_add_of_nonneg_of_le hpow (mul_le_mul_of_nonpos_left hpen1 hlam_le))

/-- Lower boundedness of the binary-constrained reformulation objective set. -/
theorem binarySet_bddBelow (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) :
    BddBelow {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
      v = net.simpleTotalPower a pTilde s} := by
  refine ⟨0, ?_⟩
  rintro v ⟨pTilde, s, hfeas, rfl⟩
  rw [isBinaryReformFeasible_def, isContinuousRelaxFeasible_def] at hfeas
  exact net.simpleTotalPower_nonneg ha hfeas.1.1 (fun i j ↦ (hfeas.1.2.2.2.2 i j).2)

/-- Every continuous-relaxation feasible point bounds `dualValue` from above. -/
theorem dualValue_le_partialLagrangian (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n)
    (hfeas : net.IsContinuousRelaxFeasible a pTilde s) (lam : ℝ) :
    net.dualValue a lam ≤ net.partialLagrangian a pTilde s lam := by
  rw [dualValue_def]
  exact csInf_le (net.dualSet_bddBelow ha lam) ⟨pTilde, s, hfeas, rfl⟩

/-- Every binary-reformulation feasible point bounds `binaryOptVal` from above. -/
theorem binaryOptVal_le_simpleTotalPower (net : MecNetwork) {a : net.ChannelAlloc}
    {pTilde : net.PowerAlloc} {s : net.OffloadDec} (ha : ∀ i j n, 0 ≤ a i j n)
    (hfeas : net.IsBinaryReformFeasible a pTilde s) :
    net.binaryOptVal a ≤ net.simpleTotalPower a pTilde s := by
  rw [binaryOptVal_def]
  exact csInf_le (net.binarySet_bddBelow ha) ⟨pTilde, s, hfeas, rfl⟩

/-- Nonnegativity of `MecNetwork.binaryOptVal` under `0 ≤ a`. -/
theorem binaryOptVal_nonneg (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) :
    0 ≤ net.binaryOptVal a := by
  rw [binaryOptVal_def]
  refine le_csInf ⟨_, 0, 0, net.binaryReform_nonempty a, rfl⟩ ?_
  rintro v ⟨pTilde, s, hfeas, rfl⟩
  rw [isBinaryReformFeasible_def, isContinuousRelaxFeasible_def] at hfeas
  exact net.simpleTotalPower_nonneg ha hfeas.1.1 (fun i j ↦ (hfeas.1.2.2.2.2 i j).2)

/-- Monotonicity of the dual function `φ(λ)` for `0 ≤ λ₁ ≤ λ₂`. -/
theorem dualValue_monotone (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    net.dualValue a lam₁ ≤ net.dualValue a lam₂ := by
  rw [dualValue_def, dualValue_def]
  refine le_csInf ⟨_, 0, 0, net.continuousRelax_nonempty a, rfl⟩ ?_
  rintro v ⟨pTilde, s, hfeas, rfl⟩
  have hbdd : BddBelow {w | ∃ pTilde' s', net.IsContinuousRelaxFeasible a pTilde' s' ∧
      w = net.partialLagrangian a pTilde' s' lam₁} := by
    refine ⟨0, ?_⟩
    rintro w ⟨pTilde', s', hfeas', rfl⟩
    rw [isContinuousRelaxFeasible_def] at hfeas'
    exact net.partialLagrangian_nonneg ha hfeas'.1 hfeas'.2.2.2.2 hlam₁
  have hmem : net.partialLagrangian a pTilde s lam₁ ≤ net.partialLagrangian a pTilde s lam₂ := by
    rw [isContinuousRelaxFeasible_def] at hfeas
    rw [partialLagrangian_apply, partialLagrangian_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (net.penaltySum_nonneg hfeas.2.2.2.2))
  exact (csInf_le hbdd ⟨pTilde, s, hfeas, rfl⟩).trans hmem

/-- Weak duality (`\eqref{max_varphi_definition}`): `φ(λ) ≤ binaryOptVal` for all `λ`. -/
theorem dualValue_le_binaryOpt (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, 0 ≤ a i j n) (lam : ℝ) :
    net.dualValue a lam ≤ net.binaryOptVal a := by
  rw [dualValue_def, binaryOptVal_def]
  refine le_csInf ⟨_, 0, 0, net.binaryReform_nonempty a, rfl⟩ ?_
  rintro v ⟨pTilde, s, hfeas, rfl⟩
  rw [isBinaryReformFeasible_def, isContinuousRelaxFeasible_def] at hfeas
  rcases hfeas with ⟨⟨hpTilde, hc1, hc2, hc3, hs⟩, hpen_le⟩
  have hcr : net.IsContinuousRelaxFeasible a pTilde s :=
    (net.isContinuousRelaxFeasible_def a pTilde s).mpr ⟨hpTilde, hc1, hc2, hc3, hs⟩
  have hpen0 : net.penaltySum s = 0 := le_antisymm hpen_le (net.penaltySum_nonneg hs)
  have hl : net.partialLagrangian a pTilde s lam = net.simpleTotalPower a pTilde s := by
    rw [partialLagrangian_apply, hpen0, mul_zero, add_zero]
  exact csInf_le (net.dualSet_bddBelow ha lam) ⟨pTilde, s, hcr, hl.symm⟩

/-- Conditional strong duality and exactness: if a continuous-relaxation minimizer
`(pTilde*, s*)` at `λ*` has zero penalty, then it solves `\eqref{main_format_2}` and
`φ(λ) = binaryOptVal` for every `λ ≥ λ*`. -/
theorem exact_of_binary_minimizer (net : MecNetwork) {a : net.ChannelAlloc}
    {pTildeStar : net.PowerAlloc} {sStar : net.OffloadDec} {lamStar : ℝ}
    (hfeas : net.IsContinuousRelaxFeasible a pTildeStar sStar)
    (hmin : ∀ pTilde s, net.IsContinuousRelaxFeasible a pTilde s →
      net.partialLagrangian a pTildeStar sStar lamStar ≤ net.partialLagrangian a pTilde s lamStar)
    (hpen : net.penaltySum sStar = 0) :
    net.IsBinaryReformFeasible a pTildeStar sStar ∧
      (∀ pTilde s, net.IsBinaryReformFeasible a pTilde s →
        net.simpleTotalPower a pTildeStar sStar ≤ net.simpleTotalPower a pTilde s) ∧
      net.simpleTotalPower a pTildeStar sStar = net.binaryOptVal a ∧
      (∀ lam, lamStar ≤ lam → net.dualValue a lam = net.binaryOptVal a) := by
  have hbr : net.IsBinaryReformFeasible a pTildeStar sStar :=
    (net.isBinaryReformFeasible_def a pTildeStar sStar).mpr ⟨hfeas, hpen.le⟩
  have hopt : ∀ pTilde s, net.IsBinaryReformFeasible a pTilde s →
      net.simpleTotalPower a pTildeStar sStar ≤ net.simpleTotalPower a pTilde s := by
    intro pTilde s hfeas'
    rw [isBinaryReformFeasible_def, isContinuousRelaxFeasible_def] at hfeas'
    rcases hfeas' with ⟨⟨hpTilde, hc1, hc2, hc3, hs⟩, hpen_le⟩
    have hcr : net.IsContinuousRelaxFeasible a pTilde s :=
      (net.isContinuousRelaxFeasible_def a pTilde s).mpr ⟨hpTilde, hc1, hc2, hc3, hs⟩
    have hpen0 : net.penaltySum s = 0 := le_antisymm hpen_le (net.penaltySum_nonneg hs)
    have hl := hmin pTilde s hcr
    rwa [partialLagrangian_apply, partialLagrangian_apply, hpen, hpen0,
      mul_zero, add_zero, add_zero] at hl
  have hval : net.simpleTotalPower a pTildeStar sStar = net.binaryOptVal a := by
    rw [binaryOptVal_def]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, 0, 0, net.binaryReform_nonempty a, rfl⟩ ?_
      rintro v ⟨pTilde, s, hfeas', rfl⟩
      exact hopt pTilde s hfeas'
    · refine csInf_le ⟨net.simpleTotalPower a pTildeStar sStar, ?_⟩
        ⟨pTildeStar, sStar, hbr, rfl⟩
      rintro v ⟨pTilde, s, hfeas', rfl⟩
      exact hopt pTilde s hfeas'
  refine ⟨hbr, hopt, hval, fun lam hlam ↦ ?_⟩
  rw [← hval, dualValue_def]
  have hlow : ∀ pTilde s, net.IsContinuousRelaxFeasible a pTilde s →
      net.simpleTotalPower a pTildeStar sStar ≤ net.partialLagrangian a pTilde s lam := by
    intro pTilde s hfeas'
    have hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1 :=
      ((net.isContinuousRelaxFeasible_def a pTilde s).mp hfeas').2.2.2.2
    have hl1 : net.simpleTotalPower a pTildeStar sStar ≤
        net.partialLagrangian a pTilde s lamStar := by
      have hl := hmin pTilde s hfeas'
      rwa [partialLagrangian_apply, hpen, mul_zero, add_zero] at hl
    have hl2 : net.partialLagrangian a pTilde s lamStar ≤
        net.partialLagrangian a pTilde s lam := by
      rw [partialLagrangian_apply, partialLagrangian_apply]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hlam (net.penaltySum_nonneg hs))
    exact hl1.trans hl2
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨net.simpleTotalPower a pTildeStar sStar, ?_⟩
      ⟨pTildeStar, sStar, hfeas, ?_⟩
    · rintro v ⟨pTilde, s, hfeas', rfl⟩
      exact hlow pTilde s hfeas'
    · rw [partialLagrangian_apply, hpen, mul_zero, add_zero]
  · refine le_csInf ⟨_, 0, 0, net.continuousRelax_nonempty a, rfl⟩ ?_
    rintro v ⟨pTilde, s, hfeas', rfl⟩
    exact hlow pTilde s hfeas'

end MecNetwork

end Papers.arxiv_1711_03771

end
