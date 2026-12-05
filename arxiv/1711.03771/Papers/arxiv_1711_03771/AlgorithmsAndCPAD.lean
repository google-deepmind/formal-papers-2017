module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Masoudi, Cicek Cavdar, "Device vs
   Edge Computing for Mobile Services: Delay-aware Decision Making to Minimize Power
   Consumption", arXiv:1711.03771 (v1), https://arxiv.org/abs/1711.03771. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_03771.DCDescentAndCounterexample
public import Papers.arxiv_1711_03771.SubchannelAssignment

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C-PAD Decomposition, Offloading Decision Rule, Algorithms 1–2, and Complexity

Formalizes the Channel assignment, Power Allocation, and Decision making (C-PAD) fixed-decision
power subproblem (Section IV-B.2, `\eqref{main_cpad_problem}` and `\eqref{cpad_problem}`), the
user offloading decision rule (`\eqref{OffloadingDM}`), the J-PAD and C-PAD iterative algorithm
transitions (Section V, Algorithms 1 and 2), and the variable/constraint/operation complexity
counts (Section V-C, Table 1) of Masoudi and Cavdar (`arXiv:1711.03771v1`).

## Main declarations

- `Papers.arxiv_1711_03771.MecNetwork.IsCpadPowerFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.IsCpadTaylorFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.convex_isCpadTaylorFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.cpadTaylorFeasible_to_cpadPowerFeasible`,
  `Papers.arxiv_1711_03771.MecNetwork.cpadTaylorStep_descent`,
  `Papers.arxiv_1711_03771.MecNetwork.cpadSequence_feasible_and_antitone`: Fixed-decision C-PAD
  D.C. power allocation, convexity, feasibility preservation, and true monotone descent of
  `reformTotalPower` and `simpleTotalPower`.
- `Papers.arxiv_1711_03771.MecNetwork.cpadErratum_missing_s_infeasible`: Proof that omitting
  `s_{i,j}` on the right-hand side of `C2` (`line 1112` and `\eqref{cpad_problem}`, `line 1130`)
  makes the problem infeasible whenever any user computes locally (`s_{i,j} = 0`).
- `Papers.arxiv_1711_03771.MecNetwork.cpadDecision`,
  `Papers.arxiv_1711_03771.MecNetwork.cpadDecision_isBinary`,
  `Papers.arxiv_1711_03771.MecNetwork.userPower_cpadDecision_le`,
  `Papers.arxiv_1711_03771.MecNetwork.totalPower_cpadDecision_le`: Binary offloading decision
  rule `\eqref{OffloadingDM}` and its exact minimization of `userPower` and `totalPower` for
  fixed `(a, p)`.
- `Papers.arxiv_1711_03771.JpadState`, `Papers.arxiv_1711_03771.CpadState`,
  `Papers.arxiv_1711_03771.MecNetwork.IsJpadStep`,
  `Papers.arxiv_1711_03771.MecNetwork.IsCpadStep`,
  `Papers.arxiv_1711_03771.jpadStep_nonvacuous_witness`,
  `Papers.arxiv_1711_03771.cpadStep_nonvacuous_witness`: Formal transition systems for
  Algorithms 1–2, MINLP feasibility invariants, and multi-cell non-vacuity witnesses.
- `Papers.arxiv_1711_03771.MecNetwork.card_subchannelSearch`,
  `Papers.arxiv_1711_03771.MecNetwork.card_jpadVars`,
  `Papers.arxiv_1711_03771.MecNetwork.card_cpadVars`,
  `Papers.arxiv_1711_03771.MecNetwork.card_cpadOffloadOps`,
  `Papers.arxiv_1711_03771.MecNetwork.card_jpadActiveConstraints`,
  `Papers.arxiv_1711_03771.MecNetwork.card_cpadActiveConstraints`,
  `Papers.arxiv_1711_03771.jpad_complexity_order`,
  `Papers.arxiv_1711_03771.cpad_complexity_order`: Exact active decision-variable and constraint
  counts for uniform cells (`Section V-C`, Table 1).

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-B.2 (lines 1088–1154):
  - Eq. `\eqref{main_cpad_problem}` (lines 1094–1109): `MecNetwork.IsCpadPowerFeasible`,
    `MecNetwork.cpadPowerObj`.
  - Lines 1112–1135 (`C3`/`C4`, `\eqref{cpad_problem}`):
    `MecNetwork.IsCpadTaylorFeasible`, `MecNetwork.convex_isCpadTaylorFeasible`,
    `MecNetwork.cpadTaylorStep_descent`, `MecNetwork.cpadSequence_feasible_and_antitone`,
    `MecNetwork.cpadErratum_missing_s_infeasible`.
  - Eq. `\eqref{OffloadingDM}` (lines 1148–1153): `MecNetwork.cpadDecision`,
    `MecNetwork.userPower_cpadDecision_le`, `MecNetwork.totalPower_cpadDecision_le`.
- `MCCFinalTMC_WithoutColor.tex` Section V (`\label{SectionV}`, lines 1161–1265):
  - Algorithm 1 (`\label{Algorithm1}`, lines 1168–1189): `JpadState`, `MecNetwork.IsJpadStep`,
    `MecNetwork.jpadStep_continuousRelax_feasible`,
    `MecNetwork.jpadFixedAlloc_partialLagrangian_le`.
  - Algorithm 2 (`\label{Algorithm2}`, lines 1202–1225): `CpadState`, `MecNetwork.IsCpadStep`,
    `MecNetwork.cpadStep_ofdmaFeasible`, `MecNetwork.cpadFixedAllocOffload_totalPower_le`.
  - Section V-C (`Complexity Analysis`, lines 1233–1260, Table 1): variable, constraint, and
    polynomial complexity theorems.

## Formalization notes

- `line 1112` (unlabelled C-PAD rate constraint analogous to `\eqref{ineq1}` at `line 1540`) and
  `\eqref{cpad_problem}` (`line 1130`) omit the factor `s_{i,j}` on the right-hand side of `C2`
  (`s_{i,j} R_{min}`), rendering the printed equations infeasible whenever any user computes locally
  (`cpadErratum_missing_s_infeasible`), and lines 1129–1132 write `\nabla Q_{i,j}(\tilde{p}^t)`
  and `\nabla Z_i(\tilde{p}^t)` instead of evaluating gradients at `\tilde{p}^{t-1}`.
- Algorithm 2 line 1217 cites `\eqref{DC_joint_main_problem}` instead of `\eqref{cpad_problem}`.
- Compiled Section V-C (`lines 1234, 1240`) writes `N_c (3 F + N + 1)` (J-PAD) and
  `N_c (2 F + N + 1)` (C-PAD) constraints, whereas the active constraints in
  `\eqref{DC_joint_final_problem}` and `\eqref{cpad_problem}` count `N_c (3 F + 1)` and
  `N_c (2 F + 1)` (`MecNetwork.card_jpadActiveConstraints`,
  `MecNetwork.card_cpadActiveConstraints`).
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

namespace MecNetwork

/-! ### C-PAD Power Allocation Feasibility, Convexity, and Descent -/

/-- Feasibility of transformed power vector `p` for fixed `(a, s)` in the C-PAD D.C. problem
`\eqref{main_cpad_problem}` (Section IV-B.2, lines 1094–1116, with corrected `s_{i,j} R_{min}`
matching line 1103). -/
def IsCpadPowerFeasible (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) : Prop :=
  p ∈ nonnegPowerCone net ∧
  (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤ s i j * net.maxTxPower) ∧
  (∀ i j, s i j * net.minNormRate i j ≤ net.userZ a i j p - net.userQ a i p) ∧
  (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZ a i p)

/-- Definitional characterization of `MecNetwork.IsCpadPowerFeasible`. -/
theorem isCpadPowerFeasible_def (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) :
    net.IsCpadPowerFeasible a s p ↔
      p ∈ nonnegPowerCone net ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
        s i j * net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ net.userZ a i j p - net.userQ a i p) ∧
      (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZ a i p) := by
  unfold IsCpadPowerFeasible; rfl

/-- Equivalence between `IsCpadPowerFeasible` and `IsContinuousRelaxFeasible` when `a` is
binary and `s ∈ [0, 1]`. -/
theorem isCpadPowerFeasible_iff_continuousRelax (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {s : net.OffloadDec}
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) (p : PowerVec net) :
    net.IsCpadPowerFeasible a s p ↔
      net.IsContinuousRelaxFeasible a (ofPowerVec p) s := by
  have hs_box : toOffloadVec s ∈ offloadBox net := by
    rw [mem_offloadBox_iff]
    intro ⟨i, j⟩
    rw [toOffloadVec_ofLp]
    exact hs i j
  have hcr := net.isContinuousRelaxFeasible_iff_dc ha p (toOffloadVec s)
  rw [ofOffloadVec_toOffloadVec] at hcr
  rw [hcr, isCpadPowerFeasible_def]
  simp only [toOffloadVec_ofLp, hs_box, and_true]

/-- The zero power vector `0 : PowerVec net` is always C-PAD feasible when `s = 0`. -/
theorem isCpadPowerFeasible_zero (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) :
    net.IsCpadPowerFeasible a 0 0 := by
  rw [net.isCpadPowerFeasible_iff_continuousRelax ha (s := 0) (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)]
  have hz : ofPowerVec (0 : PowerVec net) = 0 := by ext; simp
  rw [hz]
  exact net.continuousRelax_nonempty a

/-- Discrepancy proof for `line 1112` (unlabelled C-PAD rate constraint analogous to
`\eqref{ineq1}` at `line 1540`) and `\eqref{cpad_problem}` (`line 1130`): if any user `(i, j)`
computes locally (`s_{i,j} = 0`) and `a` is binary, then any `p ≥ 0` satisfying `C1` yields
`Z_{i,j}(p) - Q_{i,j}(p) = 0 < R_{min}`, so omitting `s_{i,j}` on the right-hand side of `C2`
renders the printed constraint unsatisfiable. -/
theorem cpadErratum_missing_s_infeasible (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ i j n, IsBinary (a i j n)) {s : net.OffloadDec}
    (hlocal : ∃ i j, s i j = 0) (p : PowerVec net)
    (hp : p ∈ nonnegPowerCone net)
    (hc1 : ∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
      s i j * net.maxTxPower) :
    ∃ i j, net.userZ a i j p - net.userQ a i p < net.minNormRate i j := by
  obtain ⟨i, j, hs0⟩ := hlocal
  have ha0 : ∀ k m n, 0 ≤ a k m n := fun k m n ↦ (ha k m n).nonneg
  have hp0 : ∀ idx, 0 ≤ p.ofLp idx := (mem_nonnegPowerCone_iff.mp hp)
  have hsum_le : ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤ 0 := by
    simpa [hs0] using hc1 i j
  have hsum_eq : ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun n _ ↦ mul_nonneg (ha0 i j n) (hp0 ⟨i, j, n⟩))
  have hterm0 : ∀ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ = 0 := by
    intro n
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ mul_nonneg (ha0 i j m) (hp0 ⟨i, j, m⟩))).mp hsum_eq n (Finset.mem_univ n)
  have hdiff0 : net.userZ a i j p - net.userQ a i p = 0 := by
    rw [net.userZ_sub_userQ_eq ha0 (ha i j) hp0, transNormRate_apply]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rcases (isBinary_iff _).mp (ha i j n) with ha0' | ha1'
    · simp [ha0']
    · have hp_zero : p.ofLp ⟨i, j, n⟩ = 0 := by simpa [ha1'] using hterm0 n
      simp [transSinr_apply, ofPowerVec_apply, hp_zero]
  exact ⟨i, j, by rw [hdiff0]; exact net.minNormRate_pos i j⟩

/-- Feasibility for the convex linearized C-PAD subproblem `\eqref{cpad_problem}` (lines
1120–1135) centered at `p₀` with fixed `(a, s)`. -/
def IsCpadTaylorFeasible (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p₀ p : PowerVec net) : Prop :=
  p ∈ nonnegPowerCone net ∧
  (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤ s i j * net.maxTxPower) ∧
  (∀ i j, s i j * net.minNormRate i j ≤ net.userZ a i j p - net.userQTaylor a i p₀ p) ∧
  (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZTaylor a i p₀ p)

/-- Definitional characterization of `MecNetwork.IsCpadTaylorFeasible`. -/
theorem isCpadTaylorFeasible_def (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p₀ p : PowerVec net) :
    net.IsCpadTaylorFeasible a s p₀ p ↔
      p ∈ nonnegPowerCone net ∧
      (∀ i j, ∑ n : Fin net.numSubchannels, a i j n * p.ofLp ⟨i, j, n⟩ ≤
        s i j * net.maxTxPower) ∧
      (∀ i j, s i j * net.minNormRate i j ≤ net.userZ a i j p - net.userQTaylor a i p₀ p) ∧
      (∀ i, -net.maxProcRate i ≤ net.cellQ a i p - net.cellZTaylor a i p₀ p) := by
  unfold IsCpadTaylorFeasible; rfl

/-- Equivalence between `IsCpadTaylorFeasible` and fixed-`s` `IsDCTaylorFeasible` when
`s ∈ [0, 1]`. -/
theorem isCpadTaylorFeasible_iff_dcTaylor (net : MecNetwork) (a : net.ChannelAlloc)
    {s : net.OffloadDec} (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) (p₀ p : PowerVec net) :
    net.IsCpadTaylorFeasible a s p₀ p ↔ net.IsDCTaylorFeasible a p₀ p (toOffloadVec s) := by
  have hs_box : toOffloadVec s ∈ offloadBox net := by
    rw [mem_offloadBox_iff]; intro ⟨i, j⟩; rw [toOffloadVec_ofLp]; exact hs i j
  rw [isCpadTaylorFeasible_def, isDCTaylorFeasible_def]
  simp only [toOffloadVec_ofLp, hs_box, and_true]

/-- Convexity of the feasible region of the linearized C-PAD subproblem `\eqref{cpad_problem}`
when `0 ≤ a`. -/
theorem convex_isCpadTaylorFeasible (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (s : net.OffloadDec) (p₀ : PowerVec net) :
    Convex ℝ {p : PowerVec net | net.IsCpadTaylorFeasible a s p₀ p} := by
  intro p₁ h₁ p₂ h₂ u v hu hv huv
  rw [Set.mem_ofPred_eq, isCpadTaylorFeasible_def] at h₁ h₂ ⊢
  rcases h₁ with ⟨hp₁, hc1₁, hc2₁, hc3₁⟩
  rcases h₂ with ⟨hp₂, hc1₂, hc2₂, hc3₂⟩
  refine ⟨convex_nonnegPowerCone net hp₁ hp₂ hu hv huv, ?_, ?_, ?_⟩
  · intro i j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hsum :
        (∑ n : Fin net.numSubchannels,
          a i j n * (u * p₁.ofLp ⟨i, j, n⟩ + v * p₂.ofLp ⟨i, j, n⟩)) =
          u * (∑ n : Fin net.numSubchannels, a i j n * p₁.ofLp ⟨i, j, n⟩) +
            v * (∑ n : Fin net.numSubchannels, a i j n * p₂.ofLp ⟨i, j, n⟩) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hsum]
    have h1 := mul_le_mul_of_nonneg_left (hc1₁ i j) hu
    have h2 := mul_le_mul_of_nonneg_left (hc1₂ i j) hv
    have hconst : s i j * net.maxTxPower =
        u * (s i j * net.maxTxPower) + v * (s i j * net.maxTxPower) := by
      rw [← add_mul, huv, one_mul]
    linarith
  · intro i j
    have hz := (net.concaveOn_userZ ha i j).2 hp₁ hp₂ hu hv huv
    have hq := net.userQTaylor_convex_combo a i p₀ p₁ p₂ huv
    simp only [smul_eq_mul] at hz hq
    have h1 := mul_le_mul_of_nonneg_left (hc2₁ i j) hu
    have h2 := mul_le_mul_of_nonneg_left (hc2₂ i j) hv
    have hconst : s i j * net.minNormRate i j =
        u * (s i j * net.minNormRate i j) + v * (s i j * net.minNormRate i j) := by
      rw [← add_mul, huv, one_mul]
    linarith
  · intro i
    have hq := (net.concaveOn_cellQ ha i).2 hp₁ hp₂ hu hv huv
    have hz := net.cellZTaylor_convex_combo a i p₀ p₁ p₂ huv
    simp only [smul_eq_mul] at hq hz
    have h1 := mul_le_mul_of_nonneg_left (hc3₁ i) hu
    have h2 := mul_le_mul_of_nonneg_left (hc3₂ i) hv
    have hconst : -(net.maxProcRate i) =
        u * -(net.maxProcRate i) + v * -(net.maxProcRate i) := by
      rw [← add_mul, huv, one_mul]
    linarith

/-- Self-feasibility of any `IsCpadPowerFeasible` point for `IsCpadTaylorFeasible`. -/
theorem isCpadTaylorFeasible_self (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    {p : PowerVec net} (hfeas : net.IsCpadPowerFeasible a s p) :
    net.IsCpadTaylorFeasible a s p p := by
  rw [isCpadPowerFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3⟩
  rw [isCpadTaylorFeasible_def]
  exact ⟨hp, hc1, fun i j ↦ by rw [userQTaylor_self]; exact hc2 i j,
    fun i ↦ by rw [cellZTaylor_self]; exact hc3 i⟩

/-- Feasibility preservation for C-PAD (`\eqref{cpad_problem}`): any point feasible for
`IsCpadTaylorFeasible` centered at `p₀ ∈ nonnegPowerCone net` is feasible for
`IsCpadPowerFeasible`. -/
theorem cpadTaylorFeasible_to_cpadPowerFeasible (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (s : net.OffloadDec) {p₀ p : PowerVec net}
    (hp₀ : p₀ ∈ nonnegPowerCone net) (hfeas : net.IsCpadTaylorFeasible a s p₀ p) :
    net.IsCpadPowerFeasible a s p := by
  rw [isCpadTaylorFeasible_def] at hfeas
  rcases hfeas with ⟨hp, hc1, hc2, hc3⟩
  rw [isCpadPowerFeasible_def]
  refine ⟨hp, hc1, ?_, ?_⟩
  · intro i j
    have hq := net.userQ_le_userQTaylor ha i hp₀ hp
    linarith [hc2 i j]
  · intro i
    have hz := net.cellZ_le_cellZTaylor ha i hp₀ hp
    linarith [hc3 i]

/-- Full fixed-decision power objective `P^{Total}` (`\eqref{main_cpad_problem}` and
`\eqref{cpad_problem}`) as a function of `p : PowerVec net`. -/
noncomputable def cpadPowerObj (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) : ℝ :=
  net.reformTotalPower a (ofPowerVec p) s

/-- Definitional characterization of `MecNetwork.cpadPowerObj`. -/
theorem cpadPowerObj_def (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec) :
    net.cpadPowerObj a s = fun p ↦ net.reformTotalPower a (ofPowerVec p) s := by
  unfold cpadPowerObj; rfl

/-- Evaluation formula for `MecNetwork.cpadPowerObj`. -/
@[simp]
theorem cpadPowerObj_apply (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) :
    net.cpadPowerObj a s p = net.reformTotalPower a (ofPowerVec p) s := by
  unfold cpadPowerObj; rfl

/-- Global convexity (affinity) of `MecNetwork.cpadPowerObj` in `p : PowerVec net`. -/
theorem convexOn_cpadPowerObj (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec) :
    ConvexOn ℝ Set.univ (net.cpadPowerObj a s) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ u v _ _ huv ↦ ?_⟩
  simp only [cpadPowerObj_apply, reformTotalPower_apply, ofPowerVec_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsum1 :
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
          (s i j * net.circuitPower + (1 / net.ampEfficiency) *
            ∑ n : Fin net.numSubchannels,
              a i j n * (u * p₁.ofLp ⟨i, j, n⟩ + v * p₂.ofLp ⟨i, j, n⟩))) =
        u * (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
            (s i j * net.circuitPower + (1 / net.ampEfficiency) *
              ∑ n : Fin net.numSubchannels, a i j n * p₁.ofLp ⟨i, j, n⟩)) +
          v * (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
            (s i j * net.circuitPower + (1 / net.ampEfficiency) *
              ∑ n : Fin net.numSubchannels, a i j n * p₂.ofLp ⟨i, j, n⟩)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : s i j * net.circuitPower =
        u * (s i j * net.circuitPower) + v * (s i j * net.circuitPower) := by
      rw [← add_mul, huv, one_mul]
    have hpow : (∑ n : Fin net.numSubchannels,
          1 / net.ampEfficiency * (a i j n * (u * p₁.ofLp ⟨i, j, n⟩ + v * p₂.ofLp ⟨i, j, n⟩))) =
        (∑ n : Fin net.numSubchannels,
            u * (1 / net.ampEfficiency * (a i j n * p₁.ofLp ⟨i, j, n⟩))) +
          ∑ n : Fin net.numSubchannels,
            v * (1 / net.ampEfficiency * (a i j n * p₂.ofLp ⟨i, j, n⟩)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    linarith [hc, hpow]
  have hloc :
      (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i), (1 - s i j) * net.localPower i j) =
        u * (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
            (1 - s i j) * net.localPower i j) +
          v * (∑ i : Fin net.numCells, ∑ j : Fin (net.numUsers i),
            (1 - s i j) * net.localPower i j) := by
    rw [← add_mul, huv, one_mul]
  linarith

/-- Simplified fixed-decision power objective (`η = 1, p_c = 0`) as a function of `p`. -/
noncomputable def cpadSimpleObj (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) : ℝ :=
  net.simpleTotalPower a (ofPowerVec p) s

/-- Definitional characterization of `MecNetwork.cpadSimpleObj`. -/
theorem cpadSimpleObj_def (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec) :
    net.cpadSimpleObj a s = fun p ↦ net.simpleTotalPower a (ofPowerVec p) s := by
  unfold cpadSimpleObj; rfl

/-- Evaluation formula for `MecNetwork.cpadSimpleObj`. -/
@[simp]
theorem cpadSimpleObj_apply (net : MecNetwork) (a : net.ChannelAlloc) (s : net.OffloadDec)
    (p : PowerVec net) :
    net.cpadSimpleObj a s p = net.simpleTotalPower a (ofPowerVec p) s := by
  unfold cpadSimpleObj; rfl

/-- One-step C-PAD power allocation descent: unlike J-PAD (Proposition 3), fixing `(a, s)` makes
any optimal solution `p₁` of `\eqref{cpad_problem}` centered at a C-PAD feasible point `p₀`
preserve C-PAD feasibility and reduce `cpadPowerObj`. -/
theorem cpadTaylorStep_descent (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') (s : net.OffloadDec) {p₀ p₁ : PowerVec net}
    (hfeas₀ : net.IsCpadPowerFeasible a s p₀)
    (hfeas₁ : net.IsCpadTaylorFeasible a s p₀ p₁)
    (hopt : ∀ p, net.IsCpadTaylorFeasible a s p₀ p →
      net.cpadPowerObj a s p₁ ≤ net.cpadPowerObj a s p) :
    net.IsCpadPowerFeasible a s p₁ ∧ net.cpadPowerObj a s p₁ ≤ net.cpadPowerObj a s p₀ :=
  ⟨net.cpadTaylorFeasible_to_cpadPowerFeasible ha s
      ((isCpadPowerFeasible_def net a s p₀).mp hfeas₀).1 hfeas₁,
    hopt p₀ (net.isCpadTaylorFeasible_self a s hfeas₀)⟩

/-- Multi-step C-PAD power allocation convergence for fixed `(a, s)`: iterates solving
`\eqref{cpad_problem}` remain feasible and decrease `P^{Total}` (`cpadPowerObj`) monotonically to
a nonnegative infimum. -/
theorem cpadSequence_feasible_and_antitone (net : MecNetwork) {a : net.ChannelAlloc}
    (ha : ∀ k m n', 0 ≤ a k m n') {s : net.OffloadDec}
    (hs : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1) {pSeq : ℕ → PowerVec net}
    (h0 : net.IsCpadPowerFeasible a s (pSeq 0))
    (hstep : ∀ t : ℕ, net.IsCpadTaylorFeasible a s (pSeq t) (pSeq (t + 1)) ∧
      ∀ p, net.IsCpadTaylorFeasible a s (pSeq t) p →
        net.cpadPowerObj a s (pSeq (t + 1)) ≤ net.cpadPowerObj a s p) :
    (∀ t : ℕ, net.IsCpadPowerFeasible a s (pSeq t)) ∧
      Antitone (fun t ↦ net.cpadPowerObj a s (pSeq t)) ∧
      ∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (fun t ↦ net.cpadPowerObj a s (pSeq t))
        Filter.atTop (nhds L) := by
  have hfeas : ∀ t : ℕ, net.IsCpadPowerFeasible a s (pSeq t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih =>
        exact (net.cpadTaylorStep_descent ha s ih (hstep t).1 (hstep t).2).1
  have hanti : Antitone (fun t ↦ net.cpadPowerObj a s (pSeq t)) :=
    antitone_nat_of_succ_le fun t ↦
      (net.cpadTaylorStep_descent ha s (hfeas t) (hstep t).1 (hstep t).2).2
  have hnonneg : ∀ t : ℕ, 0 ≤ net.cpadPowerObj a s (pSeq t) := by
    intro t
    have hft := (isCpadPowerFeasible_def net a s _).mp (hfeas t)
    have hpt : ∀ i j n, 0 ≤ ofPowerVec (pSeq t) i j n :=
      mem_nonnegPowerCone_iff_ofPowerVec.mp hft.1
    exact net.reformTotalPower_nonneg ha hpt (fun i j ↦ (hs i j).1) (fun i j ↦ (hs i j).2)
  have hbdd : BddBelow (Set.range fun t ↦ net.cpadPowerObj a s (pSeq t)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hnonneg t
  refine ⟨hfeas, hanti, ⨅ t : ℕ, net.cpadPowerObj a s (pSeq t),
    le_ciInf hnonneg, tendsto_atTop_ciInf hanti hbdd⟩

/-- Any C-PAD power allocation feasible under a binary OFDMA channel assignment `a` and binary
decision `s` maps directly to a feasible MINLP solution of `\eqref{Original_problem}` with the
exact same total power. -/
theorem cpadPowerFeasible_to_ofdma (net : MecNetwork) {a : net.ChannelAlloc}
    (ha_bin : ∀ i j n, IsBinary (a i j n))
    (ha_sum : ∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1)
    {s : net.OffloadDec} (hs_bin : ∀ i j, IsBinary (s i j))
    {p : PowerVec net} (hfeas : net.IsCpadPowerFeasible a s p) :
    let p' : net.PowerAlloc := fun i j n ↦ a i j n * p.ofLp ⟨i, j, n⟩
    net.IsOfdmaFeasible a p' s ∧ net.totalPower a p' s = net.cpadPowerObj a s p := by
  have hs_box : ∀ i j, 0 ≤ s i j ∧ s i j ≤ 1 := fun i j ↦
    ⟨(hs_bin i j).nonneg, (hs_bin i j).le_one⟩
  have hcr : net.IsContinuousRelaxFeasible a (ofPowerVec p) s :=
    (net.isCpadPowerFeasible_iff_continuousRelax ha_bin hs_box p).mp hfeas
  have hbr : net.IsBinaryReformFeasible a (ofPowerVec p) s := by
    rw [isBinaryReformFeasible_def]
    exact ⟨hcr, ((net.penaltySum_eq_zero_iff_isBinary hs_box).mpr hs_bin).le⟩
  simpa [cpadPowerObj_apply, ofPowerVec_apply] using
    net.binaryReform_to_ofdmaFeasible ha_bin ha_sum hbr

/-! ### Offloading Decision Making Rule (`\eqref{OffloadingDM}`, lines 1148–1153) -/

/-- Binary user offloading decision rule (`\eqref{OffloadingDM}`, line 1149): user `(i, j)`
offloads (`1`) iff `P^{Local}_{i,j} > P^{Tx}_{i,j}`, and computes locally (`0`) otherwise. -/
noncomputable def cpadDecision (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) :
    net.OffloadDec :=
  fun i j ↦ if net.offloadPower a p i j < net.localPower i j then 1 else 0

/-- Definitional characterization of `MecNetwork.cpadDecision`. -/
theorem cpadDecision_def (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc) :
    net.cpadDecision a p =
      fun i j ↦ if net.offloadPower a p i j < net.localPower i j then 1 else 0 := by
  unfold cpadDecision; rfl

/-- Evaluation formula for `MecNetwork.cpadDecision`. -/
@[simp]
theorem cpadDecision_apply (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.cpadDecision a p i j =
      if net.offloadPower a p i j < net.localPower i j then 1 else 0 := by
  unfold cpadDecision; rfl

/-- `MecNetwork.cpadDecision` always produces binary offloading decisions (`C6`). -/
theorem cpadDecision_isBinary (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    IsBinary (net.cpadDecision a p i j) := by
  rw [cpadDecision_apply]
  split_ifs
  · exact isBinary_one
  · exact isBinary_zero

/-- Condition for `cpadDecision = 1` (`P^{Local}_{i,j} > P^{Tx}_{i,j}`). -/
theorem cpadDecision_eq_one_iff (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.cpadDecision a p i j = 1 ↔ net.offloadPower a p i j < net.localPower i j := by
  rw [cpadDecision_apply]
  split_ifs with h
  · simp only [true_iff]; exact h
  · simp only [zero_ne_one, false_iff]; exact h

/-- Condition for `cpadDecision = 0` (`P^{Local}_{i,j} ≤ P^{Tx}_{i,j}`). -/
theorem cpadDecision_eq_zero_iff (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.cpadDecision a p i j = 0 ↔ net.localPower i j ≤ net.offloadPower a p i j := by
  rw [cpadDecision_apply]
  split_ifs with h
  · simp only [one_ne_zero, false_iff]; exact h.not_ge
  · simp only [true_iff]; exact not_lt.mp h

/-- User power attained by `MecNetwork.cpadDecision` equals
`min (offloadPower a p i j) (localPower i j)`. -/
theorem userPower_cpadDecision_eq_min (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.userPower a p (net.cpadDecision a p) i j =
      min (net.offloadPower a p i j) (net.localPower i j) := by
  rw [userPower_apply, cpadDecision_apply]
  split_ifs with h
  · rw [one_mul, sub_self, zero_mul, add_zero, min_eq_left h.le]
  · rw [zero_mul, sub_zero, one_mul, zero_add, min_eq_right (not_lt.mp h)]

/-- Per-user optimality of `\eqref{OffloadingDM}`: for fixed `(a, p)`, `cpadDecision` minimizes
`userPower a p s i j` over all `s_{i,j} ∈ [0, 1]`. -/
theorem userPower_cpadDecision_le (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    {s : net.OffloadDec} (hs0 : ∀ i j, 0 ≤ s i j) (hs1 : ∀ i j, s i j ≤ 1)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    net.userPower a p (net.cpadDecision a p) i j ≤ net.userPower a p s i j := by
  rw [net.userPower_cpadDecision_eq_min, userPower_apply]
  have hs0' := hs0 i j
  have hs1' : 0 ≤ 1 - s i j := sub_nonneg.mpr (hs1 i j)
  calc
    min (net.offloadPower a p i j) (net.localPower i j)
      = s i j * min (net.offloadPower a p i j) (net.localPower i j) +
          (1 - s i j) * min (net.offloadPower a p i j) (net.localPower i j) := by ring
    _ ≤ s i j * net.offloadPower a p i j + (1 - s i j) * net.localPower i j :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs0')
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hs1')

/-- Network-wide optimality of `\eqref{OffloadingDM}`: for fixed `(a, p)`, `cpadDecision`
minimizes `totalPower a p s` over all `s` with `s_{i,j} ∈ [0, 1]`. -/
theorem totalPower_cpadDecision_le (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc)
    {s : net.OffloadDec} (hs0 : ∀ i j, 0 ≤ s i j) (hs1 : ∀ i j, s i j ≤ 1) :
    net.totalPower a p (net.cpadDecision a p) ≤ net.totalPower a p s := by
  rw [totalPower_apply, totalPower_apply]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    net.userPower_cpadDecision_le a p hs0 hs1 i j

end MecNetwork

/-! ### Algorithms 1 and 2 (J-PAD and C-PAD Transitions, Section V) -/

/-- Iterative state of Algorithm 1 (J-PAD, lines 1168–1189). -/
structure JpadState (net : MecNetwork) where
  /-- Current sub-channel assignment `a`. -/
  alloc : net.ChannelAlloc
  /-- Current transformed power vector `\tilde{p}`. -/
  power : PowerVec net
  /-- Current relaxed offloading decision vector `s`. -/
  offload : OffloadVec net
  /-- Current penalty factor `λ`. -/
  penalty : ℝ

/-- Iterative state of Algorithm 2 (C-PAD, lines 1202–1225). -/
structure CpadState (net : MecNetwork) where
  /-- Current sub-channel assignment `a`. -/
  alloc : net.ChannelAlloc
  /-- Current transformed power vector `\tilde{p}`. -/
  power : PowerVec net
  /-- Current binary offloading decision vector `s`. -/
  offload : net.OffloadDec
  /-- Current penalty factor `λ`. -/
  penalty : ℝ

namespace MecNetwork

/-- Binary OFDMA channel assignment predicate (`C4` and `C5`). -/
def IsOfdmaChannelAlloc (net : MecNetwork) (a : net.ChannelAlloc) : Prop :=
  (∀ i j n, IsBinary (a i j n)) ∧ (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1)

/-- Definitional characterization of `MecNetwork.IsOfdmaChannelAlloc`. -/
theorem isOfdmaChannelAlloc_def (net : MecNetwork) (a : net.ChannelAlloc) :
    net.IsOfdmaChannelAlloc a ↔
      (∀ i j n, IsBinary (a i j n)) ∧ (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) := by
  unfold IsOfdmaChannelAlloc; rfl

/-- One iteration of Algorithm 1 (J-PAD, lines 1173–1187): updates the OFDMA channel assignment
`st'.alloc`, solves the linearized convex D.C. subproblem `\eqref{DC_joint_final_problem}`
centered at `(st.power, st.offload)` to obtain `(st'.power, st'.offload)`, and updates `λ`
non-decreasingly. -/
def IsJpadStep (net : MecNetwork) (st st' : JpadState net) : Prop :=
  net.IsOfdmaChannelAlloc st'.alloc ∧
  net.IsDCTaylorFeasible st'.alloc st.power st'.power st'.offload ∧
  (∀ p s, net.IsDCTaylorFeasible st'.alloc st.power p s →
    net.dcTaylorObj st'.alloc st.penalty st.offload (st'.power, st'.offload) ≤
      net.dcTaylorObj st'.alloc st.penalty st.offload (p, s)) ∧
  st.penalty ≤ st'.penalty

/-- Definitional characterization of `MecNetwork.IsJpadStep`. -/
theorem isJpadStep_def (net : MecNetwork) (st st' : JpadState net) :
    net.IsJpadStep st st' ↔
      net.IsOfdmaChannelAlloc st'.alloc ∧
      net.IsDCTaylorFeasible st'.alloc st.power st'.power st'.offload ∧
      (∀ p s, net.IsDCTaylorFeasible st'.alloc st.power p s →
        net.dcTaylorObj st'.alloc st.penalty st.offload (st'.power, st'.offload) ≤
          net.dcTaylorObj st'.alloc st.penalty st.offload (p, s)) ∧
      st.penalty ≤ st'.penalty := by
  unfold IsJpadStep; rfl

/-- Every Algorithm 1 step starting from `st.power ∈ nonnegPowerCone net` produces a
continuous-relaxation feasible iterate `(st'.power, st'.offload)` for `st'.alloc`. -/
theorem jpadStep_continuousRelax_feasible (net : MecNetwork) {st st' : JpadState net}
    (hp₀ : st.power ∈ nonnegPowerCone net) (hstep : net.IsJpadStep st st') :
    net.IsContinuousRelaxFeasible st'.alloc (ofPowerVec st'.power) (ofOffloadVec st'.offload) := by
  rw [isJpadStep_def] at hstep
  exact net.dcTaylorFeasible_to_continuousRelax hstep.1.1 hp₀ hstep.2.1

/-- Fixed-channel Algorithm 1 descent invariant: whenever `st'.alloc = st.alloc` and `0 ≤ λ`,
an Algorithm 1 step preserves continuous-relaxation feasibility and decreases the penalized
partial Lagrangian `partialLagrangian`. -/
theorem jpadFixedAlloc_partialLagrangian_le (net : MecNetwork) {st st' : JpadState net}
    (halloc : st'.alloc = st.alloc) (hlam : 0 ≤ st.penalty)
    (hfeas₀ :
      net.IsContinuousRelaxFeasible st.alloc (ofPowerVec st.power) (ofOffloadVec st.offload))
    (hstep : net.IsJpadStep st st') :
    net.IsContinuousRelaxFeasible st'.alloc (ofPowerVec st'.power) (ofOffloadVec st'.offload) ∧
      net.partialLagrangian st'.alloc (ofPowerVec st'.power) (ofOffloadVec st'.offload)
          st.penalty ≤
        net.partialLagrangian st.alloc (ofPowerVec st.power) (ofOffloadVec st.offload)
          st.penalty := by
  rw [isJpadStep_def] at hstep
  have hfeas' : net.IsContinuousRelaxFeasible st'.alloc (ofPowerVec st.power)
      (ofOffloadVec st.offload) := halloc ▸ hfeas₀
  have hself : net.IsDCTaylorFeasible st'.alloc st.power st.power st.offload :=
    net.isDCTaylorFeasible_self hstep.1.1 hfeas'
  have hobj := hstep.2.2.1 st.power st.offload hself
  have hp₀ : st.power ∈ nonnegPowerCone net :=
    ((net.isContinuousRelaxFeasible_iff_dc hstep.1.1 st.power st.offload).mp hfeas').1
  have hdesc := net.dcTaylorStep_descent hstep.1.1 hlam hp₀ hstep.2.1 hobj
  rw [halloc] at hdesc ⊢
  exact hdesc

/-- When a continuous-relaxation feasible J-PAD state has binary offloading decisions `s` and an
OFDMA channel allocation `a`, it maps directly to an OFDMA-feasible solution of
`\eqref{Original_problem}`. -/
theorem jpadState_to_ofdmaFeasible_of_isBinary (net : MecNetwork) {st : JpadState net}
    (ha : net.IsOfdmaChannelAlloc st.alloc)
    (hfeas : net.IsContinuousRelaxFeasible st.alloc (ofPowerVec st.power) (ofOffloadVec st.offload))
    (hbin : ∀ i j, IsBinary (ofOffloadVec st.offload i j)) :
    let p' : net.PowerAlloc := fun i j n ↦ st.alloc i j n * st.power.ofLp ⟨i, j, n⟩
    net.IsOfdmaFeasible st.alloc p' (ofOffloadVec st.offload) ∧
      net.totalPower st.alloc p' (ofOffloadVec st.offload) =
        net.reformTotalPower st.alloc (ofPowerVec st.power) (ofOffloadVec st.offload) := by
  have hs_box : ∀ i j, 0 ≤ ofOffloadVec st.offload i j ∧ ofOffloadVec st.offload i j ≤ 1 :=
    fun i j ↦ ⟨(hbin i j).nonneg, (hbin i j).le_one⟩
  have hbr : net.IsBinaryReformFeasible st.alloc (ofPowerVec st.power) (ofOffloadVec st.offload) :=
    (net.isBinaryReformFeasible_def _ _ _).mpr
      ⟨hfeas, ((net.penaltySum_eq_zero_iff_isBinary hs_box).mpr hbin).le⟩
  simpa [ofPowerVec_apply] using net.binaryReform_to_ofdmaFeasible ha.1 ha.2 hbr

/-- One iteration of Algorithm 2 (C-PAD, lines 1207–1223): updates OFDMA channel assignment
`st'.alloc`, updates binary offloading decision `st'.offload = cpadDecision st'.alloc (ofPowerVec
st.power)` (`\eqref{OffloadingDM}`), and solves the convexified power allocation subproblem
`\eqref{cpad_problem}` for `st'.power`. -/
def IsCpadStep (net : MecNetwork) (st st' : CpadState net) : Prop :=
  net.IsOfdmaChannelAlloc st'.alloc ∧
  st'.offload = net.cpadDecision st'.alloc (ofPowerVec st.power) ∧
  net.IsCpadTaylorFeasible st'.alloc st'.offload st.power st'.power ∧
  ∀ p, net.IsCpadTaylorFeasible st'.alloc st'.offload st.power p →
    net.cpadPowerObj st'.alloc st'.offload st'.power ≤ net.cpadPowerObj st'.alloc st'.offload p

/-- Definitional characterization of `MecNetwork.IsCpadStep`. -/
theorem isCpadStep_def (net : MecNetwork) (st st' : CpadState net) :
    net.IsCpadStep st st' ↔
      net.IsOfdmaChannelAlloc st'.alloc ∧
      st'.offload = net.cpadDecision st'.alloc (ofPowerVec st.power) ∧
      net.IsCpadTaylorFeasible st'.alloc st'.offload st.power st'.power ∧
      ∀ p, net.IsCpadTaylorFeasible st'.alloc st'.offload st.power p →
        net.cpadPowerObj st'.alloc st'.offload st'.power ≤
          net.cpadPowerObj st'.alloc st'.offload p := by
  unfold IsCpadStep; rfl

/-- Binary offloading property of Algorithm 2 (`\eqref{OffloadingDM}`). -/
theorem cpadStep_offload_isBinary (net : MecNetwork) {st st' : CpadState net}
    (hstep : net.IsCpadStep st st') (i : Fin net.numCells) (j : Fin (net.numUsers i)) :
    IsBinary (st'.offload i j) := by
  rw [isCpadStep_def] at hstep
  rw [hstep.2.1]
  exact net.cpadDecision_isBinary st'.alloc (ofPowerVec st.power) i j

/-- Every Algorithm 2 step starting from `st.power ∈ nonnegPowerCone net` produces a
C-PAD feasible power vector AND an immediately OFDMA-feasible solution to `\eqref{Original_problem}`
with matching total power. -/
theorem cpadStep_ofdmaFeasible (net : MecNetwork) {st st' : CpadState net}
    (hp₀ : st.power ∈ nonnegPowerCone net) (hstep : net.IsCpadStep st st') :
    let p' : net.PowerAlloc := fun i j n ↦ st'.alloc i j n * st'.power.ofLp ⟨i, j, n⟩
    net.IsCpadPowerFeasible st'.alloc st'.offload st'.power ∧
      net.IsOfdmaFeasible st'.alloc p' st'.offload ∧
      net.totalPower st'.alloc p' st'.offload =
        net.cpadPowerObj st'.alloc st'.offload st'.power := by
  have hstep' := hstep
  rw [isCpadStep_def] at hstep'
  have ha0 : ∀ i j n, 0 ≤ st'.alloc i j n := fun i j n ↦ (hstep'.1.1 i j n).nonneg
  have hcpad : net.IsCpadPowerFeasible st'.alloc st'.offload st'.power :=
    net.cpadTaylorFeasible_to_cpadPowerFeasible ha0 st'.offload hp₀ hstep'.2.2.1
  have hbin : ∀ i j, IsBinary (st'.offload i j) := net.cpadStep_offload_isBinary hstep
  obtain ⟨hof, heq⟩ := net.cpadPowerFeasible_to_ofdma hstep'.1.1 hstep'.1.2 hbin hcpad
  exact ⟨hcpad, hof, heq⟩

/-- Fixed-channel, fixed-decision Algorithm 2 power descent: whenever `st'.alloc = st.alloc`,
`st'.offload = st.offload`, and `st.power` is C-PAD feasible, an Algorithm 2 step preserves
C-PAD feasibility and reduces `cpadPowerObj` (`P^{Total}`). -/
theorem cpadFixedAllocOffload_totalPower_le (net : MecNetwork) {st st' : CpadState net}
    (halloc : st'.alloc = st.alloc) (hoff : st'.offload = st.offload)
    (hfeas₀ : net.IsCpadPowerFeasible st.alloc st.offload st.power)
    (hstep : net.IsCpadStep st st') :
    net.IsCpadPowerFeasible st'.alloc st'.offload st'.power ∧
      net.cpadPowerObj st'.alloc st'.offload st'.power ≤
        net.cpadPowerObj st.alloc st.offload st.power := by
  rw [isCpadStep_def] at hstep
  have ha0 : ∀ i j n, 0 ≤ st'.alloc i j n := fun i j n ↦ (hstep.1.1 i j n).nonneg
  have hfeas₀' : net.IsCpadPowerFeasible st'.alloc st'.offload st.power := by
    rw [halloc, hoff]; exact hfeas₀
  have hdesc := net.cpadTaylorStep_descent ha0 st'.offload hfeas₀' hstep.2.2.1 hstep.2.2.2
  rw [halloc, hoff] at hdesc ⊢
  exact hdesc

/-! ### Computational Complexity Counts (Section V-C, lines 1233–1260 & Table 1) -/

/-- Sub-channel assignment scan cardinality `N * F * N_c` when every cell serves `F` users
(`O(N F N_c)`, line 1234). -/
theorem card_subchannelSearch (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card (Fin net.numSubchannels × net.UserIdx) =
      net.numSubchannels * F * net.numCells := by
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, hF, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- J-PAD joint decision variable count `N_c * F * (N + 1)` (`PowerIdx ⊕ UserIdx`, line 1234). -/
theorem card_jpadVars (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card (net.PowerIdx ⊕ net.UserIdx) =
      net.numCells * F * (net.numSubchannels + 1) := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hF,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- C-PAD offloading decision comparison count `N_c * F` (`UserIdx`, line 1240). -/
theorem card_cpadOffloadOps (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card net.UserIdx = net.numCells * F := by
  simp only [Fintype.card_sigma, Fintype.card_fin, hF, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- C-PAD power allocation variable count `N_c * F * N` (`PowerIdx`, line 1240). -/
theorem card_cpadVars (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card net.PowerIdx = net.numCells * F * net.numSubchannels := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, hF, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

/-- Active J-PAD constraint index count (`C1`, `C2`, `C6/R₁` per user + `C3` per cell):
`N_c * (3 * F + 1)` in compiled `\eqref{DC_joint_final_problem}` (compare `line 1234`). -/
theorem card_jpadActiveConstraints (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card ((Fin 3 × net.UserIdx) ⊕ Fin net.numCells) = net.numCells * (3 * F + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, hF,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Active C-PAD constraint index count (`C1`, `C2` per user + `C3` per cell):
`N_c * (2 * F + 1)` in compiled `\eqref{cpad_problem}` (compare `line 1240`). -/
theorem card_cpadActiveConstraints (net : MecNetwork) (F : ℕ) (hF : ∀ i, net.numUsers i = F) :
    Fintype.card ((Fin 2 × net.UserIdx) ⊕ Fin net.numCells) = net.numCells * (2 * F + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, hF,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end MecNetwork

/-- Asymptotic complexity bound justifying Table 1 / line 1235 for J-PAD:
`(N_c F (N + 1))^3 (N_c (3 F + N + 1)) ≤ 16 N_c^4 F^3 N^3 (3 F + N)` for `1 ≤ N, 1 ≤ F`. -/
theorem jpad_complexity_order {Nc F N : ℕ} (hF : 1 ≤ F) (hN : 1 ≤ N) :
    (Nc * F * (N + 1)) ^ 3 * (Nc * (3 * F + N + 1)) ≤
      16 * Nc ^ 4 * F ^ 3 * N ^ 3 * (3 * F + N) := by
  have h1 : N + 1 ≤ 2 * N := by omega
  have h2 : 3 * F + N + 1 ≤ 2 * (3 * F + N) := by omega
  calc
    (Nc * F * (N + 1)) ^ 3 * (Nc * (3 * F + N + 1))
      ≤ (Nc * F * (2 * N)) ^ 3 * (Nc * (2 * (3 * F + N))) := by gcongr
    _ = 16 * Nc ^ 4 * F ^ 3 * N ^ 3 * (3 * F + N) := by ring

/-- Asymptotic complexity bound justifying Table 1 / line 1240 for C-PAD:
`(N_c F N)^3 (N_c (2 F + N + 1)) ≤ 2 N_c^4 F^3 N^3 (2 F + N)` for `1 ≤ N, 1 ≤ F`. -/
theorem cpad_complexity_order {Nc F N : ℕ} (hF : 1 ≤ F) (hN : 1 ≤ N) :
    (Nc * F * N) ^ 3 * (Nc * (2 * F + N + 1)) ≤
      2 * Nc ^ 4 * F ^ 3 * N ^ 3 * (2 * F + N) := by
  have h2 : 2 * F + N + 1 ≤ 2 * (2 * F + N) := by omega
  calc
    (Nc * F * N) ^ 3 * (Nc * (2 * F + N + 1))
      ≤ (Nc * F * N) ^ 3 * (Nc * (2 * (2 * F + N))) := by gcongr
    _ = 2 * Nc ^ 4 * F ^ 3 * N ^ 3 * (2 * F + N) := by ring

/-! ### Non-Degenerate Multi-Cell Instantiations of `JpadState` and `CpadState` -/

private noncomputable def algoDemoNet : MecNetwork where
  numCells := 2
  numUsers := fun _ ↦ 2
  numSubchannels := 2
  bandwidth := 1
  bandwidth_pos := one_pos
  noisePower := 1
  noisePower_pos := one_pos
  channelGain := fun _ _ _ ↦ 2
  channelGain_nonneg := fun _ _ _ ↦ by norm_num
  interfGain := fun _ _ _ _ ↦ 1 / 4
  interfGain_nonneg := fun _ _ _ _ ↦ by norm_num
  dataLength := fun _ _ ↦ 1
  dataLength_pos := fun _ _ ↦ one_pos
  delayThreshold := fun _ _ ↦ 1
  delayThreshold_pos := fun _ _ ↦ one_pos
  localFactor := fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then 5 else 1
  localFactor_nonneg := fun _ _ ↦ by split_ifs <;> norm_num
  powerExponent := 2
  powerExponent_nonneg := by norm_num
  ampEfficiency := 1 / 2
  ampEfficiency_pos := by norm_num
  circuitPower := 2
  circuitPower_nonneg := by norm_num
  maxTxPower := 10
  maxTxPower_nonneg := by norm_num
  maxProcRate := fun _ ↦ 10
  maxProcRate_nonneg := fun _ ↦ by norm_num

private noncomputable def algoDemoAlloc : algoDemoNet.ChannelAlloc :=
  fun _ j n ↦ if (j : ℕ) = (n : ℕ) then 1 else 0

private lemma sum_fin_two_algo {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

private lemma algoDemoAlloc_isOfdma : algoDemoNet.IsOfdmaChannelAlloc algoDemoAlloc := by
  rw [MecNetwork.isOfdmaChannelAlloc_def]
  refine ⟨fun _ j n ↦ ?_, fun i n ↦ ?_⟩
  · dsimp [algoDemoAlloc]; split_ifs <;> simp
  · rw [sum_fin_two_algo (show algoDemoNet.numUsers i = 2 from rfl)]
    dsimp [algoDemoAlloc]
    fin_cases n <;> norm_num

/-- Concrete 2-cell, 2-user/cell, 2-subchannel instantiation of `JpadState`, `IsJpadStep`, and
continuous-relaxation feasibility invariance for Algorithm 1. -/
theorem jpadStep_nonvacuous_witness :
    ∃ (net : MecNetwork) (st st' : JpadState net),
      net.numCells = 2 ∧
      (∀ i, net.numUsers i = 2) ∧
      net.numSubchannels = 2 ∧
      net.IsJpadStep st st' ∧
      net.IsContinuousRelaxFeasible st'.alloc
        (ofPowerVec st'.power) (ofOffloadVec st'.offload) := by
  let st : JpadState algoDemoNet :=
    { alloc := algoDemoAlloc
      power := 0
      offload := 0
      penalty := 5 }
  have hpow0 : ofPowerVec (0 : PowerVec algoDemoNet) = 0 := by ext; simp
  have hoff0 : ofOffloadVec (0 : OffloadVec algoDemoNet) = 0 := by ext; simp
  refine ⟨algoDemoNet, st, st, rfl, fun _ ↦ rfl, rfl, ?_, ?_⟩
  · rw [MecNetwork.isJpadStep_def]
    refine ⟨algoDemoAlloc_isOfdma, ?_, ?_, le_rfl⟩
    · have h0 : algoDemoNet.IsContinuousRelaxFeasible algoDemoAlloc
          (ofPowerVec (0 : PowerVec algoDemoNet))
          (ofOffloadVec (0 : OffloadVec algoDemoNet)) := by
        rw [hpow0, hoff0]
        exact algoDemoNet.continuousRelax_nonempty algoDemoAlloc
      exact algoDemoNet.isDCTaylorFeasible_self algoDemoAlloc_isOfdma.1 h0
    · intro p s hfeas
      rw [MecNetwork.isDCTaylorFeasible_def] at hfeas
      rcases hfeas with ⟨hp, _, _, _, hs⟩
      rw [mem_nonnegPowerCone_iff] at hp
      rw [mem_offloadBox_iff] at hs
      have hgrad0 : algoDemoNet.dcF2Grad 5 (0 : OffloadVec algoDemoNet) = 0 := by
        ext u; simp [MecNetwork.dcF2Grad_apply]
      have hf2_0 : algoDemoNet.dcF2 5 (0, (0 : OffloadVec algoDemoNet)) = 0 := by
        simp [MecNetwork.dcF2_apply]
      simp only [st, MecNetwork.dcTaylorObj_apply, MecNetwork.dcF2Taylor_apply,
        hf2_0, hgrad0, inner_zero_left, add_zero, sub_zero, MecNetwork.dcF1_apply, PiLp.zero_apply,
        mul_zero, zero_add, one_mul, Finset.sum_const_zero]
      have hpow_ge : 0 ≤ ∑ idx : algoDemoNet.PowerIdx,
          algoDemoAlloc idx.1 idx.2.1 idx.2.2 * p.ofLp idx :=
        Finset.sum_nonneg fun idx _ ↦
          mul_nonneg (algoDemoAlloc_isOfdma.1 idx.1 idx.2.1 idx.2.2).nonneg (hp idx)
      have hoff_le : (∑ u : algoDemoNet.UserIdx, algoDemoNet.localPower u.1 u.2) ≤
          ∑ u : algoDemoNet.UserIdx,
            ((1 - s.ofLp u) * algoDemoNet.localPower u.1 u.2 + 5 * s.ofLp u) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hloc : algoDemoNet.localPower u.1 u.2 ≤ 5 := by
          rw [MecNetwork.localPower_apply]
          dsimp only [algoDemoNet]
          split_ifs <;> norm_num
        nlinarith [(hs u).1, (hs u).2]
      linarith
  · simpa [st, hpow0, hoff0] using algoDemoNet.continuousRelax_nonempty algoDemoAlloc

/-- Concrete 2-cell, 2-user/cell, 2-subchannel witness showing `cpadDecision` simultaneously
produces offloading (`1`) for heavy-task users and local processing (`0`) for light-task users. -/
theorem cpadDecision_nontrivial_witness :
    ∃ (net : MecNetwork) (a : net.ChannelAlloc) (p : net.PowerAlloc),
      net.numCells = 2 ∧
      (∀ i, net.numUsers i = 2) ∧
      (∃ i j, net.cpadDecision a p i j = 1) ∧
      (∃ i j, net.cpadDecision a p i j = 0) := by
  refine ⟨algoDemoNet, algoDemoAlloc, (fun _ _ _ ↦ 0), rfl, fun _ ↦ rfl, ?_, ?_⟩
  · refine ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ?_⟩
    rw [MecNetwork.cpadDecision_eq_one_iff, MecNetwork.localPower_apply,
      MecNetwork.offloadPower_apply, MecNetwork.txPower_apply]
    dsimp [algoDemoNet]
    simp only [mul_zero, Finset.sum_const_zero, zero_add]
    norm_num
  · refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    rw [MecNetwork.cpadDecision_eq_zero_iff, MecNetwork.localPower_apply,
      MecNetwork.offloadPower_apply, MecNetwork.txPower_apply]
    dsimp [algoDemoNet]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, one_mul]
    norm_num

/-- Concrete 2-cell, 2-user/cell, 2-subchannel instantiation of `CpadState`, `IsCpadStep`, and
OFDMA MINLP feasibility for Algorithm 2. -/
theorem cpadStep_nonvacuous_witness :
    ∃ (net : MecNetwork) (st st' : CpadState net),
      net.numCells = 2 ∧
      (∀ i, net.numUsers i = 2) ∧
      net.numSubchannels = 2 ∧
      net.IsCpadStep st st' ∧
      net.IsOfdmaFeasible st'.alloc
        (fun i j n ↦ st'.alloc i j n * st'.power.ofLp ⟨i, j, n⟩) st'.offload := by
  let lightNet : MecNetwork :=
    { algoDemoNet with
      localFactor := fun _ _ ↦ 1
      localFactor_nonneg := fun _ _ ↦ zero_le_one }
  have hlightAlloc : lightNet.IsOfdmaChannelAlloc algoDemoAlloc := by
    rw [MecNetwork.isOfdmaChannelAlloc_def]
    refine ⟨fun _ j n ↦ ?_, fun i n ↦ ?_⟩
    · dsimp [algoDemoAlloc]; split_ifs <;> simp
    · rw [sum_fin_two_algo (show lightNet.numUsers i = 2 from rfl)]
      dsimp [algoDemoAlloc]
      fin_cases n <;> norm_num
  let st : CpadState lightNet :=
    { alloc := algoDemoAlloc
      power := 0
      offload := 0
      penalty := 1 }
  have hp_zero : ofPowerVec st.power = fun _ _ _ ↦ 0 := by ext; simp [st]
  have hdec0 : lightNet.cpadDecision algoDemoAlloc (ofPowerVec st.power) = 0 := by
    ext i j
    rw [Pi.zero_apply, Pi.zero_apply, hp_zero, MecNetwork.cpadDecision_eq_zero_iff,
      MecNetwork.localPower_apply, MecNetwork.offloadPower_apply, MecNetwork.txPower_apply]
    dsimp [lightNet, algoDemoNet]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, one_mul]
    norm_num
  refine ⟨lightNet, st, st, rfl, fun _ ↦ rfl, rfl, ?_, ?_⟩
  · rw [MecNetwork.isCpadStep_def]
    refine ⟨hlightAlloc, hdec0.symm, ?_, ?_⟩
    · exact lightNet.isCpadTaylorFeasible_self algoDemoAlloc 0
        (lightNet.isCpadPowerFeasible_zero hlightAlloc.1)
    · intro p hp
      rw [MecNetwork.isCpadTaylorFeasible_def] at hp
      have hp0 := mem_nonnegPowerCone_iff.mp hp.1
      simp only [st, MecNetwork.cpadPowerObj_apply, MecNetwork.reformTotalPower_apply,
        ofPowerVec_apply, PiLp.zero_apply, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, sub_zero, one_mul]
      refine add_le_add (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_) le_rfl
      rw [zero_add]
      exact mul_nonneg (one_div_nonneg.mpr lightNet.ampEfficiency_pos.le)
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hlightAlloc.1 i j n).nonneg (hp0 ⟨i, j, n⟩))
  · have hfeas : lightNet.IsCpadPowerFeasible st.alloc st.offload st.power := by
      simpa [st] using lightNet.isCpadPowerFeasible_zero hlightAlloc.1
    exact (lightNet.cpadPowerFeasible_to_ofdma hlightAlloc.1 hlightAlloc.2
      (fun _ _ ↦ isBinary_zero) hfeas).1

end Papers.arxiv_1711_03771

end
