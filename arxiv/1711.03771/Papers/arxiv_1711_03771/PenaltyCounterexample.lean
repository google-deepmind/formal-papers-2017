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

public import Papers.arxiv_1711_03771.PenaltyReformulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Proposition 2 (Exact Penalty Equivalence)

Constructs a concrete strictly positive 2-cell, 1-user/cell, 2-subchannel OFDMA MEC network
(`prop2CounterexampleNet` and its scaled family `prop2ScaledNet`) refuting Proposition 2 of
Masoudi and Cavdar (`arXiv:1711.03771v1`), which claims that for sufficiently large `λ`, the
penalized problem `\eqref{penalized}` is equivalent to the binary-constrained reformulation
`\eqref{main_format_2}`.

On `prop2CounterexampleNet` with the unique OFDMA assignment `prop2AllOneAlloc`:
1. Every binary-feasible schedule `(p̃, s)` either has some `s_{i,j} = 0` (incurring power
   `≥ 100`) or `s = (1, 1)` (forcing `(p̃₀₀, p̃₀₁, p̃₁₀, p̃₁₁) = (1, 1, 1, 0)` and
   `simpleTotalPower = 3`, `reformTotalPower = 3 / η + 2 * pc`), so `binaryOptVal = 3`.
2. A continuous-relaxation family `(prop2FracPower net t, prop2FracOffload net t)` for
   `t ∈ (0, 1 / 10]` satisfies `IsContinuousRelaxFeasible` with `s₀ = 1 - t²`, `s₁ = 1`,
   `simpleTotalPower = 3 - t / 2 + 98 * t²`, and `penaltySum = t² * (1 - t²)`, so for every
   `λ : ℝ` we have `dualValue a λ < binaryOptVal a`, and no continuous-relaxation minimizer
   is binary-feasible.

## Main declarations

- `Papers.arxiv_1711_03771.prop2ScaledNet`,
  `Papers.arxiv_1711_03771.prop2CounterexampleNet`: Strictly positive 2-cell, 1-user/cell,
  2-subchannel counterexample networks.
- `Papers.arxiv_1711_03771.prop2AllOneAlloc`: All-ones binary OFDMA subchannel allocation.
- `Papers.arxiv_1711_03771.prop2CounterexampleNet_binaryOptVal`: Exact binary optimum `3`.
- `Papers.arxiv_1711_03771.prop2ScaledNet_frac_feasible`,
  `Papers.arxiv_1711_03771.prop2CounterexampleNet_dualValue_lt_binaryOptVal`: Strict duality
  gap for every `λ : ℝ`.
- `Papers.arxiv_1711_03771.prop2_exact_penalty_false`,
  `Papers.arxiv_1711_03771.prop2_exact_penalty_full_false`: Public counterexample refutations of
  Proposition 2 for both `partialLagrangian` and `partialLagrangianFull`.

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-B.1 Proposition 2 (line 983) and Appendix A (line
  1535): refuted by `prop2_exact_penalty_false` and `prop2_exact_penalty_full_false`.

## Formalization notes

- Appendix A (line 1535) asserts that if any minimizer has positive penalty `∑ (s - s²) > 0`,
  then `φ(λ) → ∞`, overlooking that a fractional solution with `s_{i,j} = 1 - O(t²)` can
  achieve `O(t²)` penalty and `O(t)` power reduction simultaneously, keeping `φ(λ) < opt`
  for all `λ ∈ ℝ`.
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

/-! ### Sum Evaluation Helpers -/

private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_one]; rfl

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

/-! ### Counterexample Network and Channel Allocation -/

/-- Scaled 2-cell, 1-user/cell, 2-subchannel MEC network with strictly positive gains and local
CPU power coefficient `lf`. -/
noncomputable def prop2ScaledNet (η pc lf : ℝ) (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    MecNetwork where
  numCells := 2
  numUsers := fun _ ↦ 1
  numSubchannels := 2
  bandwidth := 1
  bandwidth_pos := one_pos
  noisePower := 1
  noisePower_pos := one_pos
  channelGain := fun i _ n ↦
    if i.1 = 0 then (if n.1 = 0 then 25 else 1 / 2)
    else (if n.1 = 0 then 6 else 1 / 1000)
  channelGain_nonneg := fun i _ n ↦ by split_ifs <;> norm_num
  interfGain := fun k _ i n ↦
    if k = i then 1
    else if i.1 = 0 then (if n.1 = 0 then 14 else 1)
    else 1
  interfGain_nonneg := fun _ _ _ _ ↦ by split_ifs <;> norm_num
  dataLength := fun _ _ ↦ 2
  dataLength_pos := fun _ _ ↦ by norm_num
  delayThreshold := fun _ _ ↦ 1
  delayThreshold_pos := fun _ _ ↦ one_pos
  localFactor := fun _ _ ↦ lf
  localFactor_nonneg := fun _ _ ↦ hlf
  powerExponent := 2
  powerExponent_nonneg := by norm_num
  ampEfficiency := η
  ampEfficiency_pos := hη
  circuitPower := pc
  circuitPower_nonneg := hpc
  maxTxPower := 2
  maxTxPower_nonneg := by norm_num
  maxProcRate := fun _ ↦ 100
  maxProcRate_nonneg := fun _ ↦ by norm_num

/-- Concrete 2-cell, 1-user/cell, 2-subchannel MEC network (`localFactor = 25`,
`localPower = 100`) refuting Proposition 2. -/
noncomputable def prop2CounterexampleNet (η pc : ℝ) (hη : 0 < η) (hpc : 0 ≤ pc) : MecNetwork :=
  prop2ScaledNet η pc 25 hη hpc (by norm_num)

/-- Definitional relation between `prop2CounterexampleNet` and `prop2ScaledNet`. -/
theorem prop2CounterexampleNet_def (η pc : ℝ) (hη : 0 < η) (hpc : 0 ≤ pc) :
    prop2CounterexampleNet η pc hη hpc = prop2ScaledNet η pc 25 hη hpc (by norm_num) := by
  unfold prop2CounterexampleNet
  rfl

/-- Number of cells of `prop2ScaledNet`. -/
theorem prop2ScaledNet_numCells {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).numCells = 2 := by
  unfold prop2ScaledNet; rfl

/-- Number of users per cell of `prop2ScaledNet`. -/
theorem prop2ScaledNet_numUsers {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop2ScaledNet η pc lf hη hpc hlf).numUsers i = 1 := by
  unfold prop2ScaledNet; rfl

/-- Number of subchannels of `prop2ScaledNet`. -/
theorem prop2ScaledNet_numSubchannels {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels = 2 := by
  unfold prop2ScaledNet; rfl

/-- Noise power of `prop2ScaledNet`. -/
theorem prop2ScaledNet_noisePower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).noisePower = 1 := by
  unfold prop2ScaledNet; rfl

/-- Maximum transmit power of `prop2ScaledNet`. -/
theorem prop2ScaledNet_maxTxPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).maxTxPower = 2 := by
  unfold prop2ScaledNet; rfl

/-- Maximum edge processing rate of `prop2ScaledNet`. -/
theorem prop2ScaledNet_maxProcRate {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells) :
    (prop2ScaledNet η pc lf hη hpc hlf).maxProcRate i = 100 := by
  unfold prop2ScaledNet; rfl

/-- Local factor of `prop2ScaledNet`. -/
theorem prop2ScaledNet_localFactor {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i)) :
    (prop2ScaledNet η pc lf hη hpc hlf).localFactor i j = lf := by
  unfold prop2ScaledNet; rfl

/-- Power exponent of `prop2ScaledNet`. -/
theorem prop2ScaledNet_powerExponent {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).powerExponent = 2 := by
  unfold prop2ScaledNet; rfl

/-- Minimum normalized rate of `prop2ScaledNet` equals `2`. -/
theorem prop2ScaledNet_minNormRate {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i)) :
    (prop2ScaledNet η pc lf hη hpc hlf).minNormRate i j = 2 := by
  rw [MecNetwork.minNormRate_apply]; unfold prop2ScaledNet; norm_num

/-- Local CPU power of `prop2ScaledNet` equals `4 * lf`. -/
theorem prop2ScaledNet_localPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i)) :
    (prop2ScaledNet η pc lf hη hpc hlf).localPower i j = 4 * lf := by
  rw [MecNetwork.localPower_apply]; unfold prop2ScaledNet; norm_num; ring

/-- Amplifier efficiency of `prop2ScaledNet`. -/
theorem prop2ScaledNet_ampEfficiency {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).ampEfficiency = η := by
  unfold prop2ScaledNet; rfl

/-- Circuit power of `prop2ScaledNet`. -/
theorem prop2ScaledNet_circuitPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (prop2ScaledNet η pc lf hη hpc hlf).circuitPower = pc := by
  unfold prop2ScaledNet; rfl

/-- Channel gain formula for `prop2ScaledNet`. -/
theorem prop2ScaledNet_channelGain {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i))
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop2ScaledNet η pc lf hη hpc hlf).channelGain i j n =
      if i.1 = 0 then (if n.1 = 0 then 25 else 1 / 2)
      else (if n.1 = 0 then 6 else 1 / 1000) := by
  unfold prop2ScaledNet; rfl

/-- Interference gain formula for `prop2ScaledNet`. -/
theorem prop2ScaledNet_interfGain {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (k : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (m : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers k))
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop2ScaledNet η pc lf hη hpc hlf).interfGain k m i n =
      if k = i then 1
      else if i.1 = 0 then (if n.1 = 0 then 14 else 1)
      else 1 := by
  unfold prop2ScaledNet; rfl

/-- Strict positivity of direct channel gains in `prop2ScaledNet`. -/
theorem prop2ScaledNet_channelGain_pos {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i))
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    0 < (prop2ScaledNet η pc lf hη hpc hlf).channelGain i j n := by
  rw [prop2ScaledNet_channelGain]; split_ifs <;> norm_num

/-- Strict positivity of interference gains in `prop2ScaledNet`. -/
theorem prop2ScaledNet_interfGain_pos {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (k : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (m : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers k))
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    0 < (prop2ScaledNet η pc lf hη hpc hlf).interfGain k m i n := by
  rw [prop2ScaledNet_interfGain]; split_ifs <;> norm_num

/-- Number of cells of `prop2CounterexampleNet`. -/
theorem prop2CounterexampleNet_numCells {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    (prop2CounterexampleNet η pc hη hpc).numCells = 2 := by
  unfold prop2CounterexampleNet; exact prop2ScaledNet_numCells hη hpc (by norm_num)

/-- Number of users per cell of `prop2CounterexampleNet`. -/
theorem prop2CounterexampleNet_numUsers {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (i : Fin (prop2CounterexampleNet η pc hη hpc).numCells) :
    (prop2CounterexampleNet η pc hη hpc).numUsers i = 1 := by
  unfold prop2CounterexampleNet; exact prop2ScaledNet_numUsers hη hpc (by norm_num) i

/-- Number of subchannels of `prop2CounterexampleNet`. -/
theorem prop2CounterexampleNet_numSubchannels {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    (prop2CounterexampleNet η pc hη hpc).numSubchannels = 2 := by
  unfold prop2CounterexampleNet; exact prop2ScaledNet_numSubchannels hη hpc (by norm_num)

/-- Local CPU power of `prop2CounterexampleNet` equals `100`. -/
theorem prop2CounterexampleNet_localPower {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (i : Fin (prop2CounterexampleNet η pc hη hpc).numCells)
    (j : Fin ((prop2CounterexampleNet η pc hη hpc).numUsers i)) :
    (prop2CounterexampleNet η pc hη hpc).localPower i j = 100 := by
  rw [MecNetwork.localPower_apply]; unfold prop2CounterexampleNet prop2ScaledNet; norm_num

/-- Strict positivity of direct channel gains in `prop2CounterexampleNet`. -/
theorem prop2CounterexampleNet_channelGain_pos {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    ∀ i j n, 0 < (prop2CounterexampleNet η pc hη hpc).channelGain i j n := by
  unfold prop2CounterexampleNet
  exact prop2ScaledNet_channelGain_pos hη hpc (by norm_num)

/-- Strict positivity of interference gains in `prop2CounterexampleNet`. -/
theorem prop2CounterexampleNet_interfGain_pos {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    ∀ k m i n, 0 < (prop2CounterexampleNet η pc hη hpc).interfGain k m i n := by
  unfold prop2CounterexampleNet
  exact prop2ScaledNet_interfGain_pos hη hpc (by norm_num)

/-- All-ones OFDMA channel assignment `a_{i,j,n} = 1` (valid for 1-user-per-cell networks). -/
noncomputable def prop2AllOneAlloc (net : MecNetwork) : net.ChannelAlloc :=
  fun _ _ _ ↦ 1

/-- Definitional characterization of `prop2AllOneAlloc`. -/
theorem prop2AllOneAlloc_def (net : MecNetwork) :
    prop2AllOneAlloc net = fun _ _ _ ↦ 1 := by
  unfold prop2AllOneAlloc; rfl

/-- Evaluation formula for `prop2AllOneAlloc`. -/
@[simp]
theorem prop2AllOneAlloc_apply (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    prop2AllOneAlloc net i j n = 1 := by
  unfold prop2AllOneAlloc; rfl

/-- Every entry of `prop2AllOneAlloc` is binary (`1`). -/
theorem prop2AllOneAlloc_isBinary (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    IsBinary (prop2AllOneAlloc net i j n) := by
  simp

/-- Nonnegativity of `prop2AllOneAlloc`. -/
theorem prop2AllOneAlloc_nonneg (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    0 ≤ prop2AllOneAlloc net i j n := by
  rw [prop2AllOneAlloc_apply]
  exact zero_le_one

/-- In `prop2ScaledNet`, `prop2AllOneAlloc` satisfies OFDMA exclusivity `∑ j, a_{i,j,n} ≤ 1`. -/
theorem prop2ScaledNet_allOneAlloc_sum_le_one {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    ∑ j : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i),
      prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf) i j n ≤ 1 := by
  rw [sum_fin_one (prop2ScaledNet_numUsers hη hpc hlf i)]
  simp

/-! ### Canonical Index and Sum Evaluation Helpers for `prop2ScaledNet` -/

private noncomputable def idxC0 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells :=
  ⟨0, by rw [prop2ScaledNet_numCells]; decide⟩

private noncomputable def idxC1 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells :=
  ⟨1, by rw [prop2ScaledNet_numCells]; decide⟩

private noncomputable def idxU0 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers (idxC0 hη hpc hlf)) :=
  ⟨0, by rw [prop2ScaledNet_numUsers]; decide⟩

private noncomputable def idxU1 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers (idxC1 hη hpc hlf)) :=
  ⟨0, by rw [prop2ScaledNet_numUsers]; decide⟩

private noncomputable def idxN0 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels :=
  ⟨0, by rw [prop2ScaledNet_numSubchannels]; decide⟩

private noncomputable def idxN1 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels :=
  ⟨1, by rw [prop2ScaledNet_numSubchannels]; decide⟩

private lemma idxC0_val {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (idxC0 hη hpc hlf).1 = 0 := rfl

private lemma idxC1_val {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (idxC1 hη hpc hlf).1 = 1 := rfl

private lemma idxN0_val {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (idxN0 hη hpc hlf).1 = 0 := rfl

private lemma idxN1_val {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf) :
    (idxN1 hη hpc hlf).1 = 1 := rfl

private lemma prop2Net_user_unique {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells)
    (u u' : Fin ((prop2ScaledNet η pc lf hη hpc hlf).numUsers i)) : u = u' := by
  ext
  have := u.isLt; have := u'.isLt
  have := prop2ScaledNet_numUsers hη hpc hlf i
  omega

private lemma prop2Net_cell_cases {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (i : Fin (prop2ScaledNet η pc lf hη hpc hlf).numCells) :
    i = idxC0 hη hpc hlf ∨ i = idxC1 hη hpc hlf := by
  have hi : i.1 = 0 ∨ i.1 = 1 := by
    have := i.isLt; have := prop2ScaledNet_numCells hη hpc hlf; omega
  rcases hi with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private lemma prop2Net_transInterference_0 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc)
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop2ScaledNet η pc lf hη hpc hlf).transInterference
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde (idxC0 hη hpc hlf) n =
      pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) n * (if n.1 = 0 then 14 else 1) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 2 := prop2ScaledNet_numCells hη hpc hlf
  have hnu1 : net.numUsers (idxC1 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  rw [MecNetwork.transInterference_apply, sum_fin_two hnc]
  have h0eq : (⟨0, by omega⟩ : Fin net.numCells) = idxC0 hη hpc hlf := Fin.ext rfl
  have h1eq : (⟨1, by omega⟩ : Fin net.numCells) = idxC1 hη hpc hlf := Fin.ext rfl
  have hne : idxC1 hη hpc hlf ≠ idxC0 hη hpc hlf := fun h ↦ by
    have := congrArg Fin.val h; rw [idxC1_val, idxC0_val] at this; omega
  rw [h0eq, h1eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add, sum_fin_one hnu1]
  have hu : (⟨0, by omega⟩ : Fin (net.numUsers (idxC1 hη hpc hlf))) = idxU1 hη hpc hlf :=
    prop2Net_user_unique hη hpc hlf _ _ _
  rw [hu, prop2AllOneAlloc_apply, one_mul, prop2ScaledNet_interfGain,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd (idxC0_val hη hpc hlf) h)]

private lemma prop2Net_transInterference_1 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc)
    (n : Fin (prop2ScaledNet η pc lf hη hpc hlf).numSubchannels) :
    (prop2ScaledNet η pc lf hη hpc hlf).transInterference
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde (idxC1 hη hpc hlf) n =
      pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) n := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 2 := prop2ScaledNet_numCells hη hpc hlf
  have hnu0 : net.numUsers (idxC0 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  rw [MecNetwork.transInterference_apply, sum_fin_two hnc]
  have h0eq : (⟨0, by omega⟩ : Fin net.numCells) = idxC0 hη hpc hlf := Fin.ext rfl
  have h1eq : (⟨1, by omega⟩ : Fin net.numCells) = idxC1 hη hpc hlf := Fin.ext rfl
  have hne : idxC0 hη hpc hlf ≠ idxC1 hη hpc hlf := fun h ↦ by
    have := congrArg Fin.val h; rw [idxC0_val, idxC1_val] at this; omega
  rw [h0eq, h1eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero, sum_fin_one hnu0]
  have hu : (⟨0, by omega⟩ : Fin (net.numUsers (idxC0 hη hpc hlf))) = idxU0 hη hpc hlf :=
    prop2Net_user_unique hη hpc hlf _ _ _
  rw [hu, prop2AllOneAlloc_apply, one_mul, prop2ScaledNet_interfGain,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ by rw [idxC1_val] at h; omega), mul_one]

private lemma prop2Net_transNormRate_0 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc) :
    (prop2ScaledNet η pc lf hη hpc hlf).transNormRate
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde
      (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) =
      Real.logb 2 (1 + 25 * pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf) /
          (1 + 14 * pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf))) +
        Real.logb 2 (1 + pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf) /
          (2 * (1 + pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf)))) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  rw [MecNetwork.transNormRate_apply, sum_fin_two hns]
  have h0eq : (⟨0, by omega⟩ : Fin net.numSubchannels) = idxN0 hη hpc hlf := Fin.ext rfl
  have h1eq : (⟨1, by omega⟩ : Fin net.numSubchannels) = idxN1 hη hpc hlf := Fin.ext rfl
  rw [h0eq, h1eq]
  simp only [prop2AllOneAlloc_apply, one_mul, MecNetwork.transSinr_apply]
  rw [prop2Net_transInterference_0 hη hpc hlf pTilde (idxN0 hη hpc hlf),
    prop2Net_transInterference_0 hη hpc hlf pTilde (idxN1 hη hpc hlf),
    prop2ScaledNet_noisePower, prop2ScaledNet_channelGain, prop2ScaledNet_channelGain]
  simp only [idxC0_val, idxN0_val, idxN1_val, ↓reduceIte, one_ne_zero, mul_one]
  congr 2
  · congr 1; ring
  · congr 1
    have hdiv : ∀ a b : ℝ, a * (1 / 2) / b = a / (2 * b) := fun a b ↦ by
      rw [div_eq_mul_inv, one_div, div_eq_mul_inv, mul_inv]; ring
    exact hdiv _ _

private lemma prop2Net_transNormRate_1 {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc) :
    (prop2ScaledNet η pc lf hη hpc hlf).transNormRate
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde
      (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) =
      Real.logb 2 (1 + 6 * pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf) /
          (1 + pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf))) +
        Real.logb 2 (1 + pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf) /
          (1000 * (1 + pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf)))) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  rw [MecNetwork.transNormRate_apply, sum_fin_two hns]
  have h0eq : (⟨0, by omega⟩ : Fin net.numSubchannels) = idxN0 hη hpc hlf := Fin.ext rfl
  have h1eq : (⟨1, by omega⟩ : Fin net.numSubchannels) = idxN1 hη hpc hlf := Fin.ext rfl
  rw [h0eq, h1eq]
  simp only [prop2AllOneAlloc_apply, one_mul, MecNetwork.transSinr_apply]
  rw [prop2Net_transInterference_1 hη hpc hlf pTilde (idxN0 hη hpc hlf),
    prop2Net_transInterference_1 hη hpc hlf pTilde (idxN1 hη hpc hlf),
    prop2ScaledNet_noisePower, prop2ScaledNet_channelGain, prop2ScaledNet_channelGain]
  simp only [idxC1_val, idxN0_val, idxN1_val, ↓reduceIte, one_ne_zero]
  congr 2
  · congr 1; ring
  · congr 1
    have hdiv : ∀ a b : ℝ, a * (1 / 1000) / b = a / (1000 * b) := fun a b ↦ by
      rw [div_eq_mul_inv, one_div, div_eq_mul_inv, mul_inv]; ring
    exact hdiv _ _

private lemma prop2Net_simpleTotalPower_eval {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc)
    (s : (prop2ScaledNet η pc lf hη hpc hlf).OffloadDec) :
    (prop2ScaledNet η pc lf hη hpc hlf).simpleTotalPower
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s =
      pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf) +
        pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf) +
        pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf) +
        pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf) +
        (1 - s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)) * (4 * lf) +
        (1 - s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) * (4 * lf) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 2 := prop2ScaledNet_numCells hη hpc hlf
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  have hnu0 : net.numUsers (idxC0 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  have hnu1 : net.numUsers (idxC1 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  rw [MecNetwork.simpleTotalPower_apply, sum_fin_two hnc, sum_fin_two hnc]
  have hc0eq : (⟨0, by omega⟩ : Fin net.numCells) = idxC0 hη hpc hlf := Fin.ext rfl
  have hc1eq : (⟨1, by omega⟩ : Fin net.numCells) = idxC1 hη hpc hlf := Fin.ext rfl
  rw [hc0eq, hc1eq, sum_fin_one hnu0, sum_fin_one hnu1, sum_fin_one hnu0, sum_fin_one hnu1]
  have hu0eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC0 hη hpc hlf))) = idxU0 hη hpc hlf :=
    Fin.ext rfl
  have hu1eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC1 hη hpc hlf))) = idxU1 hη hpc hlf :=
    Fin.ext rfl
  rw [hu0eq, hu1eq, sum_fin_two hns, sum_fin_two hns]
  have hn0eq : (⟨0, by omega⟩ : Fin net.numSubchannels) = idxN0 hη hpc hlf := Fin.ext rfl
  have hn1eq : (⟨1, by omega⟩ : Fin net.numSubchannels) = idxN1 hη hpc hlf := Fin.ext rfl
  rw [hn0eq, hn1eq, prop2AllOneAlloc_apply, prop2AllOneAlloc_apply,
    prop2AllOneAlloc_apply, prop2AllOneAlloc_apply,
    prop2ScaledNet_localPower, prop2ScaledNet_localPower]
  ring

private lemma prop2Net_reformTotalPower_eval {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) (pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc)
    (s : (prop2ScaledNet η pc lf hη hpc hlf).OffloadDec) :
    (prop2ScaledNet η pc lf hη hpc hlf).reformTotalPower
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s =
      (s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) + s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) * pc +
        (1 / η) * (pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf) +
          pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf) +
          pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf) +
          pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf)) +
        (1 - s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)) * (4 * lf) +
        (1 - s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) * (4 * lf) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 2 := prop2ScaledNet_numCells hη hpc hlf
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  have hnu0 : net.numUsers (idxC0 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  have hnu1 : net.numUsers (idxC1 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  rw [MecNetwork.reformTotalPower_apply, sum_fin_two hnc, sum_fin_two hnc]
  have hc0eq : (⟨0, by omega⟩ : Fin net.numCells) = idxC0 hη hpc hlf := Fin.ext rfl
  have hc1eq : (⟨1, by omega⟩ : Fin net.numCells) = idxC1 hη hpc hlf := Fin.ext rfl
  rw [hc0eq, hc1eq, sum_fin_one hnu0, sum_fin_one hnu1, sum_fin_one hnu0, sum_fin_one hnu1]
  have hu0eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC0 hη hpc hlf))) = idxU0 hη hpc hlf :=
    Fin.ext rfl
  have hu1eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC1 hη hpc hlf))) = idxU1 hη hpc hlf :=
    Fin.ext rfl
  rw [hu0eq, hu1eq, sum_fin_two hns, sum_fin_two hns]
  have hn0eq : (⟨0, by omega⟩ : Fin net.numSubchannels) = idxN0 hη hpc hlf := Fin.ext rfl
  have hn1eq : (⟨1, by omega⟩ : Fin net.numSubchannels) = idxN1 hη hpc hlf := Fin.ext rfl
  rw [hn0eq, hn1eq, prop2AllOneAlloc_apply, prop2AllOneAlloc_apply,
    prop2AllOneAlloc_apply, prop2AllOneAlloc_apply,
    prop2ScaledNet_localPower, prop2ScaledNet_localPower,
    prop2ScaledNet_ampEfficiency, prop2ScaledNet_circuitPower]
  ring

private lemma prop2Net_penaltySum_eval {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (s : (prop2ScaledNet η pc lf hη hpc hlf).OffloadDec) :
    (prop2ScaledNet η pc lf hη hpc hlf).penaltySum s =
      (s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) - s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) ^ 2) +
        (s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) -
          s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) ^ 2) := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hnc : net.numCells = 2 := prop2ScaledNet_numCells hη hpc hlf
  have hnu0 : net.numUsers (idxC0 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  have hnu1 : net.numUsers (idxC1 hη hpc hlf) = 1 := prop2ScaledNet_numUsers hη hpc hlf _
  rw [MecNetwork.penaltySum_apply, sum_fin_two hnc]
  have hc0eq : (⟨0, by omega⟩ : Fin net.numCells) = idxC0 hη hpc hlf := Fin.ext rfl
  have hc1eq : (⟨1, by omega⟩ : Fin net.numCells) = idxC1 hη hpc hlf := Fin.ext rfl
  rw [hc0eq, hc1eq, sum_fin_one hnu0, sum_fin_one hnu1]
  have hu0eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC0 hη hpc hlf))) = idxU0 hη hpc hlf :=
    Fin.ext rfl
  have hu1eq : (⟨0, by omega⟩ : Fin (net.numUsers (idxC1 hη hpc hlf))) = idxU1 hη hpc hlf :=
    Fin.ext rfl
  rw [hu0eq, hu1eq]

/-! ### Binary Optimum of `\eqref{main_format_2}` on `prop2ScaledNet` -/

private lemma prop2_binary_algebra {x p01 y z : ℝ}
    (hx0 : 0 ≤ x) (hp010 : 0 ≤ p01) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hc10 : x + p01 ≤ 2) (hc11 : y + z ≤ 2)
    (hr0 : 4 ≤ (1 + 25 * x / (1 + 14 * y)) * (1 + p01 / (2 * (1 + z))))
    (hr1 : 4 ≤ (1 + 6 * y / (1 + x)) * (1 + z / (1000 * (1 + p01)))) :
    x = 1 ∧ p01 = 1 ∧ y = 1 ∧ z = 0 := by
  have h1y : 0 < 1 + 14 * y := by linarith
  have h1z : 0 < 1 + z := by linarith
  have h1x : 0 < 1 + x := by linarith
  have h1p : 0 < 1 + p01 := by linarith
  have hq0 : 0 ≤ 1 + 25 * x / (1 + 14 * y) := by positivity
  have hq1 : 0 ≤ 1 + 6 * y / (1 + x) := by positivity
  have hp_ub : 1 + p01 / (2 * (1 + z)) ≤ 1 + (2 - x) / (2 * (1 + z)) := by
    have hdiv : p01 / (2 * (1 + z)) ≤ (2 - x) / (2 * (1 + z)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hr0' : 4 ≤ (1 + 25 * x / (1 + 14 * y)) * (1 + (2 - x) / (2 * (1 + z))) :=
    hr0.trans (mul_le_mul_of_nonneg_left hp_ub hq0)
  have hAlg0 : (1 + 14 * y) * (4 + x + 6 * z) ≤ 25 * x * (4 - x + 2 * z) := by
    have hm := mul_le_mul_of_nonneg_right hr0' (by positivity : 0 ≤ 2 * (1 + 14 * y) * (1 + z))
    have hEq :
        (1 + 25 * x / (1 + 14 * y)) * (1 + (2 - x) / (2 * (1 + z))) *
          (2 * (1 + 14 * y) * (1 + z)) =
        (1 + 14 * y + 25 * x) * (4 - x + 2 * z) := by
      field_simp; ring
    rw [hEq] at hm
    linarith
  have hz_ub : 1 + z / (1000 * (1 + p01)) ≤ 1 + z / 1000 := by
    have hdiv : z / (1000 * (1 + p01)) ≤ z / 1000 :=
      div_le_div_of_nonneg_left hz0 (by norm_num) (by linarith)
    linarith
  have hr1' : 4 ≤ (1 + 6 * y / (1 + x)) * (1 + z / 1000) :=
    hr1.trans (mul_le_mul_of_nonneg_left hz_ub hq1)
  have hAlg1 : 4000 * (1 + x) ≤ (1 + x + 6 * y) * (1000 + z) := by
    have hm := mul_le_mul_of_nonneg_right hr1' (by positivity : 0 ≤ 1000 * (1 + x))
    have hEq : (1 + 6 * y / (1 + x)) * (1 + z / 1000) * (1000 * (1 + x)) =
        (1 + x + 6 * y) * (1000 + z) := by
      field_simp
    rw [hEq] at hm
    linarith
  have h6y : (1 + x) * (3000 - z) ≤ 6 * y * (1000 + z) := by linarith
  have hElim :
      (3 * (1000 + z) + 7 * (1 + x) * (3000 - z)) * (4 + x + 6 * z) ≤
        75 * x * (1000 + z) * (4 - x + 2 * z) := by
    have h1 : 3 * (1000 + z) + 7 * (1 + x) * (3000 - z) ≤ 3 * (1000 + z) * (1 + 14 * y) := by
      linarith
    have h2 : (3 * (1000 + z) + 7 * (1 + x) * (3000 - z)) * (4 + x + 6 * z) ≤
        3 * (1000 + z) * (1 + 14 * y) * (4 + x + 6 * z) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : 3 * (1000 + z) * (1 + 14 * y) * (4 + x + 6 * z) ≤
        3 * (1000 + z) * (25 * x * (4 - x + 2 * z)) := by
      have hm := mul_le_mul_of_nonneg_left hAlg0 (by positivity : 0 ≤ 3 * (1000 + z))
      linarith
    have h4 : 3 * (1000 + z) * (25 * x * (4 - x + 2 * z)) =
        75 * x * (1000 + z) * (4 - x + 2 * z) := by ring
    linarith
  have hId :
      (3 * (1000 + z) + 7 * (1 + x) * (3000 - z)) * (4 + x + 6 * z) -
        75 * x * (1000 + z) * (4 - x + 2 * z) =
      96000 * (x - 1) ^ 2 + z * (143984 - 24332 * x + 68 * x ^ 2 - 24 * z - 192 * x * z) := by
    ring
  have hNonpos :
      96000 * (x - 1) ^ 2 +
        z * (143984 - 24332 * x + 68 * x ^ 2 - 24 * z - 192 * x * z) ≤ 0 := by
    linarith
  have hx_le2 : x ≤ 2 := by linarith
  have hz_le2 : z ≤ 2 := by linarith
  have hCoeff : 94504 ≤ 143984 - 24332 * x + 68 * x ^ 2 - 24 * z - 192 * x * z := by
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hxz : x * z ≤ 4 := by nlinarith
    nlinarith
  have hz_term : 94504 * z ≤ z * (143984 - 24332 * x + 68 * x ^ 2 - 24 * z - 192 * x * z) := by
    nlinarith
  have hSum0 : 96000 * (x - 1) ^ 2 + 94504 * z ≤ 0 := by linarith
  have hx1 : x = 1 := by
    have hsq : (x - 1) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq]
  have hz0' : z = 0 := by
    have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
    linarith
  subst hx1; subst hz0'
  have hy_ge : 1 ≤ y := by nlinarith
  have hy_le : y ≤ 1 := by nlinarith
  have hy1 : y = 1 := le_antisymm hy_le hy_ge
  subst hy1
  have hp_le : p01 ≤ 1 := by linarith
  have hp_ge : 1 ≤ p01 := by
    norm_num at hr0
    linarith
  exact ⟨rfl, le_antisymm hp_le hp_ge, rfl, rfl⟩

/-- Binary witness allocation `(x, p01, y, z) = (1, 1, 1, 0)` achieving the binary optimum. -/
noncomputable def prop2BinaryWitnessPower (net : MecNetwork) : net.PowerAlloc :=
  fun i _ n ↦ if i.1 = 0 then 1 else if n.1 = 0 then 1 else 0

/-- Definitional characterization of `prop2BinaryWitnessPower`. -/
theorem prop2BinaryWitnessPower_def (net : MecNetwork) :
    prop2BinaryWitnessPower net =
      fun i _ n ↦ if i.1 = 0 then 1 else if n.1 = 0 then 1 else 0 := by
  unfold prop2BinaryWitnessPower; rfl

/-- Evaluation formula for `prop2BinaryWitnessPower`. -/
@[simp]
theorem prop2BinaryWitnessPower_apply (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    prop2BinaryWitnessPower net i j n =
      if i.1 = 0 then 1 else if n.1 = 0 then 1 else 0 := by
  unfold prop2BinaryWitnessPower; rfl

/-- Binary all-offloading witness `s = (1, 1)`. -/
noncomputable def prop2BinaryWitnessOffload (net : MecNetwork) : net.OffloadDec :=
  fun _ _ ↦ 1

/-- Definitional characterization of `prop2BinaryWitnessOffload`. -/
theorem prop2BinaryWitnessOffload_def (net : MecNetwork) :
    prop2BinaryWitnessOffload net = fun _ _ ↦ 1 := by
  unfold prop2BinaryWitnessOffload; rfl

/-- Evaluation formula for `prop2BinaryWitnessOffload`. -/
@[simp]
theorem prop2BinaryWitnessOffload_apply (net : MecNetwork) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) :
    prop2BinaryWitnessOffload net i j = 1 := by
  unfold prop2BinaryWitnessOffload; rfl

/-- `(prop2BinaryWitnessPower net, prop2BinaryWitnessOffload net)` is feasible for
`IsBinaryReformFeasible` on `prop2ScaledNet`. -/
theorem prop2ScaledNet_binaryWitness_feasible {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.IsBinaryReformFeasible (prop2AllOneAlloc net) (prop2BinaryWitnessPower net)
      (prop2BinaryWitnessOffload net) := by
  intro net
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  rw [MecNetwork.isBinaryReformFeasible_iff_isBinary]
  refine ⟨?_, ?_, ?_, ?_, fun _ _ ↦ isBinary_one⟩
  · intro i j n; rw [prop2BinaryWitnessPower_apply]; split_ifs <;> norm_num
  · intro i j
    rw [sum_fin_two hns, prop2ScaledNet_maxTxPower]
    rcases prop2Net_cell_cases hη hpc hlf i with rfl | rfl
    · simp [idxC0_val]; norm_num
    · simp [idxC1_val]
  · intro i j
    rw [prop2ScaledNet_minNormRate]
    simp only [prop2BinaryWitnessOffload_apply, one_mul]
    rcases prop2Net_cell_cases hη hpc hlf i with hieq | hieq <;> subst hieq
    · have hjeq : j = idxU0 hη hpc hlf := prop2Net_user_unique hη hpc hlf _ _ _
      subst hjeq
      rw [prop2Net_transNormRate_0 hη hpc hlf]
      simp only [prop2BinaryWitnessPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      have hlog : Real.logb 2 (1 + 25 * 1 / (1 + 14 * 1)) +
          Real.logb 2 (1 + 1 / (2 * (1 + 0))) = 2 := by
        rw [← Real.logb_mul (by norm_num) (by norm_num)]
        have h4 : (1 + 25 * (1 : ℝ) / (1 + 14 * 1)) * (1 + 1 / (2 * (1 + 0))) = 4 := by
          norm_num
        rw [h4, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
        simp
      linarith
    · have hjeq : j = idxU1 hη hpc hlf := prop2Net_user_unique hη hpc hlf _ _ _
      subst hjeq
      rw [prop2Net_transNormRate_1 hη hpc hlf]
      simp only [prop2BinaryWitnessPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      have hlog : Real.logb 2 (1 + 6 * 1 / (1 + 1)) +
          Real.logb 2 (1 + 0 / (1000 * (1 + 1))) = 2 := by
        have h4 : (1 + 6 * (1 : ℝ) / (1 + 1)) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, Real.logb_pow]; simp
      linarith
  · intro i
    have hnui : net.numUsers i = 1 := prop2ScaledNet_numUsers hη hpc hlf i
    rw [sum_fin_one hnui, prop2ScaledNet_maxProcRate]
    rcases prop2Net_cell_cases hη hpc hlf i with hieq | hieq <;> subst hieq
    · have hu : (⟨0, by omega⟩ : Fin (net.numUsers _)) = idxU0 hη hpc hlf :=
        prop2Net_user_unique hη hpc hlf _ _ _
      rw [hu, prop2Net_transNormRate_0 hη hpc hlf]
      simp only [prop2BinaryWitnessPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      have h4 : (1 + 25 * (1 : ℝ) / (1 + 14 * 1)) * (1 + 1 / (2 * (1 + 0))) = 4 := by norm_num
      rw [← Real.logb_mul (by norm_num) (by norm_num), h4,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
      norm_num
    · have hu : (⟨0, by omega⟩ : Fin (net.numUsers _)) = idxU1 hη hpc hlf :=
        prop2Net_user_unique hη hpc hlf _ _ _
      rw [hu, prop2Net_transNormRate_1 hη hpc hlf]
      simp only [prop2BinaryWitnessPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      have h4 : (1 + 6 * (1 : ℝ) / (1 + 1)) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, Real.logb_pow]; norm_num

/-- Simplified total power of the binary witness equals `3`. -/
theorem prop2ScaledNet_binaryWitness_simplePower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.simpleTotalPower (prop2AllOneAlloc net) (prop2BinaryWitnessPower net)
      (prop2BinaryWitnessOffload net) = 3 := by
  intro net
  rw [prop2Net_simpleTotalPower_eval hη hpc hlf]
  simp [idxC0_val, idxC1_val, idxN0_val, idxN1_val]
  norm_num

/-- Full total power of the binary witness equals `3 / η + 2 * pc`. -/
theorem prop2ScaledNet_binaryWitness_reformPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.reformTotalPower (prop2AllOneAlloc net) (prop2BinaryWitnessPower net)
      (prop2BinaryWitnessOffload net) = 3 / η + 2 * pc := by
  intro net
  rw [prop2Net_reformTotalPower_eval hη hpc hlf]
  simp [idxC0_val, idxC1_val, idxN0_val, idxN1_val]
  ring

/-- On `prop2ScaledNet`, any binary-feasible schedule with some `s_{i,j} = 0` incurs both
`simpleTotalPower ≥ 4 * lf` and `reformTotalPower ≥ 4 * lf`. -/
theorem prop2ScaledNet_binary_local_lb {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    {pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc}
    {s : (prop2ScaledNet η pc lf hη hpc hlf).OffloadDec}
    (hfeas : (prop2ScaledNet η pc lf hη hpc hlf).IsBinaryReformFeasible
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s)
    (hloc : ∃ i j, s i j = 0) :
    4 * lf ≤ (prop2ScaledNet η pc lf hη hpc hlf).simpleTotalPower
        (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s ∧
      4 * lf ≤ (prop2ScaledNet η pc lf hη hpc hlf).reformTotalPower
        (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s := by
  rw [MecNetwork.isBinaryReformFeasible_iff_isBinary] at hfeas
  rcases hfeas with ⟨hp, _, _, _, hsbin⟩
  have h0 := hp (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf)
  have h1 := hp (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf)
  have h2 := hp (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf)
  have h3 := hp (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf)
  have hs0_nn := (hsbin (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)).nonneg
  have hs1_nn := (hsbin (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)).nonneg
  have hs0_le := (hsbin (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)).le_one
  have hs1_le := (hsbin (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)).le_one
  have hinv : 0 ≤ 1 / η := one_div_nonneg.mpr hη.le
  rcases hloc with ⟨i, j, hij⟩
  have hzero : s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) = 0 ∨
      s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) = 0 := by
    rcases prop2Net_cell_cases hη hpc hlf i with h | h <;> subst h
    · rw [prop2Net_user_unique hη hpc hlf _ j (idxU0 hη hpc hlf)] at hij; exact Or.inl hij
    · rw [prop2Net_user_unique hη hpc hlf _ j (idxU1 hη hpc hlf)] at hij; exact Or.inr hij
  rw [prop2Net_simpleTotalPower_eval hη hpc hlf, prop2Net_reformTotalPower_eval hη hpc hlf]
  have hp_sum : 0 ≤ (1 / η) * (pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf) +
      pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf) +
      pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf) +
      pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf)) :=
    mul_nonneg hinv (by linarith)
  have hpc_nn : 0 ≤ (s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) +
      s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) * pc := mul_nonneg (by linarith) hpc
  have hl0 : 0 ≤ (1 - s (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)) * (4 * lf) :=
    mul_nonneg (by linarith) (by linarith)
  have hl1 : 0 ≤ (1 - s (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) * (4 * lf) :=
    mul_nonneg (by linarith) (by linarith)
  rcases hzero with hs0 | hs1
  · rw [hs0] at hpc_nn ⊢; constructor <;> linarith
  · rw [hs1] at hpc_nn ⊢; constructor <;> linarith

/-- Every binary-feasible schedule on `prop2ScaledNet` either executes at least one user locally
(incurring power `≥ 4 * lf`) or offloads both users uniquely at `(1, 1, 1, 0)` (incurring
`simpleTotalPower = 3` and `reformTotalPower = 3 / η + 2 * pc`). -/
theorem prop2ScaledNet_binaryFeasible_lower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (hlf : 0 ≤ lf) {pTilde : (prop2ScaledNet η pc lf hη hpc hlf).PowerAlloc}
    {s : (prop2ScaledNet η pc lf hη hpc hlf).OffloadDec}
    (hfeas : (prop2ScaledNet η pc lf hη hpc hlf).IsBinaryReformFeasible
      (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s) :
    min (4 * lf) 3 ≤ (prop2ScaledNet η pc lf hη hpc hlf).simpleTotalPower
        (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s ∧
      min (4 * lf) (3 / η + 2 * pc) ≤ (prop2ScaledNet η pc lf hη hpc hlf).reformTotalPower
        (prop2AllOneAlloc (prop2ScaledNet η pc lf hη hpc hlf)) pTilde s := by
  let net := prop2ScaledNet η pc lf hη hpc hlf
  have hfeas' := hfeas
  rw [MecNetwork.isBinaryReformFeasible_iff_isBinary] at hfeas'
  rcases hfeas' with ⟨hp, hc1, hc2, _, hsbin⟩
  rcases (isBinary_iff _).mp (hsbin (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)) with hs00 | hs01
  · obtain ⟨hs, hr⟩ := prop2ScaledNet_binary_local_lb hη hpc hlf hfeas ⟨_, _, hs00⟩
    exact ⟨(min_le_left _ _).trans hs, (min_le_left _ _).trans hr⟩
  rcases (isBinary_iff _).mp (hsbin (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)) with hs10 | hs11
  · obtain ⟨hs, hr⟩ := prop2ScaledNet_binary_local_lb hη hpc hlf hfeas ⟨_, _, hs10⟩
    exact ⟨(min_le_left _ _).trans hs, (min_le_left _ _).trans hr⟩
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  let x := pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN0 hη hpc hlf)
  let p01 := pTilde (idxC0 hη hpc hlf) (idxU0 hη hpc hlf) (idxN1 hη hpc hlf)
  let y := pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN0 hη hpc hlf)
  let z := pTilde (idxC1 hη hpc hlf) (idxU1 hη hpc hlf) (idxN1 hη hpc hlf)
  have hx0 : 0 ≤ x := hp _ _ _
  have hp010 : 0 ≤ p01 := hp _ _ _
  have hy0 : 0 ≤ y := hp _ _ _
  have hz0 : 0 ≤ z := hp _ _ _
  have hc10 : x + p01 ≤ 2 := by
    have h := hc1 (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)
    rw [sum_fin_two hns, prop2ScaledNet_maxTxPower, hs01] at h
    simpa [x, p01, idxN0, idxN1] using h
  have hc11 : y + z ≤ 2 := by
    have h := hc1 (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)
    rw [sum_fin_two hns, prop2ScaledNet_maxTxPower, hs11] at h
    simpa [y, z, idxN0, idxN1] using h
  have hr0 : 4 ≤ (1 + 25 * x / (1 + 14 * y)) * (1 + p01 / (2 * (1 + z))) := by
    have h := hc2 (idxC0 hη hpc hlf) (idxU0 hη hpc hlf)
    rw [prop2ScaledNet_minNormRate, hs01, one_mul, prop2Net_transNormRate_0 hη hpc hlf] at h
    have ha : 0 < 1 + 25 * x / (1 + 14 * y) := by positivity
    have hb : 0 < 1 + p01 / (2 * (1 + z)) := by positivity
    rw [← Real.logb_mul ha.ne' hb.ne', Real.le_logb_iff_rpow_le (by norm_num) (mul_pos ha hb)] at h
    norm_num at h
    exact h
  have hr1 : 4 ≤ (1 + 6 * y / (1 + x)) * (1 + z / (1000 * (1 + p01))) := by
    have h := hc2 (idxC1 hη hpc hlf) (idxU1 hη hpc hlf)
    rw [prop2ScaledNet_minNormRate, hs11, one_mul, prop2Net_transNormRate_1 hη hpc hlf] at h
    have ha : 0 < 1 + 6 * y / (1 + x) := by positivity
    have hb : 0 < 1 + z / (1000 * (1 + p01)) := by positivity
    rw [← Real.logb_mul ha.ne' hb.ne', Real.le_logb_iff_rpow_le (by norm_num) (mul_pos ha hb)] at h
    norm_num at h
    exact h
  obtain ⟨hx1, hp1, hy1, hz1⟩ := prop2_binary_algebra
    hx0 hp010 hy0 hz0 hc10 hc11 hr0 hr1
  dsimp only [x, p01, y, z] at hx1 hp1 hy1 hz1
  have hsimp : net.simpleTotalPower (prop2AllOneAlloc net) pTilde s = 3 := by
    rw [prop2Net_simpleTotalPower_eval hη hpc hlf, hs01, hs11, hx1, hp1, hy1, hz1]; ring
  have href : net.reformTotalPower (prop2AllOneAlloc net) pTilde s = 3 / η + 2 * pc := by
    rw [prop2Net_reformTotalPower_eval hη hpc hlf, hs01, hs11, hx1, hp1, hy1, hz1]; ring
  exact ⟨(min_le_right _ _).trans hsimp.ge, (min_le_right _ _).trans href.ge⟩

/-- On `prop2CounterexampleNet`, the binary optimum `binaryOptVal` equals `3`. -/
theorem prop2CounterexampleNet_binaryOptVal {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    (prop2CounterexampleNet η pc hη hpc).binaryOptVal
      (prop2AllOneAlloc (prop2CounterexampleNet η pc hη hpc)) = 3 := by
  rw [prop2CounterexampleNet_def, MecNetwork.binaryOptVal_def]
  refine le_antisymm ?_ ?_
  · have hbdd := (prop2ScaledNet η pc 25 hη hpc (by norm_num)).binarySet_bddBelow
      (prop2AllOneAlloc_nonneg _)
    have hmem : (3 : ℝ) ∈ {v | ∃ pTilde s,
        (prop2ScaledNet η pc 25 hη hpc (by norm_num)).IsBinaryReformFeasible
          (prop2AllOneAlloc (prop2ScaledNet η pc 25 hη hpc (by norm_num))) pTilde s ∧
          v = (prop2ScaledNet η pc 25 hη hpc (by norm_num)).simpleTotalPower
            (prop2AllOneAlloc (prop2ScaledNet η pc 25 hη hpc (by norm_num))) pTilde s} :=
      ⟨_, _, prop2ScaledNet_binaryWitness_feasible hη hpc (by norm_num),
        (prop2ScaledNet_binaryWitness_simplePower hη hpc (by norm_num)).symm⟩
    exact csInf_le hbdd hmem
  · refine le_csInf ⟨_, _, _, prop2ScaledNet_binaryWitness_feasible hη hpc (by norm_num), rfl⟩ ?_
    rintro v ⟨pTilde, s, hfeas, rfl⟩
    have hlb := (prop2ScaledNet_binaryFeasible_lower hη hpc (by norm_num) hfeas).1
    have hmin : min ((4 : ℝ) * 25) 3 = 3 := by norm_num
    linarith

/-- On `prop2ScaledNet` with `3 / η + 2 * pc ≤ 4 * lf`, the binary optimum of `reformTotalPower`
equals `3 / η + 2 * pc`. -/
theorem prop2ScaledNet_reformOptVal {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (hcap : 3 / η + 2 * pc ≤ 4 * lf) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    sInf {v | ∃ pTilde s, net.IsBinaryReformFeasible (prop2AllOneAlloc net) pTilde s ∧
        v = net.reformTotalPower (prop2AllOneAlloc net) pTilde s} =
      3 / η + 2 * pc := by
  intro net
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩
      ⟨_, _, prop2ScaledNet_binaryWitness_feasible hη hpc hlf,
        (prop2ScaledNet_binaryWitness_reformPower hη hpc hlf).symm⟩
    rintro v ⟨pTilde, s, hfeas, rfl⟩
    rw [MecNetwork.isBinaryReformFeasible_def, MecNetwork.isContinuousRelaxFeasible_def] at hfeas
    exact net.reformTotalPower_nonneg
      (prop2AllOneAlloc_nonneg _) hfeas.1.1
      (fun i j ↦ (hfeas.1.2.2.2.2 i j).1) (fun i j ↦ (hfeas.1.2.2.2.2 i j).2)
  · refine le_csInf ⟨_, _, _, prop2ScaledNet_binaryWitness_feasible hη hpc hlf, rfl⟩ ?_
    rintro v ⟨pTilde, s, hfeas, rfl⟩
    have hlb := (prop2ScaledNet_binaryFeasible_lower hη hpc hlf hfeas).2
    have hmin : min (4 * lf) (3 / η + 2 * pc) = 3 / η + 2 * pc := min_eq_right hcap
    linarith

/-! ### Fractional Family Beating Binary Optimum for Every `λ ∈ ℝ` -/

/-- Fractional power allocation parameterized by `t ∈ (0, 1 / 10]`. -/
noncomputable def prop2FracPower (net : MecNetwork) (t : ℝ) : net.PowerAlloc :=
  fun i _ n ↦
    if i.1 = 0 then (if n.1 = 0 then 1 - t else 1 + t - 2 * t ^ 2)
    else (if n.1 = 0 then 1 - t / 2 else 0)

/-- Definitional characterization of `prop2FracPower`. -/
theorem prop2FracPower_def (net : MecNetwork) (t : ℝ) :
    prop2FracPower net t = fun i _ n ↦
      if i.1 = 0 then (if n.1 = 0 then 1 - t else 1 + t - 2 * t ^ 2)
      else (if n.1 = 0 then 1 - t / 2 else 0) := by
  unfold prop2FracPower; rfl

/-- Evaluation formula for `prop2FracPower`. -/
@[simp]
theorem prop2FracPower_apply (net : MecNetwork) (t : ℝ) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    prop2FracPower net t i j n =
      if i.1 = 0 then (if n.1 = 0 then 1 - t else 1 + t - 2 * t ^ 2)
      else (if n.1 = 0 then 1 - t / 2 else 0) := by
  unfold prop2FracPower; rfl

/-- Fractional offloading decision `(1 - t², 1)` parameterized by `t ∈ (0, 1 / 10]`. -/
noncomputable def prop2FracOffload (net : MecNetwork) (t : ℝ) : net.OffloadDec :=
  fun i _ ↦ if i.1 = 0 then 1 - t ^ 2 else 1

/-- Definitional characterization of `prop2FracOffload`. -/
theorem prop2FracOffload_def (net : MecNetwork) (t : ℝ) :
    prop2FracOffload net t = fun i _ ↦ if i.1 = 0 then 1 - t ^ 2 else 1 := by
  unfold prop2FracOffload; rfl

/-- Evaluation formula for `prop2FracOffload`. -/
@[simp]
theorem prop2FracOffload_apply (net : MecNetwork) (t : ℝ) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) :
    prop2FracOffload net t i j = if i.1 = 0 then 1 - t ^ 2 else 1 := by
  unfold prop2FracOffload; rfl

private lemma prop2_frac_cell0_rate {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) :
    2 * (1 - t ^ 2) ≤
      Real.logb 2 (1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2))) +
        Real.logb 2 (1 + (1 + t - 2 * t ^ 2) / 2) := by
  have hu : 0 < 1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2)) := by
    have : 0 < 1 + 14 * (1 - t / 2) := by linarith
    have : 0 ≤ 25 * (1 - t) := by linarith
    positivity
  have hv : 0 < 1 + (1 + t - 2 * t ^ 2) / 2 := by
    have : 0 ≤ 1 + t - 2 * t ^ 2 := by nlinarith
    linarith
  rw [← Real.logb_mul hu.ne' hv.ne', Real.le_logb_iff_rpow_le (by norm_num) (mul_pos hu hv)]
  have huv : (1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2))) * (1 + (1 + t - 2 * t ^ 2) / 2) =
      (40 - 32 * t) * (3 + t - 2 * t ^ 2) / (2 * (15 - 7 * t)) := by
    have hd : 1 + 14 * (1 - t / 2) = 15 - 7 * t := by ring
    have hne : 15 - 7 * t ≠ 0 := by linarith
    have hA : 1 + 25 * (1 - t) / (15 - 7 * t) = (40 - 32 * t) / (15 - 7 * t) := by
      rw [one_add_div hne]; ring
    have hB : 1 + (1 + t - 2 * t ^ 2) / 2 = (3 + t - 2 * t ^ 2) / 2 := by ring
    rw [hd, hA, hB, div_mul_div_comm]
    ring
  rw [huv]
  have hrpow : (2 : ℝ) ^ (2 * (1 - t ^ 2)) = 4 / Real.exp (2 * t ^ 2 * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hexp : Real.log 2 * (2 * (1 - t ^ 2)) =
        (Real.log 2 + Real.log 2) - 2 * t ^ 2 * Real.log 2 := by ring
    rw [hexp, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num)]
    ring
  have hexp_lb : 1 + (69 / 50 : ℝ) * t ^ 2 ≤ Real.exp (2 * t ^ 2 * Real.log 2) := by
    have hlog2 := Real.log_two_gt_d9
    have hlin : (69 / 50 : ℝ) * t ^ 2 ≤ 2 * t ^ 2 * Real.log 2 := by
      nlinarith [sq_nonneg t]
    linarith [Real.add_one_le_exp (2 * t ^ 2 * Real.log 2)]
  have hden_pos : 0 < 1 + (69 / 50 : ℝ) * t ^ 2 := by positivity
  have hstep1 : 4 / Real.exp (2 * t ^ 2 * Real.log 2) ≤ 4 / (1 + (69 / 50 : ℝ) * t ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) hden_pos hexp_lb
  have hstep2 : 4 / (1 + (69 / 50 : ℝ) * t ^ 2) ≤
      (40 - 32 * t) * (3 + t - 2 * t ^ 2) / (2 * (15 - 7 * t)) := by
    rw [div_le_div_iff₀ hden_pos (by linarith)]
    have hpoly :
        (40 - 32 * t) * (3 + t - 2 * t ^ 2) * (1 + (69 / 50 : ℝ) * t ^ 2) -
          4 * (2 * (15 - 7 * t)) =
        t ^ 2 * (1340 / 25 - 332 / 25 * t - 3864 / 25 * t ^ 2 + 2208 / 25 * t ^ 3) := by
      ring
    have hinner : 0 ≤ 1340 / 25 - 332 / 25 * t - 3864 / 25 * t ^ 2 + 2208 / 25 * t ^ 3 := by
      have hcub : 0 ≤ 2208 / 25 * t ^ 3 := by positivity
      have ht2 : t ^ 2 ≤ 1 / 100 := by nlinarith
      nlinarith
    have hmul : 0 ≤ t ^ 2 * (1340 / 25 - 332 / 25 * t - 3864 / 25 * t ^ 2 + 2208 / 25 * t ^ 3) :=
      mul_nonneg (sq_nonneg t) hinner
    linarith
  rw [hrpow]
  exact hstep1.trans hstep2

private lemma prop2_frac_cell1_rate {t : ℝ} (ht1 : t ≤ 1 / 10) :
    Real.logb 2 (1 + 6 * (1 - t / 2) / (1 + (1 - t))) +
        Real.logb 2 (1 + 0 / (1000 * (1 + (1 + t - 2 * t ^ 2)))) = 2 := by
  have hfrac : 1 + 6 * (1 - t / 2) / (1 + (1 - t)) = 4 := by
    have hne : 1 + (1 - t) ≠ 0 := by linarith
    have hnum : 6 * (1 - t / 2) = 3 * (1 + (1 - t)) := by ring
    rw [hnum, mul_div_cancel_right₀ 3 hne]; norm_num
  rw [hfrac, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
  norm_num

/-- For every `t ∈ (0, 1 / 10]`, `(prop2FracPower net t, prop2FracOffload net t)` is feasible
for the continuous relaxation `IsContinuousRelaxFeasible` on `prop2ScaledNet`. -/
theorem prop2ScaledNet_frac_feasible {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 10) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.IsContinuousRelaxFeasible (prop2AllOneAlloc net) (prop2FracPower net t)
      (prop2FracOffload net t) := by
  intro net
  have hns : net.numSubchannels = 2 := prop2ScaledNet_numSubchannels hη hpc hlf
  rw [MecNetwork.isContinuousRelaxFeasible_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j n
    rw [prop2FracPower_apply]
    split_ifs <;> nlinarith
  · intro i j
    rw [sum_fin_two hns, prop2ScaledNet_maxTxPower]
    rcases prop2Net_cell_cases hη hpc hlf i with rfl | rfl
    · simp only [prop2AllOneAlloc_apply, prop2FracPower_apply, prop2FracOffload_apply,
        idxC0_val, ↓reduceIte, one_ne_zero, one_mul]
      linarith
    · simp only [prop2AllOneAlloc_apply, prop2FracPower_apply, prop2FracOffload_apply,
        idxC1_val, one_ne_zero, ↓reduceIte, one_mul]
      linarith
  · intro i j
    rw [prop2ScaledNet_minNormRate]
    rcases prop2Net_cell_cases hη hpc hlf i with hieq | hieq <;> subst hieq
    · have hjeq : j = idxU0 hη hpc hlf := prop2Net_user_unique hη hpc hlf _ _ _
      subst hjeq
      rw [prop2Net_transNormRate_0 hη hpc hlf]
      simp only [prop2FracOffload_apply, prop2FracPower_apply, idxC0_val, idxC1_val,
        idxN0_val, idxN1_val, ↓reduceIte, one_ne_zero]
      linarith [prop2_frac_cell0_rate ht0 ht1]
    · have hjeq : j = idxU1 hη hpc hlf := prop2Net_user_unique hη hpc hlf _ _ _
      subst hjeq
      rw [prop2Net_transNormRate_1 hη hpc hlf]
      simp only [prop2FracOffload_apply, prop2FracPower_apply, idxC0_val, idxC1_val,
        idxN0_val, idxN1_val, ↓reduceIte, one_ne_zero]
      linarith [prop2_frac_cell1_rate ht1]
  · intro i
    have hnui : net.numUsers i = 1 := prop2ScaledNet_numUsers hη hpc hlf i
    rw [sum_fin_one hnui, prop2ScaledNet_maxProcRate]
    rcases prop2Net_cell_cases hη hpc hlf i with hieq | hieq <;> subst hieq
    · have hu : (⟨0, by omega⟩ : Fin (net.numUsers _)) = idxU0 hη hpc hlf :=
        prop2Net_user_unique hη hpc hlf _ _ _
      rw [hu, prop2Net_transNormRate_0 hη hpc hlf]
      simp only [prop2FracPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      have hl1 : Real.logb 2 (1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2))) ≤ 2 := by
        have hpos : 0 < 1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2)) := by
          have : 0 < 1 + 14 * (1 - t / 2) := by linarith
          have : 0 ≤ 25 * (1 - t) := by linarith
          positivity
        rw [Real.logb_le_iff_le_rpow (by norm_num) hpos]
        have hle : 1 + 25 * (1 - t) / (1 + 14 * (1 - t / 2)) ≤ 4 := by
          rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
          norm_num; nlinarith
        linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      have hl2 : Real.logb 2 (1 + (1 + t - 2 * t ^ 2) / 2) ≤ 2 := by
        have hpos : 0 < 1 + (1 + t - 2 * t ^ 2) / 2 := by nlinarith
        rw [Real.logb_le_iff_le_rpow (by norm_num) hpos]
        have hle : 1 + (1 + t - 2 * t ^ 2) / 2 ≤ 4 := by nlinarith
        linarith [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      linarith
    · have hu : (⟨0, by omega⟩ : Fin (net.numUsers _)) = idxU1 hη hpc hlf :=
        prop2Net_user_unique hη hpc hlf _ _ _
      rw [hu, prop2Net_transNormRate_1 hη hpc hlf]
      simp only [prop2FracPower_apply, idxC0_val, idxC1_val, idxN0_val, idxN1_val,
        ↓reduceIte, one_ne_zero]
      linarith [prop2_frac_cell1_rate ht1]
  · intro i j
    rw [prop2FracOffload_apply]
    split_ifs
    · constructor <;> nlinarith
    · exact ⟨zero_le_one, le_rfl⟩

/-- Simplified total power of `(prop2FracPower net t, prop2FracOffload net t)`. -/
theorem prop2ScaledNet_frac_simplePower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (t : ℝ) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.simpleTotalPower (prop2AllOneAlloc net) (prop2FracPower net t)
      (prop2FracOffload net t) = 3 - t / 2 + (4 * lf - 2) * t ^ 2 := by
  intro net
  rw [prop2Net_simpleTotalPower_eval hη hpc hlf]
  simp [idxC0_val, idxC1_val, idxN0_val, idxN1_val]
  ring

/-- Simplified total power of `(prop2FracPower net t, prop2FracOffload net t)` on
`prop2CounterexampleNet` equals `3 - t / 2 + 98 * t²`. -/
theorem prop2CounterexampleNet_frac_simplePower {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (t : ℝ) :
    let net := prop2CounterexampleNet η pc hη hpc
    net.simpleTotalPower (prop2AllOneAlloc net) (prop2FracPower net t)
      (prop2FracOffload net t) = 3 - t / 2 + 98 * t ^ 2 := by
  intro net
  dsimp only [net]
  rw [prop2CounterexampleNet_def, prop2ScaledNet_frac_simplePower]
  ring

/-- Full total power of `(prop2FracPower net t, prop2FracOffload net t)`. -/
theorem prop2ScaledNet_frac_reformPower {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (t : ℝ) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.reformTotalPower (prop2AllOneAlloc net) (prop2FracPower net t)
      (prop2FracOffload net t) =
      3 / η + 2 * pc - t / (2 * η) + (4 * lf - pc - 2 / η) * t ^ 2 := by
  intro net
  rw [prop2Net_reformTotalPower_eval hη hpc hlf]
  simp [idxC0_val, idxC1_val, idxN0_val, idxN1_val]
  ring

/-- Penalty sum of `prop2FracOffload net t` equals `t² * (1 - t²)`. -/
theorem prop2ScaledNet_frac_penaltySum {η pc lf : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) (hlf : 0 ≤ lf)
    (t : ℝ) :
    let net := prop2ScaledNet η pc lf hη hpc hlf
    net.penaltySum (prop2FracOffload net t) = t ^ 2 * (1 - t ^ 2) := by
  intro net
  rw [prop2Net_penaltySum_eval hη hpc hlf]
  simp [idxC0_val, idxC1_val]
  ring

private lemma prop2_lam_penalty_ub (lam t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lam * (t ^ 2 * (1 - t ^ 2)) ≤ max lam 0 * t ^ 2 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hpen_le : t ^ 2 * (1 - t ^ 2) ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  have hpen_nn : 0 ≤ t ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg t) (by linarith)
  have h1 : lam * (t ^ 2 * (1 - t ^ 2)) ≤ max lam 0 * (t ^ 2 * (1 - t ^ 2)) :=
    mul_le_mul_of_nonneg_right (le_max_left lam 0) hpen_nn
  have h2 : max lam 0 * (t ^ 2 * (1 - t ^ 2)) ≤ max lam 0 * t ^ 2 :=
    mul_le_mul_of_nonneg_left hpen_le (le_max_right lam 0)
  exact h1.trans h2

/-- Strict duality gap witness for `partialLagrangian` on `prop2CounterexampleNet` at every
`λ : ℝ`. -/
theorem prop2CounterexampleNet_dualValue_lt_binaryOptVal {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc)
    (lam : ℝ) :
    let net := prop2CounterexampleNet η pc hη hpc
    ∃ pTilde s,
      net.IsContinuousRelaxFeasible (prop2AllOneAlloc net) pTilde s ∧
      net.partialLagrangian (prop2AllOneAlloc net) pTilde s lam <
        net.binaryOptVal (prop2AllOneAlloc net) := by
  intro net
  dsimp only [net]
  rw [prop2CounterexampleNet_binaryOptVal]
  let C : ℝ := 98 + max lam 0 + 1
  have hC : 0 < C := by positivity
  let t : ℝ := min (1 / 10) (1 / (4 * C))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 / 10 := min_le_left _ _
  have htC : t ≤ 1 / (4 * C) := min_le_right _ _
  refine ⟨prop2FracPower (prop2CounterexampleNet η pc hη hpc) t,
    prop2FracOffload (prop2CounterexampleNet η pc hη hpc) t, ?_, ?_⟩
  · rw [prop2CounterexampleNet_def]
    exact prop2ScaledNet_frac_feasible hη hpc (by norm_num) ht0 ht1
  · rw [prop2CounterexampleNet_def, MecNetwork.partialLagrangian_apply,
      prop2ScaledNet_frac_simplePower, prop2ScaledNet_frac_penaltySum]
    have hlam_ub := prop2_lam_penalty_ub lam t ht0.le (by linarith)
    have hquad : (98 + max lam 0) * t ^ 2 < t / 4 := by
      have hC_mul : C * t ≤ 1 / 4 := by
        calc C * t ≤ C * (1 / (4 * C)) := mul_le_mul_of_nonneg_left htC hC.le
          _ = 1 / 4 := by field_simp
      have hlt : (98 + max lam 0) * t < C * t := mul_lt_mul_of_pos_right (by linarith) ht0
      nlinarith
    have hsum_quad :
        (4 * (25 : ℝ) - 2) * t ^ 2 + max lam 0 * t ^ 2 = (98 + max lam 0) * t ^ 2 := by
      ring
    linarith

/-! ### Public Refutations of Proposition 2 (`MCCFinalTMC_WithoutColor.tex:983`) -/

/-- **Refutation of Proposition 2 for `partialLagrangian`**:
There exist a strictly positive `MecNetwork` (all scalar parameters and channel/interference gains
`> 0`) and a binary OFDMA allocation `a` such that for EVERY penalty weight `λ : ℝ`,
`net.dualValue a λ < net.binaryOptVal a`, and NO `λ : ℝ` admits a continuous-relaxation
minimizer of `partialLagrangian` that is binary-feasible or attains `binaryOptVal`. -/
theorem prop2_exact_penalty_false :
    ∃ (net : MecNetwork) (a : net.ChannelAlloc),
      (0 < net.numCells ∧ (∀ i, 0 < net.numUsers i) ∧ 0 < net.numSubchannels) ∧
      (0 < net.circuitPower ∧ 0 < net.maxTxPower ∧ (∀ i, 0 < net.maxProcRate i) ∧
        0 < net.powerExponent) ∧
      (∀ i j, 0 < net.localFactor i j ∧ 0 < net.localPower i j) ∧
      (∀ i j n, 0 < net.channelGain i j n) ∧
      (∀ k m i n, 0 < net.interfGain k m i n) ∧
      (∀ i j n, IsBinary (a i j n)) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
      (∀ lam : ℝ, net.dualValue a lam < net.binaryOptVal a) ∧
      (∀ (lam : ℝ) (pTilde : net.PowerAlloc) (s : net.OffloadDec),
        net.IsContinuousRelaxFeasible a pTilde s →
        (∀ pTilde' s', net.IsContinuousRelaxFeasible a pTilde' s' →
          net.partialLagrangian a pTilde s lam ≤ net.partialLagrangian a pTilde' s' lam) →
        ¬ net.IsBinaryReformFeasible a pTilde s ∧
          net.partialLagrangian a pTilde s lam < net.binaryOptVal a) := by
  let net := prop2CounterexampleNet 1 1 one_pos zero_le_one
  let a := prop2AllOneAlloc net
  refine ⟨net, a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [prop2CounterexampleNet_numCells]; decide
    · rw [prop2CounterexampleNet_numUsers]; decide
    · rw [prop2CounterexampleNet_numSubchannels]; decide
  · refine ⟨?_, ?_, fun i ↦ ?_, ?_⟩
    · dsimp only [net]
      rw [prop2CounterexampleNet_def, prop2ScaledNet_circuitPower]; exact one_pos
    · dsimp only [net]; rw [prop2CounterexampleNet_def, prop2ScaledNet_maxTxPower]; norm_num
    · dsimp only [net]; unfold prop2CounterexampleNet prop2ScaledNet; norm_num
    · dsimp only [net]; rw [prop2CounterexampleNet_def, prop2ScaledNet_powerExponent]; norm_num
  · intro i j
    refine ⟨?_, ?_⟩
    · dsimp only [net]; unfold prop2CounterexampleNet prop2ScaledNet; norm_num
    · rw [prop2CounterexampleNet_localPower]; norm_num
  · exact prop2CounterexampleNet_channelGain_pos one_pos zero_le_one
  · exact prop2CounterexampleNet_interfGain_pos one_pos zero_le_one
  · exact prop2AllOneAlloc_isBinary net
  · dsimp only [net, a]; unfold prop2CounterexampleNet
    exact prop2ScaledNet_allOneAlloc_sum_le_one one_pos zero_le_one (by norm_num)
  · intro lam
    obtain ⟨pTilde, s, hfeas, hlt⟩ :=
      prop2CounterexampleNet_dualValue_lt_binaryOptVal one_pos zero_le_one lam
    exact (net.dualValue_le_partialLagrangian
      (prop2AllOneAlloc_nonneg net) hfeas lam).trans_lt hlt
  · intro lam pTilde s hfeas hmin
    obtain ⟨pTilde', s', hfeas', hlt'⟩ :=
      prop2CounterexampleNet_dualValue_lt_binaryOptVal one_pos zero_le_one lam
    have hlt_min : net.partialLagrangian a pTilde s lam < net.binaryOptVal a :=
      (hmin pTilde' s' hfeas').trans_lt hlt'
    refine ⟨fun hbr ↦ ?_, hlt_min⟩
    have hcr := hbr
    rw [MecNetwork.isBinaryReformFeasible_def, MecNetwork.isContinuousRelaxFeasible_def] at hbr
    have hpen0 : net.penaltySum s = 0 :=
      le_antisymm hbr.2 (net.penaltySum_nonneg hbr.1.2.2.2.2)
    have hlb : net.binaryOptVal a ≤ net.partialLagrangian a pTilde s lam := by
      rw [MecNetwork.partialLagrangian_apply, hpen0, mul_zero, add_zero]
      exact net.binaryOptVal_le_simpleTotalPower (prop2AllOneAlloc_nonneg net) hcr
    linarith

/-- **Refutation of Proposition 2 for `partialLagrangianFull`**:
For arbitrary amplifier efficiency `η > 0` (in particular `0 < η ≤ 1`) and circuit power
`pc ≥ 0`, there exist a `MecNetwork` (with `ampEfficiency = η`, `circuitPower = pc`, and all
remaining parameters and channel/interference gains strictly positive) and a binary OFDMA
allocation `a` such that for EVERY `λ : ℝ`, the continuous-relaxation infimum of
`partialLagrangianFull` is strictly smaller than the binary-constrained infimum of
`reformTotalPower`, and no continuous-relaxation minimizer at any `λ` is binary-feasible. -/
theorem prop2_exact_penalty_full_false {η pc : ℝ} (hη : 0 < η) (hpc : 0 ≤ pc) :
    ∃ (net : MecNetwork) (a : net.ChannelAlloc),
      net.ampEfficiency = η ∧
      net.circuitPower = pc ∧
      (0 < net.numCells ∧ (∀ i, 0 < net.numUsers i) ∧ 0 < net.numSubchannels) ∧
      (0 < net.maxTxPower ∧ (∀ i, 0 < net.maxProcRate i) ∧ 0 < net.powerExponent) ∧
      (∀ i j, 0 < net.localFactor i j ∧ 0 < net.localPower i j) ∧
      (∀ i j n, 0 < net.channelGain i j n) ∧
      (∀ k m i n, 0 < net.interfGain k m i n) ∧
      (∀ i j n, IsBinary (a i j n)) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), a i j n ≤ 1) ∧
      (∀ lam : ℝ,
        sInf {v | ∃ pTilde s, net.IsContinuousRelaxFeasible a pTilde s ∧
          v = net.partialLagrangianFull a pTilde s lam} <
        sInf {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
          v = net.reformTotalPower a pTilde s}) ∧
      (∀ (lam : ℝ) (pTilde : net.PowerAlloc) (s : net.OffloadDec),
        net.IsContinuousRelaxFeasible a pTilde s →
        (∀ pTilde' s', net.IsContinuousRelaxFeasible a pTilde' s' →
          net.partialLagrangianFull a pTilde s lam ≤
            net.partialLagrangianFull a pTilde' s' lam) →
        ¬ net.IsBinaryReformFeasible a pTilde s ∧
          net.partialLagrangianFull a pTilde s lam <
            sInf {v | ∃ pTilde' s', net.IsBinaryReformFeasible a pTilde' s' ∧
              v = net.reformTotalPower a pTilde' s'}) := by
  let lf : ℝ := 25 + 3 / η + 2 * pc
  have hlf : 0 ≤ lf := by positivity
  have hcap : 3 / η + 2 * pc ≤ 4 * lf := by
    dsimp [lf]
    have : 0 ≤ 3 / η := by positivity
    linarith
  let net := prop2ScaledNet η pc lf hη hpc hlf
  let a := prop2AllOneAlloc net
  have hopt : sInf {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
      v = net.reformTotalPower a pTilde s} = 3 / η + 2 * pc :=
    prop2ScaledNet_reformOptVal hη hpc hlf hcap
  have hdual_bdd : ∀ lam : ℝ,
      BddBelow {v | ∃ pTilde s, net.IsContinuousRelaxFeasible a pTilde s ∧
        v = net.partialLagrangianFull a pTilde s lam} := by
    intro lam
    refine ⟨min 0 (lam * ∑ i : Fin net.numCells, (net.numUsers i : ℝ)), ?_⟩
    rintro v ⟨pTilde, s, hfeas, rfl⟩
    rw [MecNetwork.isContinuousRelaxFeasible_def] at hfeas
    have hpow : 0 ≤ net.reformTotalPower a pTilde s :=
      net.reformTotalPower_nonneg (prop2AllOneAlloc_nonneg net)
        hfeas.1 (fun i j ↦ (hfeas.2.2.2.2 i j).1) (fun i j ↦ (hfeas.2.2.2.2 i j).2)
    have hpen0 := net.penaltySum_nonneg hfeas.2.2.2.2
    have hpen1 := net.penaltySum_le_numUsers hfeas.2.2.2.2
    rw [MecNetwork.partialLagrangianFull_apply]
    by_cases hlam : 0 ≤ lam
    · exact (min_le_left _ _).trans (add_nonneg hpow (mul_nonneg hlam hpen0))
    · have hle : lam ≤ 0 := le_of_not_ge hlam
      exact (min_le_right _ _).trans
        (le_add_of_nonneg_of_le hpow (mul_le_mul_of_nonpos_left hpen1 hle))
  have hbin_bdd : BddBelow {v | ∃ pTilde s, net.IsBinaryReformFeasible a pTilde s ∧
      v = net.reformTotalPower a pTilde s} := by
    refine ⟨0, ?_⟩
    rintro v ⟨pTilde, s, hfeas, rfl⟩
    rw [MecNetwork.isBinaryReformFeasible_def, MecNetwork.isContinuousRelaxFeasible_def] at hfeas
    exact net.reformTotalPower_nonneg
      (prop2AllOneAlloc_nonneg net) hfeas.1.1
      (fun i j ↦ (hfeas.1.2.2.2.2 i j).1) (fun i j ↦ (hfeas.1.2.2.2.2 i j).2)
  have hgap : ∀ lam : ℝ, ∃ pTilde s,
      net.IsContinuousRelaxFeasible a pTilde s ∧
      net.partialLagrangianFull a pTilde s lam < 3 / η + 2 * pc := by
    intro lam
    let C : ℝ := 4 * lf + max lam 0 + 1
    have hC : 0 < C := by positivity
    let t : ℝ := min (1 / 10) (1 / (4 * η * C))
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have ht1 : t ≤ 1 / 10 := min_le_left _ _
    have htC : t ≤ 1 / (4 * η * C) := min_le_right _ _
    refine ⟨prop2FracPower net t, prop2FracOffload net t,
      prop2ScaledNet_frac_feasible hη hpc hlf ht0 ht1, ?_⟩
    rw [MecNetwork.partialLagrangianFull_apply, prop2ScaledNet_frac_reformPower,
      prop2ScaledNet_frac_penaltySum]
    have hlam_ub := prop2_lam_penalty_ub lam t ht0.le (by linarith)
    have hquad_le : (4 * lf - pc - 2 / η) * t ^ 2 ≤ 4 * lf * t ^ 2 := by
      have hnonneg : 0 ≤ pc + 2 / η := by positivity
      nlinarith [sq_nonneg t]
    have hquad : (4 * lf + max lam 0) * t ^ 2 < t / (4 * η) := by
      have hC_mul : C * t ≤ 1 / (4 * η) := by
        calc C * t ≤ C * (1 / (4 * η * C)) := mul_le_mul_of_nonneg_left htC hC.le
          _ = 1 / (4 * η) := by field_simp
      have hlt : (4 * lf + max lam 0) * t < C * t := mul_lt_mul_of_pos_right (by linarith) ht0
      have ht_lt : (4 * lf + max lam 0) * t < 1 / (4 * η) := hlt.trans_le hC_mul
      have hmul := mul_lt_mul_of_pos_right ht_lt ht0
      have hEq1 : (4 * lf + max lam 0) * t * t = (4 * lf + max lam 0) * t ^ 2 := by ring
      have hEq2 : 1 / (4 * η) * t = t / (4 * η) := by ring
      linarith
    have hsum_quad : 4 * lf * t ^ 2 + max lam 0 * t ^ 2 = (4 * lf + max lam 0) * t ^ 2 := by
      ring
    have hlin : t / (4 * η) - t / (2 * η) < 0 := by
      have hpos : 0 < t / (4 * η) := by positivity
      have hEq : t / (2 * η) = 2 * (t / (4 * η)) := by ring
      linarith
    linarith
  refine ⟨net, a, prop2ScaledNet_ampEfficiency hη hpc hlf, prop2ScaledNet_circuitPower hη hpc hlf,
    ?_, ?_, ?_, prop2ScaledNet_channelGain_pos hη hpc hlf,
    prop2ScaledNet_interfGain_pos hη hpc hlf, prop2AllOneAlloc_isBinary net,
    prop2ScaledNet_allOneAlloc_sum_le_one hη hpc hlf, ?_, ?_⟩
  · refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [prop2ScaledNet_numCells]; decide
    · rw [prop2ScaledNet_numUsers]; decide
    · rw [prop2ScaledNet_numSubchannels]; decide
  · refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [prop2ScaledNet_maxTxPower]; norm_num
    · rw [prop2ScaledNet_maxProcRate]; norm_num
    · rw [prop2ScaledNet_powerExponent]; norm_num
  · intro i j
    refine ⟨?_, ?_⟩
    · rw [prop2ScaledNet_localFactor]; linarith [show 0 ≤ 3 / η by positivity]
    · rw [prop2ScaledNet_localPower]; linarith [show 0 ≤ 3 / η by positivity]
  · intro lam
    rw [hopt]
    obtain ⟨pTilde, s, hfeas, hlt⟩ := hgap lam
    exact (csInf_le (hdual_bdd lam) ⟨pTilde, s, hfeas, rfl⟩).trans_lt hlt
  · intro lam pTilde s hfeas hmin
    rw [hopt]
    obtain ⟨pTilde', s', hfeas', hlt'⟩ := hgap lam
    have hlt_min : net.partialLagrangianFull a pTilde s lam < 3 / η + 2 * pc :=
      (hmin pTilde' s' hfeas').trans_lt hlt'
    refine ⟨fun hbr ↦ ?_, hlt_min⟩
    have hcr := hbr
    rw [MecNetwork.isBinaryReformFeasible_def, MecNetwork.isContinuousRelaxFeasible_def] at hbr
    have hpen0 : net.penaltySum s = 0 :=
      le_antisymm hbr.2 (net.penaltySum_nonneg hbr.1.2.2.2.2)
    have hlb : 3 / η + 2 * pc ≤ net.partialLagrangianFull a pTilde s lam := by
      rw [MecNetwork.partialLagrangianFull_apply, hpen0, mul_zero, add_zero, ← hopt]
      exact csInf_le hbin_bdd ⟨pTilde, s, hcr, rfl⟩
    linarith

end Papers.arxiv_1711_03771

end
