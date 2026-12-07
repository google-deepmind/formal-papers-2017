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
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Channel Assignment, Effective Interference, and Refutation of Proposition 1

Formalizes the effective unit-power SINR metric `EI_{i,j,n}`, the single-user single-channel
minimum transmit power formula (`\eqref{Effective_Interference}`), monotonicity of minimum
transmit power in effective interference, and the counterexample refutations of Proposition 1
and its channel-allocation criterion (`\eqref{Channel_Allocation}`) from
Section IV-A of Masoudi and Cavdar (`arXiv:1711.03771v2`).

## Main declarations

- `Papers.arxiv_1711_03771.MecNetwork.effectiveInterference`: Effective unit-power SINR
  `h_{i,j,n} / (σ² + I_{i,n})` on sub-channel `n` for user `(i, j)`.
- `Papers.arxiv_1711_03771.MecNetwork.singleChannelMinPower`: Minimum transmit power
  `(2^{r_{min}} - 1) / EI` attaining rate `r_{min}` on a single sub-channel
  (`\eqref{Effective_Interference}`).
- `Papers.arxiv_1711_03771.MecNetwork.singleChannelRate_ge_iff`,
  `Papers.arxiv_1711_03771.MecNetwork.singleChannelMinPower_antitone`,
  `Papers.arxiv_1711_03771.MecNetwork.singleChannelMinPower_strictAnti`: Single-channel rate
  equivalence and antitone dependence of transmit power on effective interference.
- `Papers.arxiv_1711_03771.prop1CounterexampleNet`: Concrete strictly positive 1-cell, 2-user,
  2-subchannel `MecNetwork` witnessing both refutations of Section IV-A.
- `prop1_per_subchannel_argmax_not_optimal`: Refutation of Proposition 1, proving that
  per-subchannel argmax starves user 1 (making all-user
  offloading infeasible and forcing higher total power even when user 1 computes locally), while
  cross-matching is OFDMA-feasible with `s = 1` and strictly lower power (`1/9 + 1/8 < 1/10 + 1`).
- `Papers.arxiv_1711_03771.prop1_criterion_violates_ofdma`: Refutation of
  `\eqref{Channel_Allocation}`, proving that assigning each user `(i, j)` to `argmax_n EI_{i,j,n}`
  assigns sub-channel `0` to both users, violating OFDMA exclusivity `C4` (`1 < ∑ j, a 0 j 0`).

## Source correspondence

- `MCCFinalTMC_WithoutColor.tex` Section IV-A (`\label{SectionIV}`, lines 886–912):
  - Eq. `\eqref{Effective_Interference}` (line 899): `MecNetwork.singleChannelMinPower`,
    `MecNetwork.singleChannelRate_eq_iff`, `MecNetwork.singleChannelRate_ge_iff`,
    `MecNetwork.singleChannelMinPower_antitone`.
  - Proposition 1 (`\label{SubChannel}`, line 888): refuted by
    `prop1_per_subchannel_argmax_not_optimal`.
  - Eq. `\eqref{Channel_Allocation}` (line 906): refuted by `prop1_criterion_violates_ofdma`.

## Formalization notes

- Proposition 1 (`\label{SubChannel}`, line 888) states that minimum power is attained when each
  sub-channel in each cell is assigned to the user with the highest effective interference on
  that sub-channel. Its proof only establishes single-user single-channel monotonicity in `EI`. On
  a 2-user, 2-subchannel cell where user 0 dominates user 1 on both sub-channels (`10 > 8`,
  `9 > 1`), per-subchannel argmax assigns zero sub-channels to user 1
  (`prop1_per_subchannel_argmax_not_optimal`).
- Eq. `\eqref{Channel_Allocation}` (line 906) states the reverse per-user rule
  `\tilde{a}_{i,j,\tilde{n}} = 1` at `\tilde{n} = argmax_n EI_{i,j,n}` for all `i, j`, which
  assigns two users in the same cell to the same sub-channel whenever they share the same best
  sub-channel, violating `C4` (`prop1_criterion_violates_ofdma`).
-/

public section

namespace Papers.arxiv_1711_03771

open Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one)

namespace MecNetwork

/-! ### Effective Unit-Power SINR and Single-Channel Power Monotonicity -/

/-- Effective unit-power SINR `EI_{i,j,n} = h_{i,j,n} / (σ² + I_{i,n})` for fixed inter-cell
interference `interf` (Section IV-A, line 903). -/
noncomputable def effectiveInterference (net : MecNetwork)
    (interf : Fin net.numCells → Fin net.numSubchannels → ℝ)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) : ℝ :=
  net.channelGain i j n / (net.noisePower + interf i n)

/-- Definitional characterization of `MecNetwork.effectiveInterference`. -/
theorem effectiveInterference_def (net : MecNetwork)
    (interf : Fin net.numCells → Fin net.numSubchannels → ℝ) :
    net.effectiveInterference interf = fun i j n ↦
      net.channelGain i j n / (net.noisePower + interf i n) := by
  unfold effectiveInterference; rfl

/-- Evaluation formula for `MecNetwork.effectiveInterference`. -/
@[simp]
theorem effectiveInterference_apply (net : MecNetwork)
    (interf : Fin net.numCells → Fin net.numSubchannels → ℝ)
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.effectiveInterference interf i j n =
      net.channelGain i j n / (net.noisePower + interf i n) := by
  unfold effectiveInterference; rfl

/-- Nonnegativity of `MecNetwork.effectiveInterference` under nonnegative interference. -/
theorem effectiveInterference_nonneg (net : MecNetwork)
    {interf : Fin net.numCells → Fin net.numSubchannels → ℝ}
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels)
    (hinterf : 0 ≤ interf i n) :
    0 ≤ net.effectiveInterference interf i j n := by
  rw [effectiveInterference_apply]
  exact div_nonneg (net.channelGain_nonneg i j n)
    (add_pos_of_pos_of_nonneg net.noisePower_pos hinterf).le

/-- Strict positivity of `MecNetwork.effectiveInterference` when `h_{i,j,n} > 0` and
`0 ≤ I_{i,n}`. -/
theorem effectiveInterference_pos (net : MecNetwork)
    {interf : Fin net.numCells → Fin net.numSubchannels → ℝ}
    (i : Fin net.numCells) (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels)
    (hgain : 0 < net.channelGain i j n) (hinterf : 0 ≤ interf i n) :
    0 < net.effectiveInterference interf i j n := by
  rw [effectiveInterference_apply]
  exact div_pos hgain (add_pos_of_pos_of_nonneg net.noisePower_pos hinterf)

/-- Factorization of uplink SINR as transmit power times effective unit-power SINR. -/
theorem sinr_eq_mul_effectiveInterference (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (s : net.OffloadDec) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n : Fin net.numSubchannels) :
    net.sinr a p s i j n =
      p i j n * net.effectiveInterference (net.interference a p s) i j n := by
  rw [sinr_apply, effectiveInterference_apply, mul_div_assoc]

/-- Minimum single-channel transmit power `(2^{r_{min}} - 1) / EI` required to achieve normalized
rate `r_{min}` at effective unit-power SINR `EI` (`\eqref{Effective_Interference}`). -/
noncomputable def singleChannelMinPower (rMin ei : ℝ) : ℝ :=
  (2 ^ rMin - 1) / ei

/-- Definitional characterization of `MecNetwork.singleChannelMinPower`. -/
theorem singleChannelMinPower_def :
    singleChannelMinPower = fun rMin ei ↦ (2 ^ rMin - 1) / ei := by
  unfold singleChannelMinPower; rfl

/-- Evaluation formula for `MecNetwork.singleChannelMinPower`. -/
@[simp]
theorem singleChannelMinPower_apply (rMin ei : ℝ) :
    singleChannelMinPower rMin ei = (2 ^ rMin - 1) / ei := by
  unfold singleChannelMinPower; rfl

/-- Nonnegativity of `singleChannelMinPower` for `0 ≤ rMin` and `0 ≤ ei`. -/
theorem singleChannelMinPower_nonneg {rMin ei : ℝ} (hr : 0 ≤ rMin) (hei : 0 ≤ ei) :
    0 ≤ singleChannelMinPower rMin ei := by
  rw [singleChannelMinPower_apply]
  exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr)) hei

/-- Strict positivity of `singleChannelMinPower` for `0 < rMin` and `0 < ei`. -/
theorem singleChannelMinPower_pos {rMin ei : ℝ} (hr : 0 < rMin) (hei : 0 < ei) :
    0 < singleChannelMinPower rMin ei := by
  rw [singleChannelMinPower_apply]
  exact div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)) hei

/-- Single-channel rate equality characterization (`\eqref{Effective_Interference}`):
`log₂(1 + p * ei) = rMin` iff `p = singleChannelMinPower rMin ei` whenever `0 < ei` and `0 ≤ p`. -/
theorem singleChannelRate_eq_iff {rMin ei p : ℝ} (hei : 0 < ei) (hp : 0 ≤ p) :
    Real.logb 2 (1 + p * ei) = rMin ↔ p = singleChannelMinPower rMin ei := by
  have hpos : 0 < 1 + p * ei := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp hei.le)
  rw [singleChannelMinPower_apply, Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hpos,
    eq_div_iff hei.ne']
  constructor <;> intro h <;> linarith

/-- Single-channel rate threshold equivalence: for `0 < ei` and `0 ≤ p` (and any `rMin : ℝ`,
in particular `0 ≤ rMin`), `rMin ≤ log₂(1 + p * ei) ↔ singleChannelMinPower rMin ei ≤ p`. -/
theorem singleChannelRate_ge_iff {rMin ei p : ℝ} (hei : 0 < ei) (hp : 0 ≤ p) :
    rMin ≤ Real.logb 2 (1 + p * ei) ↔ singleChannelMinPower rMin ei ≤ p := by
  have hpos : 0 < 1 + p * ei := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hp hei.le)
  rw [singleChannelMinPower_apply, div_le_iff₀ hei, Real.le_logb_iff_rpow_le (by norm_num) hpos]
  constructor <;> intro h <;> linarith

/-- Monotonicity of single-channel minimum transmit power: higher effective interference reduces
the required transmit power for any target rate `rMin > 0`. -/
theorem singleChannelMinPower_antitone {rMin ei₁ ei₂ : ℝ} (hr : 0 < rMin)
    (hei₁ : 0 < ei₁) (hle : ei₁ ≤ ei₂) :
    singleChannelMinPower rMin ei₂ ≤ singleChannelMinPower rMin ei₁ := by
  rw [singleChannelMinPower_apply, singleChannelMinPower_apply]
  have hnum : 0 ≤ (2 : ℝ) ^ rMin - 1 := sub_nonneg.mpr (Real.one_lt_rpow (by norm_num) hr).le
  exact div_le_div_of_nonneg_left hnum hei₁ hle

/-- Strict monotonicity of single-channel minimum transmit power when `0 < rMin` and
`0 < ei₁ < ei₂`. -/
theorem singleChannelMinPower_strictAnti {rMin ei₁ ei₂ : ℝ} (hr : 0 < rMin)
    (hei₁ : 0 < ei₁) (hlt : ei₁ < ei₂) :
    singleChannelMinPower rMin ei₂ < singleChannelMinPower rMin ei₁ := by
  rw [singleChannelMinPower_apply, singleChannelMinPower_apply]
  have hnum : 0 < (2 : ℝ) ^ rMin - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hr)
  exact div_lt_div_of_pos_left hnum hei₁ hlt

/-- Normalized uplink rate of a user assigned exclusively to a single sub-channel `n₀`. -/
theorem normTxRate_eq_of_single_channel (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (s : net.OffloadDec) (i : Fin net.numCells)
    (j : Fin (net.numUsers i)) (n₀ : Fin net.numSubchannels)
    (h1 : a i j n₀ = 1) (h0 : ∀ n, n ≠ n₀ → a i j n = 0) :
    net.normTxRate a p s i j =
      Real.logb 2
        (1 + p i j n₀ * net.effectiveInterference (net.interference a p s) i j n₀) := by
  rw [normTxRate_apply, Finset.sum_eq_single n₀]
  · rw [h1, one_mul, sinr_eq_mul_effectiveInterference]
  · intro n _ hn; rw [h0 n hn, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ n₀) hmem

/-- Transmit power of a user assigned exclusively to a single sub-channel `n₀`. -/
theorem txPower_eq_of_single_channel (net : MecNetwork) (a : net.ChannelAlloc)
    (p : net.PowerAlloc) (i : Fin net.numCells) (j : Fin (net.numUsers i))
    (n₀ : Fin net.numSubchannels) (h1 : a i j n₀ = 1) (h0 : ∀ n, n ≠ n₀ → a i j n = 0) :
    net.txPower a p i j = p i j n₀ := by
  rw [txPower_apply, Finset.sum_eq_single n₀]
  · rw [h1, one_mul]
  · intro n _ hn; rw [h0 n hn, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ n₀) hmem

end MecNetwork

/-! ### Refutations of Proposition 1 and `\eqref{Channel_Allocation}` -/

/-- Concrete strictly positive 1-cell, 2-user, 2-subchannel `MecNetwork` (`σ² = 1`, `B = 1`,
`channelGain 0 0 = ![10, 9]`, `channelGain 0 1 = ![8, 1]`, `R_min = 1`, `p_max = 10`,
`R_max^{Proc} = 100`, `M = 1`, `η = 1`, `p_c = 0`) witnessing the refutations of Proposition 1
and Eq. `\eqref{Channel_Allocation}`. -/
def prop1CounterexampleNet : MecNetwork where
  numCells := 1
  numUsers := fun _ ↦ 2
  numSubchannels := 2
  bandwidth := 1
  bandwidth_pos := one_pos
  noisePower := 1
  noisePower_pos := one_pos
  channelGain := fun _ j n ↦
    if j.1 = 0 then (if n.1 = 0 then 10 else 9) else (if n.1 = 0 then 8 else 1)
  channelGain_nonneg := fun _ j n ↦ by split_ifs <;> norm_num
  interfGain := fun _ _ _ _ ↦ 1
  interfGain_nonneg := fun _ _ _ _ ↦ zero_le_one
  dataLength := fun _ _ ↦ 1
  dataLength_pos := fun _ _ ↦ one_pos
  delayThreshold := fun _ _ ↦ 1
  delayThreshold_pos := fun _ _ ↦ one_pos
  localFactor := fun _ _ ↦ 1
  localFactor_nonneg := fun _ _ ↦ zero_le_one
  powerExponent := 2
  powerExponent_nonneg := by norm_num
  ampEfficiency := 1
  ampEfficiency_pos := one_pos
  circuitPower := 0
  circuitPower_nonneg := le_rfl
  maxTxPower := 10
  maxTxPower_nonneg := by norm_num
  maxProcRate := fun _ ↦ 100
  maxProcRate_nonneg := fun _ ↦ by norm_num

/-- Number of cells of `prop1CounterexampleNet`. -/
theorem prop1CounterexampleNet_numCells : prop1CounterexampleNet.numCells = 1 := by
  unfold prop1CounterexampleNet; rfl

/-- Number of users per cell of `prop1CounterexampleNet`. -/
theorem prop1CounterexampleNet_numUsers (i : Fin prop1CounterexampleNet.numCells) :
    prop1CounterexampleNet.numUsers i = 2 := by
  unfold prop1CounterexampleNet; rfl

/-- Number of sub-channels of `prop1CounterexampleNet`. -/
theorem prop1CounterexampleNet_numSubchannels : prop1CounterexampleNet.numSubchannels = 2 := by
  unfold prop1CounterexampleNet; rfl

/-- Channel gain formula for `prop1CounterexampleNet` (`![10, 9]` for user `0`,
`![8, 1]` for user `1`). -/
theorem prop1CounterexampleNet_channelGain (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i))
    (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1CounterexampleNet.channelGain i j n =
      if j.1 = 0 then (if n.1 = 0 then 10 else 9) else (if n.1 = 0 then 8 else 1) := by
  unfold prop1CounterexampleNet; rfl

/-- Explicit vector correspondence for `prop1CounterexampleNet.channelGain`: user `0` has
`![10, 9]` and user `1` has `![8, 1]`. -/
theorem prop1CounterexampleNet_channelGain_vec (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i))
    (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1CounterexampleNet.channelGain i j n =
      ![![10, 9], ![8, 1]]
        (finCongr (prop1CounterexampleNet_numUsers i) j)
        (finCongr prop1CounterexampleNet_numSubchannels n) := by
  rw [prop1CounterexampleNet_channelGain]
  have hj : j.1 = 0 ∨ j.1 = 1 := by
    have := j.isLt; have := prop1CounterexampleNet_numUsers i; omega
  have hn : n.1 = 0 ∨ n.1 = 1 := by
    have := n.isLt; have := prop1CounterexampleNet_numSubchannels; omega
  rcases hj with hj0 | hj1 <;> rcases hn with hn0 | hn1
  · rw [show finCongr (prop1CounterexampleNet_numUsers i) j = 0 from Fin.ext hj0,
      show finCongr prop1CounterexampleNet_numSubchannels n = 0 from Fin.ext hn0,
      hj0, hn0]; norm_num
  · rw [show finCongr (prop1CounterexampleNet_numUsers i) j = 0 from Fin.ext hj0,
      show finCongr prop1CounterexampleNet_numSubchannels n = 1 from Fin.ext hn1,
      hj0, hn1]; norm_num
  · rw [show finCongr (prop1CounterexampleNet_numUsers i) j = 1 from Fin.ext hj1,
      show finCongr prop1CounterexampleNet_numSubchannels n = 0 from Fin.ext hn0,
      hj1, hn0]; norm_num
  · rw [show finCongr (prop1CounterexampleNet_numUsers i) j = 1 from Fin.ext hj1,
      show finCongr prop1CounterexampleNet_numSubchannels n = 1 from Fin.ext hn1,
      hj1, hn1]; norm_num

/-- Physical parameter values of `prop1CounterexampleNet` (`σ² = 1`, `B = 1`, `R_min = 1`,
`p_max = 10`, `R_max^{Proc} = 100`, `M = 1`, `η = 1`, `p_c = 0`, and strictly positive gains). -/
theorem prop1CounterexampleNet_params :
    prop1CounterexampleNet.bandwidth = 1 ∧
    prop1CounterexampleNet.noisePower = 1 ∧
    prop1CounterexampleNet.ampEfficiency = 1 ∧
    prop1CounterexampleNet.circuitPower = 0 ∧
    prop1CounterexampleNet.maxTxPower = 10 ∧
    (∀ i, prop1CounterexampleNet.maxProcRate i = 100) ∧
    (∀ i j, prop1CounterexampleNet.minNormRate i j = 1) ∧
    (∀ i j, prop1CounterexampleNet.localPower i j = 1) ∧
    (∀ i j n, 0 < prop1CounterexampleNet.channelGain i j n) ∧
    (∀ k m i n, 0 < prop1CounterexampleNet.interfGain k m i n) := by
  refine ⟨by unfold prop1CounterexampleNet; rfl, by unfold prop1CounterexampleNet; rfl,
    by unfold prop1CounterexampleNet; rfl, by unfold prop1CounterexampleNet; rfl,
    by unfold prop1CounterexampleNet; rfl, fun _ ↦ by unfold prop1CounterexampleNet; rfl,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j n ↦ ?_, fun _ _ _ _ ↦ ?_⟩
  · rw [MecNetwork.minNormRate_apply]; unfold prop1CounterexampleNet; norm_num
  · rw [MecNetwork.localPower_apply]; unfold prop1CounterexampleNet; norm_num
  · rw [prop1CounterexampleNet_channelGain]; split_ifs <;> norm_num
  · unfold prop1CounterexampleNet; norm_num

private lemma sum_fin_one {n : ℕ} (hn : n = 1) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_one]; rfl

private lemma sum_fin_two {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

private lemma prop1Net_interference_eq_zero
    (a : prop1CounterexampleNet.ChannelAlloc) (p : prop1CounterexampleNet.PowerAlloc)
    (s : prop1CounterexampleNet.OffloadDec)
    (i : Fin prop1CounterexampleNet.numCells) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1CounterexampleNet.interference a p s i n = 0 := by
  rw [MecNetwork.interference_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : k = i := Fin.ext (by
    have := k.isLt; have := i.isLt; have := prop1CounterexampleNet_numCells; omega)
  simp [hk]

private lemma prop1Net_ei_eq_channelGain
    (a₀ : prop1CounterexampleNet.ChannelAlloc) (p₀ : prop1CounterexampleNet.PowerAlloc)
    (s₀ : prop1CounterexampleNet.OffloadDec)
    (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i))
    (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1CounterexampleNet.effectiveInterference
        (prop1CounterexampleNet.interference a₀ p₀ s₀) i j n =
      prop1CounterexampleNet.channelGain i j n := by
  rw [MecNetwork.effectiveInterference_apply, prop1Net_interference_eq_zero]
  have hσ : prop1CounterexampleNet.noisePower = 1 := by unfold prop1CounterexampleNet; rfl
  rw [hσ, add_zero, div_one]

private lemma prop1Net_minNormRate_eq_one (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) :
    prop1CounterexampleNet.minNormRate i j = 1 := by
  rw [MecNetwork.minNormRate_apply]; unfold prop1CounterexampleNet; norm_num

private lemma prop1Net_localPower_eq_one (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) :
    prop1CounterexampleNet.localPower i j = 1 := by
  rw [MecNetwork.localPower_apply]; unfold prop1CounterexampleNet; norm_num

private lemma prop1Net_user_cases (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) : j.1 = 0 ∨ j.1 = 1 := by
  have := j.isLt; have := prop1CounterexampleNet_numUsers i; omega

private lemma prop1Net_subch_cases (n : Fin prop1CounterexampleNet.numSubchannels) :
    n.1 = 0 ∨ n.1 = 1 := by
  have := n.isLt; have := prop1CounterexampleNet_numSubchannels; omega

private lemma prop1Net_channelGain_pos (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i))
    (n : Fin prop1CounterexampleNet.numSubchannels) :
    0 < prop1CounterexampleNet.channelGain i j n := by
  rw [prop1CounterexampleNet_channelGain]; split_ifs <;> norm_num

private lemma prop1Net_normTxRate_single (a : prop1CounterexampleNet.ChannelAlloc)
    (p : prop1CounterexampleNet.PowerAlloc) (s : prop1CounterexampleNet.OffloadDec)
    (i : Fin prop1CounterexampleNet.numCells) (j : Fin (prop1CounterexampleNet.numUsers i))
    (n₀ : Fin prop1CounterexampleNet.numSubchannels)
    (h1 : a i j n₀ = 1) (h0 : ∀ n, n ≠ n₀ → a i j n = 0)
    (hpval : p i j n₀ = 1 / prop1CounterexampleNet.channelGain i j n₀) :
    prop1CounterexampleNet.normTxRate a p s i j = 1 := by
  rw [MecNetwork.normTxRate_eq_of_single_channel _ _ _ _ i j n₀ h1 h0,
    prop1Net_ei_eq_channelGain, hpval,
    one_div_mul_cancel (prop1Net_channelGain_pos i j n₀).ne']
  norm_num [Real.logb_self_eq_one]

private lemma prop1Net_of_rates_feasible (a : prop1CounterexampleNet.ChannelAlloc)
    (p : prop1CounterexampleNet.PowerAlloc)
    (hp0 : ∀ i j n, 0 ≤ p i j n)
    (hc1 : ∀ i j, prop1CounterexampleNet.txPower a p i j ≤ 10)
    (hrate : ∀ i j, prop1CounterexampleNet.normTxRate a p (fun _ _ ↦ 1) i j = 1)
    (hc4 : ∀ i n, ∑ j : Fin (prop1CounterexampleNet.numUsers i), a i j n ≤ 1)
    (hc5 : ∀ i j n, IsBinary (a i j n)) :
    prop1CounterexampleNet.IsOfdmaFeasible a p (fun _ _ ↦ 1) := by
  rw [MecNetwork.isOfdmaFeasible_def]
  refine ⟨hp0, ?_, ?_, ?_, hc4, hc5, fun _ _ ↦ isBinary_one⟩
  · intro i j
    have hmax : prop1CounterexampleNet.maxTxPower = 10 := by unfold prop1CounterexampleNet; rfl
    rw [hmax]; exact hc1 i j
  · intro i j; rw [one_mul, one_mul, prop1Net_minNormRate_eq_one, hrate]
  · intro i
    have hmax : prop1CounterexampleNet.maxProcRate i = 100 := by unfold prop1CounterexampleNet; rfl
    rw [sum_fin_two (prop1CounterexampleNet_numUsers i), hmax]
    simp only [one_mul, hrate]; norm_num

private lemma prop1Net_totalPower_allOffload (a : prop1CounterexampleNet.ChannelAlloc)
    (p : prop1CounterexampleNet.PowerAlloc) :
    prop1CounterexampleNet.totalPower a p (fun _ _ ↦ 1) =
      ∑ i : Fin prop1CounterexampleNet.numCells,
        ∑ j : Fin (prop1CounterexampleNet.numUsers i),
          ∑ n : Fin prop1CounterexampleNet.numSubchannels, a i j n * p i j n := by
  rw [MecNetwork.totalPower_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hη : prop1CounterexampleNet.ampEfficiency = 1 := by unfold prop1CounterexampleNet; rfl
  have hpc : prop1CounterexampleNet.circuitPower = 0 := by unfold prop1CounterexampleNet; rfl
  simp [MecNetwork.userPower_apply, MecNetwork.offloadPower_apply, MecNetwork.txPower_apply,
    hη, hpc]

/-- Cross-matched bijective channel allocation on `prop1CounterexampleNet`:
user 0 receives sub-channel 1 (gain 9) and user 1 receives sub-channel 0 (gain 8). -/
noncomputable def prop1AltChannelAlloc : prop1CounterexampleNet.ChannelAlloc :=
  fun _ j n ↦ if j.1 ≠ n.1 then 1 else 0

/-- Definitional characterization of `prop1AltChannelAlloc`. -/
theorem prop1AltChannelAlloc_def :
    prop1AltChannelAlloc = fun _ j n ↦ if j.1 ≠ n.1 then 1 else 0 := by
  unfold prop1AltChannelAlloc; rfl

/-- Evaluation formula for `prop1AltChannelAlloc`. -/
@[simp]
theorem prop1AltChannelAlloc_apply (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1AltChannelAlloc i j n = if j.1 ≠ n.1 then 1 else 0 := by
  unfold prop1AltChannelAlloc; rfl

/-- Offloading power allocation matching `prop1AltChannelAlloc` on `prop1CounterexampleNet`:
`p_{0,0,1} = 1 / 9`, `p_{0,1,0} = 1 / 8`. -/
noncomputable def prop1AltPowerAlloc : prop1CounterexampleNet.PowerAlloc :=
  fun _ j n ↦ if j.1 = 0 ∧ n.1 = 1 then 1 / 9 else if j.1 = 1 ∧ n.1 = 0 then 1 / 8 else 0

/-- Definitional characterization of `prop1AltPowerAlloc`. -/
theorem prop1AltPowerAlloc_def :
    prop1AltPowerAlloc =
      fun _ j n ↦ if j.1 = 0 ∧ n.1 = 1 then 1 / 9 else if j.1 = 1 ∧ n.1 = 0 then 1 / 8 else 0 := by
  unfold prop1AltPowerAlloc; rfl

/-- Evaluation formula for `prop1AltPowerAlloc`. -/
@[simp]
theorem prop1AltPowerAlloc_apply (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1AltPowerAlloc i j n =
      if j.1 = 0 ∧ n.1 = 1 then 1 / 9 else if j.1 = 1 ∧ n.1 = 0 then 1 / 8 else 0 := by
  unfold prop1AltPowerAlloc; rfl

/-- Same-index bijective channel allocation on `prop1CounterexampleNet`:
user 0 receives sub-channel 0 (gain 10) and user 1 receives sub-channel 1 (gain 1). -/
noncomputable def prop1BijChannelAlloc : prop1CounterexampleNet.ChannelAlloc :=
  fun _ j n ↦ if j.1 = n.1 then 1 else 0

/-- Definitional characterization of `prop1BijChannelAlloc`. -/
theorem prop1BijChannelAlloc_def :
    prop1BijChannelAlloc = fun _ j n ↦ if j.1 = n.1 then 1 else 0 := by
  unfold prop1BijChannelAlloc; rfl

/-- Evaluation formula for `prop1BijChannelAlloc`. -/
@[simp]
theorem prop1BijChannelAlloc_apply (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1BijChannelAlloc i j n = if j.1 = n.1 then 1 else 0 := by
  unfold prop1BijChannelAlloc; rfl

/-- Offloading power allocation matching `prop1BijChannelAlloc` on `prop1CounterexampleNet`:
`p_{0,0,0} = 1 / 10`, `p_{0,1,1} = 1`. -/
noncomputable def prop1BijPowerAlloc : prop1CounterexampleNet.PowerAlloc :=
  fun _ j n ↦ if j.1 = 0 ∧ n.1 = 0 then 1 / 10 else if j.1 = 1 ∧ n.1 = 1 then 1 else 0

/-- Definitional characterization of `prop1BijPowerAlloc`. -/
theorem prop1BijPowerAlloc_def :
    prop1BijPowerAlloc =
      fun _ j n ↦ if j.1 = 0 ∧ n.1 = 0 then 1 / 10 else if j.1 = 1 ∧ n.1 = 1 then 1 else 0 := by
  unfold prop1BijPowerAlloc; rfl

/-- Evaluation formula for `prop1BijPowerAlloc`. -/
@[simp]
theorem prop1BijPowerAlloc_apply (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1BijPowerAlloc i j n =
      if j.1 = 0 ∧ n.1 = 0 then 1 / 10 else if j.1 = 1 ∧ n.1 = 1 then 1 else 0 := by
  unfold prop1BijPowerAlloc; rfl

/-- Per-subchannel argmax channel allocation on `prop1CounterexampleNet`: assigns both
sub-channels to user 0 and zero sub-channels to user 1. -/
noncomputable def prop1ArgmaxChannelAlloc : prop1CounterexampleNet.ChannelAlloc :=
  fun _ j _ ↦ if j.1 = 0 then 1 else 0

/-- Definitional characterization of `prop1ArgmaxChannelAlloc`. -/
theorem prop1ArgmaxChannelAlloc_def :
    prop1ArgmaxChannelAlloc = fun _ j _ ↦ if j.1 = 0 then 1 else 0 := by
  unfold prop1ArgmaxChannelAlloc; rfl

/-- Evaluation formula for `prop1ArgmaxChannelAlloc`. -/
@[simp]
theorem prop1ArgmaxChannelAlloc_apply (i : Fin prop1CounterexampleNet.numCells)
    (j : Fin (prop1CounterexampleNet.numUsers i)) (n : Fin prop1CounterexampleNet.numSubchannels) :
    prop1ArgmaxChannelAlloc i j n = if j.1 = 0 then 1 else 0 := by
  unfold prop1ArgmaxChannelAlloc; rfl

private lemma prop1Net_matching_feasible
    (a : prop1CounterexampleNet.ChannelAlloc) (p : prop1CounterexampleNet.PowerAlloc)
    (cA cB : Fin prop1CounterexampleNet.numSubchannels) (hcne : cA ≠ cB)
    (ha_u0 : a ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
      ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cA = 1 ∧
      a ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
        ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cB = 0)
    (ha_u1 : a ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
      ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cB = 1 ∧
      a ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
        ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cA = 0)
    (hp_nonneg : ∀ i j n, 0 ≤ p i j n)
    (hp_u0 : p ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
      ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cA =
        1 / prop1CounterexampleNet.channelGain
          ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
          ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cA)
    (hp_u1 : p ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
      ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cB =
        1 / prop1CounterexampleNet.channelGain
          ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
          ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cB) :
    prop1CounterexampleNet.IsOfdmaFeasible a p (fun _ _ ↦ 1) ∧
      prop1CounterexampleNet.totalPower a p (fun _ _ ↦ 1) =
        1 / prop1CounterexampleNet.channelGain
            ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
            ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cA +
          1 / prop1CounterexampleNet.channelGain
            ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
            ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩ cB := by
  let i0 : Fin prop1CounterexampleNet.numCells :=
    ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
  let u0 : Fin (prop1CounterexampleNet.numUsers i0) :=
    ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let u1 : Fin (prop1CounterexampleNet.numUsers i0) :=
    ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  have hsub_cases : ∀ n : Fin prop1CounterexampleNet.numSubchannels, n = cA ∨ n = cB := by
    intro n
    rcases prop1Net_subch_cases n with hn | hn <;>
      rcases prop1Net_subch_cases cA with hA | hA <;>
      rcases prop1Net_subch_cases cB with hB | hB
    · exact absurd (Fin.ext (by omega)) hcne
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
    · exact absurd (Fin.ext (by omega)) hcne
    · exact absurd (Fin.ext (by omega)) hcne
    · exact Or.inr (Fin.ext (by omega))
    · exact Or.inl (Fin.ext (by omega))
    · exact absurd (Fin.ext (by omega)) hcne
  have hsum_sub : ∀ f : Fin prop1CounterexampleNet.numSubchannels → ℝ,
      (∑ n : Fin prop1CounterexampleNet.numSubchannels, f n) = f cA + f cB := by
    intro f
    have h0lt : 0 < prop1CounterexampleNet.numSubchannels := by
      rw [prop1CounterexampleNet_numSubchannels]; decide
    have h1lt : 1 < prop1CounterexampleNet.numSubchannels := by
      rw [prop1CounterexampleNet_numSubchannels]; decide
    rw [sum_fin_two prop1CounterexampleNet_numSubchannels]
    rcases prop1Net_subch_cases cA with hA0 | hA1 <;>
      rcases prop1Net_subch_cases cB with hB0 | hB1
    · exact absurd (Fin.ext (by omega)) hcne
    · rw [show (⟨0, h0lt⟩ : Fin prop1CounterexampleNet.numSubchannels) = cA from Fin.ext hA0.symm,
        show (⟨1, h1lt⟩ : Fin prop1CounterexampleNet.numSubchannels) = cB from Fin.ext hB1.symm]
    · rw [show (⟨0, h0lt⟩ : Fin prop1CounterexampleNet.numSubchannels) = cB from Fin.ext hB0.symm,
        show (⟨1, h1lt⟩ : Fin prop1CounterexampleNet.numSubchannels) = cA from Fin.ext hA1.symm,
        add_comm]
    · exact absurd (Fin.ext (by omega)) hcne
  have hi_eq : ∀ i : Fin prop1CounterexampleNet.numCells, i = i0 := fun i ↦ Fin.ext (by
    have := i.isLt; have := prop1CounterexampleNet_numCells; omega)
  have hr0 : ∀ s, prop1CounterexampleNet.normTxRate a p s i0 u0 = 1 := fun s ↦
    prop1Net_normTxRate_single a p s i0 u0 cA ha_u0.1
      (fun n hn ↦ by
        rcases hsub_cases n with rfl | rfl
        · exact absurd rfl hn
        · exact ha_u0.2)
      hp_u0
  have hr1 : ∀ s, prop1CounterexampleNet.normTxRate a p s i0 u1 = 1 := fun s ↦
    prop1Net_normTxRate_single a p s i0 u1 cB ha_u1.1
      (fun n hn ↦ by
        rcases hsub_cases n with rfl | rfl
        · exact ha_u1.2
        · exact absurd rfl hn)
      hp_u1
  have hrate : ∀ i j, prop1CounterexampleNet.normTxRate a p (fun _ _ ↦ 1) i j = 1 := by
    intro i j; obtain rfl := hi_eq i
    rcases prop1Net_user_cases i0 j with hj0 | hj1
    · rw [show j = u0 from Fin.ext hj0]; exact hr0 _
    · rw [show j = u1 from Fin.ext hj1]; exact hr1 _
  have hgain_ge1 : ∀ i j n, 1 ≤ prop1CounterexampleNet.channelGain i j n := by
    intro i j n; rw [prop1CounterexampleNet_channelGain]; split_ifs <;> norm_num
  have hfeas : prop1CounterexampleNet.IsOfdmaFeasible a p (fun _ _ ↦ 1) := by
    refine prop1Net_of_rates_feasible a p hp_nonneg ?_ hrate ?_ ?_
    · intro i j; obtain rfl := hi_eq i
      rw [MecNetwork.txPower_apply, hsum_sub]
      rcases prop1Net_user_cases i0 j with hj0 | hj1
      · rw [show j = u0 from Fin.ext hj0, ha_u0.1, ha_u0.2, one_mul, zero_mul, add_zero, hp_u0]
        exact (div_le_one (prop1Net_channelGain_pos i0 u0 cA)).mpr
          (hgain_ge1 i0 u0 cA) |>.trans (by norm_num)
      · rw [show j = u1 from Fin.ext hj1, ha_u1.1, ha_u1.2, one_mul, zero_mul, zero_add, hp_u1]
        exact (div_le_one (prop1Net_channelGain_pos i0 u1 cB)).mpr
          (hgain_ge1 i0 u1 cB) |>.trans (by norm_num)
    · intro i n; obtain rfl := hi_eq i
      rw [sum_fin_two (prop1CounterexampleNet_numUsers i0)]
      change a i0 u0 n + a i0 u1 n ≤ 1
      rcases hsub_cases n with rfl | rfl
      · rw [ha_u0.1, ha_u1.2]; norm_num
      · rw [ha_u0.2, ha_u1.1]; norm_num
    · intro i j n; obtain rfl := hi_eq i
      rcases prop1Net_user_cases i0 j with hj0 | hj1 <;>
        rcases hsub_cases n with rfl | rfl
      · rw [show j = u0 from Fin.ext hj0, ha_u0.1]; exact isBinary_one
      · rw [show j = u0 from Fin.ext hj0, ha_u0.2]; exact isBinary_zero
      · rw [show j = u1 from Fin.ext hj1, ha_u1.2]; exact isBinary_zero
      · rw [show j = u1 from Fin.ext hj1, ha_u1.1]; exact isBinary_one
  have hpow : prop1CounterexampleNet.totalPower a p (fun _ _ ↦ 1) =
      1 / prop1CounterexampleNet.channelGain i0 u0 cA +
        1 / prop1CounterexampleNet.channelGain i0 u1 cB := by
    rw [prop1Net_totalPower_allOffload, sum_fin_one prop1CounterexampleNet_numCells,
      sum_fin_two (prop1CounterexampleNet_numUsers _), hsum_sub, hsum_sub]
    change (a i0 u0 cA * p i0 u0 cA + a i0 u0 cB * p i0 u0 cB) +
        (a i0 u1 cA * p i0 u1 cA + a i0 u1 cB * p i0 u1 cB) = _
    rw [ha_u0.1, ha_u0.2, ha_u1.1, ha_u1.2, hp_u0, hp_u1]
    ring
  exact ⟨hfeas, hpow⟩

private lemma prop1Alt_feasible_and_power :
    prop1CounterexampleNet.IsOfdmaFeasible
        prop1AltChannelAlloc prop1AltPowerAlloc (fun _ _ ↦ 1) ∧
      prop1CounterexampleNet.totalPower
          prop1AltChannelAlloc prop1AltPowerAlloc (fun _ _ ↦ 1) = 1 / 9 + 1 / 8 := by
  let c0 : Fin prop1CounterexampleNet.numSubchannels :=
    ⟨0, by rw [prop1CounterexampleNet_numSubchannels]; decide⟩
  let c1 : Fin prop1CounterexampleNet.numSubchannels :=
    ⟨1, by rw [prop1CounterexampleNet_numSubchannels]; decide⟩
  have h := prop1Net_matching_feasible prop1AltChannelAlloc prop1AltPowerAlloc c1 c0
    (fun h ↦ by have := congrArg Fin.val h; simp [c0, c1] at this)
    (by simp [prop1AltChannelAlloc, c0, c1])
    (by simp [prop1AltChannelAlloc, c0, c1])
    (fun i j n ↦ by dsimp [prop1AltPowerAlloc]; split_ifs <;> norm_num)
    (by rw [prop1CounterexampleNet_channelGain]; simp [prop1AltPowerAlloc, c1])
    (by rw [prop1CounterexampleNet_channelGain]; simp [prop1AltPowerAlloc, c0])
  rw [prop1CounterexampleNet_channelGain, prop1CounterexampleNet_channelGain] at h
  simpa [c0, c1] using h

private lemma prop1Bij_feasible_and_power_lb :
    prop1CounterexampleNet.IsOfdmaFeasible
        prop1BijChannelAlloc prop1BijPowerAlloc (fun _ _ ↦ 1) ∧
      prop1CounterexampleNet.totalPower
          prop1BijChannelAlloc prop1BijPowerAlloc (fun _ _ ↦ 1) = 1 / 10 + 1 ∧
      ∀ p : prop1CounterexampleNet.PowerAlloc,
        prop1CounterexampleNet.IsOfdmaFeasible prop1BijChannelAlloc p (fun _ _ ↦ 1) →
        1 / 10 + 1 ≤ prop1CounterexampleNet.totalPower prop1BijChannelAlloc p (fun _ _ ↦ 1) := by
  let i0 : Fin prop1CounterexampleNet.numCells :=
    ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
  let u0 : Fin (prop1CounterexampleNet.numUsers i0) :=
    ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let u1 : Fin (prop1CounterexampleNet.numUsers i0) :=
    ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let c0 : Fin prop1CounterexampleNet.numSubchannels :=
    ⟨0, by rw [prop1CounterexampleNet_numSubchannels]; decide⟩
  let c1 : Fin prop1CounterexampleNet.numSubchannels :=
    ⟨1, by rw [prop1CounterexampleNet_numSubchannels]; decide⟩
  have h := prop1Net_matching_feasible prop1BijChannelAlloc prop1BijPowerAlloc c0 c1
    (fun h ↦ by have := congrArg Fin.val h; simp [c0, c1] at this)
    (by simp [prop1BijChannelAlloc, c0, c1])
    (by simp [prop1BijChannelAlloc, c0, c1])
    (fun i j n ↦ by dsimp [prop1BijPowerAlloc]; split_ifs <;> norm_num)
    (by rw [prop1CounterexampleNet_channelGain]; simp [prop1BijPowerAlloc, c0])
    (by rw [prop1CounterexampleNet_channelGain]; simp [prop1BijPowerAlloc, c1])
  rw [prop1CounterexampleNet_channelGain, prop1CounterexampleNet_channelGain] at h
  have h' : prop1CounterexampleNet.IsOfdmaFeasible
      prop1BijChannelAlloc prop1BijPowerAlloc (fun _ _ ↦ 1) ∧
      prop1CounterexampleNet.totalPower
        prop1BijChannelAlloc prop1BijPowerAlloc (fun _ _ ↦ 1) = 1 / 10 + 1 := by
    simpa [c0, c1] using h
  refine ⟨h'.1, h'.2, fun p hpfeas ↦ ?_⟩
  rw [MecNetwork.isOfdmaFeasible_def] at hpfeas
  rcases hpfeas with ⟨hp0, _, hrate, _, _, _, _⟩
  have hr0 := hrate i0 u0
  have hr1 := hrate i0 u1
  rw [one_mul, one_mul, prop1Net_minNormRate_eq_one] at hr0 hr1
  rw [MecNetwork.normTxRate_eq_of_single_channel _ _ _ _ i0 u0 c0
    (by dsimp [prop1BijChannelAlloc]; simp [u0, c0])
    (fun n hn ↦ by
      rcases prop1Net_subch_cases n with hn0 | hn1
      · exact absurd (Fin.ext (by simp [c0, hn0])) hn
      · dsimp [prop1BijChannelAlloc]; simp [u0, hn1]),
    prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain] at hr0
  rw [MecNetwork.normTxRate_eq_of_single_channel _ _ _ _ i0 u1 c1
    (by dsimp [prop1BijChannelAlloc]; simp [u1, c1])
    (fun n hn ↦ by
      rcases prop1Net_subch_cases n with hn0 | hn1
      · dsimp [prop1BijChannelAlloc]; simp [u1, hn0]
      · exact absurd (Fin.ext (by simp [c1, hn1])) hn),
    prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain] at hr1
  simp only [u0, u1, c0, c1, ↓reduceIte, one_ne_zero] at hr0 hr1
  have hp00 : (1 : ℝ) / 10 ≤ p i0 u0 c0 := by
    have h0 := (MecNetwork.singleChannelRate_ge_iff (by norm_num : (0 : ℝ) < 10)
      (hp0 i0 u0 c0)).mp hr0
    rw [MecNetwork.singleChannelMinPower_apply] at h0
    norm_num [Real.rpow_one] at h0; exact h0
  have hp11 : (1 : ℝ) ≤ p i0 u1 c1 := by
    have h1 := (MecNetwork.singleChannelRate_ge_iff (by norm_num : (0 : ℝ) < 1)
      (hp0 i0 u1 c1)).mp hr1
    rw [MecNetwork.singleChannelMinPower_apply] at h1
    norm_num [Real.rpow_one] at h1; exact h1
  rw [prop1Net_totalPower_allOffload, sum_fin_one prop1CounterexampleNet_numCells,
    sum_fin_two (prop1CounterexampleNet_numUsers _),
    sum_fin_two prop1CounterexampleNet_numSubchannels,
    sum_fin_two prop1CounterexampleNet_numSubchannels]
  simp only [prop1BijChannelAlloc, ↓reduceIte, zero_ne_one, one_ne_zero, one_mul, zero_mul,
    add_zero, zero_add]
  linarith

/-- **Refutation of Proposition 1 (`\label{SubChannel}`, line 888)**:
On the strictly positive 1-cell, 2-user, 2-subchannel network `prop1CounterexampleNet`:
(a) `prop1ArgmaxChannelAlloc` satisfies `C4`, `C5`, and the per-subchannel argmax rule, and for
    ANY binary channel allocation `a` obeying the per-subchannel argmax rule wrt `EI`, user 1
    receives zero sub-channels (`a i j n = 0` whenever `j.1 = 1`), so no power vector `p` makes
    `(a, p, fun _ _ ↦ 1)` OFDMA-feasible (and even allowing `s_{0,1} = 0`, any feasible `(p, s)`
    incurs strictly more total power than `(prop1AltChannelAlloc, prop1AltPowerAlloc, 1)`);
(b) Meanwhile, `(prop1AltChannelAlloc, prop1AltPowerAlloc, fun _ _ ↦ 1)` IS OFDMA-feasible with
    total power `1 / 9 + 1 / 8`, which strictly beats both any feasible schedule under
    per-subchannel argmax and the opposite bijective assignment `(prop1BijChannelAlloc, p, 1)`
    whose minimum feasible total power is `1 / 10 + 1`. -/
theorem prop1_per_subchannel_argmax_not_optimal :
    let net := prop1CounterexampleNet
    let s_all : net.OffloadDec := fun _ _ ↦ 1
    ((∀ i j n, IsBinary (prop1ArgmaxChannelAlloc i j n)) ∧
      (∀ i n, ∑ j : Fin (net.numUsers i), prop1ArgmaxChannelAlloc i j n ≤ 1) ∧
      (∀ a₀ p₀ s₀ i n j,
        let ei := net.effectiveInterference (net.interference a₀ p₀ s₀)
        prop1ArgmaxChannelAlloc i j n = 1 ↔ ∀ j', j' ≠ j → ei i j' n < ei i j n)) ∧
    (∀ (a₀ : net.ChannelAlloc) (p₀ : net.PowerAlloc) (s₀ : net.OffloadDec)
      (a : net.ChannelAlloc),
      (∀ i j n, IsBinary (a i j n)) →
      (let ei := net.effectiveInterference (net.interference a₀ p₀ s₀)
        ∀ i n j, a i j n = 1 ↔ ∀ j', j' ≠ j → ei i j' n < ei i j n) →
      (∀ i (j : Fin (net.numUsers i)), j.1 = 1 → ∀ n, a i j n = 0) ∧
      (¬ ∃ p : net.PowerAlloc, net.IsOfdmaFeasible a p s_all) ∧
      (∀ (p : net.PowerAlloc) (s : net.OffloadDec), net.IsOfdmaFeasible a p s →
        net.totalPower prop1AltChannelAlloc prop1AltPowerAlloc s_all < net.totalPower a p s)) ∧
    (net.IsOfdmaFeasible prop1AltChannelAlloc prop1AltPowerAlloc s_all ∧
      net.totalPower prop1AltChannelAlloc prop1AltPowerAlloc s_all = 1 / 9 + 1 / 8 ∧
      net.IsOfdmaFeasible prop1BijChannelAlloc prop1BijPowerAlloc s_all ∧
      net.totalPower prop1BijChannelAlloc prop1BijPowerAlloc s_all = 1 / 10 + 1 ∧
      ∀ p : net.PowerAlloc, net.IsOfdmaFeasible prop1BijChannelAlloc p s_all →
        net.totalPower prop1AltChannelAlloc prop1AltPowerAlloc s_all <
          net.totalPower prop1BijChannelAlloc p s_all) := by
  intro net s_all
  let i0 : Fin net.numCells := ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
  let u0 : Fin (net.numUsers i0) := ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let u1 : Fin (net.numUsers i0) := ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j n; dsimp [prop1ArgmaxChannelAlloc]; split_ifs <;> simp
  · intro i n
    rw [sum_fin_two (prop1CounterexampleNet_numUsers i)]
    dsimp [prop1ArgmaxChannelAlloc]; norm_num
  · intro a₀ p₀ s₀ i n j
    dsimp only [net]
    rw [prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain]
    dsimp [prop1ArgmaxChannelAlloc]
    rcases prop1Net_user_cases i j with hj0 | hj1 <;>
      rcases prop1Net_subch_cases n with hn0 | hn1
    · simp only [hj0, ↓reduceIte, true_iff]
      intro j' hj'
      rcases prop1Net_user_cases i j' with hj'0 | hj'1
      · exact absurd (Fin.ext (by simp [hj0, hj'0])) hj'
      · rw [prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain]
        simp [hj'1, hn0]; norm_num
    · simp only [hj0, ↓reduceIte, true_iff]
      intro j' hj'
      rcases prop1Net_user_cases i j' with hj'0 | hj'1
      · exact absurd (Fin.ext (by simp [hj0, hj'0])) hj'
      · rw [prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain]
        simp [hj'1, hn1]
    · simp only [hj1, one_ne_zero, ↓reduceIte, zero_ne_one, false_iff, not_forall]
      refine ⟨⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩,
        fun h ↦ by have := congrArg Fin.val h; simp [hj1] at this, ?_⟩
      rw [prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain]
      simp [hn0]; norm_num
    · simp only [hj1, one_ne_zero, ↓reduceIte, zero_ne_one, false_iff, not_forall]
      refine ⟨⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩,
        fun h ↦ by have := congrArg Fin.val h; simp [hj1] at this, ?_⟩
      rw [prop1Net_ei_eq_channelGain, prop1CounterexampleNet_channelGain]
      simp [hn1]
  · intro a₀ p₀ s₀ a hbin hrule
    have ha_zero : ∀ i (j : Fin (net.numUsers i)), j.1 = 1 → ∀ n, a i j n = 0 := by
      intro i j hj1 n
      let j0 : Fin (net.numUsers i) := ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩
      have hj0ne : j0 ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [j0, hj1] at this
      have hnot : ¬ (∀ j' : Fin (net.numUsers i), j' ≠ j →
          net.effectiveInterference (net.interference a₀ p₀ s₀) i j' n <
            net.effectiveInterference (net.interference a₀ p₀ s₀) i j n) := by
        intro h
        have hlt := h j0 hj0ne
        dsimp only [net] at hlt
        rw [prop1Net_ei_eq_channelGain, prop1Net_ei_eq_channelGain,
          prop1CounterexampleNet_channelGain, prop1CounterexampleNet_channelGain] at hlt
        rcases prop1Net_subch_cases n with hn0 | hn1
        · simp [j0, hj1, hn0] at hlt; linarith
        · simp [j0, hj1, hn1] at hlt
      rcases (isBinary_iff _).mp (hbin i j n) with h0 | h1
      · exact h0
      · exact absurd ((hrule i n j).mp h1) hnot
    have hno_offload : ¬ ∃ p : net.PowerAlloc, net.IsOfdmaFeasible a p s_all := by
      rintro ⟨p, hpfeas⟩
      rw [MecNetwork.isOfdmaFeasible_def] at hpfeas
      have hrate := hpfeas.2.2.1 i0 u1
      have hnorm0 : net.normTxRate a p s_all i0 u1 = 0 := by
        rw [MecNetwork.normTxRate_apply, sum_fin_two prop1CounterexampleNet_numSubchannels]
        rw [ha_zero i0 u1 rfl _, ha_zero i0 u1 rfl _]; simp
      rw [hnorm0, prop1Net_minNormRate_eq_one] at hrate
      simp only [s_all, one_mul] at hrate; linarith
    have hlt_all : ∀ (p : net.PowerAlloc) (s : net.OffloadDec), net.IsOfdmaFeasible a p s →
        net.totalPower prop1AltChannelAlloc prop1AltPowerAlloc s_all < net.totalPower a p s := by
      intro p s hfeas
      have hfeas' := hfeas
      rw [MecNetwork.isOfdmaFeasible_def] at hfeas'
      rcases hfeas' with ⟨hp, _, hrate, _, _, _, hsbin⟩
      have hs01 : s i0 u1 = 0 := by
        rcases (isBinary_iff _).mp (hsbin i0 u1) with hs0 | hs1
        · exact hs0
        · exfalso
          have hr1 := hrate i0 u1
          have hnorm0 : net.normTxRate a p s i0 u1 = 0 := by
            rw [MecNetwork.normTxRate_apply, sum_fin_two prop1CounterexampleNet_numSubchannels]
            rw [ha_zero i0 u1 rfl _, ha_zero i0 u1 rfl _]; simp
          rw [hs1, one_mul, one_mul, hnorm0, prop1Net_minNormRate_eq_one] at hr1; linarith
      have hge1 : 1 ≤ net.totalPower a p s := by
        rw [MecNetwork.totalPower_apply, sum_fin_one prop1CounterexampleNet_numCells,
          sum_fin_two (prop1CounterexampleNet_numUsers _)]
        have hu0 : 0 ≤ net.userPower a p s i0 u0 :=
          net.userPower_nonneg (fun i j n ↦ (hbin i j n).nonneg) hp
            (fun i j ↦ (hsbin i j).nonneg) (fun i j ↦ (hsbin i j).le_one) i0 u0
        have hu1 : net.userPower a p s i0 u1 = 1 := by
          rw [MecNetwork.userPower_apply, hs01, prop1Net_localPower_eq_one]; norm_num
        linarith
      rw [prop1Alt_feasible_and_power.2]; linarith
    exact ⟨ha_zero, hno_offload, hlt_all⟩
  · obtain ⟨hAltFeas, hAltPow⟩ := prop1Alt_feasible_and_power
    obtain ⟨hBijFeas, hBijPow, hBijLb⟩ := prop1Bij_feasible_and_power_lb
    refine ⟨hAltFeas, hAltPow, hBijFeas, hBijPow, fun p hp ↦ ?_⟩
    have h1 := hBijLb p hp; rw [hAltPow]; linarith

/-- **Refutation of Eq. `\eqref{Channel_Allocation}` (line 906)**:
On `prop1CounterexampleNet`, any channel allocation `a` satisfying the per-user argmax criterion
`∀ i j, ∃ n_star, (∀ n ≠ n_star, EI_{i,j,n} < EI_{i,j,n_star}) ∧ a_{i,j,n_star} = 1` assigns
both users `j = 0` (`10 > 9`) and `j = 1` (`8 > 1`) to sub-channel `n_star = 0`, yielding
`1 < ∑ j, a i j n₀` and violating the OFDMA exclusivity constraint `C4` (hence infeasible for every
`(p, s)`). -/
theorem prop1_criterion_violates_ofdma :
    let net := prop1CounterexampleNet
    ∀ (a₀ : net.ChannelAlloc) (p₀ : net.PowerAlloc) (s₀ : net.OffloadDec)
      (a : net.ChannelAlloc),
      (let ei := net.effectiveInterference (net.interference a₀ p₀ s₀)
        ∀ i j, ∃ n_star : Fin net.numSubchannels,
          (∀ n, n ≠ n_star → ei i j n < ei i j n_star) ∧ a i j n_star = 1) →
      (∃ (i : Fin net.numCells) (n₀ : Fin net.numSubchannels),
        n₀.1 = 0 ∧
        (∀ j : Fin (net.numUsers i), a i j n₀ = 1) ∧
        1 < ∑ j : Fin (net.numUsers i), a i j n₀) ∧
      (∀ (p : net.PowerAlloc) (s : net.OffloadDec), ¬ net.IsOfdmaFeasible a p s) := by
  intro net a₀ p₀ s₀ a hcrit
  let i0 : Fin net.numCells := ⟨0, by rw [prop1CounterexampleNet_numCells]; decide⟩
  let u0 : Fin (net.numUsers i0) := ⟨0, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let u1 : Fin (net.numUsers i0) := ⟨1, by rw [prop1CounterexampleNet_numUsers]; decide⟩
  let c0 : Fin net.numSubchannels := ⟨0, by rw [prop1CounterexampleNet_numSubchannels]; decide⟩
  obtain ⟨n0, hn0, ha0⟩ := hcrit i0 u0
  obtain ⟨n1, hn1, ha1⟩ := hcrit i0 u1
  have hn0_eq : n0 = c0 := by
    rcases prop1Net_subch_cases n0 with h0 | h1
    · exact Fin.ext h0
    · exfalso
      have hlt := hn0 c0 (fun h ↦ by have := congrArg Fin.val h; simp [c0, h1] at this)
      dsimp only [net] at hlt
      rw [prop1Net_ei_eq_channelGain, prop1Net_ei_eq_channelGain,
        prop1CounterexampleNet_channelGain, prop1CounterexampleNet_channelGain] at hlt
      simp [u0, c0, h1] at hlt; linarith
  have hn1_eq : n1 = c0 := by
    rcases prop1Net_subch_cases n1 with h0 | h1
    · exact Fin.ext h0
    · exfalso
      have hlt := hn1 c0 (fun h ↦ by have := congrArg Fin.val h; simp [c0, h1] at this)
      dsimp only [net] at hlt
      rw [prop1Net_ei_eq_channelGain, prop1Net_ei_eq_channelGain,
        prop1CounterexampleNet_channelGain, prop1CounterexampleNet_channelGain] at hlt
      simp [u1, c0, h1] at hlt
  rw [hn0_eq] at ha0
  rw [hn1_eq] at ha1
  have hall : ∀ j : Fin (net.numUsers i0), a i0 j c0 = 1 := by
    intro j
    rcases prop1Net_user_cases i0 j with hj0 | hj1
    · rw [show j = u0 from Fin.ext hj0]; exact ha0
    · rw [show j = u1 from Fin.ext hj1]; exact ha1
  have hsum : 1 < ∑ j : Fin (net.numUsers i0), a i0 j c0 := by
    rw [sum_fin_two (prop1CounterexampleNet_numUsers i0)]
    change 1 < a i0 u0 c0 + a i0 u1 c0
    rw [ha0, ha1]; norm_num
  have hnot : ∀ (p : net.PowerAlloc) (s : net.OffloadDec), ¬ net.IsOfdmaFeasible a p s := by
    intro p s hfeas
    rw [MecNetwork.isOfdmaFeasible_def] at hfeas
    have hc4 := hfeas.2.2.2.2.1 i0 c0
    linarith
  exact ⟨⟨i0, c0, rfl, hall, hsum⟩, hnot⟩

end Papers.arxiv_1711_03771

end
