module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijin Pan, Cunhua Pan, Zhaohui Yang, Ming
   Chen, "Resource Allocation for D2D Communications Underlaying a NOMA-Based Cellular Network",
   arXiv:1710.05149 (v1), https://arxiv.org/abs/1710.05149. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model and Optimization Formulations for NOMA-D2D Underlay Networks

Core mathematical definitions and API for downlink NOMA-based cellular networks with underlaid
device-to-device (D2D) pairs:

1. **Network parameters & SINR/rate equations**: `NomaD2dSystem`, `cuSinr`, `cuRate`, `d2dSinr`,
   `d2dRate`, `SicPairwiseCond`, `SicAdjacentCond`, `ChannelAssignCond`, and `IsP1Feasible`
   (problem $\mathcal{P}1$).
2. **Closed-form NOMA CU power control**: `xiCoeff`, `deltaCoeff`, `gammaWeight`,
   `optCuPowerOfInterf`, `scInterf`, `optCuPower`, `optCuPowerAssigned`, and
   `optCuPowerSuffixSum`.
3. **Reduced D2D problem $\mathcal{P}2$**: `hasD2dToCuInterf`, `bsPowerCapD2d`, `SicBoundSet`,
   `sicPairBound`, `maxD2dPowerBound`, `dCoeff`, `eCoeff`, `reducedD2dRate`, `IsP2Feasible`, and
   `p2Objective`.
4. **Convex perspective relaxation $\mathcal{P}3$, KKT operators & DBIRA algorithm**:
   `perspectiveD2dRate`, `IsP3Feasible`, `p3FeasibleSet`, `p3Objective`, `p3Lagrangian`,
   `kktDiscriminantTrue`, `kktDiscriminantPaper`, `kktQuadRoot`, `clipInterval`,
   `optAuxPowerFactor`, `marginalGainH`, `dbiraAssignment`, `dualSubgradUpdate`, `DbiraState`,
   `dbiraStep`, `dbiraRun`, and concrete non-degenerate `sampleSystem`.

## Main declarations

- `Papers.arxiv_1710_05149.NomaD2dSystem`, `cuSinr`, `cuRate`, `d2dSinr`, `d2dRate`,
  `SicPairwiseCond`, `SicAdjacentCond`, `ChannelAssignCond`, `IsP1Feasible`, `p1Objective`.
- `Papers.arxiv_1710_05149.NomaD2dSystem.xiCoeff`, `deltaCoeff`, `gammaWeight`,
  `optCuPowerOfInterf`, `optCuPower`, `optCuPowerAssigned`, `optCuPowerSuffixSum`.
- `Papers.arxiv_1710_05149.NomaD2dSystem.maxD2dPowerBound`, `dCoeff`, `eCoeff`, `reducedD2dRate`,
  `IsP2Feasible`, `p2Objective`.
- `Papers.arxiv_1710_05149.NomaD2dSystem.perspectiveD2dRate`, `IsP3Feasible`, `p3FeasibleSet`,
  `p3Objective`, `p3Lagrangian`, `kktDiscriminantTrue`, `kktQuadRoot`, `optAuxPowerFactor`,
  `marginalGainH`, `dbiraAssignment`, `dualSubgradUpdate`, `DbiraState`, `dbiraStep`, `dbiraRun`,
  `sampleSystem`.

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex`
(`arXiv:1710.05149v1`, Section II, Section III, and Section IV Algorithm 1):
- Eqs. `(2)`–`(12a)`:
  `cuSinr`, `SicPairwiseCond`, `SicAdjacentCond`, `cuRate`, `ChannelAssignCond`, `d2dSinr`,
  `d2dRate`, `IsP1Feasible`, `p1Objective`.
- Eqs. `(13)`–`(25c)`:
  `xiCoeff`, `deltaCoeff`, `gammaWeight`, `optCuPowerOfInterf`, `optCuPowerSuffixSum`,
  `bsPowerCapD2d`, `maxD2dPowerBound`, `dCoeff`, `eCoeff`, `reducedD2dRate`, `IsP2Feasible`.
- Eqs. `(26a)`–`(34)` and Algorithm 1:
  `perspectiveD2dRate`, `IsP3Feasible`, `p3Lagrangian`, `kktDiscriminantTrue`, `kktQuadRoot`,
  `optAuxPowerFactor`, `marginalGainH`, `dbiraAssignment`, `dualSubgradUpdate`, `DbiraState`,
  `dbiraStep`, `dbiraRun`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for typographical statement discrepancies in
`arXiv:1710.05149v1` (the discriminant $\Delta$ at line 320 following Eq. `(30)`, fractional power
recovery $q^n_k = \alpha^n_k x^n_k$ at line 349 following Eq. `(34)`, and the assignment domain
${\alpha^n_k}^* \in (0, Q^n_k)$ in Eq. `(29)` at line 310) as well as clarified boundary, active-box
surplus, baseline feasibility, and optimality hypotheses.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149

/-! ### 1. Downlink NOMA-D2D Underlay System Model -/

/-- Parameters of a downlink NOMA cellular network with `N` subchannels, `M` multiplexed cellular
users (CUs) per subchannel ordered by nondecreasing BS-to-CU channel power gain, and `K`
underlaid D2D pairs. -/
@[ext]
structure NomaD2dSystem (N M K : ℕ) where
  /-- Squared BS-to-CU channel gain `|h^n_i|^2` for subchannel `n` and CU `i`. -/
  cuGain : Fin N → Fin M → ℝ
  /-- Strictly positive BS-to-CU channel gains. -/
  cuGain_pos : ∀ n i, 0 < cuGain n i
  /-- SIC decoding order: BS-to-CU channel gains are nondecreasing in `i` on each subchannel. -/
  cuGain_mono : ∀ n, Monotone (cuGain n)
  /-- Squared interference channel gain `|h^n_{k,i}|^2` from D2D pair `k` to CU `i` on SC `n`. -/
  d2dToCuGain : Fin N → Fin K → Fin M → ℝ
  /-- Nonnegative D2D-to-CU interference gains. -/
  d2dToCuGain_nonneg : ∀ n k i, 0 ≤ d2dToCuGain n k i
  /-- Squared direct channel gain `|g^n_k|^2` of D2D pair `k` on subchannel `n`. -/
  d2dGain : Fin N → Fin K → ℝ
  /-- Strictly positive D2D link gains. -/
  d2dGain_pos : ∀ n k, 0 < d2dGain n k
  /-- Squared interference channel gain `|g^n_{k,B}|^2` from BS to D2D receiver `k` on SC `n`. -/
  bsToD2dGain : Fin N → Fin K → ℝ
  /-- Nonnegative BS-to-D2D interference gains. -/
  bsToD2dGain_nonneg : ∀ n k, 0 ≤ bsToD2dGain n k
  /-- Additive white Gaussian noise power `σ^2`. -/
  noisePower : ℝ
  /-- Strictly positive noise power. -/
  noisePower_pos : 0 < noisePower
  /-- Minimum data rate requirement `γ^n_i` (bits/s/Hz) for CU `i` on subchannel `n`. -/
  minCuRate : Fin N → Fin M → ℝ
  /-- Strictly positive CU rate requirements. -/
  minCuRate_pos : ∀ n i, 0 < minCuRate n i
  /-- Maximum BS transmit power `P^C_max` per subchannel. -/
  maxBsPower : ℝ
  /-- Strictly positive BS power budget. -/
  maxBsPower_pos : 0 < maxBsPower
  /-- Maximum total transmit power `P^D_max` per D2D pair across all subchannels. -/
  maxD2dPower : ℝ
  /-- Strictly positive D2D power budget. -/
  maxD2dPower_pos : 0 < maxD2dPower

namespace NomaD2dSystem

variable {N M K : ℕ}

/-- Received SINR `SINR^n_{i → j}` at CU `i` when decoding CU `j`'s signal on subchannel `n`
(Eq. `(2)`). -/
def cuSinr (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) (n : Fin N) (i j : Fin M) : ℝ :=
  (p n j * sys.cuGain n i) /
    (sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
      ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower)

lemma cuSinr_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) (n : Fin N) (i j : Fin M) :
    sys.cuSinr p α q n i j =
      (p n j * sys.cuGain n i) /
        (sys.cuGain n i * ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ j < t), p n t +
          ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) := rfl

/-- Achievable rate `R^n_{i → j} = log_2(1 + SINR^n_{i → j})` in bits/s/Hz (Eq. `(5)`). -/
noncomputable def cuRate (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) (n : Fin N) (i j : Fin M) : ℝ :=
  Real.logb 2 (1 + sys.cuSinr p α q n i j)

lemma cuRate_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) (n : Fin N) (i j : Fin M) :
    sys.cuRate p α q n i j = Real.logb 2 (1 + sys.cuSinr p α q n i j) := rfl

/-- Pairwise SIC decoding order preservation constraints across all `j < i` (Eq. `(3)`). -/
def SicPairwiseCond (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) : Prop :=
  ∀ (n : Fin N) (i j : Fin M), j < i →
    (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i ≤
      (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) / sys.cuGain n j

lemma sicPairwiseCond_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.SicPairwiseCond α q =
      (∀ (n : Fin N) (i j : Fin M), j < i →
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i ≤
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) /
            sys.cuGain n j) := rfl

@[simp, grind =]
lemma sicPairwiseCond_iff (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.SicPairwiseCond α q ↔
      ∀ (n : Fin N) (i j : Fin M), j < i →
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i ≤
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k j + sys.noisePower) /
            sys.cuGain n j := Iff.rfl

/-- Adjacent SIC decoding order constraints for `i ∈ {1, ..., M - 1}` (Eq. `(4)`). -/
def SicAdjacentCond (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) : Prop :=
  ∀ (n : Fin N) (i : Fin M) (hi : i.1 + 1 < M),
    (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k ⟨i.1 + 1, hi⟩ + sys.noisePower) /
        sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
      (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) / sys.cuGain n i

lemma sicAdjacentCond_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.SicAdjacentCond α q =
      (∀ (n : Fin N) (i : Fin M) (hi : i.1 + 1 < M),
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k ⟨i.1 + 1, hi⟩ + sys.noisePower) /
            sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) /
            sys.cuGain n i) := rfl

@[simp, grind =]
lemma sicAdjacentCond_iff (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.SicAdjacentCond α q ↔
      ∀ (n : Fin N) (i : Fin M) (hi : i.1 + 1 < M),
        (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k ⟨i.1 + 1, hi⟩ + sys.noisePower) /
            sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
          (∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i + sys.noisePower) /
            sys.cuGain n i := Iff.rfl

/-- Binary subchannel assignment constraint: at most one D2D pair per subchannel (Eq. `(6)`). -/
def ChannelAssignCond (N K : ℕ) (α : Fin N → Fin K → ℝ) : Prop :=
  (∀ n k, α n k = 0 ∨ α n k = 1) ∧ ∀ n, ∑ k : Fin K, α n k ≤ 1

lemma channelAssignCond_def (N K : ℕ) (α : Fin N → Fin K → ℝ) :
    ChannelAssignCond N K α =
      ((∀ n k, α n k = 0 ∨ α n k = 1) ∧ ∀ n, ∑ k : Fin K, α n k ≤ 1) := rfl

@[simp, grind =]
lemma channelAssignCond_iff (N K : ℕ) (α : Fin N → Fin K → ℝ) :
    ChannelAssignCond N K α ↔
      (∀ n k, α n k = 0 ∨ α n k = 1) ∧ ∀ n, ∑ k : Fin K, α n k ≤ 1 := Iff.rfl

/-- Received SINR `SINR^n_k` at D2D receiver `k` on subchannel `n` (Eq. `(7)`). -/
def d2dSinr (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (q : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  (q n k * sys.d2dGain n k) /
    (sys.bsToD2dGain n k * ∑ i : Fin M, p n i + sys.noisePower)

lemma d2dSinr_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (q : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    sys.d2dSinr p q n k =
      (q n k * sys.d2dGain n k) /
        (sys.bsToD2dGain n k * ∑ i : Fin M, p n i + sys.noisePower) := rfl

/-- Achievable rate `R^n_k = log_2(1 + SINR^n_k)` of D2D pair `k` on subchannel `n` (Eq. `(8)`). -/
noncomputable def d2dRate (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (q : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + sys.d2dSinr p q n k)

lemma d2dRate_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (q : Fin N → Fin K → ℝ) (n : Fin N) (k : Fin K) :
    sys.d2dRate p q n k = Real.logb 2 (1 + sys.d2dSinr p q n k) := rfl

/-- Feasibility predicate for the original mixed-integer resource allocation problem
$\mathcal{P}1$ (Eqs. `(4)`, `(6)`, `(9)`, `(10)`, `(11)`). -/
def IsP1Feasible (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) : Prop :=
  (∀ n i, 0 ≤ p n i) ∧
  (∀ n k, 0 ≤ q n k) ∧
  sys.SicAdjacentCond α q ∧
  ChannelAssignCond N K α ∧
  (∀ n i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) ∧
  (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
  (∀ n, ∑ i : Fin M, p n i ≤ sys.maxBsPower)

lemma isP1Feasible_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) :
    sys.IsP1Feasible p α q =
      ((∀ n i, 0 ≤ p n i) ∧
       (∀ n k, 0 ≤ q n k) ∧
       sys.SicAdjacentCond α q ∧
       ChannelAssignCond N K α ∧
       (∀ n i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) ∧
       (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
       (∀ n, ∑ i : Fin M, p n i ≤ sys.maxBsPower)) := rfl

@[simp, grind =]
lemma isP1Feasible_iff (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) :
    sys.IsP1Feasible p α q ↔
      (∀ n i, 0 ≤ p n i) ∧
      (∀ n k, 0 ≤ q n k) ∧
      sys.SicAdjacentCond α q ∧
      ChannelAssignCond N K α ∧
      (∀ n i, sys.minCuRate n i ≤ sys.cuRate p α q n i i) ∧
      (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
      (∀ n, ∑ i : Fin M, p n i ≤ sys.maxBsPower) := Iff.rfl

/-- Total D2D sum rate objective `R^D_max` of problem $\mathcal{P}1$ (Eq. `(12a)`). -/
noncomputable def p1Objective (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, α n k * sys.d2dRate p q n k

lemma p1Objective_def (sys : NomaD2dSystem N M K) (p : Fin N → Fin M → ℝ)
    (α q : Fin N → Fin K → ℝ) :
    sys.p1Objective p α q = ∑ k : Fin K, ∑ n : Fin N, α n k * sys.d2dRate p q n k := rfl

/-! ### 2. Closed-Form Optimal Power Control for Cellular Users -/

/-- Normalized D2D-to-CU interference ratio `ξ^n_{k,i} = |h^n_{k,i}|^2 / |h^n_i|^2` (Eq. `(13)`). -/
def xiCoeff (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (i : Fin M) : ℝ :=
  sys.d2dToCuGain n k i / sys.cuGain n i

lemma xiCoeff_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (i : Fin M) :
    sys.xiCoeff n k i = sys.d2dToCuGain n k i / sys.cuGain n i := rfl

/-- Normalized noise power `Δ^n_i = σ^2 / |h^n_i|^2` (Eq. `(13)`). -/
def deltaCoeff (sys : NomaD2dSystem N M K) (n : Fin N) (i : Fin M) : ℝ :=
  sys.noisePower / sys.cuGain n i

lemma deltaCoeff_def (sys : NomaD2dSystem N M K) (n : Fin N) (i : Fin M) :
    sys.deltaCoeff n i = sys.noisePower / sys.cuGain n i := rfl

/-- Cumulative NOMA rate-weight factor `Γ^n_j = 2^{\sum_{l < j} γ^n_l} (2^{γ^n_j} - 1)`
(Eq. `(20)`). -/
noncomputable def gammaWeight (sys : NomaD2dSystem N M K) (n : Fin N) (j : Fin M) : ℝ :=
  (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ l < j), sys.minCuRate n l) *
    ((2 : ℝ) ^ sys.minCuRate n j - 1)

lemma gammaWeight_def (sys : NomaD2dSystem N M K) (n : Fin N) (j : Fin M) :
    sys.gammaWeight n j =
      (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ l < j), sys.minCuRate n l) *
        ((2 : ℝ) ^ sys.minCuRate n j - 1) := rfl

/-- Closed-form optimal CU transmit power `p^*_i` on subchannel `n` given D2D interference profile
`interf : Fin M → ℝ` (Eqs. `(14)` and `(19)`). -/
noncomputable def optCuPowerOfInterf (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) : ℝ :=
  ((2 : ℝ) ^ sys.minCuRate n i - 1) *
    ((interf i + sys.noisePower) / sys.cuGain n i +
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j),
          sys.minCuRate n l) *
        ((2 : ℝ) ^ sys.minCuRate n j - 1) *
        ((interf j + sys.noisePower) / sys.cuGain n j))

lemma optCuPowerOfInterf_def (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) :
    sys.optCuPowerOfInterf interf n i =
      ((2 : ℝ) ^ sys.minCuRate n i - 1) *
        ((interf i + sys.noisePower) / sys.cuGain n i +
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
            (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j),
              sys.minCuRate n l) *
            ((2 : ℝ) ^ sys.minCuRate n j - 1) *
            ((interf j + sys.noisePower) / sys.cuGain n j)) := rfl

/-- Co-channel D2D interference `\sum_k α^n_k q^n_k |h^n_{k,i}|^2` experienced by CU `i` on
subchannel `n`. -/
def scInterf (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ)
    (n : Fin N) (i : Fin M) : ℝ :=
  ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i

lemma scInterf_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ)
    (n : Fin N) (i : Fin M) :
    sys.scInterf α q n i = ∑ k : Fin K, α n k * q n k * sys.d2dToCuGain n k i := rfl

/-- Optimal CU transmit power `p^{n*}_i` induced by D2D assignment and power `(α, q)`. -/
noncomputable def optCuPower (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ)
    (n : Fin N) (i : Fin M) : ℝ :=
  sys.optCuPowerOfInterf (sys.scInterf α q n) n i

lemma optCuPower_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ)
    (n : Fin N) (i : Fin M) :
    sys.optCuPower α q n i = sys.optCuPowerOfInterf (sys.scInterf α q n) n i := rfl

/-- Explicit closed-form optimal CU transmit power `p^*_i` when subchannel `n` is assigned
exclusively to D2D pair `k` with power `q_k` (Eqs. `(14)` and `(19)`). -/
noncomputable def optCuPowerAssigned (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (q_k : ℝ) (i : Fin M) : ℝ :=
  ((2 : ℝ) ^ sys.minCuRate n i - 1) *
    ((q_k * sys.xiCoeff n k i + sys.deltaCoeff n i) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
        (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j),
          sys.minCuRate n l) *
        ((2 : ℝ) ^ sys.minCuRate n j - 1) *
        (q_k * sys.xiCoeff n k j + sys.deltaCoeff n j))

lemma optCuPowerAssigned_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (q_k : ℝ) (i : Fin M) :
    sys.optCuPowerAssigned n k q_k i =
      ((2 : ℝ) ^ sys.minCuRate n i - 1) *
        ((q_k * sys.xiCoeff n k i + sys.deltaCoeff n i) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ i < j),
            (2 : ℝ) ^ (∑ l ∈ Finset.univ.filter (fun l : Fin M ↦ i < l ∧ l < j),
              sys.minCuRate n l) *
            ((2 : ℝ) ^ sys.minCuRate n j - 1) *
            (q_k * sys.xiCoeff n k j + sys.deltaCoeff n j)) := rfl

/-- Suffix sum `S_i = \sum_{t \ge i} p^*_t` of optimal CU transmit powers (Eq. `(18)`). -/
noncomputable def optCuPowerSuffixSum (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i ≤ t), sys.optCuPowerOfInterf interf n t

lemma optCuPowerSuffixSum_def (sys : NomaD2dSystem N M K)
    (interf : Fin M → ℝ) (n : Fin N) (i : Fin M) :
    sys.optCuPowerSuffixSum interf n i =
      ∑ t ∈ Finset.univ.filter (fun t : Fin M ↦ i ≤ t),
        sys.optCuPowerOfInterf interf n t := rfl

/-! ### 3. Reduced D2D Resource Allocation Problem $\mathcal{P}2$ -/

/-- Whether D2D pair `k` produces strictly positive weighted interference to CUs on
subchannel `n`. -/
def hasD2dToCuInterf (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) : Prop :=
  0 < ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j

lemma hasD2dToCuInterf_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.hasD2dToCuInterf n k =
      (0 < ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j) := rfl

@[simp, grind =]
lemma hasD2dToCuInterf_iff (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.hasD2dToCuInterf n k ↔
      0 < ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j := Iff.rfl

/-- BS power-budget upper bound on D2D transmit power `q^n_k` (Eq. `(21)`). -/
noncomputable def bsPowerCapD2d (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) : ℝ :=
  (sys.maxBsPower - ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j) /
    (∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j)

lemma bsPowerCapD2d_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.bsPowerCapD2d n k =
      (sys.maxBsPower - ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j) /
        (∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j) := rfl

/-- Active adjacent CU pairs `r < M - 1` where `ξ^n_{k,r} < ξ^n_{k,r+1}` in Eq. `(23)`. -/
noncomputable def SicBoundSet (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    Finset (Fin (M - 1)) :=
  Finset.univ.filter fun r : Fin (M - 1) ↦
    sys.xiCoeff n k ⟨r.1, by omega⟩ < sys.xiCoeff n k ⟨r.1 + 1, by omega⟩

lemma sicBoundSet_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.SicBoundSet n k =
      Finset.univ.filter fun r : Fin (M - 1) ↦
        sys.xiCoeff n k ⟨r.1, by omega⟩ < sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ := rfl

/-- Pairwise SIC decoding power threshold `(Δ^n_{r+1} - Δ^n_r) / (ξ^n_{k,r} - ξ^n_{k,r+1})`
(Eq. `(23)`). -/
def sicPairBound (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (r : Fin (M - 1)) : ℝ :=
  (sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ - sys.deltaCoeff n ⟨r.1, by omega⟩) /
    (sys.xiCoeff n k ⟨r.1, by omega⟩ - sys.xiCoeff n k ⟨r.1 + 1, by omega⟩)

lemma sicPairBound_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (r : Fin (M - 1)) :
    sys.sicPairBound n k r =
      (sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ - sys.deltaCoeff n ⟨r.1, by omega⟩) /
        (sys.xiCoeff n k ⟨r.1, by omega⟩ - sys.xiCoeff n k ⟨r.1 + 1, by omega⟩) := rfl

/-- Effective per-subchannel D2D power upper bound `Q^n_k` combining BS power and SIC decoding
order constraints (Eq. `(25c)`, line 267). -/
noncomputable def maxD2dPowerBound (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) : ℝ := by
  classical
  exact if sys.hasD2dToCuInterf n k then
    if hne : (sys.SicBoundSet n k).Nonempty then
      min (max 0 (sys.bsPowerCapD2d n k)) ((sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k))
    else
      max 0 (sys.bsPowerCapD2d n k)
  else
    if hne : (sys.SicBoundSet n k).Nonempty then
      min sys.maxD2dPower ((sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k))
    else
      sys.maxD2dPower

lemma maxD2dPowerBound_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.maxD2dPowerBound n k = by
      classical
      exact if sys.hasD2dToCuInterf n k then
        if hne : (sys.SicBoundSet n k).Nonempty then
          min (max 0 (sys.bsPowerCapD2d n k))
            ((sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k))
        else
          max 0 (sys.bsPowerCapD2d n k)
      else
        if hne : (sys.SicBoundSet n k).Nonempty then
          min sys.maxD2dPower ((sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k))
        else
          sys.maxD2dPower := rfl

/-- Parameter `d^n_k` in the reduced D2D rate expression (Eq. `(24)`). -/
noncomputable def dCoeff (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) : ℝ :=
  sys.d2dGain n k /
    (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j)

lemma dCoeff_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.dCoeff n k =
      sys.d2dGain n k /
        (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j) := rfl

/-- Parameter `e^n_k` in the reduced D2D rate expression (Eq. `(24)`). -/
noncomputable def eCoeff (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) : ℝ :=
  (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j + sys.noisePower) /
    (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j)

lemma eCoeff_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) :
    sys.eCoeff n k =
      (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j +
        sys.noisePower) /
        (sys.bsToD2dGain n k * ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j) := rfl

/-- Reduced single-variable D2D rate `R^n_k(q^n_k) = log_2(1 + d^n_k q^n_k / (q^n_k + e^n_k))`
(Eq. `(24)`). -/
noncomputable def reducedD2dRate (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (q : ℝ) : ℝ :=
  Real.logb 2 (1 + sys.dCoeff n k * q / (q + sys.eCoeff n k))

lemma reducedD2dRate_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (q : ℝ) :
    sys.reducedD2dRate n k q =
      Real.logb 2 (1 + sys.dCoeff n k * q / (q + sys.eCoeff n k)) := rfl

/-- Feasibility predicate for reduced problem $\mathcal{P}2$
(Eqs. `(6)`, `(10)`, `(25b)`–`(25c)`). -/
def IsP2Feasible (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) : Prop :=
  ChannelAssignCond N K α ∧
  (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
  (∀ n k, 0 ≤ q n k ∧ q n k ≤ sys.maxD2dPowerBound n k)

lemma isP2Feasible_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.IsP2Feasible α q =
      (ChannelAssignCond N K α ∧
       (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
       (∀ n k, 0 ≤ q n k ∧ q n k ≤ sys.maxD2dPowerBound n k)) := rfl

@[simp, grind =]
lemma isP2Feasible_iff (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.IsP2Feasible α q ↔
      ChannelAssignCond N K α ∧
      (∀ k, ∑ n : Fin N, α n k * q n k ≤ sys.maxD2dPower) ∧
      (∀ n k, 0 ≤ q n k ∧ q n k ≤ sys.maxD2dPowerBound n k) := Iff.rfl

/-- Objective function of reduced problem $\mathcal{P}2$ (Eq. `(25a)`). -/
noncomputable def p2Objective (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, α n k * sys.reducedD2dRate n k (q n k)

lemma p2Objective_def (sys : NomaD2dSystem N M K) (α q : Fin N → Fin K → ℝ) :
    sys.p2Objective α q = ∑ k : Fin K, ∑ n : Fin N, α n k * sys.reducedD2dRate n k (q n k) := rfl

/-! ### 4. Convex Perspective Relaxation $\mathcal{P}3$, KKT Operators & DBIRA Algorithm -/

/-- Perspective extension `\alpha R^n_k(x / \alpha)` for `\alpha > 0` and `0` for `\alpha ≤ 0`
(Eq. `(26a)`). -/
noncomputable def perspectiveD2dRate (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (α x : ℝ) : ℝ :=
  TauCeti.realPerspective (sys.reducedD2dRate n k) (x, α)

lemma perspectiveD2dRate_def (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (α x : ℝ) :
    sys.perspectiveD2dRate n k α x =
      TauCeti.realPerspective (sys.reducedD2dRate n k) (x, α) := rfl

/-- Feasibility predicate for convex relaxation $\mathcal{P}3$ (Eqs. `(26a)`–`(26c)`). -/
noncomputable def IsP3Feasible (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ) : Prop :=
  (∀ n k, 0 ≤ α n k ∧ α n k ≤ 1) ∧
  (∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k) ∧
  (∀ k, ∑ n : Fin N, x n k ≤ sys.maxD2dPower) ∧
  (∀ n, ∑ k : Fin K, α n k ≤ 1)

lemma isP3Feasible_def (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ) :
    sys.IsP3Feasible α x =
      ((∀ n k, 0 ≤ α n k ∧ α n k ≤ 1) ∧
       (∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k) ∧
       (∀ k, ∑ n : Fin N, x n k ≤ sys.maxD2dPower) ∧
       (∀ n, ∑ k : Fin K, α n k ≤ 1)) := rfl

@[simp, grind =]
lemma isP3Feasible_iff (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ) :
    sys.IsP3Feasible α x ↔
      (∀ n k, 0 ≤ α n k ∧ α n k ≤ 1) ∧
      (∀ n k, 0 ≤ x n k ∧ x n k ≤ α n k * sys.maxD2dPowerBound n k) ∧
      (∀ k, ∑ n : Fin N, x n k ≤ sys.maxD2dPower) ∧
      (∀ n, ∑ k : Fin K, α n k ≤ 1) := Iff.rfl

/-- Feasible region of $\mathcal{P}3$ as a subset of `(Fin N → Fin K → ℝ) × (Fin N → Fin K → ℝ)`. -/
noncomputable def p3FeasibleSet (sys : NomaD2dSystem N M K) :
    Set ((Fin N → Fin K → ℝ) × (Fin N → Fin K → ℝ)) :=
  {p | sys.IsP3Feasible p.1 p.2}

lemma p3FeasibleSet_def (sys : NomaD2dSystem N M K) :
    sys.p3FeasibleSet = {p | sys.IsP3Feasible p.1 p.2} := rfl

@[simp, grind =]
lemma mem_p3FeasibleSet_iff (sys : NomaD2dSystem N M K)
    (p : (Fin N → Fin K → ℝ) × (Fin N → Fin K → ℝ)) :
    p ∈ sys.p3FeasibleSet ↔ sys.IsP3Feasible p.1 p.2 := Iff.rfl

/-- Concave objective function of $\mathcal{P}3$ (Eq. `(26a)`). -/
noncomputable def p3Objective (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, ∑ n : Fin N, sys.perspectiveD2dRate n k (α n k) (x n k)

lemma p3Objective_def (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ) :
    sys.p3Objective α x =
      ∑ k : Fin K, ∑ n : Fin N, sys.perspectiveD2dRate n k (α n k) (x n k) := rfl

/-- Partial Lagrangian of $\mathcal{P}3$ with dual multipliers `lam : Fin K → ℝ` and
`beta : Fin N → ℝ` (Eq. `(27)`). -/
noncomputable def p3Lagrangian (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ)
    (lam : Fin K → ℝ) (beta : Fin N → ℝ) : ℝ :=
  sys.p3Objective α x +
    ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) +
    ∑ n : Fin N, beta n * (1 - ∑ k : Fin K, α n k)

lemma p3Lagrangian_def (sys : NomaD2dSystem N M K) (α x : Fin N → Fin K → ℝ)
    (lam : Fin K → ℝ) (beta : Fin N → ℝ) :
    sys.p3Lagrangian α x lam beta =
      sys.p3Objective α x +
        ∑ k : Fin K, lam k * (sys.maxD2dPower - ∑ n : Fin N, x n k) +
        ∑ n : Fin N, beta n * (1 - ∑ k : Fin K, α n k) := rfl

/-- Exact discriminant `Δ_true = (d^n_k e^n_k)^2 + 4 (d^n_k)^2 e^n_k / (λ_k ln 2) +
4 d^n_k e^n_k / (λ_k ln 2)` of quadratic stationarity equation `(30)`. -/
noncomputable def kktDiscriminantTrue (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  (sys.dCoeff n k * sys.eCoeff n k) ^ 2 +
    4 * (sys.dCoeff n k) ^ 2 * sys.eCoeff n k / (lam_k * Real.log 2) +
    4 * sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2)

lemma kktDiscriminantTrue_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.kktDiscriminantTrue n k lam_k =
      (sys.dCoeff n k * sys.eCoeff n k) ^ 2 +
        4 * (sys.dCoeff n k) ^ 2 * sys.eCoeff n k / (lam_k * Real.log 2) +
        4 * sys.dCoeff n k * sys.eCoeff n k / (lam_k * Real.log 2) := rfl

/-- Printed discriminant expression `Δ_paper` from line 320 of `arXiv:1710.05149v1` (recorded for
comparison in `ErrataCounterexamples.lean`). -/
noncomputable def kktDiscriminantPaper (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  (sys.eCoeff n k * sys.dCoeff n k) ^ 2 +
    4 * (sys.dCoeff n k) ^ 2 / (lam_k * Real.log 2) +
    sys.eCoeff n k * sys.dCoeff n k / (lam_k * Real.log 2)

lemma kktDiscriminantPaper_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.kktDiscriminantPaper n k lam_k =
      (sys.eCoeff n k * sys.dCoeff n k) ^ 2 +
        4 * (sys.dCoeff n k) ^ 2 / (lam_k * Real.log 2) +
        sys.eCoeff n k * sys.dCoeff n k / (lam_k * Real.log 2) := rfl

/-- Unconstrained positive quadratic root `t^n_k(λ_k)` for stationarity Eq. `(30)` (line 321). -/
noncomputable def kktQuadRoot (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  (-(sys.dCoeff n k + 2) * sys.eCoeff n k + Real.sqrt (sys.kktDiscriminantTrue n k lam_k)) /
    (2 * (sys.dCoeff n k + 1))

lemma kktQuadRoot_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.kktQuadRoot n k lam_k =
      (-(sys.dCoeff n k + 2) * sys.eCoeff n k + Real.sqrt (sys.kktDiscriminantTrue n k lam_k)) /
        (2 * (sys.dCoeff n k + 1)) := rfl

/-- Interval projection `[x]^a_b = min(max(x, b), a)` (line 326). -/
def clipInterval (b a x : ℝ) : ℝ :=
  min (max x b) a

lemma clipInterval_def (b a x : ℝ) :
    clipInterval b a x = min (max x b) a := rfl

/-- Optimal auxiliary power ratio `T^{n*}_k(λ_k) = [t^n_k(λ_k)]^{Q^n_k}_0` for `λ_k > 0`, extended
by `Q^n_k` at `λ_k ≤ 0` (Eq. `(31)`). -/
noncomputable def optAuxPowerFactor (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  if 0 < lam_k then
    clipInterval 0 (sys.maxD2dPowerBound n k) (sys.kktQuadRoot n k lam_k)
  else
    sys.maxD2dPowerBound n k

lemma optAuxPowerFactor_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.optAuxPowerFactor n k lam_k =
      if 0 < lam_k then
        clipInterval 0 (sys.maxD2dPowerBound n k) (sys.kktQuadRoot n k lam_k)
      else
        sys.maxD2dPowerBound n k := rfl

/-- Subchannel marginal Lagrangian surplus `H^n_k(λ_k) = R^n_k(T^{n*}_k) - λ_k T^{n*}_k`
(Eq. `(32)`, line 334). -/
noncomputable def marginalGainH (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K)
    (lam_k : ℝ) : ℝ :=
  let t := sys.optAuxPowerFactor n k lam_k
  sys.reducedD2dRate n k t - lam_k * t

lemma marginalGainH_def (sys : NomaD2dSystem N M K) (n : Fin N) (k : Fin K) (lam_k : ℝ) :
    sys.marginalGainH n k lam_k =
      let t := sys.optAuxPowerFactor n k lam_k
      sys.reducedD2dRate n k t - lam_k * t := rfl

/-- Greedy subchannel assignment selecting the D2D pair maximizing `H^n_k(λ_k)` when positive
(Eq. `(33)`). -/
noncomputable def dbiraAssignment (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (k : Fin K) : ℝ := by
  classical
  exact if hK : (Finset.univ : Finset (Fin K)).Nonempty then
    let kMax :=
      (Finset.univ.exists_max_image (fun j : Fin K ↦ sys.marginalGainH n j (lam j)) hK).choose
    if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k = kMax then 1 else 0
  else
    0

lemma dbiraAssignment_def (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (n : Fin N) (k : Fin K) :
    sys.dbiraAssignment lam n k = by
      classical
      exact if hK : (Finset.univ : Finset (Fin K)).Nonempty then
        let kMax :=
          (Finset.univ.exists_max_image (fun j : Fin K ↦ sys.marginalGainH n j (lam j)) hK).choose
        if 0 < sys.marginalGainH n kMax (lam kMax) ∧ k = kMax then 1 else 0
      else
        0 := rfl

/-- Projected dual subgradient update `\lambda^{(t+1)}_k = max(0, \lambda^{(t)}_k - \theta^{(t)}_k
(P^D_max - \sum_n x^n_k))` (Eq. `(34)`). -/
def dualSubgradUpdate (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (step : Fin K → ℝ) (x : Fin N → Fin K → ℝ) (k : Fin K) : ℝ :=
  max 0 (lam k - step k * (sys.maxD2dPower - ∑ n : Fin N, x n k))

lemma dualSubgradUpdate_def (sys : NomaD2dSystem N M K) (lam : Fin K → ℝ)
    (step : Fin K → ℝ) (x : Fin N → Fin K → ℝ) (k : Fin K) :
    sys.dualSubgradUpdate lam step x k =
      max 0 (lam k - step k * (sys.maxD2dPower - ∑ n : Fin N, x n k)) := rfl

/-- State of the Dual-Based Iterative Resource Allocation (DBIRA) algorithm (Algorithm 1). -/
structure DbiraState (N K : ℕ) where
  /-- Current subchannel assignment variables `α^n_k`. -/
  alpha : Fin N → Fin K → ℝ
  /-- Current auxiliary D2D power variables `x^n_k`. -/
  auxPower : Fin N → Fin K → ℝ
  /-- Current dual multipliers `λ_k`. -/
  lam : Fin K → ℝ
  /-- Current objective value `R^D_max`. -/
  objVal : ℝ

/-- Initial state of DBIRA at iteration `0` (Algorithm 1, Steps 1–2). -/
def dbiraInit (lam₀ : Fin K → ℝ) : DbiraState N K where
  alpha := fun _ _ ↦ 0
  auxPower := fun _ _ ↦ 0
  lam := lam₀
  objVal := 0

/-- Single DBIRA iteration updating primal variables `(α, x)`, dual variables `λ`, and
objective `R^D_max` (Algorithm 1, Steps 4–9). -/
noncomputable def dbiraStep (sys : NomaD2dSystem N M K) (step : Fin K → ℝ)
    (st : DbiraState N K) : DbiraState N K :=
  let α' : Fin N → Fin K → ℝ := sys.dbiraAssignment st.lam
  let x' : Fin N → Fin K → ℝ := fun n k ↦ α' n k * sys.optAuxPowerFactor n k (st.lam k)
  let lam' : Fin K → ℝ := sys.dualSubgradUpdate st.lam step x'
  let obj' : ℝ := sys.p3Objective α' x'
  { alpha := α', auxPower := x', lam := lam', objVal := obj' }

/-- `T`-step trajectory of the DBIRA algorithm given step-size schedule `steps : ℕ → Fin K → ℝ`. -/
noncomputable def dbiraRun (sys : NomaD2dSystem N M K) (lam₀ : Fin K → ℝ)
    (steps : ℕ → Fin K → ℝ) : ℕ → DbiraState N K
  | 0 => dbiraInit lam₀
  | t + 1 => sys.dbiraStep (steps t) (sys.dbiraRun lam₀ steps t)

/-- Concrete non-degenerate `2 × 2 × 2` NOMA-D2D underlay system witness (`N = 2` subchannels,
`M = 2` CUs per subchannel, `K = 2` D2D pairs) demonstrating joint satisfiability of all
system assumptions and baseline CU rate feasibility. -/
def sampleSystem : NomaD2dSystem 2 2 2 where
  cuGain := fun _ i ↦ if i = 0 then 1 else 2
  cuGain_pos := by intro _ i; fin_cases i <;> norm_num
  cuGain_mono := by
    intro _ i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  d2dToCuGain := fun n k i ↦ if k = n then (if i = 0 then 1 / 2 else 1 / 4) else 1 / 8
  d2dToCuGain_nonneg := by
    intro n k i; fin_cases n <;> fin_cases k <;> fin_cases i <;> norm_num
  d2dGain := fun _ _ ↦ 2
  d2dGain_pos := by intro _ _; norm_num
  bsToD2dGain := fun _ _ ↦ 1 / 2
  bsToD2dGain_nonneg := by intro _ _; norm_num
  noisePower := 1 / 4
  noisePower_pos := by norm_num
  minCuRate := fun _ _ ↦ 1
  minCuRate_pos := by intro _ _; norm_num
  maxBsPower := 4
  maxBsPower_pos := by norm_num
  maxD2dPower := 2
  maxD2dPower_pos := by norm_num

end NomaD2dSystem

end Papers.arxiv_1710_05149
