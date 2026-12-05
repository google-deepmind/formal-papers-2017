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

public import Papers.arxiv_1710_05149.ConvexPerspective
public import Papers.arxiv_1710_05149.DualKktAndDbira
public import Papers.arxiv_1710_05149.SicAndCuPower

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Reduction from $\mathcal{P}1$ to $\mathcal{P}2$ and End-to-End DBIRA Optimality

Formalization of Section III.B problem reduction (`(20)`–`(25c)` and Remark on SIC order
protection) and end-to-end global optimality of Algorithm 1 (DBIRA) for the original
mixed-integer resource allocation problem $\mathcal{P}1$ in `arXiv:1710.05149v1`:

1. **BS power budget reduction `(20)`–`(21)`**:
   - `bsPower_assigned_le_iff` and `bsPower_assigned_le_iff_le_bsPowerCapD2d`: equivalence between
     the BS total power constraint $\sum_i p^{n*}_i \le P^C_{\max}$ and the per-subchannel D2D
     power cap $q^n_k \le (P^C_{\max} - \sum_j \Gamma^n_j \Delta^n_j) / \sum_j \Gamma^n_j
     \xi^n_{k,j}$.
2. **SIC decoding order reduction `(22)`–`(23)` and Remark**:
   - `deltaCoeff_antitone`, `sicAdjacentCond_sc_assigned_iff`,
     `sicAdjacentCond_remark_unconstrained`, `sicAdjacentCond_sc_assigned_iff_le_inf`, and
     `sicAdjacentCond_sc_of_unassigned`.
3. **Reduced D2D rate identity `(24)`**:
   - `d2dRate_optCuPower_eq_reduced`: exact reformulation of $R^n_k(p^*, q)$ as
     $\log_2(1 + d^n_k q^n_k / (q^n_k + e^n_k))$.
4. **Equivalence of $\mathcal{P}1$ and $\mathcal{P}2$ (`(25a)`–`(25c)`), DBIRA global optimality
   for $\mathcal{P}1$, and joint non-vacuity**:
   - `isP2Feasible_of_isP1Feasible`, `p1Objective_le_p2Objective_of_isP1Feasible`,
     `isP1Feasible_of_isP2Feasible`, `p1Objective_eq_p2Objective_of_isP2Feasible`,
     `dbira_p1_global_optimality`, and `sampleSystem_p1_and_p2_feasible`.

## Main declarations

- `Papers.arxiv_1710_05149.NomaD2dSystem.bsPower_assigned_le_iff`
- `Papers.arxiv_1710_05149.NomaD2dSystem.bsPower_assigned_le_iff_le_bsPowerCapD2d`
- `Papers.arxiv_1710_05149.NomaD2dSystem.deltaCoeff_antitone`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicAdjacentCond_sc_assigned_iff`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicAdjacentCond_remark_unconstrained`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sicAdjacentCond_sc_assigned_iff_le_inf`
- `Papers.arxiv_1710_05149.NomaD2dSystem.d2dRate_optCuPower_eq_reduced`
- `Papers.arxiv_1710_05149.NomaD2dSystem.isP2Feasible_of_isP1Feasible`
- `Papers.arxiv_1710_05149.NomaD2dSystem.p1Objective_le_p2Objective_of_isP1Feasible`
- `Papers.arxiv_1710_05149.NomaD2dSystem.isP1Feasible_of_isP2Feasible`
- `Papers.arxiv_1710_05149.NomaD2dSystem.p1Objective_eq_p2Objective_of_isP2Feasible`
- `Papers.arxiv_1710_05149.NomaD2dSystem.dbira_p1_global_optimality`
- `Papers.arxiv_1710_05149.NomaD2dSystem.sampleSystem_p1_and_p2_feasible`

## Source correspondence

Corresponds to `Final_2017_09_27_NOMA_D2D_Uderlay_RA_Onecolumn.tex`
(`arXiv:1710.05149v1`, Section III.B lines 227–269 and Section IV Algorithm 1):
- Eqs. `(20)`–`(21)` (`\label{c7}`, lines 229–237): `bsPower_assigned_le_iff`,
  `bsPower_assigned_le_iff_le_bsPowerCapD2d`.
- Eqs. `(22)`–`(23)` and Remark (`\label{c6}`, lines 238–250):
  `deltaCoeff_antitone`, `sicAdjacentCond_sc_assigned_iff`,
  `sicAdjacentCond_remark_unconstrained`, `sicAdjacentCond_sc_assigned_iff_le_inf`.
- Eq. `(24)` (`\label{Rkn}`, lines 252–256): `d2dRate_optCuPower_eq_reduced`.
- Eqs. `(25a)`–`(25c)` (`\label{Rmax}`, lines 257–268):
  `isP2Feasible_of_isP1Feasible`, `p1Objective_le_p2Objective_of_isP1Feasible`,
  `isP1Feasible_of_isP2Feasible`, `p1Objective_eq_p2Objective_of_isP2Feasible`.
- Algorithm 1 (`\label{alg1}`, lines 365–380): `dbira_p1_global_optimality`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1710_05149.NomaD2dSystem

variable {N M K : ℕ}

/-! ### 1. BS Power-Budget Reduction `(20)`–`(21)` -/

private lemma channelAssignCond_unique_of_eq_one {α : Fin N → Fin K → ℝ}
    (hassign : ChannelAssignCond N K α) {n : Fin N} {k : Fin K} (hk : α n k = 1) :
    ∀ k' ≠ k, α n k' = 0 := by
  rw [channelAssignCond_iff] at hassign
  rcases hassign with ⟨hbin, hsum⟩
  intro k' hne
  rcases hbin n k' with h0 | h1
  · exact h0
  · exfalso
    have hle : α n k + α n k' ≤ ∑ j : Fin K, α n j := by
      have hsub : ({k, k'} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ α n j := fun j _ ↦ by
        rcases hbin n j with hj0 | hj1 <;> linarith
      calc α n k + α n k'
          = ∑ j ∈ ({k, k'} : Finset (Fin K)), α n j := by
            rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ j ∈ Finset.univ, α n j := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
            hnonneg j hj
    linarith [hsum n]

private lemma channelAssignCond_cases (α : Fin N → Fin K → ℝ)
    (hassign : ChannelAssignCond N K α) (n : Fin N) :
    (∀ k, α n k = 0) ∨ ∃ k, α n k = 1 ∧ ∀ k' ≠ k, α n k' = 0 := by
  by_cases hall : ∀ k, α n k = 0
  · exact Or.inl hall
  · push Not at hall
    rcases hall with ⟨k, hk⟩
    have hbin := ((channelAssignCond_iff N K α).mp hassign).1 n k
    have hk1 : α n k = 1 := hbin.resolve_left hk
    exact Or.inr ⟨k, hk1, channelAssignCond_unique_of_eq_one hassign hk1⟩

/-- Equivalence `(20)` for the BS total transmit power constraint on subchannel `n` when
exclusively assigned to D2D pair `k`. -/
theorem bsPower_assigned_le_iff (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) :
    ∑ i : Fin M, sys.optCuPower α q n i ≤ sys.maxBsPower ↔
      ∑ j : Fin M, sys.gammaWeight n j * (q n k * sys.xiCoeff n k j + sys.deltaCoeff n j) ≤
        sys.maxBsPower := by
  simp_rw [sys.optCuPowerAssigned_eq_optCuPower hk hk']
  rw [sys.optCuPowerAssigned_sum_eq]

private lemma sum_gammaWeight_mul_xi_add_delta (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K) (q_k : ℝ) :
    (∑ j : Fin M, sys.gammaWeight n j * (q_k * sys.xiCoeff n k j + sys.deltaCoeff n j)) =
      q_k * (∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j) +
        ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j := by
  have hterm : ∀ j : Fin M,
      sys.gammaWeight n j * (q_k * sys.xiCoeff n k j + sys.deltaCoeff n j) =
        q_k * (sys.gammaWeight n j * sys.xiCoeff n k j) +
          sys.gammaWeight n j * sys.deltaCoeff n j := fun _ ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Equivalent explicit D2D power upper bound `(21)` on subchannel `n` when D2D pair `k` produces
positive weighted interference to CUs (`hasD2dToCuInterf n k`). -/
theorem bsPower_assigned_le_iff_le_bsPowerCapD2d (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (hint : sys.hasD2dToCuInterf n k) :
    ∑ i : Fin M, sys.optCuPower α q n i ≤ sys.maxBsPower ↔
      q n k ≤ sys.bsPowerCapD2d n k := by
  rw [sys.bsPower_assigned_le_iff hk hk', sys.bsPowerCapD2d_def]
  rw [sys.hasD2dToCuInterf_iff n k] at hint
  rw [sys.sum_gammaWeight_mul_xi_add_delta n k (q n k), le_div_iff₀ hint]
  constructor <;> intro h <;> linarith

/-- When D2D pair `k` causes zero weighted interference to CUs on subchannel `n`, the BS power
constraint reduces to baseline CU power feasibility independent of `q^n_k`. -/
theorem bsPower_assigned_le_of_uninterf (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (hnoint : ¬ sys.hasD2dToCuInterf n k) :
    ∑ i : Fin M, sys.optCuPower α q n i ≤ sys.maxBsPower ↔
      ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j ≤ sys.maxBsPower := by
  rw [sys.bsPower_assigned_le_iff hk hk']
  rw [sys.hasD2dToCuInterf_iff n k] at hnoint
  have hnonneg : 0 ≤ ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [sys.xiCoeff_def]
    exact mul_nonneg (sys.gammaWeight_pos n j).le
      (div_nonneg (sys.d2dToCuGain_nonneg n k j) (sys.cuGain_pos n j).le)
  have hzero : ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j = 0 :=
    le_antisymm (not_lt.mp hnoint) hnonneg
  rw [sys.sum_gammaWeight_mul_xi_add_delta n k (q n k), hzero, mul_zero, zero_add]

/-! ### 2. SIC Decoding Order Reduction `(22)`–`(23)` and Remark -/

/-- Normalized noise power `\Delta^n_i = \sigma^2 / |h^n_i|^2` is antitone in the CU index `i`
because BS-to-CU channel gains are nondecreasing (line 242). -/
theorem deltaCoeff_antitone (sys : NomaD2dSystem N M K) (n : Fin N) :
    Antitone (sys.deltaCoeff n) := by
  intro i j hij
  rw [sys.deltaCoeff_def, sys.deltaCoeff_def]
  exact div_le_div_of_nonneg_left sys.noisePower_pos.le (sys.cuGain_pos n i)
    (sys.cuGain_mono n hij)

/-- Reformulation `(22)` of the adjacent SIC decoding order constraints on subchannel `n` when
exclusively assigned to D2D pair `k`. -/
theorem sicAdjacentCond_sc_assigned_iff (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) :
    (∀ (i : Fin M) (hi : i.1 + 1 < M),
      (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' ⟨i.1 + 1, hi⟩ + sys.noisePower) /
          sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
        (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' i + sys.noisePower) /
          sys.cuGain n i) ↔
      ∀ (i : Fin M) (hi : i.1 + 1 < M),
        q n k * sys.xiCoeff n k ⟨i.1 + 1, hi⟩ + sys.deltaCoeff n ⟨i.1 + 1, hi⟩ ≤
          q n k * sys.xiCoeff n k i + sys.deltaCoeff n i := by
  have hterm : ∀ j : Fin M,
      (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' j + sys.noisePower) /
          sys.cuGain n j =
        q n k * sys.xiCoeff n k j + sys.deltaCoeff n j := by
    intro j
    have hsc := sys.scInterf_eq_of_assigned (q := q) hk hk' j
    rw [sys.scInterf_def] at hsc
    rw [hsc, sys.xiCoeff_def, sys.deltaCoeff_def]
    ring
  simp_rw [hterm]

/-- Remark on SIC order protection (line 250): if `\xi^n_{k,i} \ge \xi^n_{k,i+1}` for all
adjacent CU pairs, the SIC decoding order constraints hold for every `q^n_k \ge 0` without any
additional power cap. -/
theorem sicAdjacentCond_remark_unconstrained (sys : NomaD2dSystem N M K)
    (n : Fin N) (k : Fin K)
    (hmono : ∀ r : Fin (M - 1),
      sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ ≤ sys.xiCoeff n k ⟨r.1, by omega⟩)
    {q_k : ℝ} (hq : 0 ≤ q_k) :
    ∀ r : Fin (M - 1),
      q_k * sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ + sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ ≤
        q_k * sys.xiCoeff n k ⟨r.1, by omega⟩ + sys.deltaCoeff n ⟨r.1, by omega⟩ := by
  intro r
  have hxi := mul_le_mul_of_nonneg_left (hmono r) hq
  have hle_fin : (⟨r.1, by omega⟩ : Fin M) ≤ ⟨r.1 + 1, by omega⟩ :=
    Fin.mk_le_mk.mpr (Nat.le_succ r.1)
  have hdelta := sys.deltaCoeff_antitone n hle_fin
  linarith

/-- Equivalence `(23)` and Remark (lines 246–250): when subchannel `n` is exclusively assigned to
D2D pair `k` with `q^n_k \ge 0`, the adjacent SIC decoding order constraints on `n` hold iff
`q^n_k` is bounded above by the minimum pairwise SIC threshold over `SicBoundSet n k`. -/
theorem sicAdjacentCond_sc_assigned_iff_le_inf (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (hqk : 0 ≤ q n k) :
    (∀ (i : Fin M) (hi : i.1 + 1 < M),
      (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' ⟨i.1 + 1, hi⟩ + sys.noisePower) /
          sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
        (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' i + sys.noisePower) /
          sys.cuGain n i) ↔
      ∀ hne : (sys.SicBoundSet n k).Nonempty,
        q n k ≤ (sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k) := by
  rw [sys.sicAdjacentCond_sc_assigned_iff hk hk']
  have hidx :
      (∀ (i : Fin M) (hi : i.1 + 1 < M),
        q n k * sys.xiCoeff n k ⟨i.1 + 1, hi⟩ + sys.deltaCoeff n ⟨i.1 + 1, hi⟩ ≤
          q n k * sys.xiCoeff n k i + sys.deltaCoeff n i) ↔
      ∀ r : Fin (M - 1),
        q n k * sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ + sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ ≤
          q n k * sys.xiCoeff n k ⟨r.1, by omega⟩ + sys.deltaCoeff n ⟨r.1, by omega⟩ := by
    constructor
    · intro h r
      exact h ⟨r.1, Nat.lt_of_lt_pred r.2⟩ (Nat.add_lt_of_lt_sub r.2)
    · intro h i hi
      exact h ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
  rw [hidx]
  have hpair :
      (∀ r : Fin (M - 1),
        q n k * sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ + sys.deltaCoeff n ⟨r.1 + 1, by omega⟩ ≤
          q n k * sys.xiCoeff n k ⟨r.1, by omega⟩ + sys.deltaCoeff n ⟨r.1, by omega⟩) ↔
      ∀ r ∈ sys.SicBoundSet n k, q n k ≤ sys.sicPairBound n k r := by
    constructor
    · intro h r hr
      rw [sys.sicBoundSet_def, Finset.mem_filter] at hr
      rcases hr with ⟨_, hxi⟩
      rw [sys.sicPairBound_def]
      have hneg : sys.xiCoeff n k ⟨r.1, by omega⟩ - sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ < 0 :=
        sub_neg.mpr hxi
      rw [le_div_iff_of_neg hneg]
      have hr' := h r
      linarith
    · intro h r
      by_cases hmem : r ∈ sys.SicBoundSet n k
      · have hbnd := h r hmem
        rw [sys.sicBoundSet_def, Finset.mem_filter] at hmem
        rcases hmem with ⟨_, hxi⟩
        rw [sys.sicPairBound_def] at hbnd
        have hneg : sys.xiCoeff n k ⟨r.1, by omega⟩ - sys.xiCoeff n k ⟨r.1 + 1, by omega⟩ < 0 :=
          sub_neg.mpr hxi
        rw [le_div_iff_of_neg hneg] at hbnd
        linarith
      · rw [sys.sicBoundSet_def, Finset.mem_filter] at hmem
        push Not at hmem
        have hxi := mul_le_mul_of_nonneg_left (hmem (Finset.mem_univ r)) hqk
        have hle_fin : (⟨r.1, by omega⟩ : Fin M) ≤ ⟨r.1 + 1, by omega⟩ :=
          Fin.mk_le_mk.mpr (Nat.le_succ r.1)
        have hdelta := sys.deltaCoeff_antitone n hle_fin
        linarith
  rw [hpair]
  constructor
  · intro h hne
    rw [Finset.le_inf'_iff]
    exact h
  · intro h r hr
    exact (Finset.le_inf'_iff _ _).mp (h ⟨r, hr⟩) r hr

/-- When no D2D pair is assigned to subchannel `n`, the adjacent SIC decoding order condition on
`n` holds automatically because `\Delta^n_{i+1} \le \Delta^n_i`. -/
theorem sicAdjacentCond_sc_of_unassigned (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} (hunassigned : ∀ k, α n k = 0)
    (i : Fin M) (hi : i.1 + 1 < M) :
    (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' ⟨i.1 + 1, hi⟩ + sys.noisePower) /
        sys.cuGain n ⟨i.1 + 1, hi⟩ ≤
      (∑ k' : Fin K, α n k' * q n k' * sys.d2dToCuGain n k' i + sys.noisePower) /
        sys.cuGain n i := by
  have hsc₁ := sys.scInterf_eq_zero_of_unassigned (q := q) hunassigned ⟨i.1 + 1, hi⟩
  have hsc₀ := sys.scInterf_eq_zero_of_unassigned (q := q) hunassigned i
  rw [sys.scInterf_def] at hsc₁ hsc₀
  rw [hsc₁, hsc₀, zero_add, ← sys.deltaCoeff_def, ← sys.deltaCoeff_def]
  exact sys.deltaCoeff_antitone n (Fin.mk_le_mk.mpr (Nat.le_succ i.1))

/-! ### 3. Reduced D2D Achievable Rate Identity `(24)` -/

/-- Exact reformulation `(24)` of the achievable rate of D2D pair `k` on subchannel `n` under
optimal CU power allocation `optCuPower α q` when `n` is exclusively assigned to `k`. -/
theorem d2dRate_optCuPower_eq_reduced (sys : NomaD2dSystem N M K)
    {α q : Fin N → Fin K → ℝ} {n : Fin N} {k : Fin K}
    (hk : α n k = 1) (hk' : ∀ k' ≠ k, α n k' = 0) (hqk : 0 ≤ q n k)
    (hg : 0 < sys.bsToD2dGain n k) (hint : sys.hasD2dToCuInterf n k) :
    sys.d2dRate (sys.optCuPower α q) q n k = sys.reducedD2dRate n k (q n k) := by
  rw [sys.d2dRate_def, sys.reducedD2dRate_def]
  congr 2
  rw [sys.d2dSinr_def, sys.dCoeff_def, sys.eCoeff_def]
  simp_rw [sys.optCuPowerAssigned_eq_optCuPower hk hk']
  rw [sys.optCuPowerAssigned_sum_eq]
  rw [sys.hasD2dToCuInterf_iff n k] at hint
  set Sxi := ∑ j : Fin M, sys.gammaWeight n j * sys.xiCoeff n k j
  set Sdelta := ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j
  have hden_pos : 0 < sys.bsToD2dGain n k * Sxi := mul_pos hg hint
  have hSdelta_nonneg : 0 ≤ Sdelta := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [sys.deltaCoeff_def]
    exact mul_nonneg (sys.gammaWeight_pos n j).le
      (div_nonneg sys.noisePower_pos.le (sys.cuGain_pos n j).le)
  rw [sys.sum_gammaWeight_mul_xi_add_delta n k (q n k)]
  have hσ : 0 < sys.noisePower := sys.noisePower_pos
  have hbg : 0 < sys.bsToD2dGain n k := hg
  have hdenom₁ : 0 < sys.bsToD2dGain n k * (q n k * Sxi + Sdelta) + sys.noisePower := by
    positivity
  dsimp only [Sxi, Sdelta] at hdenom₁
  have hdenom₂ :
      0 < q n k + (sys.bsToD2dGain n k * Sdelta + sys.noisePower) /
        (sys.bsToD2dGain n k * Sxi) := by
    positivity
  have hden_ne : sys.bsToD2dGain n k * Sxi ≠ 0 := hden_pos.ne'
  field_simp [hden_ne, hdenom₁.ne', hdenom₂.ne']
  ring

/-! ### 4. Equivalence of Problems $\mathcal{P}1$ and $\mathcal{P}2$ and DBIRA Optimality -/

/-- Projection from any feasible solution `(p, \alpha, q)` of mixed-integer problem `\mathcal{P}1`
to a feasible solution `(\alpha, \alpha \cdot q)` of reduced problem `\mathcal{P}2`
(Eqs. `(25a)`–`(25c)`). -/
theorem isP2Feasible_of_isP1Feasible (sys : NomaD2dSystem N M K)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ}
    (h : sys.IsP1Feasible p α q) :
    sys.IsP2Feasible α (fun n k ↦ α n k * q n k) := by
  rw [sys.isP1Feasible_iff] at h
  rcases h with ⟨hp_nonneg, hq_nonneg, hsic, hassign, hrate, hd2d_pow, hbs_pow⟩
  have hbin := ((channelAssignCond_iff N K α).mp hassign).1
  rw [sys.isP2Feasible_iff]
  refine ⟨hassign, ?_, ?_⟩
  · intro k
    have hterm : ∀ n : Fin N, α n k * (α n k * q n k) = α n k * q n k := by
      intro n
      rcases hbin n k with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hterm]
    exact hd2d_pow k
  · intro n k
    rcases hbin n k with h0 | h1
    · rw [h0, zero_mul]
      exact ⟨le_rfl, sys.maxD2dPowerBound_nonneg n k⟩
    · rw [h1, one_mul]
      refine ⟨hq_nonneg n k, ?_⟩
      have hk' := channelAssignCond_unique_of_eq_one hassign h1
      have hα_nonneg : ∀ n' k', 0 ≤ α n' k' := fun n' k' ↦ by
        rcases hbin n' k' with hj0 | hj1 <;> linarith
      have hbs_opt : ∑ i : Fin M, sys.optCuPower α q n i ≤ sys.maxBsPower :=
        (sys.sum_optCuPower_le_of_cuRate_ge (hp_nonneg n) (hα_nonneg n)
          (hq_nonneg n) (hrate n)).trans (hbs_pow n)
      have hsic_inf : ∀ hne : (sys.SicBoundSet n k).Nonempty,
          q n k ≤ (sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k) :=
        (sys.sicAdjacentCond_sc_assigned_iff_le_inf h1 hk' (hq_nonneg n k)).mp (hsic n)
      rw [sys.maxD2dPowerBound_def n k]
      split_ifs with hint hne₁ hne₂
      · have hcap : q n k ≤ sys.bsPowerCapD2d n k :=
          (sys.bsPower_assigned_le_iff_le_bsPowerCapD2d h1 hk' hint).mp hbs_opt
        exact le_min (le_trans hcap (le_max_right 0 _)) (hsic_inf hne₁)
      · have hcap : q n k ≤ sys.bsPowerCapD2d n k :=
          (sys.bsPower_assigned_le_iff_le_bsPowerCapD2d h1 hk' hint).mp hbs_opt
        exact le_trans hcap (le_max_right 0 _)
      · have hmax : q n k ≤ sys.maxD2dPower := by
          have hsingle : α n k * q n k ≤ ∑ m : Fin N, α m k * q m k :=
            Finset.single_le_sum (fun m _ ↦ mul_nonneg (hα_nonneg m k) (hq_nonneg m k))
              (Finset.mem_univ n)
          rw [h1, one_mul] at hsingle
          exact hsingle.trans (hd2d_pow k)
        exact le_min hmax (hsic_inf hne₂)
      · have hsingle : α n k * q n k ≤ ∑ m : Fin N, α m k * q m k :=
          Finset.single_le_sum (fun m _ ↦ mul_nonneg (hα_nonneg m k) (hq_nonneg m k))
            (Finset.mem_univ n)
        rw [h1, one_mul] at hsingle
        exact hsingle.trans (hd2d_pow k)

/-- Projection from `\mathcal{P}1` to `\mathcal{P}2` does not decrease the objective value. -/
theorem p1Objective_le_p2Objective_of_isP1Feasible (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {p : Fin N → Fin M → ℝ} {α q : Fin N → Fin K → ℝ}
    (h : sys.IsP1Feasible p α q) :
    sys.p1Objective p α q ≤ sys.p2Objective α (fun n k ↦ α n k * q n k) := by
  have hcopy := h
  rw [sys.isP1Feasible_iff] at hcopy
  rcases hcopy with ⟨hp_nonneg, hq_nonneg, _, hassign, hrate, _, _⟩
  have hbin := ((channelAssignCond_iff N K α).mp hassign).1
  have hα_nonneg : ∀ n k, 0 ≤ α n k := fun n k ↦ by
    rcases hbin n k with hj0 | hj1 <;> linarith
  have hle := sys.p1Objective_le_optCuPower hp_nonneg hα_nonneg hq_nonneg hrate
  have heq : sys.p1Objective (sys.optCuPower α q) α q =
      sys.p2Objective α (fun n k ↦ α n k * q n k) := by
    rw [sys.p1Objective_def, sys.p2Objective_def]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rcases hbin n k with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul]
      have hk' := channelAssignCond_unique_of_eq_one hassign h1
      exact sys.d2dRate_optCuPower_eq_reduced h1 hk' (hq_nonneg n k) (hg n k) (hint n k)
  linarith

/-- Lifting from any feasible solution `(\alpha, q)` of reduced problem `\mathcal{P}2` to a
feasible solution `(optCuPower \alpha q, \alpha, q)` of `\mathcal{P}1` under baseline CU power
feasibility (Eqs. `(25a)`–`(25c)`). -/
theorem isP1Feasible_of_isP2Feasible (sys : NomaD2dSystem N M K)
    (hbase : ∀ n : Fin N,
      ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j ≤ sys.maxBsPower)
    {α q : Fin N → Fin K → ℝ} (h : sys.IsP2Feasible α q) :
    sys.IsP1Feasible (sys.optCuPower α q) α q := by
  rw [sys.isP2Feasible_iff] at h
  rcases h with ⟨hassign, hd2d_pow, hbnd⟩
  have hbin := ((channelAssignCond_iff N K α).mp hassign).1
  have hα_nonneg : ∀ n k, 0 ≤ α n k := fun n k ↦ by
    rcases hbin n k with hj0 | hj1 <;> linarith
  have hq_nonneg : ∀ n k, 0 ≤ q n k := fun n k ↦ (hbnd n k).1
  rw [sys.isP1Feasible_iff]
  refine ⟨?_, hq_nonneg, ?_, hassign, ?_, hd2d_pow, ?_⟩
  · intro n i
    exact sys.optCuPower_nonneg (hα_nonneg n) (hq_nonneg n) i
  · intro n i hi
    rcases channelAssignCond_cases α hassign n with hunasg | ⟨k, hk, hk'⟩
    · exact sys.sicAdjacentCond_sc_of_unassigned hunasg i hi
    · have hq_le := (hbnd n k).2
      rw [sys.maxD2dPowerBound_def n k] at hq_le
      have hinf : ∀ hne : (sys.SicBoundSet n k).Nonempty,
          q n k ≤ (sys.SicBoundSet n k).inf' hne (sys.sicPairBound n k) := by
        intro hne
        split_ifs at hq_le with hint
        · exact (le_min_iff.mp hq_le).2
        · exact (le_min_iff.mp hq_le).2
      exact (sys.sicAdjacentCond_sc_assigned_iff_le_inf hk hk' (hq_nonneg n k)).mpr hinf i hi
  · intro n i
    exact le_of_eq (sys.optCuPower_cuRate_eq hα_nonneg hq_nonneg n i).symm
  · intro n
    rcases channelAssignCond_cases α hassign n with hunasg | ⟨k, hk, hk'⟩
    · rw [sys.sum_optCuPower_eq_of_unassigned hunasg]
      exact hbase n
    · by_cases hint : sys.hasD2dToCuInterf n k
      · rw [sys.bsPower_assigned_le_iff_le_bsPowerCapD2d hk hk' hint]
        have hq_le := (hbnd n k).2
        rw [sys.maxD2dPowerBound_def n k] at hq_le
        have hmax_le : q n k ≤ max 0 (sys.bsPowerCapD2d n k) := by
          split_ifs at hq_le with hint'
          · exact (le_min_iff.mp hq_le).1
          · exact hq_le
        have hcap_nonneg : 0 ≤ sys.bsPowerCapD2d n k := by
          rw [sys.bsPowerCapD2d_def]
          have hint' := hint
          rw [sys.hasD2dToCuInterf_iff n k] at hint'
          exact div_nonneg (sub_nonneg.mpr (hbase n)) hint'.le
        rwa [max_eq_right hcap_nonneg] at hmax_le
      · rw [sys.bsPower_assigned_le_of_uninterf hk hk' hint]
        exact hbase n

/-- Lifting a feasible solution `(\alpha, q)` of `\mathcal{P}2` to `(optCuPower \alpha q, \alpha,
q)` preserves the D2D sum-rate objective exactly. -/
theorem p1Objective_eq_p2Objective_of_isP2Feasible (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    {α q : Fin N → Fin K → ℝ} (h : sys.IsP2Feasible α q) :
    sys.p1Objective (sys.optCuPower α q) α q = sys.p2Objective α q := by
  rw [sys.isP2Feasible_iff] at h
  rcases h with ⟨hassign, _, hbnd⟩
  have hbin := ((channelAssignCond_iff N K α).mp hassign).1
  rw [sys.p1Objective_def, sys.p2Objective_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rcases hbin n k with h0 | h1
  · simp [h0]
  · simp only [h1, one_mul]
    have hk' := channelAssignCond_unique_of_eq_one hassign h1
    exact sys.d2dRate_optCuPower_eq_reduced h1 hk' (hbnd n k).1 (hg n k) (hint n k)

/-- End-to-end global optimality of Algorithm 1 (DBIRA) for the original mixed-integer resource
allocation problem `\mathcal{P}1` whenever primal power feasibility and complementary slackness
hold (Algorithm 1). -/
theorem dbira_p1_global_optimality (sys : NomaD2dSystem N M K)
    (hg : ∀ n k, 0 < sys.bsToD2dGain n k) (hint : ∀ n k, sys.hasD2dToCuInterf n k)
    (hbase : ∀ n : Fin N,
      ∑ j : Fin M, sys.gammaWeight n j * sys.deltaCoeff n j ≤ sys.maxBsPower)
    {lam : Fin K → ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hpow : ∀ k, ∑ n : Fin N,
      sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k) ≤ sys.maxD2dPower)
    (hcs : ∀ k, lam k * (sys.maxD2dPower -
      ∑ n : Fin N, sys.dbiraAssignment lam n k * sys.optAuxPowerFactor n k (lam k)) = 0) :
    let α := sys.dbiraAssignment lam
    let q := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
    let p := sys.optCuPower α q
    sys.IsP1Feasible p α q ∧
      ∀ p' α' q', sys.IsP1Feasible p' α' q' → sys.p1Objective p' α' q' ≤ sys.p1Objective p α q := by
  dsimp only
  let α := sys.dbiraAssignment lam
  let q := fun n k ↦ α n k * sys.optAuxPowerFactor n k (lam k)
  let p := sys.optCuPower α q
  have hopt := sys.dbira_global_optimality_of_complementary_slackness hg hint hlam hpow hcs
  dsimp only at hopt
  rcases hopt with ⟨_, _, hP2, hP2_opt⟩
  refine ⟨sys.isP1Feasible_of_isP2Feasible hbase hP2, ?_⟩
  intro p' α' q' hfeas'
  have hproj := sys.isP2Feasible_of_isP1Feasible hfeas'
  have hle1 := sys.p1Objective_le_p2Objective_of_isP1Feasible hg hint hfeas'
  have hle2 := hP2_opt α' (fun n k ↦ α' n k * q' n k) hproj
  have heq := sys.p1Objective_eq_p2Objective_of_isP2Feasible hg hint hP2
  linarith

private lemma sampleSystem_gammaWeight_zero (n : Fin 2) :
    NomaD2dSystem.sampleSystem.gammaWeight n 0 = 1 := by
  rw [NomaD2dSystem.gammaWeight_def]
  have hfilt : (Finset.univ.filter (fun l : Fin 2 ↦ l < (0 : Fin 2))) = ∅ := by decide
  rw [hfilt, Finset.sum_empty]
  change (2 : ℝ) ^ (0 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) = 1
  norm_num

private lemma sampleSystem_gammaWeight_one (n : Fin 2) :
    NomaD2dSystem.sampleSystem.gammaWeight n 1 = 2 := by
  rw [NomaD2dSystem.gammaWeight_def]
  have hfilt : (Finset.univ.filter (fun l : Fin 2 ↦ l < (1 : Fin 2))) = {0} := by decide
  rw [hfilt, Finset.sum_singleton]
  change (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) = 2
  norm_num

private lemma sampleSystem_delta_sum (n : Fin 2) :
    (∑ j : Fin 2, NomaD2dSystem.sampleSystem.gammaWeight n j *
      NomaD2dSystem.sampleSystem.deltaCoeff n j) = 1 / 2 := by
  rw [Fin.sum_univ_two, sampleSystem_gammaWeight_zero, sampleSystem_gammaWeight_one,
    NomaD2dSystem.deltaCoeff_def, NomaD2dSystem.deltaCoeff_def]
  change 1 * ((1 / 4 : ℝ) / 1) + 2 * ((1 / 4 : ℝ) / 2) = 1 / 2
  norm_num

private lemma sampleSystem_xi_sum (n k : Fin 2) :
    (∑ j : Fin 2, NomaD2dSystem.sampleSystem.gammaWeight n j *
      NomaD2dSystem.sampleSystem.xiCoeff n k j) = if k = n then 3 / 4 else 1 / 4 := by
  rw [Fin.sum_univ_two, sampleSystem_gammaWeight_zero, sampleSystem_gammaWeight_one,
    NomaD2dSystem.xiCoeff_def, NomaD2dSystem.xiCoeff_def]
  fin_cases n <;> fin_cases k
  · simp only [Fin.zero_eta, ↓reduceIte]
    change 1 * ((1 / 2 : ℝ) / 1) + 2 * ((1 / 4 : ℝ) / 2) = 3 / 4
    norm_num
  · change 1 * ((1 / 8 : ℝ) / 1) + 2 * ((1 / 8 : ℝ) / 2) = 1 / 4
    norm_num
  · change 1 * ((1 / 8 : ℝ) / 1) + 2 * ((1 / 8 : ℝ) / 2) = 1 / 4
    norm_num
  · simp only [Fin.mk_one, ↓reduceIte]
    change 1 * ((1 / 2 : ℝ) / 1) + 2 * ((1 / 4 : ℝ) / 2) = 3 / 4
    norm_num

private lemma sampleSystem_maxD2dPowerBound_diag (n : Fin 2) :
    NomaD2dSystem.sampleSystem.maxD2dPowerBound n n = 14 / 3 := by
  rw [NomaD2dSystem.maxD2dPowerBound_def]
  have hinterf : NomaD2dSystem.sampleSystem.hasD2dToCuInterf n n := by
    rw [NomaD2dSystem.hasD2dToCuInterf_iff, sampleSystem_xi_sum]
    simp
  have hsic : ¬ (NomaD2dSystem.sampleSystem.SicBoundSet n n).Nonempty := by
    rw [NomaD2dSystem.sicBoundSet_def, Finset.not_nonempty_iff_eq_empty]
    ext r
    fin_cases r
    simp only [Fin.zero_eta, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    change ¬ NomaD2dSystem.sampleSystem.xiCoeff n n 0 <
      NomaD2dSystem.sampleSystem.xiCoeff n n 1
    rw [NomaD2dSystem.xiCoeff_def, NomaD2dSystem.xiCoeff_def]
    fin_cases n <;>
      (change ¬ ((1 / 2 : ℝ) / 1 < (1 / 4 : ℝ) / 2); norm_num)
  have hcap : NomaD2dSystem.sampleSystem.bsPowerCapD2d n n = 14 / 3 := by
    rw [NomaD2dSystem.bsPowerCapD2d_def, sampleSystem_delta_sum, sampleSystem_xi_sum]
    simp only [↓reduceIte]
    change ((4 : ℝ) - 1 / 2) / (3 / 4) = 14 / 3
    norm_num
  split_ifs
  rw [hcap]
  norm_num

/-- Non-vacuity witness showing that `NomaD2dSystem.sampleSystem` admits a strictly positive
jointly feasible allocation `(optCuPower \alpha q, \alpha, q)` for both `\mathcal{P}1` and
`\mathcal{P}2`. -/
theorem sampleSystem_p1_and_p2_feasible :
    let α : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = k then 1 else 0
    let q : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = k then 1 else 0
    let p := NomaD2dSystem.sampleSystem.optCuPower α q
    NomaD2dSystem.sampleSystem.IsP1Feasible p α q ∧
      NomaD2dSystem.sampleSystem.IsP2Feasible α q ∧
      0 < NomaD2dSystem.sampleSystem.p1Objective p α q := by
  dsimp only
  let α : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = k then 1 else 0
  let q : Fin 2 → Fin 2 → ℝ := fun n k ↦ if n = k then 1 else 0
  have hP2 : NomaD2dSystem.sampleSystem.IsP2Feasible α q := by
    rw [NomaD2dSystem.isP2Feasible_iff, channelAssignCond_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro n k
      fin_cases n <;> fin_cases k <;> simp [α]
    · intro n
      rw [Fin.sum_univ_two]
      fin_cases n <;> simp [α]
    · intro k
      rw [Fin.sum_univ_two]
      change (if (0 : Fin 2) = k then (1 : ℝ) else 0) *
          (if (0 : Fin 2) = k then (1 : ℝ) else 0) +
        (if (1 : Fin 2) = k then (1 : ℝ) else 0) *
          (if (1 : Fin 2) = k then (1 : ℝ) else 0) ≤ 2
      fin_cases k <;> norm_num
    · intro n k
      fin_cases n <;> fin_cases k
      · change 0 ≤ (1 : ℝ) ∧ 1 ≤ NomaD2dSystem.sampleSystem.maxD2dPowerBound 0 0
        rw [sampleSystem_maxD2dPowerBound_diag 0]
        norm_num
      · change 0 ≤ (0 : ℝ) ∧ 0 ≤ NomaD2dSystem.sampleSystem.maxD2dPowerBound 0 1
        exact ⟨le_rfl, NomaD2dSystem.sampleSystem.maxD2dPowerBound_nonneg 0 1⟩
      · change 0 ≤ (0 : ℝ) ∧ 0 ≤ NomaD2dSystem.sampleSystem.maxD2dPowerBound 1 0
        exact ⟨le_rfl, NomaD2dSystem.sampleSystem.maxD2dPowerBound_nonneg 1 0⟩
      · change 0 ≤ (1 : ℝ) ∧ 1 ≤ NomaD2dSystem.sampleSystem.maxD2dPowerBound 1 1
        rw [sampleSystem_maxD2dPowerBound_diag 1]
        norm_num
  have hbase : ∀ n : Fin 2,
      ∑ j : Fin 2, NomaD2dSystem.sampleSystem.gammaWeight n j *
        NomaD2dSystem.sampleSystem.deltaCoeff n j ≤
      NomaD2dSystem.sampleSystem.maxBsPower := by
    intro n
    rw [sampleSystem_delta_sum]
    change (1 / 2 : ℝ) ≤ 4
    norm_num
  have hP1 := NomaD2dSystem.sampleSystem.isP1Feasible_of_isP2Feasible hbase hP2
  refine ⟨hP1, hP2, ?_⟩
  rw [NomaD2dSystem.sampleSystem.p1Objective_eq_p2Objective_of_isP2Feasible
    NomaD2dSystem.sampleSystem_dbira_step_witness.1
    NomaD2dSystem.sampleSystem_dbira_step_witness.2 hP2]
  rw [NomaD2dSystem.p2Objective_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hrate0 : 0 < NomaD2dSystem.sampleSystem.reducedD2dRate 0 0 1 := by
    have hlt := NomaD2dSystem.sampleSystem.strictMonoOn_reducedD2dRate
      (NomaD2dSystem.sampleSystem.dCoeff_pos
        (NomaD2dSystem.sampleSystem_dbira_step_witness.1 0 0)
        (NomaD2dSystem.sampleSystem_dbira_step_witness.2 0 0))
      (NomaD2dSystem.sampleSystem.eCoeff_pos
        (NomaD2dSystem.sampleSystem_dbira_step_witness.1 0 0)
        (NomaD2dSystem.sampleSystem_dbira_step_witness.2 0 0))
      le_rfl (by norm_num) (by norm_num : (0 : ℝ) < 1)
    rwa [NomaD2dSystem.sampleSystem.reducedD2dRate_zero 0 0] at hlt
  have hrate1 : 0 < NomaD2dSystem.sampleSystem.reducedD2dRate 1 1 1 := by
    have hlt := NomaD2dSystem.sampleSystem.strictMonoOn_reducedD2dRate
      (NomaD2dSystem.sampleSystem.dCoeff_pos
        (NomaD2dSystem.sampleSystem_dbira_step_witness.1 1 1)
        (NomaD2dSystem.sampleSystem_dbira_step_witness.2 1 1))
      (NomaD2dSystem.sampleSystem.eCoeff_pos
        (NomaD2dSystem.sampleSystem_dbira_step_witness.1 1 1)
        (NomaD2dSystem.sampleSystem_dbira_step_witness.2 1 1))
      le_rfl (by norm_num) (by norm_num : (0 : ℝ) < 1)
    rwa [NomaD2dSystem.sampleSystem.reducedD2dRate_zero 1 1] at hlt
  have hrate01 : 0 ≤ NomaD2dSystem.sampleSystem.reducedD2dRate 0 1 0 := by
    rw [NomaD2dSystem.sampleSystem.reducedD2dRate_zero]
  have hrate10 : 0 ≤ NomaD2dSystem.sampleSystem.reducedD2dRate 1 0 0 := by
    rw [NomaD2dSystem.sampleSystem.reducedD2dRate_zero]
  dsimp only [α, q] at hrate01 hrate10 ⊢
  simp only [↓reduceIte, one_mul, zero_mul, one_ne_zero, zero_ne_one]
  linarith

end NomaD2dSystem

end Papers.arxiv_1710_05149
