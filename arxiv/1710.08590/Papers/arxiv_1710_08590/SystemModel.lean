module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Yuan, Nan Wu, Qinghua Guo, Yonghui
   Li, Chengwen Xing, Jingming Kuang, "Iterative Receivers for Downlink MIMO-SCMA: Message
   Passing and Distributed Cooperative Detection", arXiv:1710.08590 (v1),
   https://arxiv.org/abs/1710.08590. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Downlink MIMO-SCMA System Model, Stretched Factor Graph, and Complexity

Complex baseband downlink MIMO-SCMA system model over frequency-selective multipath channels,
probabilistic likelihood and stretched factor graph formulations, abstract sum-product belief
propagation rules, complexity comparisons, and benchmark $4 \times 6$ indicator matrix from
`arXiv:1710.08590v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations & source correspondence

* **Section II.A (Eqs. (1)–(3), Fig. 1)**: `overloadingFactor`,
  `transmittedSymbol`, `scmaIndicator`, `scmaIndicatorVector`, `scmaIndicatorMatrix`,
  `IsBinaryIndicatorMatrix`, `userActiveAntennas`, `antennaConflictingUsers`,
  `IsScmaCodewordCompatible`, `transmittedSymbol_eq_sum_antennaConflictingUsers`, `ScmaCodebook`,
  `scmaEncode`, `isScmaCodewordCompatible_scmaEncode`, `card_nonzero_scmaEncode_eq_D`,
  `receivedSignal`.
* **Section II.B & III.A (Eqs. (4)–(11), Figs. 2–3)**: `auxiliarySignal`,
  `receivedSignal_eq_sum_auxiliarySignal`, `receivedSignal_transmittedSymbol`,
  `localLikelihoodFactor`, `stretchedObservationFactor`,
  `stretchedObservationFactor_eq_localLikelihoodFactor`, `jointLikelihoodFactor`,
  `jointPriorFactor`, `jointPosteriorKernel`, `log_jointLikelihoodFactor`, `xTrajectory`,
  `marginalizedUserPosteriorKernel`, `IsMapUserEstimate`, `marginalizedUserPosteriorKernel_pos`,
  `exists_mapUserEstimate`, `isMapUserEstimate_scale_invariant`, `bpFactorToVarMsg`,
  `bpVarToFactorMsg`, `bpVarBelief`, `bpVarBelief_eq_mul_bpVarToFactorMsg`,
  `sum_bpFactorToVarMsg_mul`.
* **Section IV.C (Table I) & Section VI (Eq. (77))**: `mapComplexityOrder`,
  `mmseComplexityOrder`, `origBpEpComplexityOrder`, `stretchedBpEpComplexityOrder`,
  `convBpEpComplexityOrder`, `stretched_messages_lt_orig_messages`,
  `stretchedBpEpComplexityOrder_lt_origBpEpComplexityOrder`,
  `stretchedBpEpComplexityOrder_lt_mmseComplexityOrder`,
  `origBpEpComplexityOrder_lt_mapComplexityOrder`,
  `stretchedBpEpComplexityOrder_lt_mapComplexityOrder`, `benchmark_complexity_comparison`,
  `benchmark_table1_complexity`, `benchmarkIndicatorMatrix`,
  `isBinaryIndicatorMatrix_benchmarkIndicatorMatrix`, `sum_col_benchmarkIndicatorMatrix`,
  `card_userActiveAntennas_benchmarkIndicatorMatrix`, `sum_row_benchmarkIndicatorMatrix`,
  `card_antennaConflictingUsers_benchmarkIndicatorMatrix`, `injective_col_benchmarkIndicatorMatrix`,
  `overloadingFactor_benchmark`, `benchmarkIndicatorMatrix_complexCodeword_witness`,
  `benchmarkQpskCodebook`, `benchmarkQpskCodebook_F`.

## Formalization Notes

* Case 1 subscript-ordering typo in Section III.A (`MIMO-SCMA_wu.tex:188–192`, Eq. (11)): text
  writes $r_{k,j}^n = \sum_{l=0}^{L-1} h_{k,j}^l s_j^{n-l}$ ($h_{k,j}^l$ vs. $h_{j,k}^l$ in Eq.
  (3) and Fig. 1), Eq. (11) writes $r_{j,k}^n$ inside the observation exponential, and omits
  $\prod_j$ on $\psi_k^n$ (vs. $\psi_{k,j}^n$ in Fig. 3 and Section III.B). We formalize the
  consistent order $h_{j,k}^l$ and $r_{k,j}^n$, $\psi_{k,j}^n$. Eqs. (6)–(7) reuse $k$ as the
  inner sum index; we write $k'$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_1710_08590

/-! ### Downlink MIMO-SCMA System Model (Complex Baseband) -/

/-- Overloading factor $\varrho = K / J$ of a $K$-user downlink MIMO-SCMA system with $J$
transmit antennas. -/
noncomputable def overloadingFactor (K J : ℕ) : ℝ := (K : ℝ) / (J : ℝ)
theorem overloadingFactor_def (K J : ℕ) : overloadingFactor K J = (K : ℝ) / (J : ℝ) := by rfl
@[simp, grind =] theorem overloadingFactor_apply (K J : ℕ) :
    overloadingFactor K J = (K : ℝ) / (J : ℝ) := by rfl
theorem overloadingFactor_nonneg (K J : ℕ) : 0 ≤ overloadingFactor K J := by
  rw [overloadingFactor_def]; positivity
theorem overloadingFactor_pos {K J : ℕ} (hK : 0 < K) (hJ : 0 < J) :
    0 < overloadingFactor K J := by rw [overloadingFactor_def]; positivity
/-- Orthogonal multiple access regime: $\varrho \le 1$ iff $K \le J$ (for $J > 0$). -/
theorem overloadingFactor_le_one_iff {K J : ℕ} (hJ : 0 < J) :
    overloadingFactor K J ≤ 1 ↔ K ≤ J := by
  rw [overloadingFactor_def, div_le_one (Nat.cast_pos.mpr hJ), Nat.cast_le]
/-- Strictly underloaded regime: $\varrho < 1$ iff $K < J$ (for $J > 0$). -/
theorem overloadingFactor_lt_one_iff {K J : ℕ} (hJ : 0 < J) :
    overloadingFactor K J < 1 ↔ K < J := by
  rw [overloadingFactor_def, div_lt_one (Nat.cast_pos.mpr hJ), Nat.cast_lt]
/-- Non-orthogonal overloaded regime: $1 < \varrho$ iff $J < K$ (for $J > 0$). -/
theorem one_lt_overloadingFactor_iff {K J : ℕ} (hJ : 0 < J) :
    1 < overloadingFactor K J ↔ J < K := by
  rw [overloadingFactor_def, one_lt_div (Nat.cast_pos.mpr hJ), Nat.cast_lt]
theorem overloadingFactor_eq_one_iff {K J : ℕ} (hJ : 0 < J) :
    overloadingFactor K J = 1 ↔ K = J := by
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hJ)
  rw [overloadingFactor_def, div_eq_one_iff_eq hJ', Nat.cast_inj]

/-- Complex baseband multiplexed symbol $s_j^n = \sum_{k=1}^K x_{k,j}^n$ transmitted from the
$j$-th base-station antenna by superposing all $K$ users' codeword coordinates on antenna $j$. -/
def transmittedSymbol {K J : ℕ} (x : Fin K → Fin J → ℂ) (j : Fin J) : ℂ := ∑ k : Fin K, x k j
theorem transmittedSymbol_def {K J : ℕ} (x : Fin K → Fin J → ℂ) (j : Fin J) :
    transmittedSymbol x j = ∑ k : Fin K, x k j := by rfl
@[simp, grind =] theorem transmittedSymbol_apply {K J : ℕ} (x : Fin K → Fin J → ℂ) (j : Fin J) :
    transmittedSymbol x j = ∑ k : Fin K, x k j := by rfl
theorem transmittedSymbol_zero {K J : ℕ} (j : Fin J) :
    transmittedSymbol (0 : Fin K → Fin J → ℂ) j = 0 := by simp [transmittedSymbol_apply]
theorem transmittedSymbol_add {K J : ℕ} (x y : Fin K → Fin J → ℂ) (j : Fin J) :
    transmittedSymbol (x + y) j = transmittedSymbol x j + transmittedSymbol y j := by
  simp [transmittedSymbol_apply, Finset.sum_add_distrib]
theorem transmittedSymbol_ofReal {K J : ℕ} (x : Fin K → Fin J → ℝ) (j : Fin J) :
    transmittedSymbol (fun k j' ↦ (x k j' : ℂ)) j = ((∑ k : Fin K, x k j : ℝ) : ℂ) := by
  rw [transmittedSymbol_apply, Complex.ofReal_sum]

/-- Binary SCMA activity indicator $f_{k,j} \in \{0, 1\}$, equal to $0$ iff $x_{k,j} = 0$. -/
noncomputable def scmaIndicator (x_kj : ℂ) : ℕ := if x_kj = 0 then 0 else 1
theorem scmaIndicator_def (x_kj : ℂ) : scmaIndicator x_kj = if x_kj = 0 then 0 else 1 := by rfl
@[simp, grind =] theorem scmaIndicator_zero : scmaIndicator 0 = 0 := by
  rw [scmaIndicator_def]; simp
@[simp, grind =] theorem scmaIndicator_of_ne_zero {x_kj : ℂ} (h : x_kj ≠ 0) :
    scmaIndicator x_kj = 1 := by
  rw [scmaIndicator_def, ite_eq_right_iff]; exact fun h0 ↦ absurd h0 h
@[simp, grind =] theorem scmaIndicator_eq_zero_iff (x_kj : ℂ) :
    scmaIndicator x_kj = 0 ↔ x_kj = 0 := by
  rw [scmaIndicator_def]; split_ifs with h <;> simp [h]
@[simp, grind =] theorem scmaIndicator_eq_one_iff (x_kj : ℂ) :
    scmaIndicator x_kj = 1 ↔ x_kj ≠ 0 := by
  rw [scmaIndicator_def]; split_ifs with h <;> simp [h]
theorem scmaIndicator_le_one (x_kj : ℂ) : scmaIndicator x_kj ≤ 1 := by
  rw [scmaIndicator_def]; split_ifs <;> omega
theorem scmaIndicator_eq_zero_or_one (x_kj : ℂ) :
    scmaIndicator x_kj = 0 ∨ scmaIndicator x_kj = 1 := by
  rw [scmaIndicator_def]; split_ifs <;> simp

/-- Binary indicator vector $\mathbf{f}_k = [f_{k,1}, \dots, f_{k,J}]^T$ of user $k$. -/
noncomputable def scmaIndicatorVector {J : ℕ} (x_k : Fin J → ℂ) (j : Fin J) : ℕ :=
  scmaIndicator (x_k j)
theorem scmaIndicatorVector_def {J : ℕ} (x_k : Fin J → ℂ) (j : Fin J) :
    scmaIndicatorVector x_k j = scmaIndicator (x_k j) := by rfl
@[simp, grind =] theorem scmaIndicatorVector_apply {J : ℕ} (x_k : Fin J → ℂ) (j : Fin J) :
    scmaIndicatorVector x_k j = scmaIndicator (x_k j) := by rfl

/-- The $J \times K$ SCMA indicator matrix $\mathbf{F} = [\mathbf{f}_1, \dots, \mathbf{f}_K]$
with row index $j$ (antennas) and column index $k$ (users). -/
noncomputable def scmaIndicatorMatrix {K J : ℕ} (x : Fin K → Fin J → ℂ) :
    Matrix (Fin J) (Fin K) ℕ :=
  Matrix.of fun j k ↦ scmaIndicator (x k j)
theorem scmaIndicatorMatrix_def {K J : ℕ} (x : Fin K → Fin J → ℂ) :
    scmaIndicatorMatrix x = Matrix.of fun j k ↦ scmaIndicator (x k j) := by rfl
@[simp, grind =] theorem scmaIndicatorMatrix_apply {K J : ℕ}
    (x : Fin K → Fin J → ℂ) (j : Fin J) (k : Fin K) :
    scmaIndicatorMatrix x j k = scmaIndicator (x k j) := by rfl

/-- Predicate asserting that a $J \times K$ matrix over $\mathbb{N}$ has entries in $\{0, 1\}$. -/
def IsBinaryIndicatorMatrix {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) : Prop :=
  ∀ j k, F j k = 0 ∨ F j k = 1
theorem isBinaryIndicatorMatrix_iff {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) :
    IsBinaryIndicatorMatrix F ↔ ∀ j k, F j k = 0 ∨ F j k = 1 := Iff.rfl
theorem isBinaryIndicatorMatrix_scmaIndicatorMatrix {K J : ℕ} (x : Fin K → Fin J → ℂ) :
    IsBinaryIndicatorMatrix (scmaIndicatorMatrix x) := fun j k ↦ by
  rw [scmaIndicatorMatrix_apply]; exact scmaIndicator_eq_zero_or_one (x k j)

/-- Set of active transmit antennas occupied by user $k$ (nonzero entries of column $k$). -/
def userActiveAntennas {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) (k : Fin K) : Finset (Fin J) :=
  Finset.univ.filter fun j ↦ F j k ≠ 0
theorem userActiveAntennas_def {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) (k : Fin K) :
    userActiveAntennas F k = Finset.univ.filter fun j ↦ F j k ≠ 0 := by rfl
@[simp, grind =] theorem mem_userActiveAntennas {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ)
    (k : Fin K) (j : Fin J) : j ∈ userActiveAntennas F k ↔ F j k ≠ 0 := by
  rw [userActiveAntennas_def]; simp

/-- Set of conflicting users multiplexed on transmit antenna $j$ (nonzero entries of row $j$). -/
def antennaConflictingUsers {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) (j : Fin J) :
    Finset (Fin K) :=
  Finset.univ.filter fun k ↦ F j k ≠ 0
theorem antennaConflictingUsers_def {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) (j : Fin J) :
    antennaConflictingUsers F j = Finset.univ.filter fun k ↦ F j k ≠ 0 := by rfl
@[simp, grind =] theorem mem_antennaConflictingUsers {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ)
    (j : Fin J) (k : Fin K) : k ∈ antennaConflictingUsers F j ↔ F j k ≠ 0 := by
  rw [antennaConflictingUsers_def]; simp

theorem mem_userActiveAntennas_iff_mem_antennaConflictingUsers
    {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ) (j : Fin J) (k : Fin K) :
    j ∈ userActiveAntennas F k ↔ k ∈ antennaConflictingUsers F j := by simp

private lemma card_filter_ne_zero_eq_sum {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hf : ∀ i, f i = 0 ∨ f i = 1) :
    (Finset.univ.filter fun i ↦ f i ≠ 0).card = ∑ i : ι, f i := by
  classical
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases hf i with h | h <;> simp [h]

/-- For a binary indicator matrix, user $k$'s active antenna count equals column sum $k$. -/
theorem card_userActiveAntennas_eq_sum {J K : ℕ} {F : Matrix (Fin J) (Fin K) ℕ}
    (hF : IsBinaryIndicatorMatrix F) (k : Fin K) :
    (userActiveAntennas F k).card = ∑ j : Fin J, F j k := by
  rw [userActiveAntennas_def]; exact card_filter_ne_zero_eq_sum fun j ↦ hF j k

/-- For a binary indicator matrix, antenna $j$'s conflicting user count equals row sum $j$. -/
theorem card_antennaConflictingUsers_eq_sum {J K : ℕ} {F : Matrix (Fin J) (Fin K) ℕ}
    (hF : IsBinaryIndicatorMatrix F) (j : Fin J) :
    (antennaConflictingUsers F j).card = ∑ k : Fin K, F j k := by
  rw [antennaConflictingUsers_def]; exact card_filter_ne_zero_eq_sum fun k ↦ hF j k

/-- Compatibility of a complex multiuser codeword array $x$ with $\mathbf{F}$: whenever
$F_{j,k} = 0$, the coordinate $x_{k,j}$ vanishes. -/
def IsScmaCodewordCompatible {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ)
    (x : Fin K → Fin J → ℂ) : Prop :=
  ∀ k j, F j k = 0 → x k j = 0
theorem isScmaCodewordCompatible_iff {J K : ℕ} (F : Matrix (Fin J) (Fin K) ℕ)
    (x : Fin K → Fin J → ℂ) :
    IsScmaCodewordCompatible F x ↔ ∀ k j, F j k = 0 → x k j = 0 := Iff.rfl
theorem isScmaCodewordCompatible_scmaIndicatorMatrix {K J : ℕ} (x : Fin K → Fin J → ℂ) :
    IsScmaCodewordCompatible (scmaIndicatorMatrix x) x := by
  intro k j h; simpa [scmaIndicatorMatrix_apply] using h

/-- Under compatibility with $\mathbf{F}$, the superposed symbol on antenna $j$ reduces to the sum
over `antennaConflictingUsers F j`. -/
theorem transmittedSymbol_eq_sum_antennaConflictingUsers {J K : ℕ}
    {F : Matrix (Fin J) (Fin K) ℕ} {x : Fin K → Fin J → ℂ}
    (hF : IsScmaCodewordCompatible F x) (j : Fin J) :
    transmittedSymbol x j = ∑ k ∈ antennaConflictingUsers F j, x k j := by
  rw [transmittedSymbol_apply, antennaConflictingUsers_def]; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; exact hF k j hk

/-- Discrete $J$-dimensional SCMA codebook for $K$ users, size $M$, and $D < J$ active slots. -/
structure ScmaCodebook (J K M D : ℕ) where
  /-- Binary $J \times K$ indicator matrix. -/ F : Matrix (Fin J) (Fin K) ℕ
  /-- User codebooks mapping message to $\mathbb{C}^J$. -/ codewords : Fin K → Fin M → Fin J → ℂ
  /-- Binary entries $\{0, 1\}$. -/ binaryF : IsBinaryIndicatorMatrix F
  /-- Sparsity $D < J$. -/ sparseDim : D < J
  /-- Active count per user. -/ constWeight : ∀ k, (userActiveAntennas F k).card = D
  /-- Support matches column $k$. -/ supportMatch : ∀ k m j, codewords k m j ≠ 0 ↔ F j k = 1
  /-- Distinct indices give distinct codewords. -/
  distinctCodewords : ∀ k, Function.Injective (codewords k)
/-- Encode per-user codeword indices `idx : Fin K → Fin M` via an SCMA codebook `cb`. -/
def scmaEncode {J K M D : ℕ} (cb : ScmaCodebook J K M D) (idx : Fin K → Fin M) :
    Fin K → Fin J → ℂ := fun k j ↦ cb.codewords k (idx k) j
theorem scmaEncode_def {J K M D : ℕ} (cb : ScmaCodebook J K M D) (idx : Fin K → Fin M) :
    scmaEncode cb idx = fun k j ↦ cb.codewords k (idx k) j := by rfl
@[simp, grind =] theorem scmaEncode_apply {J K M D : ℕ} (cb : ScmaCodebook J K M D)
    (idx : Fin K → Fin M) (k : Fin K) (j : Fin J) :
    scmaEncode cb idx k j = cb.codewords k (idx k) j := by rfl
theorem isScmaCodewordCompatible_scmaEncode {J K M D : ℕ} (cb : ScmaCodebook J K M D)
    (idx : Fin K → Fin M) : IsScmaCodewordCompatible cb.F (scmaEncode cb idx) := fun k j hF ↦
  by_contra fun hne ↦ by have := (cb.supportMatch k (idx k) j).mp hne; omega
theorem card_nonzero_scmaEncode_eq_D {J K M D : ℕ} (cb : ScmaCodebook J K M D)
    (idx : Fin K → Fin M) (k : Fin K) :
    (Finset.univ.filter fun j ↦ scmaEncode cb idx k j ≠ 0).card = D := by
  trans (userActiveAntennas cb.F k).card
  · congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_userActiveAntennas,
      scmaEncode_apply, cb.supportMatch]
    rcases cb.binaryF j k with h | h <;> simp [h]
  · exact cb.constWeight k

/-- Complex baseband received sample
$y_k^n = \sum_{j=1}^J \sum_{l=0}^{L-1} h_{j,k}^l s_j^{n-l} + \omega_k^n$ at user $k$ over an
$L$-tap frequency-selective fading channel, where `s l j` models $s_j^{n-l}$ and `ω_k` is the
AWGN sample $\omega_k^n$. -/
def receivedSignal {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (ω_k : ℂ) (k : Fin K) : ℂ :=
  ∑ j : Fin J, ∑ l : Fin L, h l j k * s l j + ω_k
theorem receivedSignal_def {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (ω_k : ℂ) (k : Fin K) :
    receivedSignal h s ω_k k = ∑ j : Fin J, ∑ l : Fin L, h l j k * s l j + ω_k := by rfl
@[simp, grind =] theorem receivedSignal_apply {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (ω_k : ℂ) (k : Fin K) :
    receivedSignal h s ω_k k = ∑ j : Fin J, ∑ l : Fin L, h l j k * s l j + ω_k := by rfl

/-! ### Probabilistic Model, Stretched Factor Graph, and Sum-Product Rules -/

/-- Stretched auxiliary multipath variable $r_{k,j}^n = \sum_{l=0}^{L-1} h_{j,k}^l s_j^{n-l}$,
using channel index order $h_{j,k}^l$ (antenna $j$ to user $k$) and auxiliary variable index order
$r_{k,j}^n$ (user $k$, antenna $j$). -/
def auxiliarySignal {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (k : Fin K) (j : Fin J) : ℂ := ∑ l : Fin L, h l j k * s l j
theorem auxiliarySignal_def {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (k : Fin K) (j : Fin J) :
    auxiliarySignal h s k j = ∑ l : Fin L, h l j k * s l j := by rfl
@[simp, grind =] theorem auxiliarySignal_apply {J K L : ℕ} (h : Fin L → Fin J → Fin K → ℂ)
    (s : Fin L → Fin J → ℂ) (k : Fin K) (j : Fin J) :
    auxiliarySignal h s k j = ∑ l : Fin L, h l j k * s l j := by rfl

/-- Decomposition of `receivedSignal` into the sum of stretched auxiliary variables $r_{k,j}^n$
plus additive noise $\omega_k^n$. -/
theorem receivedSignal_eq_sum_auxiliarySignal {J K L : ℕ}
    (h : Fin L → Fin J → Fin K → ℂ) (s : Fin L → Fin J → ℂ) (ω_k : ℂ) (k : Fin K) :
    receivedSignal h s ω_k k = ∑ j : Fin J, auxiliarySignal h s k j + ω_k := by rfl

/-- Expanded multiuser form of `receivedSignal` when each delayed antenna symbol $s_j^{n-l}$ is
the superposition of user SCMA codewords $x_{k',j}^{n-l}$. -/
theorem receivedSignal_transmittedSymbol {J K L : ℕ}
    (h : Fin L → Fin J → Fin K → ℂ) (x : Fin L → Fin K → Fin J → ℂ) (ω_k : ℂ) (k : Fin K) :
    receivedSignal h (fun l j ↦ transmittedSymbol (x l) j) ω_k k =
      ∑ j : Fin J, ∑ l : Fin L, h l j k * (∑ k' : Fin K, x l k' j) + ω_k := by rfl

/-- Unnormalized local likelihood factor
$f_n^k = \exp\left(-\frac{\left|y_k^n - \sum_{j=1}^J \sum_{l=0}^{L-1} h_{j,k}^l \sum_{k'=1}^K
x_{k',j}^{n-l}\right|^2}{2 N_0}\right)$ for complex baseband observation $y_k^n$. -/
noncomputable def localLikelihoodFactor {J K L : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) : ℝ :=
  Real.exp (- ‖y_kn - ∑ j : Fin J, ∑ l : Fin L,
    h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j‖ ^ 2 / (2 * N₀))
theorem localLikelihoodFactor_def {J K L : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) :
    localLikelihoodFactor N₀ y_kn h x n k = Real.exp (- ‖y_kn - ∑ j : Fin J, ∑ l : Fin L,
      h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j‖ ^ 2 / (2 * N₀)) := by rfl
theorem localLikelihoodFactor_eq_exp_neg_normSq {J K L : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) :
    localLikelihoodFactor N₀ y_kn h x n k =
      Real.exp (- Complex.normSq (y_kn - ∑ j : Fin J, ∑ l : Fin L,
        h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j) / (2 * N₀)) := by
  rw [localLikelihoodFactor_def, Complex.sq_norm]
theorem localLikelihoodFactor_pos {J K L : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) :
    0 < localLikelihoodFactor N₀ y_kn h x n k := Real.exp_pos _
theorem localLikelihoodFactor_le_one {J K L : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀) (y_kn : ℂ)
    (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) :
    localLikelihoodFactor N₀ y_kn h x n k ≤ 1 := by
  rw [localLikelihoodFactor_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (by positivity)
theorem localLikelihoodFactor_ofReal {J K L : ℕ} (N₀ : ℝ) (y_kn : ℝ)
    (h : Fin L → Fin J → Fin K → ℝ) (x : ℤ → Fin K → Fin J → ℝ) (n : ℤ) (k : Fin K) :
    localLikelihoodFactor N₀ (y_kn : ℂ) (fun l j k' ↦ (h l j k' : ℂ))
        (fun m k' j ↦ (x m k' j : ℂ)) n k =
      Real.exp (- (y_kn - ∑ j : Fin J, ∑ l : Fin L,
        h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j) ^ 2 / (2 * N₀)) := by
  rw [localLikelihoodFactor_def]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Stretched local observation factor
$\exp\left(-\frac{\left|y_k^n - \sum_{j=1}^J r_{k,j}^n\right|^2}{2 N_0}\right)$ over complex
baseband auxiliary variables $r_{k,j}^n$. -/
noncomputable def stretchedObservationFactor {J : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (r_kn : Fin J → ℂ) : ℝ :=
  Real.exp (- ‖y_kn - ∑ j : Fin J, r_kn j‖ ^ 2 / (2 * N₀))
theorem stretchedObservationFactor_def {J : ℕ} (N₀ : ℝ) (y_kn : ℂ) (r_kn : Fin J → ℂ) :
    stretchedObservationFactor N₀ y_kn r_kn =
      Real.exp (- ‖y_kn - ∑ j : Fin J, r_kn j‖ ^ 2 / (2 * N₀)) := by rfl
theorem stretchedObservationFactor_eq_exp_neg_normSq {J : ℕ} (N₀ : ℝ) (y_kn : ℂ)
    (r_kn : Fin J → ℂ) :
    stretchedObservationFactor N₀ y_kn r_kn =
      Real.exp (- Complex.normSq (y_kn - ∑ j : Fin J, r_kn j) / (2 * N₀)) := by
  rw [stretchedObservationFactor_def, Complex.sq_norm]
theorem stretchedObservationFactor_pos {J : ℕ} (N₀ : ℝ) (y_kn : ℂ) (r_kn : Fin J → ℂ) :
    0 < stretchedObservationFactor N₀ y_kn r_kn := Real.exp_pos _
theorem stretchedObservationFactor_le_one {J : ℕ} {N₀ : ℝ} (hN₀ : 0 < N₀)
    (y_kn : ℂ) (r_kn : Fin J → ℂ) : stretchedObservationFactor N₀ y_kn r_kn ≤ 1 := by
  rw [stretchedObservationFactor_def, Real.exp_le_one_iff, neg_div, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (by positivity)
theorem stretchedObservationFactor_ofReal {J : ℕ} (N₀ : ℝ) (y_kn : ℝ) (r_kn : Fin J → ℝ) :
    stretchedObservationFactor N₀ (y_kn : ℂ) (fun j ↦ (r_kn j : ℂ)) =
      Real.exp (- (y_kn - ∑ j : Fin J, r_kn j) ^ 2 / (2 * N₀)) := by
  rw [stretchedObservationFactor_def]
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Under equality constraints $\phi_j^m : s_j^m = \sum_{k'=1}^K x_{k',j}^m$ and
$\psi_{k,j}^n : r_{k,j}^n = \sum_{l=0}^{L-1} h_{j,k}^l s_j^{n-l}$, `stretchedObservationFactor`
coincides with `localLikelihoodFactor`. -/
theorem stretchedObservationFactor_eq_localLikelihoodFactor {J K L : ℕ}
    (N₀ : ℝ) (y_kn : ℂ) (h : Fin L → Fin J → Fin K → ℂ)
    (x : ℤ → Fin K → Fin J → ℂ) (s : ℤ → Fin J → ℂ) (r_kn : Fin J → ℂ) (n : ℤ) (k : Fin K)
    (hphi : ∀ l : Fin L, ∀ j : Fin J, s (n - (l : ℤ)) j = transmittedSymbol (x (n - (l : ℤ))) j)
    (hpsi : ∀ j : Fin J, r_kn j = auxiliarySignal h (fun l j' ↦ s (n - (l : ℤ)) j') k j) :
    stretchedObservationFactor N₀ y_kn r_kn = localLikelihoodFactor N₀ y_kn h x n k := by
  rw [stretchedObservationFactor_def, localLikelihoodFactor_def]
  have hsum : ∑ j : Fin J, r_kn j =
      ∑ j : Fin J, ∑ l : Fin L, h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hpsi j, auxiliarySignal_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [hphi l j, transmittedSymbol_apply]
  rw [hsum]

theorem stretchedObservationFactor_auxiliarySignal_transmittedSymbol {J K L : ℕ}
    (N₀ : ℝ) (y_kn : ℂ) (h : Fin L → Fin J → Fin K → ℂ)
    (x : ℤ → Fin K → Fin J → ℂ) (n : ℤ) (k : Fin K) :
    stretchedObservationFactor N₀ y_kn
      (auxiliarySignal h (fun l j ↦ transmittedSymbol (x (n - (l : ℤ))) j) k) =
      localLikelihoodFactor N₀ y_kn h x n k := by rfl

/-- Joint unnormalized likelihood factor $\prod_{n \in T} f_n^k$ over $T \subset \mathbb{Z}$. -/
noncomputable def jointLikelihoodFactor {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) : ℝ :=
  ∏ n ∈ T, localLikelihoodFactor N₀ (y_k n) h x n k
theorem jointLikelihoodFactor_def {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) :
    jointLikelihoodFactor T N₀ y_k h x k =
      ∏ n ∈ T, localLikelihoodFactor N₀ (y_k n) h x n k := by rfl
theorem jointLikelihoodFactor_pos {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) :
    0 < jointLikelihoodFactor T N₀ y_k h x k := by
  rw [jointLikelihoodFactor_def]
  exact Finset.prod_pos fun n _ ↦ localLikelihoodFactor_pos N₀ (y_k n) h x n k

/-- Log-likelihood decomposition of `jointLikelihoodFactor` into negative squared complex
multipath residuals scaled by $(2 N_0)^{-1}$. -/
theorem log_jointLikelihoodFactor {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) :
    Real.log (jointLikelihoodFactor T N₀ y_k h x k) =
      ∑ n ∈ T, (- ‖y_k n - ∑ j : Fin J, ∑ l : Fin L,
        h l j k * ∑ k' : Fin K, x (n - (l : ℤ)) k' j‖ ^ 2 / (2 * N₀)) := by
  rw [jointLikelihoodFactor_def,
    Real.log_prod fun n _ ↦ (localLikelihoodFactor_pos N₀ (y_k n) h x n k).ne']
  exact Finset.sum_congr rfl fun n _ ↦ by rw [localLikelihoodFactor_def, Real.log_exp]

/-- Product prior factor $\prod_{n \in T} \prod_{j=1}^J \prod_{k=1}^K p(x_{k,j}^n)$ under
independent transmitted complex symbol coordinates. -/
def jointPriorFactor {J K : ℕ} (T : Finset ℤ)
    (prior : ℤ → Fin K → Fin J → ℂ → ℝ) (x : ℤ → Fin K → Fin J → ℂ) : ℝ :=
  ∏ n ∈ T, ∏ j : Fin J, ∏ k : Fin K, prior n k j (x n k j)
theorem jointPriorFactor_def {J K : ℕ} (T : Finset ℤ)
    (prior : ℤ → Fin K → Fin J → ℂ → ℝ) (x : ℤ → Fin K → Fin J → ℂ) :
    jointPriorFactor T prior x = ∏ n ∈ T, ∏ j : Fin J, ∏ k : Fin K, prior n k j (x n k j) := by
  rfl

/-- Unnormalized joint posterior kernel $\prod_{n \in T} \left(\prod_{j,k'} p(x_{k',j}^n) \cdot
f_n^k\right)$ of all users' transmitted symbols given user $k$'s received trajectory $y_k$. -/
noncomputable def jointPosteriorKernel {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ)
    (prior : ℤ → Fin K → Fin J → ℂ → ℝ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) : ℝ :=
  ∏ n ∈ T, ((∏ j : Fin J, ∏ k' : Fin K, prior n k' j (x n k' j)) *
    localLikelihoodFactor N₀ (y_k n) h x n k)
theorem jointPosteriorKernel_def {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ)
    (prior : ℤ → Fin K → Fin J → ℂ → ℝ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) :
    jointPosteriorKernel T N₀ y_k h prior x k =
      ∏ n ∈ T, ((∏ j : Fin J, ∏ k' : Fin K, prior n k' j (x n k' j)) *
        localLikelihoodFactor N₀ (y_k n) h x n k) := by rfl

/-- Bayes factorization of `jointPosteriorKernel` into `jointPriorFactor` times
`jointLikelihoodFactor`. -/
theorem jointPosteriorKernel_eq_mul {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ)
    (y_k : ℤ → ℂ) (h : Fin L → Fin J → Fin K → ℂ)
    (prior : ℤ → Fin K → Fin J → ℂ → ℝ) (x : ℤ → Fin K → Fin J → ℂ) (k : Fin K) :
    jointPosteriorKernel T N₀ y_k h prior x k =
      jointPriorFactor T prior x * jointLikelihoodFactor T N₀ y_k h x k := by
  rw [jointPosteriorKernel_def, jointPriorFactor_def, jointLikelihoodFactor_def,
    Finset.prod_mul_distrib]

/-- Multiuser trajectory $\mathbf{X}$ assembled from per-user messages via `decode`. -/
def xTrajectory {J K : ℕ} {Ω : Fin K → Type*} (decode : ∀ k', Ω k' → ℤ → Fin J → ℂ)
    (u : ∀ k', Ω k') : ℤ → Fin K → Fin J → ℂ := fun n k' j ↦ decode k' (u k') n j
theorem xTrajectory_def {J K : ℕ} {Ω : Fin K → Type*} (decode : ∀ k', Ω k' → ℤ → Fin J → ℂ)
    (u : ∀ k', Ω k') : xTrajectory decode u = fun n k' j ↦ decode k' (u k') n j := by rfl
@[simp, grind =] theorem xTrajectory_apply {J K : ℕ} {Ω : Fin K → Type*}
    (decode : ∀ k', Ω k' → ℤ → Fin J → ℂ) (u : ∀ k', Ω k') (n : ℤ) (k' : Fin K) (j : Fin J) :
    xTrajectory decode u n k' j = decode k' (u k') n j := by rfl
section
variable {J K L : ℕ} (T : Finset ℤ) (N₀ : ℝ) (y_k : ℤ → ℂ)
  (h : Fin L → Fin J → Fin K → ℂ) (prior : ℤ → Fin K → Fin J → ℂ → ℝ)
  {Ω : Fin K → Type*} [∀ k', Fintype (Ω k')] (decode : ∀ k', Ω k' → ℤ → Fin J → ℂ)
/-- Marginalized posterior kernel $\sum_{\mathbf{X}\setminus\mathbf{X}_k} p(\mathbf{X})
p(\mathbf{y}_k \mid \mathbf{X})$ for user $k$'s trajectory $u_k \in \Omega_k$ (Eqs. (4)–(5)). -/
noncomputable def marginalizedUserPosteriorKernel (k : Fin K) (u_k : Ω k) : ℝ :=
  ∑ u : ∀ k', Ω k', @ite ℝ (u k = u_k) (Classical.propDecidable _)
    (jointPosteriorKernel T N₀ y_k h prior (xTrajectory decode u) k) 0
theorem marginalizedUserPosteriorKernel_def (k : Fin K) (u_k : Ω k) :
    marginalizedUserPosteriorKernel T N₀ y_k h prior decode k u_k =
      ∑ u : ∀ k', Ω k', @ite ℝ (u k = u_k) (Classical.propDecidable _)
        (jointPosteriorKernel T N₀ y_k h prior (xTrajectory decode u) k) 0 := by rfl
/-- MAP optimality $\hat{\mathbf{X}}_k = \arg\max_{\mathbf{X}_k} p(\mathbf{X}_k \mid \mathbf{y}_k)$
for user $k$ (Eq. (4)). -/
def IsMapUserEstimate (k : Fin K) (u_hat : Ω k) : Prop :=
  ∀ v_k : Ω k, marginalizedUserPosteriorKernel T N₀ y_k h prior decode k v_k ≤
    marginalizedUserPosteriorKernel T N₀ y_k h prior decode k u_hat
theorem isMapUserEstimate_iff (k : Fin K) (u_hat : Ω k) :
    IsMapUserEstimate T N₀ y_k h prior decode k u_hat ↔
      ∀ v_k : Ω k, marginalizedUserPosteriorKernel T N₀ y_k h prior decode k v_k ≤
        marginalizedUserPosteriorKernel T N₀ y_k h prior decode k u_hat := Iff.rfl
theorem marginalizedUserPosteriorKernel_pos (hprior : ∀ n k' j z, 0 < prior n k' j z)
    (hΩ : ∀ k', Nonempty (Ω k')) (k : Fin K) (u_k : Ω k) :
    0 < marginalizedUserPosteriorKernel T N₀ y_k h prior decode k u_k := by
  have hjp : ∀ x, 0 < jointPosteriorKernel T N₀ y_k h prior x k := fun x ↦ by
    rw [jointPosteriorKernel_def]; exact Finset.prod_pos fun n _ ↦ mul_pos (Finset.prod_pos
      fun j _ ↦ Finset.prod_pos fun k' _ ↦ hprior n k' j (x n k' j))
      (localLikelihoodFactor_pos N₀ (y_k n) h x n k)
  let u : ∀ k', Ω k' := Function.update (fun k' ↦ Classical.choice (hΩ k')) k u_k
  rw [marginalizedUserPosteriorKernel_def]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v _ ↦ by
    split_ifs; exacts [(hjp _).le, le_rfl]) (Finset.mem_univ u))
  split_ifs with h' <;>
    first | exact hjp _ | exact absurd (Function.update_self k u_k _) h'
theorem exists_mapUserEstimate (k : Fin K) (hΩ : Nonempty (Ω k)) :
    ∃ u_hat : Ω k, IsMapUserEstimate T N₀ y_k h prior decode k u_hat :=
  let ⟨u_hat, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Ω k))
    (marginalizedUserPosteriorKernel T N₀ y_k h prior decode k)
    (Finset.univ_nonempty_iff.mpr hΩ)
  ⟨u_hat, fun v_k ↦ hmax v_k (Finset.mem_univ v_k)⟩
theorem isMapUserEstimate_scale_invariant (k : Fin K) (u_hat : Ω k) {Z : ℝ} (hZ : 0 < Z) :
    (∀ v_k : Ω k, Z * marginalizedUserPosteriorKernel T N₀ y_k h prior decode k v_k ≤
      Z * marginalizedUserPosteriorKernel T N₀ y_k h prior decode k u_hat) ↔
      IsMapUserEstimate T N₀ y_k h prior decode k u_hat := by
  simp only [mul_le_mul_iff_right₀ hZ, isMapUserEstimate_iff]
end

/-- Factor-to-variable sum-product belief propagation message
$\mu_{f \to x_i}(x_i) = \sum_{\mathbf{x} : x_i = v} f(\mathbf{x}) \prod_{i' \neq i}
\mu_{x_{i'} \to f}(x_{i'})$ on a finite alphabet $\alpha$. -/
def bpFactorToVarMsg {I : Type*} [Fintype I] [DecidableEq I] {α : Type*} [Fintype α] [DecidableEq α]
    (f : (I → α) → ℝ) (msgVarToFactor : I → α → ℝ) (i : I) (x_i : α) : ℝ :=
  ∑ x : I → α, if x i = x_i then
    f x * ∏ i' ∈ Finset.univ.erase i, msgVarToFactor i' (x i')
  else 0
theorem bpFactorToVarMsg_def {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α] [DecidableEq α]
    (f : (I → α) → ℝ) (msgVarToFactor : I → α → ℝ) (i : I) (x_i : α) :
    bpFactorToVarMsg f msgVarToFactor i x_i =
      ∑ x : I → α, if x i = x_i then
        f x * ∏ i' ∈ Finset.univ.erase i, msgVarToFactor i' (x i')
      else 0 := by rfl

/-- Variable-to-factor belief propagation message
$\mu_{x \to f}(x) = \prod_{f' \in \mathcal{N}(x) \setminus \{f\}} \mu_{f' \to x}(x)$. -/
def bpVarToFactorMsg {A : Type*} [DecidableEq A] {α : Type*}
    (neighbors : Finset A) (msgFactorToVar : A → α → ℝ) (a : A) (x_i : α) : ℝ :=
  ∏ a' ∈ neighbors.erase a, msgFactorToVar a' x_i
theorem bpVarToFactorMsg_def {A : Type*} [DecidableEq A] {α : Type*}
    (neighbors : Finset A) (msgFactorToVar : A → α → ℝ) (a : A) (x_i : α) :
    bpVarToFactorMsg neighbors msgFactorToVar a x_i =
      ∏ a' ∈ neighbors.erase a, msgFactorToVar a' x_i := by rfl

/-- Variable belief $b(x) = \prod_{f \in \mathcal{N}(x)} \mu_{f \to x}(x)$. -/
def bpVarBelief {A : Type*} {α : Type*}
    (neighbors : Finset A) (msgFactorToVar : A → α → ℝ) (x_i : α) : ℝ :=
  ∏ a ∈ neighbors, msgFactorToVar a x_i
theorem bpVarBelief_def {A : Type*} {α : Type*}
    (neighbors : Finset A) (msgFactorToVar : A → α → ℝ) (x_i : α) :
    bpVarBelief neighbors msgFactorToVar x_i = ∏ a ∈ neighbors, msgFactorToVar a x_i := by rfl

/-- For $a \in \mathcal{N}(x)$, `bpVarBelief` factors via `bpVarToFactorMsg`. -/
theorem bpVarBelief_eq_mul_bpVarToFactorMsg {A : Type*} [DecidableEq A] {α : Type*}
    (neighbors : Finset A) (msgFactorToVar : A → α → ℝ) {a : A} (ha : a ∈ neighbors) (x_i : α) :
    bpVarBelief neighbors msgFactorToVar x_i =
      msgFactorToVar a x_i * bpVarToFactorMsg neighbors msgFactorToVar a x_i := by
  rw [bpVarBelief_def, bpVarToFactorMsg_def,
    ← Finset.mul_prod_erase neighbors (fun a' ↦ msgFactorToVar a' x_i) ha]

/-- Marginalizing `bpFactorToVarMsg f msgVarToFactor i x_i * msgVarToFactor i x_i` over $x_i$
recovers the full factor partition sum. -/
theorem sum_bpFactorToVarMsg_mul {I : Type*} [Fintype I] [DecidableEq I]
    {α : Type*} [Fintype α] [DecidableEq α]
    (f : (I → α) → ℝ) (msgVarToFactor : I → α → ℝ) (i : I) :
    ∑ x_i : α, bpFactorToVarMsg f msgVarToFactor i x_i * msgVarToFactor i x_i =
      ∑ x : I → α, f x * ∏ i' : I, msgVarToFactor i' (x i') := by
  simp_rw [bpFactorToVarMsg_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsum : (∑ x_i : α, (if x i = x_i then
      f x * ∏ i' ∈ Finset.univ.erase i, msgVarToFactor i' (x i') else 0) *
        msgVarToFactor i x_i) =
      (f x * ∏ i' ∈ Finset.univ.erase i, msgVarToFactor i' (x i')) *
        msgVarToFactor i (x i) := by simp
  rw [hsum, mul_assoc, mul_comm _ (msgVarToFactor i (x i)),
    Finset.mul_prod_erase Finset.univ (fun i' ↦ msgVarToFactor i' (x i')) (Finset.mem_univ i)]

/-! ### Computational Complexity Comparison of MIMO-SCMA Receivers -/

/-- Dominant complexity order term $N \cdot 2^{J K L - 1}$ of the optimal MAP detector. -/
def mapComplexityOrder (N J K L : ℕ) : ℕ := N * 2 ^ (J * K * L - 1)
theorem mapComplexityOrder_def (N J K L : ℕ) :
    mapComplexityOrder N J K L = N * 2 ^ (J * K * L - 1) := by rfl
@[simp, grind =] theorem mapComplexityOrder_apply (N J K L : ℕ) :
    mapComplexityOrder N J K L = N * 2 ^ (J * K * L - 1) := by rfl

/-- Dominant complexity order term $(N J K)^3$ of the linear MMSE detector. -/
def mmseComplexityOrder (N J K : ℕ) : ℕ := (N * J * K) ^ 3
theorem mmseComplexityOrder_def (N J K : ℕ) :
    mmseComplexityOrder N J K = (N * J * K) ^ 3 := by rfl
@[simp, grind =] theorem mmseComplexityOrder_apply (N J K : ℕ) :
    mmseComplexityOrder N J K = (N * J * K) ^ 3 := by rfl

/-- Dominant complexity order $N (J K L - 1)^2$ of the original factor graph BP-EP receiver. -/
def origBpEpComplexityOrder (N J K L : ℕ) : ℕ := N * (J * K * L - 1) ^ 2
theorem origBpEpComplexityOrder_def (N J K L : ℕ) :
    origBpEpComplexityOrder N J K L = N * (J * K * L - 1) ^ 2 := by rfl
@[simp, grind =] theorem origBpEpComplexityOrder_apply (N J K L : ℕ) :
    origBpEpComplexityOrder N J K L = N * (J * K * L - 1) ^ 2 := by rfl

/-- Dominant complexity order term $N (J + K + L - 1)^2$ of `Stretch-BP-EP`. -/
def stretchedBpEpComplexityOrder (N J K L : ℕ) : ℕ := N * (J + K + L - 1) ^ 2
theorem stretchedBpEpComplexityOrder_def (N J K L : ℕ) :
    stretchedBpEpComplexityOrder N J K L = N * (J + K + L - 1) ^ 2 := by rfl
@[simp, grind =] theorem stretchedBpEpComplexityOrder_apply (N J K L : ℕ) :
    stretchedBpEpComplexityOrder N J K L = N * (J + K + L - 1) ^ 2 := by rfl

/-- Dominant online message-passing complexity order $N (J + K + L - 1)^2$ of `Conv-BP-EP`. -/
def convBpEpComplexityOrder (N J K L : ℕ) : ℕ := N * (J + K + L - 1) ^ 2
theorem convBpEpComplexityOrder_def (N J K L : ℕ) :
    convBpEpComplexityOrder N J K L = N * (J + K + L - 1) ^ 2 := by rfl
@[simp, grind =] theorem convBpEpComplexityOrder_apply (N J K L : ℕ) :
    convBpEpComplexityOrder N J K L = N * (J + K + L - 1) ^ 2 := by rfl

/-- Offline counting-number computation leaves the online complexity order of `Conv-BP-EP`
identical to that of `Stretch-BP-EP`. -/
theorem convBpEpComplexityOrder_eq_stretchedBpEpComplexityOrder (N J K L : ℕ) :
    convBpEpComplexityOrder N J K L = stretchedBpEpComplexityOrder N J K L := by rfl

/-- For $J, K, L \ge 2$, stretching reduces integrated messages: $J+K+L-1 < JKL-1$. -/
theorem stretched_messages_lt_orig_messages {J K L : ℕ}
    (hJ : 2 ≤ J) (hK : 2 ≤ K) (hL : 2 ≤ L) : J + K + L - 1 < J * K * L - 1 := by
  have hJK : J + K ≤ J * K := by nlinarith
  have h4 : 4 ≤ J * K := by nlinarith
  have hJKL : J + K + L < J * K * L := by nlinarith
  omega

/-- For $N \ge 1$ and $J, K, L \ge 2$, `stretchedBpEpComplexityOrder` is strictly smaller than
`origBpEpComplexityOrder`. -/
theorem stretchedBpEpComplexityOrder_lt_origBpEpComplexityOrder {N J K L : ℕ}
    (hN : 1 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hL : 2 ≤ L) :
    stretchedBpEpComplexityOrder N J K L < origBpEpComplexityOrder N J K L := by
  rw [stretchedBpEpComplexityOrder_def, origBpEpComplexityOrder_def]
  have hsq : (J + K + L - 1) ^ 2 < (J * K * L - 1) ^ 2 :=
    Nat.pow_lt_pow_left (stretched_messages_lt_orig_messages hJ hK hL) (by decide)
  exact Nat.mul_lt_mul_of_pos_left hsq (by omega)

/-- For $N \ge 1$, $J, K \ge 2$, and $1 \le L \le J K$, `stretchedBpEpComplexityOrder` is
strictly smaller than `mmseComplexityOrder`. -/
theorem stretchedBpEpComplexityOrder_lt_mmseComplexityOrder {N J K L : ℕ}
    (hN : 1 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hL : 1 ≤ L) (hLJK : L ≤ J * K) :
    stretchedBpEpComplexityOrder N J K L < mmseComplexityOrder N J K := by
  have hJK : J + K ≤ J * K := by nlinarith
  have h4 : 4 ≤ J * K := by nlinarith
  have hsum : J + K + L - 1 < 2 * (J * K) := by omega
  have hsq1 : (J + K + L - 1) ^ 2 < 4 * (J * K) ^ 2 := by nlinarith
  have hsq2 : 4 * (J * K) ^ 2 ≤ (J * K) ^ 3 := by
    rw [show (J * K) ^ 3 = (J * K) * (J * K) ^ 2 by ring]; exact Nat.mul_le_mul_right _ h4
  have hN3 : N ≤ N ^ 3 := by
    rw [show N ^ 3 = N * (N * N) by ring]; exact Nat.le_mul_of_pos_right N (by nlinarith)
  rw [stretchedBpEpComplexityOrder_def, mmseComplexityOrder_def,
    show (N * J * K) ^ 3 = N ^ 3 * (J * K) ^ 3 by ring]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hsq1 hsq2) (by omega))
    (Nat.mul_le_mul_right _ hN3)
private lemma sq_lt_two_pow_of_five_le {m : ℕ} (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have : 2 * n + 1 < n ^ 2 := by nlinarith
    have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
    omega
/-- For $N \ge 1$ and $J, K, L \ge 2$, `origBpEpComplexityOrder < mapComplexityOrder`. -/
theorem origBpEpComplexityOrder_lt_mapComplexityOrder {N J K L : ℕ}
    (hN : 1 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hL : 2 ≤ L) :
    origBpEpComplexityOrder N J K L < mapComplexityOrder N J K L := by
  have h4 : 4 ≤ J * K := by nlinarith
  have h8 : 8 ≤ J * K * L := by nlinarith
  rw [origBpEpComplexityOrder_def, mapComplexityOrder_def]
  exact Nat.mul_lt_mul_of_pos_left (sq_lt_two_pow_of_five_le (by omega)) (by omega)
/-- For $N \ge 1$ and $J, K, L \ge 2$, `stretchedBpEpComplexityOrder < mapComplexityOrder`. -/
theorem stretchedBpEpComplexityOrder_lt_mapComplexityOrder {N J K L : ℕ}
    (hN : 1 ≤ N) (hJ : 2 ≤ J) (hK : 2 ≤ K) (hL : 2 ≤ L) :
    stretchedBpEpComplexityOrder N J K L < mapComplexityOrder N J K L :=
  lt_trans (stretchedBpEpComplexityOrder_lt_origBpEpComplexityOrder hN hJ hK hL)
    (origBpEpComplexityOrder_lt_mapComplexityOrder hN hJ hK hL)

/-- Concrete evaluation on the benchmark $4 \times 6$ system with $L = 10$ taps ($19^2 = 361$ vs
$239^2 = 57121$). -/
theorem benchmark_complexity_comparison :
    4 + 6 + 10 - 1 = 19 ∧ 4 * 6 * 10 - 1 = 239 ∧
    stretchedBpEpComplexityOrder 1 4 6 10 = 361 ∧
    origBpEpComplexityOrder 1 4 6 10 = 57121 ∧
    stretchedBpEpComplexityOrder 1 4 6 10 < origBpEpComplexityOrder 1 4 6 10 := by decide

/-- Table I receiver complexity hierarchy on the benchmark $4 \times 6$ system ($L = 10, N = 1$). -/
theorem benchmark_table1_complexity :
    stretchedBpEpComplexityOrder 1 4 6 10 = convBpEpComplexityOrder 1 4 6 10 ∧
    stretchedBpEpComplexityOrder 1 4 6 10 < mmseComplexityOrder 1 4 6 ∧
    stretchedBpEpComplexityOrder 1 4 6 10 < origBpEpComplexityOrder 1 4 6 10 ∧
    stretchedBpEpComplexityOrder 1 4 6 10 < mapComplexityOrder 1 4 6 10 :=
  ⟨rfl, by decide, by decide,
    stretchedBpEpComplexityOrder_lt_mapComplexityOrder
      (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Benchmark $4 \times 6$ MIMO-SCMA System, Indicator Matrix, and Complex Witness -/

/-- Benchmark $4 \times 6$ MIMO-SCMA indicator matrix ($J = 4$ antennas, $K = 6$ users, column
weight $D = 2$, row degree $3$). -/
def benchmarkIndicatorMatrix : Matrix (Fin 4) (Fin 6) ℕ :=
  Matrix.of fun j k ↦ match j.val, k.val with
    | 0, 0 | 0, 2 | 0, 4 | 1, 0 | 1, 1 | 1, 5 | 2, 1 | 2, 2 | 2, 3 | 3, 3 | 3, 4 | 3, 5 => 1
    | _, _ => 0
theorem benchmarkIndicatorMatrix_def :
    benchmarkIndicatorMatrix = Matrix.of fun j k ↦ match j.val, k.val with
      | 0, 0 | 0, 2 | 0, 4 | 1, 0 | 1, 1 | 1, 5 | 2, 1 | 2, 2 | 2, 3 | 3, 3 | 3, 4 | 3, 5 => 1
      | _, _ => 0 := by rfl

/-- The benchmark $4 \times 6$ SCMA indicator matrix has binary entries in $\{0, 1\}$. -/
theorem isBinaryIndicatorMatrix_benchmarkIndicatorMatrix :
    IsBinaryIndicatorMatrix benchmarkIndicatorMatrix := by
  intro j k; rw [benchmarkIndicatorMatrix_def]; dsimp; split <;> simp

/-- Every user column $k \in \mathrm{Fin}\ 6$ of `benchmarkIndicatorMatrix` has weight $D = 2$. -/
theorem sum_col_benchmarkIndicatorMatrix (k : Fin 6) :
    ∑ j : Fin 4, benchmarkIndicatorMatrix j k = 2 := by revert k; decide

/-- Every user $k \in \mathrm{Fin}\ 6$ occupies exactly $D = 2$ active transmit antennas. -/
theorem card_userActiveAntennas_benchmarkIndicatorMatrix (k : Fin 6) :
    (userActiveAntennas benchmarkIndicatorMatrix k).card = 2 := by
  rw [card_userActiveAntennas_eq_sum isBinaryIndicatorMatrix_benchmarkIndicatorMatrix k]
  exact sum_col_benchmarkIndicatorMatrix k

/-- Every antenna row $j \in \mathrm{Fin}\ 4$ of `benchmarkIndicatorMatrix` has degree $3$. -/
theorem sum_row_benchmarkIndicatorMatrix (j : Fin 4) :
    ∑ k : Fin 6, benchmarkIndicatorMatrix j k = 3 := by revert j; decide

/-- Every transmit antenna $j \in \mathrm{Fin}\ 4$ has $3$ conflicting users under
`benchmarkIndicatorMatrix`. -/
theorem card_antennaConflictingUsers_benchmarkIndicatorMatrix (j : Fin 4) :
    (antennaConflictingUsers benchmarkIndicatorMatrix j).card = 3 := by
  rw [card_antennaConflictingUsers_eq_sum isBinaryIndicatorMatrix_benchmarkIndicatorMatrix j]
  exact sum_row_benchmarkIndicatorMatrix j

/-- All $6$ user indicator columns of `benchmarkIndicatorMatrix` are pairwise distinct. -/
theorem injective_col_benchmarkIndicatorMatrix :
    Function.Injective (fun k : Fin 6 ↦ fun j : Fin 4 ↦ benchmarkIndicatorMatrix j k) := by
  intro k₁ k₂ h
  have hcol : ∀ j : Fin 4, benchmarkIndicatorMatrix j k₁ = benchmarkIndicatorMatrix j k₂ :=
    congr_fun h
  revert k₁ k₂; decide

/-- The benchmark $4 \times 6$ system has overloading factor $\varrho = 6 / 4 = 3 / 2$ ($150\%$). -/
theorem overloadingFactor_benchmark : overloadingFactor 6 4 = 3 / 2 := by
  rw [overloadingFactor_def]; norm_num

/-- The benchmark $4 \times 6$ system operates in the overloaded regime $1 < \varrho$. -/
theorem one_lt_overloadingFactor_benchmark : 1 < overloadingFactor 6 4 := by
  rw [overloadingFactor_benchmark]; norm_num

/-- Nontrivial complex baseband QPSK witness for `benchmarkIndicatorMatrix`: active coordinates have
unit norm and $z^4 = 1$, superposed antenna symbols are nonzero and pairwise distinct, and the
$2$-tap frequency-selective AWGN received signal is nonzero. -/
theorem benchmarkIndicatorMatrix_complexCodeword_witness :
    ∃ (x : Fin 6 → Fin 4 → ℂ) (h : Fin 2 → Fin 4 → Fin 6 → ℂ) (ω : ℂ),
      IsScmaCodewordCompatible benchmarkIndicatorMatrix x ∧
      scmaIndicatorMatrix x = benchmarkIndicatorMatrix ∧
      (∀ k j, benchmarkIndicatorMatrix j k = 1 → ‖x k j‖ = 1 ∧ (x k j) ^ 4 = 1) ∧
      (∀ j, transmittedSymbol x j ≠ 0) ∧
      Function.Injective (transmittedSymbol x) ∧
      (∀ k : Fin 6, receivedSignal h (fun _ j ↦ transmittedSymbol x j) ω k ≠ 0) := by
  let x : Fin 6 → Fin 4 → ℂ := fun k j ↦
    match k.val, j.val with
    | 0, 0 => 1 | 2, 0 => Complex.I | 4, 0 => -1
    | 0, 1 => Complex.I | 1, 1 => 1 | 5, 1 => 1
    | 1, 2 => -Complex.I | 2, 2 => 1 | 3, 2 => -Complex.I
    | 3, 3 => -1 | 4, 3 => -Complex.I | 5, 3 => 1
    | _, _ => 0
  let h : Fin 2 → Fin 4 → Fin 6 → ℂ := fun l _ _ ↦ if l.val = 0 then 1 else Complex.I
  let ω : ℂ := 1 / 2
  have hs : ∀ j : Fin 4, transmittedSymbol x j =
      match j.val with
      | 0 => Complex.I | 1 => 2 + Complex.I | 2 => 1 - 2 * Complex.I | _ => -Complex.I := by
    intro j; fin_cases j <;> simp [transmittedSymbol_apply, Fin.sum_univ_six, x] <;> ring
  refine ⟨x, h, ω, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j hjk
    fin_cases k <;> fin_cases j <;> simp [benchmarkIndicatorMatrix_def] at hjk <;> simp [x]
  · ext j k
    fin_cases j <;> fin_cases k <;>
      simp [scmaIndicatorMatrix_apply, benchmarkIndicatorMatrix_def, x, Complex.I_ne_zero]
  · intro k j hjk
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    have hnI4 : (-Complex.I : ℂ) ^ 4 = 1 := by rw [neg_pow, hI4]; norm_num
    fin_cases k <;> fin_cases j <;>
      simp [benchmarkIndicatorMatrix_def] at hjk <;> simp [x, hI4, hnI4] <;> norm_num
  · intro j; rw [hs j]; fin_cases j <;> simp [Complex.ext_iff]
  · intro j₁ j₂ hj; rw [hs j₁, hs j₂] at hj
    fin_cases j₁ <;> fin_cases j₂ <;>
      first | rfl | (dsimp at hj; simp only [Complex.ext_iff] at hj; norm_num at hj)
  · intro k
    have hsum : ∑ j : Fin 4, transmittedSymbol x j = 3 - Complex.I := by
      rw [Fin.sum_univ_four, hs 0, hs 1, hs 2, hs 3]; simp [Complex.ext_iff]; norm_num
    have hrec : receivedSignal h (fun _ j ↦ transmittedSymbol x j) ω k =
        9 / 2 + 2 * Complex.I := by
      rw [receivedSignal_apply]
      have hinner : ∀ j : Fin 4, ∑ l : Fin 2, h l j k * transmittedSymbol x j =
          (1 + Complex.I) * transmittedSymbol x j := by
        intro j; rw [Fin.sum_univ_two]; simp [h, add_mul]
      simp_rw [hinner, ← Finset.mul_sum, hsum]
      simp only [ω]; ring_nf; rw [Complex.I_sq]; ring
    rw [hrec]; intro h0; have hre := congr_arg Complex.re h0; simp at hre

private def qpskPoint (m : Fin 4) : ℂ :=
  match m.val with | 0 => 1 | 1 => Complex.I | 2 => -1 | _ => -Complex.I
private def benchmarkQpskFirst (k : Fin 6) : Fin 4 :=
  match k.val with | 0 | 2 | 4 => 0 | 1 | 5 => 1 | _ => 2

/-- Concrete QPSK `ScmaCodebook 4 6 4 2` over `benchmarkIndicatorMatrix` via $(q_m, 1)$. -/
def benchmarkQpskCodebook : ScmaCodebook 4 6 4 2 where
  F := benchmarkIndicatorMatrix
  codewords k m j := if benchmarkIndicatorMatrix j k = 0 then 0
    else if j = benchmarkQpskFirst k then qpskPoint m else 1
  binaryF := isBinaryIndicatorMatrix_benchmarkIndicatorMatrix
  sparseDim := by decide
  constWeight := card_userActiveAntennas_benchmarkIndicatorMatrix
  supportMatch k m j := by
    have hq : qpskPoint m ≠ 0 := by fin_cases m <;> simp [qpskPoint, Complex.I_ne_zero]
    rcases isBinaryIndicatorMatrix_benchmarkIndicatorMatrix j k with h0 | h1
    · simp [h0]
    · dsimp; split_ifs <;> first | omega | simp [h1, hq]
  distinctCodewords k m₁ m₂ h := by
    have ha : benchmarkIndicatorMatrix (benchmarkQpskFirst k) k = 1 := by
      fin_cases k <;> decide
    have h1 := congr_fun h (benchmarkQpskFirst k); dsimp at h1
    have hev : ∀ m, (if benchmarkIndicatorMatrix (benchmarkQpskFirst k) k = 0 then (0 : ℂ)
        else if benchmarkQpskFirst k = benchmarkQpskFirst k then qpskPoint m else 1) =
        qpskPoint m := fun m ↦ by simp [ha]
    rw [hev m₁, hev m₂] at h1
    fin_cases m₁ <;> fin_cases m₂ <;>
      first | rfl | (simp only [qpskPoint, Complex.ext_iff] at h1; norm_num at h1)
@[simp] theorem benchmarkQpskCodebook_F :
    benchmarkQpskCodebook.F = benchmarkIndicatorMatrix := by rfl

end Papers.arxiv_1710_08590
