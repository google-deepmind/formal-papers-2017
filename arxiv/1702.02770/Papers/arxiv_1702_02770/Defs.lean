module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Hristova, "Monotone-iterative technique for an initial value problem for difference equations
with non--instantaneous impulses", arXiv:1702.02770v1 (2017-02-09),
https://arxiv.org/abs/1702.02770. Original paper copyright (c) 2017 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Discrete Impulse Partitions, Nonlinear NIDE Solutions, and Order-Interval Sets

Foundational definitions and discrete partition API for initial value problems of nonlinear
difference equations with non-instantaneous impulses, formalized under standard Lean axioms from
S. Hristova, *Monotone-iterative technique for an initial value problem for difference equations
with non--instantaneous impulses* (`arXiv:1702.02770v1`, dated 2017-02-09).

## Main declarations

* `Papers.arxiv_1702_02770.IsImpulsePartition`: standing discrete partition conditions on
  `(p, n, d)`.
* `Papers.arxiv_1702_02770.domainGrid`, `Papers.arxiv_1702_02770.intervalI`,
  `Papers.arxiv_1702_02770.intervalJ`, `Papers.arxiv_1702_02770.unionI`,
  `Papers.arxiv_1702_02770.unionJ`, `Papers.arxiv_1702_02770.impulsePts`: discrete time grid
  $\mathbb{Z}[n_0, n_{p+1}]$, step intervals $I_k$, active impulse intervals $J_k$, their unions,
  and impulse start points $\{n_1, \dots, n_p\}$.
* `Papers.arxiv_1702_02770.intervalI_pairwise_disjoint`,
  `Papers.arxiv_1702_02770.intervalJ_pairwise_disjoint`,
  `Papers.arxiv_1702_02770.mem_domainGrid_cases`, `Papers.arxiv_1702_02770.domainGrid_rec`,
  `Papers.arxiv_1702_02770.existsUnique_k_of_mem_intervalJ`,
  `Papers.arxiv_1702_02770.existsUnique_k_of_eq_n`: disjointness, four-way grid decomposition,
  unique block indexing, and strong induction over `domainGrid n p`.
* `Papers.arxiv_1702_02770.IsSol`, `Papers.arxiv_1702_02770.IsMinimalSol`,
  `Papers.arxiv_1702_02770.IsMaximalSol`, `Papers.arxiv_1702_02770.solInterval`,
  `Papers.arxiv_1702_02770.IsMinimalSolOn`, `Papers.arxiv_1702_02770.IsMaximalSolOn`,
  `Papers.arxiv_1702_02770.IsLowerSol`, `Papers.arxiv_1702_02770.IsUpperSol`: solutions, extremal
  solutions, order intervals, and lower and upper solutions of the nonlinear non-instantaneous
  impulsive difference equation.
* `Papers.arxiv_1702_02770.omegaOne`, `Papers.arxiv_1702_02770.omegaTwo`,
  `Papers.arxiv_1702_02770.sourceOmegaTwo`, `Papers.arxiv_1702_02770.lambdaSet`,
  `Papers.arxiv_1702_02770.gammaSet`, `Papers.arxiv_1702_02770.upsilonSet`: value-range sets
  associated with an ordered pair of discrete functions $(\alpha, \beta)$.
* `Papers.arxiv_1702_02770.isImpulsePartition_twoStep_example`,
  `Papers.arxiv_1702_02770.not_mem_sourceOmegaTwo_twoStep_example`: concrete two-impulse partition
  witness and separation between `sourceOmegaTwo` and `omegaTwo`.

## Source correspondence

* `main.tex` (`arXiv:1702.02770v1`), Section 2 (lines 87–104): discrete time grid
  $\mathbb{Z}[n_0, n_{p+1}]$, intervals $I_k$ and $J_k$, and initial value problem Eq. (1).
* `main.tex` (`arXiv:1702.02770v1`), Section 3 (lines 106–120): Definition 1 (minimal and maximal
  solutions) and Definition 2 (lower and upper solutions).
* `main.tex` (`arXiv:1702.02770v1`), Section 4 (lines 246–256): order interval $S(\alpha, \beta)$
  and range sets $\Omega_1, \Omega_2, \Lambda, \Gamma, \Upsilon$.

## Formalization notes

In Section 4 (line 251 of `arXiv:1702.02770v1`), $\Omega_2(\alpha, \beta)$ is written with index
union $\bigcup_{k=0}^{p-1} I_k$, whereas Eq. (1) and condition 2 of Theorem 1 evaluate
$f(n, x(n), x(n+1))$ for all $n \in \bigcup_{k=0}^p I_k$, requiring $x(n+1) \in \Omega_2$ for
$n \in I_p$ as well. Both the repaired set `Papers.arxiv_1702_02770.omegaTwo` (indexing over
`unionI p n d`, i.e., $0 \le k \le p$) and the verbatim source set
`Papers.arxiv_1702_02770.sourceOmegaTwo` ($0 \le k < p$) are formalized here, together with the
concrete separation witness `Papers.arxiv_1702_02770.not_mem_sourceOmegaTwo_twoStep_example`.
-/

public section

namespace Papers.arxiv_1702_02770

/-! ### Impulse partition conditions and sequence monotonicity -/

/-- Standing discrete partition conditions for non-instantaneous impulsive difference equations:
`1 ≤ p`, each impulse point `n i` (`1 ≤ i ≤ p`) satisfies `n (i - 1) + 3 ≤ n i`, and each impulse
duration `d i` (`1 ≤ i ≤ p`) satisfies `1 ≤ d i` and `n i + d i + 2 ≤ n (i + 1)`. -/
@[expose] def IsImpulsePartition (p : ℕ) (n d : ℕ → ℕ) : Prop :=
  1 ≤ p ∧ (∀ i ∈ Finset.Icc 1 p, n (i - 1) + 3 ≤ n i) ∧
    (∀ i ∈ Finset.Icc 1 p, 1 ≤ d i ∧ n i + d i + 2 ≤ n (i + 1))

theorem isImpulsePartition_def (p : ℕ) (n d : ℕ → ℕ) :
    IsImpulsePartition p n d =
      (1 ≤ p ∧ (∀ i ∈ Finset.Icc 1 p, n (i - 1) + 3 ≤ n i) ∧
        (∀ i ∈ Finset.Icc 1 p, 1 ≤ d i ∧ n i + d i + 2 ≤ n (i + 1))) :=
  rfl

theorem isImpulsePartition_iff {p : ℕ} {n d : ℕ → ℕ} :
    IsImpulsePartition p n d ↔
      1 ≤ p ∧ (∀ i ∈ Finset.Icc 1 p, n (i - 1) + 3 ≤ n i) ∧
        (∀ i ∈ Finset.Icc 1 p, 1 ≤ d i ∧ n i + d i + 2 ≤ n (i + 1)) :=
  Iff.rfl

/-- Under `IsImpulsePartition p n d`, the number of impulses `p` is at least `1`. -/
theorem IsImpulsePartition.one_le_p {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    1 ≤ p :=
  h.1

/-- Under `IsImpulsePartition p n d`, the number of impulses `p` is positive. -/
theorem IsImpulsePartition.p_pos {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    0 < p :=
  h.1

/-- Under `IsImpulsePartition p n d`, `n (i - 1) + 3 ≤ n i` holds for every `i ∈ Finset.Icc 1 p`. -/
theorem IsImpulsePartition.n_sub_one_add_three_le {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ∈ Finset.Icc 1 p) :
    n (i - 1) + 3 ≤ n i :=
  h.2.1 i hi

/-- Under `IsImpulsePartition p n d`, `1 ≤ d i` holds for every `i ∈ Finset.Icc 1 p`. -/
theorem IsImpulsePartition.one_le_d {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ∈ Finset.Icc 1 p) :
    1 ≤ d i :=
  (h.2.2 i hi).1

/-- Under `IsImpulsePartition p n d`, `n i + d i + 2 ≤ n (i + 1)` holds for `i ∈ Finset.Icc 1 p`. -/
theorem IsImpulsePartition.n_add_d_add_two_le {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ∈ Finset.Icc 1 p) :
    n i + d i + 2 ≤ n (i + 1) :=
  (h.2.2 i hi).2

/-- Consecutive grid landmarks satisfy `n i + 3 ≤ n (i + 1)` for all `i ≤ p`. -/
theorem n_add_three_le_n_succ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ≤ p) :
    n i + 3 ≤ n (i + 1) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · have hp : i ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩
    have hd := h.one_le_d hp
    have hnd := h.n_add_d_add_two_le hp
    omega
  · have hi1 : i + 1 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hstep := h.n_sub_one_add_three_le hi1
    simpa using hstep

/-- Consecutive grid landmarks satisfy `n i < n (i + 1)` for all `i ≤ p`. -/
theorem n_lt_n_succ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ≤ p) :
    n i < n (i + 1) := by
  have h3 := n_add_three_le_n_succ h hi
  omega

/-- Strict monotonicity of `n` across indices `i < j ≤ p + 1`. -/
theorem n_lt_of_lt {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i j : ℕ} (hij : i < j) (hj : j ≤ p + 1) :
    n i < n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_le : j ≤ p := by omega
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact n_lt_n_succ h hj_le
    · exact lt_trans (ih hlt (by omega)) (n_lt_n_succ h hj_le)

/-- Monotonicity of `n` across indices `i ≤ j ≤ p + 1`. -/
theorem n_le_of_le {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p + 1) :
    n i ≤ n j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (n_lt_of_lt h hlt hj).le

/-- The landmark sequence `n` is strictly increasing on `Set.Icc 0 (p + 1)`. -/
theorem n_strictMonoOn {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    StrictMonoOn n (Set.Icc 0 (p + 1)) :=
  fun _ _ _ hj hij ↦ n_lt_of_lt h hij hj.2

/-- The landmark sequence `n` is injective on `Set.Icc 0 (p + 1)`. -/
theorem n_injOn_Icc {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    Set.InjOn n (Set.Icc 0 (p + 1)) :=
  (n_strictMonoOn h).injOn

/-- Equality of landmark values on `0, ..., p + 1` implies equality of indices. -/
theorem eq_of_n_eq_n {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ p + 1) (hk₂ : k₂ ≤ p + 1) (heq : n k₁ = n k₂) :
    k₁ = k₂ :=
  n_injOn_Icc h ⟨Nat.zero_le k₁, hk₁⟩ ⟨Nat.zero_le k₂, hk₂⟩ heq

/-- Every positive landmark index `0 < i ≤ p + 1` satisfies `3 ≤ n i`. -/
theorem three_le_n_pos {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi_pos : 0 < i) (hi : i ≤ p + 1) :
    3 ≤ n i := by
  have h01 : n 0 + 3 ≤ n 1 := n_add_three_le_n_succ h (Nat.zero_le p)
  have h1i : n 1 ≤ n i := n_le_of_le h hi_pos hi
  omega

/-- For every `i ≤ p`, `n i` is strictly less than `n (i + 1) - 2`. -/
theorem n_pos_lt_n_succ_sub_two {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ≤ p) :
    n i < n (i + 1) - 2 := by
  have h3 := n_add_three_le_n_succ h hi
  omega

/-- For every `i ∈ Finset.Icc 1 p`, `n i + d i ≤ n (i + 1) - 2`. -/
theorem n_add_d_le {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i : ℕ} (hi : i ∈ Finset.Icc 1 p) :
    n i + d i ≤ n (i + 1) - 2 := by
  have hnd := h.n_add_d_add_two_le hi
  omega

/-! ### Discrete grid, step intervals, active impulse intervals, and impulse points -/

/-- Full discrete domain grid `ℤ[n 0, n (p + 1)]`. -/
@[expose] def domainGrid (n : ℕ → ℕ) (p : ℕ) : Finset ℕ :=
  Finset.Icc (n 0) (n (p + 1))

theorem domainGrid_def (n : ℕ → ℕ) (p : ℕ) :
    domainGrid n p = Finset.Icc (n 0) (n (p + 1)) :=
  rfl

@[simp]
theorem mem_domainGrid_iff {n : ℕ → ℕ} {p m : ℕ} :
    m ∈ domainGrid n p ↔ n 0 ≤ m ∧ m ≤ n (p + 1) :=
  Finset.mem_Icc

/-- Discrete step interval `I_k`: `ℤ[n k + d k, n (k + 1) - 2]` for `k < p` (with `d 0` replaced
by `0`), `ℤ[n p + d p, n (p + 1) - 1]` for `k = p`, and `∅` for `p < k`. -/
@[expose] def intervalI (p : ℕ) (n d : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  if k < p then Finset.Icc (n k + (if k = 0 then 0 else d k)) (n (k + 1) - 2)
  else if k = p then Finset.Icc (n p + d p) (n (p + 1) - 1)
  else ∅

theorem intervalI_def (p : ℕ) (n d : ℕ → ℕ) (k : ℕ) :
    intervalI p n d k =
      if k < p then Finset.Icc (n k + (if k = 0 then 0 else d k)) (n (k + 1) - 2)
      else if k = p then Finset.Icc (n p + d p) (n (p + 1) - 1)
      else ∅ :=
  rfl

/-- Explicit form of `intervalI p n d 0` when `0 < p`. -/
theorem intervalI_zero_of_pos {p : ℕ} (hp : 0 < p) (n d : ℕ → ℕ) :
    intervalI p n d 0 = Finset.Icc (n 0) (n 1 - 2) := by
  simp [intervalI, hp]

/-- Explicit form of `intervalI p n d k` when `k < p`. -/
theorem intervalI_of_lt {p k : ℕ} (hkp : k < p) (n d : ℕ → ℕ) :
    intervalI p n d k = Finset.Icc (n k + (if k = 0 then 0 else d k)) (n (k + 1) - 2) := by
  simp [intervalI, hkp]

/-- Explicit form of `intervalI p n d k` when `0 < k` and `k < p`. -/
theorem intervalI_of_pos_of_lt {p k : ℕ} (hk0 : 0 < k) (hkp : k < p) (n d : ℕ → ℕ) :
    intervalI p n d k = Finset.Icc (n k + d k) (n (k + 1) - 2) := by
  simp [intervalI, hkp, hk0.ne']

/-- Explicit form of the terminal step interval `intervalI p n d p`. -/
theorem intervalI_self (p : ℕ) (n d : ℕ → ℕ) :
    intervalI p n d p = Finset.Icc (n p + d p) (n (p + 1) - 1) := by
  simp [intervalI]

/-- For `p < k`, `intervalI p n d k` is empty. -/
theorem intervalI_of_gt {p k : ℕ} (hkp : p < k) (n d : ℕ → ℕ) :
    intervalI p n d k = ∅ := by
  have hnotlt : ¬k < p := by omega
  have hne : k ≠ p := by omega
  simp [intervalI, hnotlt, hne]

@[simp]
theorem mem_intervalI_iff {p : ℕ} {n d : ℕ → ℕ} {k m : ℕ} :
    m ∈ intervalI p n d k ↔
      (k < p ∧ n k + (if k = 0 then 0 else d k) ≤ m ∧ m ≤ n (k + 1) - 2) ∨
        (k = p ∧ n p + d p ≤ m ∧ m ≤ n (p + 1) - 1) := by
  unfold intervalI
  rcases lt_trichotomy k p with hlt | rfl | hgt
  · simp [hlt]
    omega
  · simp
  · have hnotlt : ¬k < p := by omega
    have hne : k ≠ p := by omega
    simp [hnotlt, hne]

/-- Active non-instantaneous impulse interval `J_k = ℤ[n k + 1, n k + d k]` for `1 ≤ k ≤ p`, and
`∅` otherwise. -/
@[expose] def intervalJ (p : ℕ) (n d : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  if 1 ≤ k ∧ k ≤ p then Finset.Icc (n k + 1) (n k + d k) else ∅

theorem intervalJ_def (p : ℕ) (n d : ℕ → ℕ) (k : ℕ) :
    intervalJ p n d k = if 1 ≤ k ∧ k ≤ p then Finset.Icc (n k + 1) (n k + d k) else ∅ :=
  rfl

/-- Explicit form of `intervalJ p n d k` for `k ∈ Finset.Icc 1 p`. -/
theorem intervalJ_of_mem_Icc {p k : ℕ} (hk : k ∈ Finset.Icc 1 p) (n d : ℕ → ℕ) :
    intervalJ p n d k = Finset.Icc (n k + 1) (n k + d k) := by
  rw [Finset.mem_Icc] at hk
  simp [intervalJ, hk]

/-- At index `0`, `intervalJ p n d 0` is empty. -/
theorem intervalJ_zero (p : ℕ) (n d : ℕ → ℕ) : intervalJ p n d 0 = ∅ := by
  simp [intervalJ]

/-- For `p < k`, `intervalJ p n d k` is empty. -/
theorem intervalJ_of_gt {p k : ℕ} (hkp : p < k) (n d : ℕ → ℕ) :
    intervalJ p n d k = ∅ := by
  have hnotle : ¬k ≤ p := by omega
  simp [intervalJ, hnotle]

@[simp]
theorem mem_intervalJ_iff {p : ℕ} {n d : ℕ → ℕ} {k m : ℕ} :
    m ∈ intervalJ p n d k ↔ 1 ≤ k ∧ k ≤ p ∧ n k + 1 ≤ m ∧ m ≤ n k + d k := by
  unfold intervalJ
  split_ifs with hk
  · simp [hk.1, hk.2]
  · simp only [Finset.notMem_empty, false_iff]
    omega

/-- Union `⋃_{k=0}^p I_k` of all step intervals. -/
@[expose] def unionI (p : ℕ) (n d : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 0 p).biUnion (intervalI p n d)

theorem unionI_def (p : ℕ) (n d : ℕ → ℕ) :
    unionI p n d = (Finset.Icc 0 p).biUnion (intervalI p n d) :=
  rfl

@[simp]
theorem mem_unionI_iff {p : ℕ} {n d : ℕ → ℕ} {m : ℕ} :
    m ∈ unionI p n d ↔ ∃ k ∈ Finset.Icc 0 p, m ∈ intervalI p n d k :=
  Finset.mem_biUnion

/-- Union `⋃_{k=1}^p J_k` of all active impulse intervals. -/
@[expose] def unionJ (p : ℕ) (n d : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).biUnion (intervalJ p n d)

theorem unionJ_def (p : ℕ) (n d : ℕ → ℕ) :
    unionJ p n d = (Finset.Icc 1 p).biUnion (intervalJ p n d) :=
  rfl

@[simp]
theorem mem_unionJ_iff {p : ℕ} {n d : ℕ → ℕ} {m : ℕ} :
    m ∈ unionJ p n d ↔ ∃ k ∈ Finset.Icc 1 p, m ∈ intervalJ p n d k :=
  Finset.mem_biUnion

/-- Finite set `{n 1, ..., n p}` of impulse start points. -/
@[expose] def impulsePts (p : ℕ) (n : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).image n

theorem impulsePts_def (p : ℕ) (n : ℕ → ℕ) :
    impulsePts p n = (Finset.Icc 1 p).image n :=
  rfl

@[simp]
theorem mem_impulsePts_iff {p : ℕ} {n : ℕ → ℕ} {m : ℕ} :
    m ∈ impulsePts p n ↔ ∃ k ∈ Finset.Icc 1 p, n k = m :=
  Finset.mem_image

/-! ### Pairwise disjointness, grid membership, exclusions, and strong induction -/

private lemma intervalI_bounds_of_mem {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k m : ℕ} (hm : m ∈ intervalI p n d k) :
    k ≤ p ∧ n k ≤ m ∧ m < n (k + 1) := by
  rw [mem_intervalI_iff] at hm
  rcases hm with ⟨hlt, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · have h3 : 3 ≤ n (k + 1) := three_le_n_pos h (by omega) (by omega)
    exact ⟨hlt.le, by omega, by omega⟩
  · have h3 : 3 ≤ n (k + 1) := three_le_n_pos h (by omega) le_rfl
    exact ⟨le_rfl, by omega, by omega⟩

/-- Distinct indices yield disjoint step intervals `intervalI p n d i` and `intervalI p n d j`. -/
theorem disjoint_intervalI_of_ne {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (intervalI p n d i) (intervalI p n d j) := by
  rw [Finset.disjoint_left]
  intro m hmi hmj
  obtain ⟨hi_le, _, hmi_hi⟩ := intervalI_bounds_of_mem h hmi
  obtain ⟨hj_le, hmj_lo, hmj_hi⟩ := intervalI_bounds_of_mem h hmj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : n (i + 1) ≤ n j := n_le_of_le h (by omega) (by omega)
    omega
  · have hle : n (j + 1) ≤ n i := n_le_of_le h (by omega) (by omega)
    have hmi_lo := (intervalI_bounds_of_mem h hmi).2.1
    omega

/-- The step intervals `intervalI p n d k` are pairwise disjoint across `k ∈ Set.Icc 0 p`. -/
theorem intervalI_pairwise_disjoint {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    (Set.Icc 0 p).PairwiseDisjoint (intervalI p n d) :=
  fun _ _ _ _ hij ↦ disjoint_intervalI_of_ne h hij

/-- Distinct indices yield disjoint active impulse intervals `intervalJ p n d i` and
`intervalJ p n d j`. -/
theorem disjoint_intervalJ_of_ne {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (intervalJ p n d i) (intervalJ p n d j) := by
  rw [Finset.disjoint_left]
  intro m hmi hmj
  rw [mem_intervalJ_iff] at hmi hmj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hi_mem : i ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hmi.1, hmi.2.1⟩
    have hnd := h.n_add_d_add_two_le hi_mem
    have hle : n (i + 1) ≤ n j := n_le_of_le h (by omega) (by omega)
    omega
  · have hj_mem : j ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hmj.1, hmj.2.1⟩
    have hnd := h.n_add_d_add_two_le hj_mem
    have hle : n (j + 1) ≤ n i := n_le_of_le h (by omega) (by omega)
    omega

/-- The active impulse intervals `intervalJ p n d k` are pairwise disjoint across
`k ∈ Set.Icc 1 p`. -/
theorem intervalJ_pairwise_disjoint {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    (Set.Icc 1 p).PairwiseDisjoint (intervalJ p n d) :=
  fun _ _ _ _ hij ↦ disjoint_intervalJ_of_ne h hij

/-- The initial landmark `n 0` belongs to `domainGrid n p`. -/
theorem n_zero_mem_domainGrid {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n 0 ∈ domainGrid n p :=
  mem_domainGrid_iff.mpr ⟨le_rfl, n_le_of_le h (Nat.zero_le _) le_rfl⟩

/-- The terminal landmark `n (p + 1)` belongs to `domainGrid n p`. -/
theorem n_succ_p_mem_domainGrid {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n (p + 1) ∈ domainGrid n p :=
  mem_domainGrid_iff.mpr ⟨n_le_of_le h (Nat.zero_le _) le_rfl, le_rfl⟩

/-- The domain grid `domainGrid n p` is nonempty under `IsImpulsePartition p n d`. -/
theorem domainGrid_nonempty {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    (domainGrid n p).Nonempty :=
  ⟨n 0, n_zero_mem_domainGrid h⟩

/-- The initial point `n 0` belongs to `intervalI p n d 0`. -/
theorem n_zero_mem_intervalI {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n 0 ∈ intervalI p n d 0 := by
  have h01 := n_add_three_le_n_succ h (Nat.zero_le p)
  rw [mem_intervalI_iff]
  exact Or.inl ⟨h.p_pos, by simp, by omega⟩

/-- The initial point `n 0` belongs to `unionI p n d`. -/
theorem n_zero_mem_unionI {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n 0 ∈ unionI p n d :=
  mem_unionI_iff.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le p⟩, n_zero_mem_intervalI h⟩

/-- For each `k ∈ Finset.Icc 1 p`, the active-impulse right endpoint `n k + d k` belongs to
`intervalI p n d k`. -/
theorem n_add_d_mem_intervalI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k + d k ∈ intervalI p n d k := by
  have hnd := h.n_add_d_add_two_le hk
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  rw [mem_intervalI_iff]
  rcases eq_or_lt_of_le hkp with rfl | hlt
  · exact Or.inr ⟨rfl, le_rfl, by omega⟩
  · have hkne : k ≠ 0 := by omega
    exact Or.inl ⟨hlt, by simp [hkne], by omega⟩

/-- For each `k ∈ Finset.Icc 1 p`, `n k + d k` belongs to `unionI p n d`. -/
theorem n_add_d_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k + d k ∈ unionI p n d := by
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  exact mem_unionI_iff.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkp⟩, n_add_d_mem_intervalI h hk⟩

/-- Every element of `intervalI p n d k` belongs to `domainGrid n p`. -/
theorem mem_domainGrid_of_mem_intervalI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k m : ℕ} (hm : m ∈ intervalI p n d k) :
    m ∈ domainGrid n p := by
  obtain ⟨hk_le, hlo, hhi⟩ := intervalI_bounds_of_mem h hm
  have hn0 : n 0 ≤ n k := n_le_of_le h (Nat.zero_le k) (by omega)
  have hnp : n (k + 1) ≤ n (p + 1) := n_le_of_le h (by omega) le_rfl
  exact mem_domainGrid_iff.mpr ⟨by omega, by omega⟩

/-- Every element of `unionI p n d` belongs to `domainGrid n p`. -/
theorem mem_domainGrid_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ unionI p n d) :
    m ∈ domainGrid n p := by
  obtain ⟨k, _, hmk⟩ := mem_unionI_iff.mp hm
  exact mem_domainGrid_of_mem_intervalI h hmk

/-- For every `m ∈ unionI p n d`, the successor `m + 1` belongs to `domainGrid n p`. -/
theorem succ_mem_domainGrid_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ unionI p n d) :
    m + 1 ∈ domainGrid n p := by
  obtain ⟨k, _, hmk⟩ := mem_unionI_iff.mp hm
  obtain ⟨hk_le, hlo, hhi⟩ := intervalI_bounds_of_mem h hmk
  have hn0 : n 0 ≤ n k := n_le_of_le h (Nat.zero_le k) (by omega)
  have hnp : n (k + 1) ≤ n (p + 1) := n_le_of_le h (by omega) le_rfl
  exact mem_domainGrid_iff.mpr ⟨by omega, by omega⟩

/-- Every landmark `n k` with `k ≤ p + 1` belongs to `domainGrid n p`. -/
theorem n_mem_domainGrid_of_le {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ≤ p + 1) :
    n k ∈ domainGrid n p :=
  mem_domainGrid_iff.mpr ⟨n_le_of_le h (Nat.zero_le k) hk, n_le_of_le h hk le_rfl⟩

/-- Every impulse point `n k` (`k ∈ Finset.Icc 1 p`) belongs to `domainGrid n p`. -/
theorem n_mem_domainGrid_of_mem_Icc {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k ∈ domainGrid n p := by
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  exact n_mem_domainGrid_of_le h (by omega)

/-- Every element of `impulsePts p n` belongs to `domainGrid n p`. -/
theorem mem_domainGrid_of_mem_impulsePts {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ impulsePts p n) :
    m ∈ domainGrid n p := by
  obtain ⟨k, hk, rfl⟩ := mem_impulsePts_iff.mp hm
  exact n_mem_domainGrid_of_mem_Icc h hk

/-- Every impulse point `n k` (`k ∈ Finset.Icc 1 p`) is strictly greater than `n 0`. -/
theorem n_zero_lt_n_of_mem_Icc {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n 0 < n k := by
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  exact n_lt_of_lt h hk1 (by omega)

/-- For every `k ∈ Finset.Icc 1 p`, `n k - 1 < n k`. -/
theorem pred_n_lt_n {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k - 1 < n k := by
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  have h3 : 3 ≤ n k := three_le_n_pos h hk1 (by omega)
  omega

/-- For every `k ∈ Finset.Icc 1 p`, the pre-impulse point `n k - 1` belongs to `domainGrid n p`. -/
theorem pred_n_mem_domainGrid_of_mem_Icc {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k - 1 ∈ domainGrid n p := by
  have hlt0 := n_zero_lt_n_of_mem_Icc h hk
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  have hlep : n k ≤ n (p + 1) := n_le_of_le h (by omega) le_rfl
  exact mem_domainGrid_iff.mpr ⟨by omega, by omega⟩

/-- Every element of `intervalJ p n d k` belongs to `domainGrid n p`. -/
theorem mem_domainGrid_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k m : ℕ} (hm : m ∈ intervalJ p n d k) :
    m ∈ domainGrid n p := by
  obtain ⟨hk1, hkp, hlo, hhi⟩ := mem_intervalJ_iff.mp hm
  have hkm : k ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
  have hn0 : n 0 ≤ n k := n_le_of_le h (Nat.zero_le k) (by omega)
  have hnd := h.n_add_d_add_two_le hkm
  have hnp : n (k + 1) ≤ n (p + 1) := n_le_of_le h (by omega) le_rfl
  exact mem_domainGrid_iff.mpr ⟨by omega, by omega⟩

/-- Every element of `unionJ p n d` belongs to `domainGrid n p`. -/
theorem mem_domainGrid_of_mem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ unionJ p n d) :
    m ∈ domainGrid n p := by
  obtain ⟨k, _, hmk⟩ := mem_unionJ_iff.mp hm
  exact mem_domainGrid_of_mem_intervalJ h hmk

/-- Every element `m ∈ intervalJ p n d k` satisfies `n k < m`. -/
theorem n_lt_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ} {k m : ℕ}
    (hm : m ∈ intervalJ p n d k) : n k < m := by
  obtain ⟨_, _, hlo, _⟩ := mem_intervalJ_iff.mp hm
  omega

/-- No impulse point `n k` (`k ∈ Finset.Icc 1 p`) equals `n 0`. -/
theorem n_ne_n_zero {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k ≠ n 0 :=
  (n_zero_lt_n_of_mem_Icc h hk).ne'

/-- The initial point `n 0` is not an impulse start point. -/
theorem n_zero_notMem_impulsePts {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n 0 ∉ impulsePts p n := by
  rw [mem_impulsePts_iff]
  rintro ⟨k, hk, heq⟩
  exact n_ne_n_zero h hk heq

/-- No landmark `n k` (`k ≤ p + 1`) belongs to any active impulse interval `intervalJ p n d j`. -/
theorem n_notMem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k j : ℕ} (hk : k ≤ p + 1) :
    n k ∉ intervalJ p n d j := by
  rw [mem_intervalJ_iff]
  rintro ⟨hj1, hjp, hlo, hhi⟩
  rcases le_or_gt k j with hkj | hjk
  · have hle : n k ≤ n j := n_le_of_le h hkj (by omega)
    omega
  · have hjm : j ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hj1, hjp⟩
    have hnd := h.n_add_d_add_two_le hjm
    have hle : n (j + 1) ≤ n k := n_le_of_le h hjk hk
    omega

/-- The initial point `n 0` does not belong to `unionJ p n d`. -/
theorem n_zero_notMem_unionJ {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n 0 ∉ unionJ p n d := by
  rw [mem_unionJ_iff]
  rintro ⟨j, _, hj⟩
  exact n_notMem_intervalJ h (Nat.zero_le _) hj

/-- No impulse point `n k` (`k ∈ Finset.Icc 1 p`) belongs to `unionJ p n d`. -/
theorem n_notMem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k ∉ unionJ p n d := by
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  rw [mem_unionJ_iff]
  rintro ⟨j, _, hj⟩
  exact n_notMem_intervalJ h (by omega) hj

/-- The sets `impulsePts p n` and `unionJ p n d` are disjoint. -/
theorem disjoint_impulsePts_unionJ {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    Disjoint (impulsePts p n) (unionJ p n d) := by
  rw [Finset.disjoint_left]
  intro m hm_imp hm_j
  obtain ⟨k, hk, rfl⟩ := mem_impulsePts_iff.mp hm_imp
  exact n_notMem_unionJ h hk hm_j

/-- For every `r ∈ unionI p n d`, `n 0 < r + 1`. -/
theorem n_zero_lt_succ_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r : ℕ} (hr : r ∈ unionI p n d) :
    n 0 < r + 1 := by
  have hmem := (mem_domainGrid_iff.mp (mem_domainGrid_of_mem_unionI h hr)).1
  omega

/-- For every `r ∈ unionI p n d`, `r + 1 ≠ n 0`. -/
theorem succ_ne_n_zero_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r : ℕ} (hr : r ∈ unionI p n d) :
    r + 1 ≠ n 0 :=
  (n_zero_lt_succ_of_mem_unionI h hr).ne'

/-- Characterization of step target points `m` (`n 0 < m ∧ m - 1 ∈ unionI p n d`) as successors of
elements of `unionI p n d`. -/
theorem n_zero_lt_and_pred_mem_unionI_iff {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} :
    (n 0 < m ∧ m - 1 ∈ unionI p n d) ↔ ∃ r ∈ unionI p n d, m = r + 1 := by
  constructor
  · rintro ⟨hlt, hpred⟩
    exact ⟨m - 1, hpred, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨n_zero_lt_succ_of_mem_unionI h hr, by simpa using hr⟩

/-- For `r ∈ unionI p n d` and `k ∈ Finset.Icc 1 p`, `r + 1 ≠ n k`. -/
theorem succ_ne_n_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r k : ℕ}
    (hr : r ∈ unionI p n d) (hk : k ∈ Finset.Icc 1 p) :
    r + 1 ≠ n k := by
  obtain ⟨j, _, hrj⟩ := mem_unionI_iff.mp hr
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  rw [mem_intervalI_iff] at hrj
  rcases hrj with ⟨hjlt, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases lt_or_ge j k with hjk | hkj
    · have h3 : 3 ≤ n (j + 1) := three_le_n_pos h (by omega) (by omega)
      have hle : n (j + 1) ≤ n k := n_le_of_le h hjk (by omega)
      omega
    · have hjne : j ≠ 0 := by omega
      have hjm : j ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, hjlt.le⟩
      have hd := h.one_le_d hjm
      have hle : n k ≤ n j := n_le_of_le h hkj (by omega)
      simp only [hjne, ↓reduceIte] at hlo
      omega
  · have hpm : j ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩
    have hd := h.one_le_d hpm
    have hle : n k ≤ n j := n_le_of_le h hkp (by omega)
    omega

/-- No step target `r + 1` (`r ∈ unionI p n d`) belongs to `impulsePts p n`. -/
theorem succ_notMem_impulsePts {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r : ℕ} (hr : r ∈ unionI p n d) :
    r + 1 ∉ impulsePts p n := by
  rw [mem_impulsePts_iff]
  rintro ⟨k, hk, heq⟩
  exact succ_ne_n_of_mem_unionI h hr hk heq.symm

/-- For every `k ∈ Finset.Icc 1 p`, the pre-impulse point `n k - 1` does not belong to
`unionI p n d`. -/
theorem n_pred_notMem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k - 1 ∉ unionI p n d := by
  intro hmem
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  have h3 : 3 ≤ n k := three_le_n_pos h hk1 (by omega)
  have hsucc : n k - 1 + 1 = n k := by omega
  exact succ_ne_n_of_mem_unionI h hmem hk hsucc

/-- No impulse point `n k` (`k ∈ Finset.Icc 1 p`) belongs to `unionI p n d`. -/
theorem n_notMem_unionI {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k ∉ unionI p n d := by
  rw [mem_unionI_iff]
  rintro ⟨j, _, hnj⟩
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  rw [mem_intervalI_iff] at hnj
  rcases hnj with ⟨hjlt, hlo, hhi⟩ | ⟨rfl, hlo, _⟩
  · rcases lt_or_ge j k with hjk | hkj
    · have h3 : 3 ≤ n (j + 1) := three_le_n_pos h (by omega) (by omega)
      have hle : n (j + 1) ≤ n k := n_le_of_le h hjk (by omega)
      omega
    · have hjne : j ≠ 0 := by omega
      have hjm : j ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, hjlt.le⟩
      have hd := h.one_le_d hjm
      have hle : n k ≤ n j := n_le_of_le h hkj (by omega)
      simp only [hjne, ↓reduceIte] at hlo
      omega
  · have hpm : j ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩
    have hd := h.one_le_d hpm
    have hle : n k ≤ n j := n_le_of_le h hkp (by omega)
    omega

/-- The terminal landmark `n (p + 1)` does not belong to `unionI p n d`. -/
theorem n_succ_p_notMem_unionI {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    n (p + 1) ∉ unionI p n d := by
  rw [mem_unionI_iff]
  rintro ⟨j, _, hj⟩
  obtain ⟨hj_le, _, hhi⟩ := intervalI_bounds_of_mem h hj
  have hle : n (j + 1) ≤ n (p + 1) := n_le_of_le h (by omega) le_rfl
  omega

/-- No step target `r + 1` (`r ∈ unionI p n d`) belongs to `intervalJ p n d k`. -/
theorem succ_notMem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r k : ℕ} (hr : r ∈ unionI p n d) :
    r + 1 ∉ intervalJ p n d k := by
  rw [mem_intervalJ_iff]
  rintro ⟨hk1, hkp, hlo_j, hhi_j⟩
  obtain ⟨j, _, hrj⟩ := mem_unionI_iff.mp hr
  rw [mem_intervalI_iff] at hrj
  rcases hrj with ⟨hjlt, hlo_i, hhi_i⟩ | ⟨rfl, hlo_i, _⟩
  · rcases lt_or_ge j k with hjk | hkj
    · have h3 : 3 ≤ n (j + 1) := three_le_n_pos h (by omega) (by omega)
      have hle : n (j + 1) ≤ n k := n_le_of_le h hjk (by omega)
      omega
    · have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte] at hlo_i
      rcases eq_or_lt_of_le hkj with rfl | hklt
      · omega
      · have hkm : k ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
        have hnd := h.n_add_d_add_two_le hkm
        have hle : n (k + 1) ≤ n j := n_le_of_le h hklt (by omega)
        omega
  · rcases eq_or_lt_of_le hkp with rfl | hklt
    · omega
    · have hkm : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
      have hnd := h.n_add_d_add_two_le hkm
      have hle : n (k + 1) ≤ n j := n_le_of_le h hklt (by omega)
      omega

/-- No step target `r + 1` (`r ∈ unionI p n d`) belongs to `unionJ p n d`. -/
theorem succ_notMem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r : ℕ} (hr : r ∈ unionI p n d) :
    r + 1 ∉ unionJ p n d := by
  rw [mem_unionJ_iff]
  rintro ⟨k, _, hk⟩
  exact succ_notMem_intervalJ h hr hk

/-- For every `m ∈ intervalJ p n d k`, `m - 1` does not belong to `unionI p n d`. -/
theorem pred_notMem_unionI_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k m : ℕ} (hm : m ∈ intervalJ p n d k) :
    m - 1 ∉ unionI p n d := by
  intro hpred
  obtain ⟨_, _, hlo, _⟩ := mem_intervalJ_iff.mp hm
  have hsucc : m - 1 + 1 = m := by omega
  exact succ_notMem_intervalJ h hpred (hsucc.symm ▸ hm)

/-- For every `m ∈ unionJ p n d`, `m - 1` does not belong to `unionI p n d`. -/
theorem pred_notMem_unionI_of_mem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ unionJ p n d) :
    m - 1 ∉ unionI p n d := by
  obtain ⟨k, _, hmk⟩ := mem_unionJ_iff.mp hm
  exact pred_notMem_unionI_of_mem_intervalJ h hmk

/-- Non-terminal points `m ∈ intervalJ p n d k` (`m < n k + d k`) do not belong to
`unionI p n d`. -/
theorem notMem_unionI_of_mem_intervalJ_lt_end {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k m : ℕ}
    (hm : m ∈ intervalJ p n d k) (hlt : m < n k + d k) :
    m ∉ unionI p n d := by
  obtain ⟨hk1, hkp, hlo_j, _⟩ := mem_intervalJ_iff.mp hm
  rw [mem_unionI_iff]
  rintro ⟨j, _, hmj⟩
  rw [mem_intervalI_iff] at hmj
  rcases hmj with ⟨hjlt, hlo_i, hhi_i⟩ | ⟨rfl, hlo_i, _⟩
  · rcases lt_or_ge j k with hjk | hkj
    · have h3 : 3 ≤ n (j + 1) := three_le_n_pos h (by omega) (by omega)
      have hle : n (j + 1) ≤ n k := n_le_of_le h hjk (by omega)
      omega
    · have hjne : j ≠ 0 := by omega
      simp only [hjne, ↓reduceIte] at hlo_i
      rcases eq_or_lt_of_le hkj with rfl | hklt
      · omega
      · have hkm : k ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
        have hnd := h.n_add_d_add_two_le hkm
        have hle : n (k + 1) ≤ n j := n_le_of_le h hklt (by omega)
        omega
  · rcases eq_or_lt_of_le hkp with rfl | hklt
    · omega
    · have hkm : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hk1, hkp⟩
      have hnd := h.n_add_d_add_two_le hkm
      have hle : n (k + 1) ≤ n j := n_le_of_le h hklt (by omega)
      omega

/-- Post-impulse transition points `n k₁ + d k₁ + 1` (`k₁ ∈ Finset.Icc 1 p`) never coincide with
any landmark `n k₂` (`k₂ ≤ p + 1`). -/
theorem n_add_d_succ_ne_n {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ Finset.Icc 1 p) (hk₂ : k₂ ≤ p + 1) :
    n k₁ + d k₁ + 1 ≠ n k₂ := by
  obtain ⟨_, hk₁p⟩ := Finset.mem_Icc.mp hk₁
  have hd := h.one_le_d hk₁
  have hnd := h.n_add_d_add_two_le hk₁
  rcases le_or_gt k₂ k₁ with hle | hgt
  · have hnle : n k₂ ≤ n k₁ := n_le_of_le h hle (by omega)
    omega
  · have hnle : n (k₁ + 1) ≤ n k₂ := n_le_of_le h hgt hk₂
    omega

/-- The active-impulse endpoint map `k ↦ n k + d k` is injective on `Set.Icc 1 p`. -/
theorem n_add_d_injOn_Icc {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d) :
    Set.InjOn (fun k ↦ n k + d k) (Set.Icc 1 p) := by
  intro k₁ hk₁ k₂ hk₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hnd := h.n_add_d_add_two_le (Finset.mem_Icc.mpr hk₁)
    have hle : n (k₁ + 1) ≤ n k₂ := n_le_of_le h hlt (Nat.le_succ_of_le hk₂.2)
    change n k₁ + d k₁ = n k₂ + d k₂ at heq
    omega
  · have hnd := h.n_add_d_add_two_le (Finset.mem_Icc.mpr hk₂)
    have hle : n (k₂ + 1) ≤ n k₁ := n_le_of_le h hgt (Nat.le_succ_of_le hk₁.2)
    change n k₁ + d k₁ = n k₂ + d k₂ at heq
    omega

/-- If `m` belongs to both `intervalJ p n d k₁` and `intervalJ p n d k₂`, then `k₁ = k₂`. -/
theorem eq_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k₁ k₂ m : ℕ}
    (hm₁ : m ∈ intervalJ p n d k₁) (hm₂ : m ∈ intervalJ p n d k₂) :
    k₁ = k₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_intervalJ_of_ne h hne) hm₁ hm₂

/-- Every `m ∈ unionJ p n d` belongs to `intervalJ p n d k` for a unique `k ∈ Finset.Icc 1 p`. -/
theorem existsUnique_k_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ unionJ p n d) :
    ∃! k, k ∈ Finset.Icc 1 p ∧ m ∈ intervalJ p n d k := by
  obtain ⟨k, hk, hmk⟩ := mem_unionJ_iff.mp hm
  exact ⟨k, ⟨hk, hmk⟩, fun j ⟨_, hmj⟩ ↦ eq_of_mem_intervalJ h hmj hmk⟩

/-- Every `m ∈ impulsePts p n` equals `n k` for a unique `k ∈ Finset.Icc 1 p`. -/
theorem existsUnique_k_of_eq_n {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ impulsePts p n) :
    ∃! k, k ∈ Finset.Icc 1 p ∧ m = n k := by
  obtain ⟨k, hk, rfl⟩ := mem_impulsePts_iff.mp hm
  refine ⟨k, ⟨hk, rfl⟩, fun j ⟨hj, hjn⟩ ↦ ?_⟩
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  obtain ⟨_, hjp⟩ := Finset.mem_Icc.mp hj
  exact eq_of_n_eq_n h (by omega) (by omega) hjn.symm

private lemma exists_n_le_and_lt_n_succ {p : ℕ} {n : ℕ → ℕ}
    {m : ℕ} (hlo : n 0 ≤ m) (hhi : m < n (p + 1)) :
    ∃ k ≤ p, n k ≤ m ∧ m < n (k + 1) := by
  let S := (Finset.Icc 0 p).filter (fun k ↦ n k ≤ m)
  have h0S : 0 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le p⟩, hlo⟩
  let k := S.max' ⟨0, h0S⟩
  have hkS : k ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  obtain ⟨hk_Icc, hnk_le⟩ := Finset.mem_filter.mp hkS
  have hk_le : k ≤ p := (Finset.mem_Icc.mp hk_Icc).2
  refine ⟨k, hk_le, hnk_le, ?_⟩
  rcases eq_or_lt_of_le hk_le with hkp | hk_lt
  · rw [hkp]; exact hhi
  · by_contra! hm_ge
    have hk1S : k + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, hm_ge⟩
    have hmax : k + 1 ≤ k := Finset.le_max' S (k + 1) hk1S
    omega

/-- Exhaustive four-way partition of `domainGrid n p`: every grid point `m` is either the initial
point `n 0`, a step target (`n 0 < m ∧ m - 1 ∈ unionI p n d`), an impulse start point `n k`
(`k ∈ Finset.Icc 1 p`), or an active impulse point in `intervalJ p n d k`
(`k ∈ Finset.Icc 1 p`). -/
theorem mem_domainGrid_cases {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {m : ℕ} (hm : m ∈ domainGrid n p) :
    m = n 0 ∨ (n 0 < m ∧ m - 1 ∈ unionI p n d) ∨
      (∃ k ∈ Finset.Icc 1 p, m = n k) ∨ (∃ k ∈ Finset.Icc 1 p, m ∈ intervalJ p n d k) := by
  obtain ⟨hlo, hhi⟩ := mem_domainGrid_iff.mp hm
  rcases eq_or_lt_of_le hhi with rfl | hm_lt
  · right; left
    have hpm : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨h.1, le_rfl⟩
    have hnd := h.n_add_d_add_two_le hpm
    have hn0p : n 0 ≤ n p := n_le_of_le h (Nat.zero_le p) (by omega)
    refine ⟨by omega, mem_unionI_iff.mpr ⟨p, Finset.mem_Icc.mpr ⟨Nat.zero_le p, le_rfl⟩, ?_⟩⟩
    rw [mem_intervalI_iff]
    exact Or.inr ⟨rfl, by omega, le_rfl⟩
  · obtain ⟨k, hk_le, hnk_le, hm_lt_succ⟩ := exists_n_le_and_lt_n_succ hlo hm_lt
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rcases eq_or_lt_of_le hnk_le with rfl | hn0_lt
      · exact Or.inl rfl
      · right; left
        refine ⟨hn0_lt, mem_unionI_iff.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le p⟩, ?_⟩⟩
        rw [mem_intervalI_iff]
        exact Or.inl ⟨h.p_pos, by simp only [↓reduceIte, add_zero]; omega, by omega⟩
    · have hk_mem : k ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
      rcases eq_or_lt_of_le hnk_le with rfl | hnk_lt
      · exact Or.inr (Or.inr (Or.inl ⟨k, hk_mem, rfl⟩))
      · rcases le_or_gt m (n k + d k) with hm_le_d | hm_gt_d
        · refine Or.inr (Or.inr (Or.inr ⟨k, hk_mem, ?_⟩))
          exact mem_intervalJ_iff.mpr ⟨hk_pos, hk_le, by omega, hm_le_d⟩
        · right; left
          have hn0_le : n 0 ≤ n k := n_le_of_le h (Nat.zero_le k) (by omega)
          refine ⟨by omega,
            mem_unionI_iff.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk_le⟩, ?_⟩⟩
          rw [mem_intervalI_iff]
          rcases eq_or_lt_of_le hk_le with rfl | hk_lt_p
          · exact Or.inr ⟨rfl, by omega, by omega⟩
          · have hkne : k ≠ 0 := by omega
            exact Or.inl ⟨hk_lt_p, by simp only [hkne, ↓reduceIte]; omega, by omega⟩

/-- Strong-induction principle over `domainGrid n p` splitting into the four mutually exclusive
grid regimes (`n 0`, `r + 1` for `r ∈ unionI p n d`, `n k` for `k ∈ Finset.Icc 1 p`, and
`m ∈ intervalJ p n d k` for `k ∈ Finset.Icc 1 p`), supplying the strong induction hypothesis
`∀ r < m, r ∈ domainGrid n p → P r` in every inductive branch. -/
theorem domainGrid_rec {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {P : ℕ → Prop}
    (h0 : P (n 0))
    (hI : ∀ r ∈ unionI p n d, (∀ s < r + 1, s ∈ domainGrid n p → P s) → P (r + 1))
    (hN : ∀ k ∈ Finset.Icc 1 p, (∀ r < n k, r ∈ domainGrid n p → P r) → P (n k))
    (hJ : ∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
      (∀ r < m, r ∈ domainGrid n p → P r) → P m)
    {m : ℕ} (hm : m ∈ domainGrid n p) : P m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases mem_domainGrid_cases h hm with rfl | hstep | ⟨k, hk, rfl⟩ | ⟨k, hk, hmj⟩
    · exact h0
    · obtain ⟨r, hr, rfl⟩ := (n_zero_lt_and_pred_mem_unionI_iff h).mp hstep
      exact hI r hr (fun s hs hsg ↦ ih s hs hsg)
    · exact hN k hk (fun r hr hrg ↦ ih r hr hrg)
    · exact hJ k hk m hmj (fun r hr hrg ↦ ih r hr hrg)

/-! ### Nonlinear non-instantaneous impulsive difference equations and extremal solutions -/

/-- A discrete function `x : ℕ → ℝ` solves the initial value problem for the nonlinear
non-instantaneous impulsive difference equation `(f, F, g, x₀)` on `(p, n, d)` if it satisfies the
step equation on `unionI p n d`, the impulse jump map at each `n k` (`1 ≤ k ≤ p`), the active
impulse equation on each `intervalJ p n d k` (`1 ≤ k ≤ p`), and `x (n 0) = x₀`. -/
@[expose] def IsSol (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℕ → ℝ) : Prop :=
  (∀ m ∈ unionI p n d, x (m + 1) = f m (x m) (x (m + 1))) ∧
    (∀ k ∈ Finset.Icc 1 p, x (n k) = F k (x (n k - 1))) ∧
    (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, x m = g m (x m) (x (n k))) ∧
    x (n 0) = x₀

theorem isSol_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (x : ℕ → ℝ) :
    IsSol p n d f F g x₀ x =
      ((∀ m ∈ unionI p n d, x (m + 1) = f m (x m) (x (m + 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, x (n k) = F k (x (n k - 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, x m = g m (x m) (x (n k))) ∧
        x (n 0) = x₀) :=
  rfl

theorem isSol_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ} :
    IsSol p n d f F g x₀ x ↔
      (∀ m ∈ unionI p n d, x (m + 1) = f m (x m) (x (m + 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, x (n k) = F k (x (n k - 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, x m = g m (x m) (x (n k))) ∧
        x (n 0) = x₀ :=
  Iff.rfl

/-- Step-equation component of `IsSol`. -/
theorem IsSol.step_eq {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) {m : ℕ} (hm : m ∈ unionI p n d) :
    x (m + 1) = f m (x m) (x (m + 1)) :=
  hx.1 m hm

/-- Impulse-point equation component of `IsSol`. -/
theorem IsSol.impulse_eq {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    x (n k) = F k (x (n k - 1)) :=
  hx.2.1 k hk

/-- Active-impulse equation component of `IsSol`. -/
theorem IsSol.active_eq {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) {k m : ℕ}
    (hk : k ∈ Finset.Icc 1 p) (hm : m ∈ intervalJ p n d k) :
    x m = g m (x m) (x (n k)) :=
  hx.2.2.1 k hk m hm

/-- Initial-condition component of `IsSol`. -/
theorem IsSol.init_eq {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) : x (n 0) = x₀ :=
  hx.2.2.2

/-- Solutions depend only on values on `domainGrid n p` under `IsImpulsePartition p n d`. -/
theorem IsSol.congr {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {x y : ℕ → ℝ} (hx : IsSol p n d f F g x₀ x)
    (heq : ∀ m ∈ domainGrid n p, x m = y m) :
    IsSol p n d f F g x₀ y := by
  refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, ?_⟩
  · rw [← heq m (mem_domainGrid_of_mem_unionI h hm),
      ← heq (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm)]
    exact hx.step_eq hm
  · rw [← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk),
      ← heq (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk)]
    exact hx.impulse_eq hk
  · rw [← heq m (mem_domainGrid_of_mem_intervalJ h hm),
      ← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk)]
    exact hx.active_eq hk hm
  · rw [← heq (n 0) (n_zero_mem_domainGrid h)]
    exact hx.init_eq

/-- Global minimal solution of the nonlinear impulsive initial value problem on `domainGrid n p`. -/
@[expose] def IsMinimalSol (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (α : ℕ → ℝ) : Prop :=
  IsSol p n d f F g x₀ α ∧
    ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, α m ≤ u m

theorem isMinimalSol_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (α : ℕ → ℝ) :
    IsMinimalSol p n d f F g x₀ α =
      (IsSol p n d f F g x₀ α ∧
        ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, α m ≤ u m) :=
  rfl

theorem isMinimalSol_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {α : ℕ → ℝ} :
    IsMinimalSol p n d f F g x₀ α ↔
      IsSol p n d f F g x₀ α ∧
        ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, α m ≤ u m :=
  Iff.rfl

/-- Global maximal solution of the nonlinear impulsive initial value problem on `domainGrid n p`. -/
@[expose] def IsMaximalSol (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (β : ℕ → ℝ) : Prop :=
  IsSol p n d f F g x₀ β ∧
    ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ β m

theorem isMaximalSol_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (β : ℕ → ℝ) :
    IsMaximalSol p n d f F g x₀ β =
      (IsSol p n d f F g x₀ β ∧
        ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ β m) :=
  rfl

theorem isMaximalSol_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {β : ℕ → ℝ} :
    IsMaximalSol p n d f F g x₀ β ↔
      IsSol p n d f F g x₀ β ∧
        ∀ u : ℕ → ℝ, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ β m :=
  Iff.rfl

/-- Pointwise order interval `S(α, β)` of discrete functions satisfying `α m ≤ u m ≤ β m` for all
`m ∈ domainGrid n p`. -/
@[expose] def solInterval (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) : Set (ℕ → ℝ) :=
  {u | ∀ m ∈ domainGrid n p, α m ≤ u m ∧ u m ≤ β m}

theorem solInterval_def (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) :
    solInterval p n α β = {u | ∀ m ∈ domainGrid n p, α m ≤ u m ∧ u m ≤ β m} :=
  rfl

@[simp]
theorem mem_solInterval_iff {p : ℕ} {n : ℕ → ℕ} {α β u : ℕ → ℝ} :
    u ∈ solInterval p n α β ↔ ∀ m ∈ domainGrid n p, α m ≤ u m ∧ u m ≤ β m :=
  Iff.rfl

/-- Minimal solution of the nonlinear impulsive initial value problem within a candidate set `S`
(such as `solInterval p n α β`). -/
@[expose] def IsMinimalSolOn (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (S : Set (ℕ → ℝ)) (A : ℕ → ℝ) : Prop :=
  A ∈ S ∧ IsSol p n d f F g x₀ A ∧
    ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, A m ≤ u m

theorem isMinimalSolOn_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (S : Set (ℕ → ℝ)) (A : ℕ → ℝ) :
    IsMinimalSolOn p n d f F g x₀ S A =
      (A ∈ S ∧ IsSol p n d f F g x₀ A ∧
        ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, A m ≤ u m) :=
  rfl

theorem isMinimalSolOn_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {S : Set (ℕ → ℝ)} {A : ℕ → ℝ} :
    IsMinimalSolOn p n d f F g x₀ S A ↔
      A ∈ S ∧ IsSol p n d f F g x₀ A ∧
        ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, A m ≤ u m :=
  Iff.rfl

@[simp]
theorem isMinimalSolOn_univ_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {A : ℕ → ℝ} :
    IsMinimalSolOn p n d f F g x₀ Set.univ A ↔ IsMinimalSol p n d f F g x₀ A := by
  simp [IsMinimalSolOn, IsMinimalSol]

/-- Maximal solution of the nonlinear impulsive initial value problem within a candidate set `S`
(such as `solInterval p n α β`). -/
@[expose] def IsMaximalSolOn (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (S : Set (ℕ → ℝ)) (B : ℕ → ℝ) : Prop :=
  B ∈ S ∧ IsSol p n d f F g x₀ B ∧
    ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ B m

theorem isMaximalSolOn_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (S : Set (ℕ → ℝ)) (B : ℕ → ℝ) :
    IsMaximalSolOn p n d f F g x₀ S B =
      (B ∈ S ∧ IsSol p n d f F g x₀ B ∧
        ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ B m) :=
  rfl

theorem isMaximalSolOn_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {S : Set (ℕ → ℝ)} {B : ℕ → ℝ} :
    IsMaximalSolOn p n d f F g x₀ S B ↔
      B ∈ S ∧ IsSol p n d f F g x₀ B ∧
        ∀ u ∈ S, IsSol p n d f F g x₀ u → ∀ m ∈ domainGrid n p, u m ≤ B m :=
  Iff.rfl

@[simp]
theorem isMaximalSolOn_univ_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {B : ℕ → ℝ} :
    IsMaximalSolOn p n d f F g x₀ Set.univ B ↔ IsMaximalSol p n d f F g x₀ B := by
  simp [IsMaximalSolOn, IsMaximalSol]

/-- Lower solution of the initial value problem for the nonlinear non-instantaneous impulsive
difference equation `(f, F, g, x₀)` on `(p, n, d)`. -/
@[expose] def IsLowerSol (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (α : ℕ → ℝ) : Prop :=
  (∀ m ∈ unionI p n d, α (m + 1) ≤ f m (α m) (α (m + 1))) ∧
    (∀ k ∈ Finset.Icc 1 p, α (n k) ≤ F k (α (n k - 1))) ∧
    (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, α m ≤ g m (α m) (α (n k))) ∧
    α (n 0) ≤ x₀

theorem isLowerSol_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (α : ℕ → ℝ) :
    IsLowerSol p n d f F g x₀ α =
      ((∀ m ∈ unionI p n d, α (m + 1) ≤ f m (α m) (α (m + 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, α (n k) ≤ F k (α (n k - 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, α m ≤ g m (α m) (α (n k))) ∧
        α (n 0) ≤ x₀) :=
  rfl

theorem isLowerSol_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {α : ℕ → ℝ} :
    IsLowerSol p n d f F g x₀ α ↔
      (∀ m ∈ unionI p n d, α (m + 1) ≤ f m (α m) (α (m + 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, α (n k) ≤ F k (α (n k - 1))) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, α m ≤ g m (α m) (α (n k))) ∧
        α (n 0) ≤ x₀ :=
  Iff.rfl

/-- Upper solution of the initial value problem for the nonlinear non-instantaneous impulsive
difference equation `(f, F, g, x₀)` on `(p, n, d)`. -/
@[expose] def IsUpperSol (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (β : ℕ → ℝ) : Prop :=
  (∀ m ∈ unionI p n d, f m (β m) (β (m + 1)) ≤ β (m + 1)) ∧
    (∀ k ∈ Finset.Icc 1 p, F k (β (n k - 1)) ≤ β (n k)) ∧
    (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, g m (β m) (β (n k)) ≤ β m) ∧
    x₀ ≤ β (n 0)

theorem isUpperSol_def (p : ℕ) (n d : ℕ → ℕ) (f : ℕ → ℝ → ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (x₀ : ℝ) (β : ℕ → ℝ) :
    IsUpperSol p n d f F g x₀ β =
      ((∀ m ∈ unionI p n d, f m (β m) (β (m + 1)) ≤ β (m + 1)) ∧
        (∀ k ∈ Finset.Icc 1 p, F k (β (n k - 1)) ≤ β (n k)) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, g m (β m) (β (n k)) ≤ β m) ∧
        x₀ ≤ β (n 0)) :=
  rfl

theorem isUpperSol_iff {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {β : ℕ → ℝ} :
    IsUpperSol p n d f F g x₀ β ↔
      (∀ m ∈ unionI p n d, f m (β m) (β (m + 1)) ≤ β (m + 1)) ∧
        (∀ k ∈ Finset.Icc 1 p, F k (β (n k - 1)) ≤ β (n k)) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, g m (β m) (β (n k)) ≤ β m) ∧
        x₀ ≤ β (n 0) :=
  Iff.rfl

/-- Every exact solution of the nonlinear impulsive initial value problem is a lower solution. -/
theorem IsSol.isLowerSol {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) : IsLowerSol p n d f F g x₀ x :=
  ⟨fun _ hm ↦ (hx.step_eq hm).le,
    fun _ hk ↦ (hx.impulse_eq hk).le,
    fun _ hk _ hm ↦ (hx.active_eq hk hm).le,
    hx.init_eq.le⟩

/-- Every exact solution of the nonlinear impulsive initial value problem is an upper solution. -/
theorem IsSol.isUpperSol {p : ℕ} {n d : ℕ → ℕ} {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ}
    {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hx : IsSol p n d f F g x₀ x) : IsUpperSol p n d f F g x₀ x :=
  ⟨fun _ hm ↦ (hx.step_eq hm).ge,
    fun _ hk ↦ (hx.impulse_eq hk).ge,
    fun _ hk _ hm ↦ (hx.active_eq hk hm).ge,
    hx.init_eq.ge⟩

/-- A discrete function that is simultaneously a lower and an upper solution is an exact
solution. -/
theorem isSol_of_isLowerSol_of_isUpperSol {p : ℕ} {n d : ℕ → ℕ}
    {f : ℕ → ℝ → ℝ → ℝ} {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {x₀ : ℝ} {x : ℕ → ℝ}
    (hlow : IsLowerSol p n d f F g x₀ x) (hupp : IsUpperSol p n d f F g x₀ x) :
    IsSol p n d f F g x₀ x :=
  ⟨fun m hm ↦ le_antisymm (hlow.1 m hm) (hupp.1 m hm),
    fun k hk ↦ le_antisymm (hlow.2.1 k hk) (hupp.2.1 k hk),
    fun k hk m hm ↦ le_antisymm (hlow.2.2.1 k hk m hm) (hupp.2.2.1 k hk m hm),
    le_antisymm hlow.2.2.2 hupp.2.2.2⟩

/-! ### Value-range order boxes associated with an ordered pair `(α, β)` -/

/-- Value-range set `Ω₁(α, β) = {u ∈ ℝ | ∃ m ∈ unionI p n d, α m ≤ u ∧ u ≤ β m}` for the current
state argument of `f`. -/
@[expose] def omegaOne (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {u : ℝ | ∃ m ∈ unionI p n d, α m ≤ u ∧ u ≤ β m}

theorem omegaOne_def (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) :
    omegaOne p n d α β = {u : ℝ | ∃ m ∈ unionI p n d, α m ≤ u ∧ u ≤ β m} :=
  rfl

@[simp]
theorem mem_omegaOne_iff {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ} {u : ℝ} :
    u ∈ omegaOne p n d α β ↔ ∃ m ∈ unionI p n d, α m ≤ u ∧ u ≤ β m :=
  Iff.rfl

/-- Repaired value-range set
`Ω₂(α, β) = {u ∈ ℝ | ∃ m ∈ unionI p n d, α (m + 1) ≤ u ∧ u ≤ β (m + 1)}` for the next-step
argument of `f` across all `k ∈ {0, ..., p}`. -/
@[expose] def omegaTwo (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {u : ℝ | ∃ m ∈ unionI p n d, α (m + 1) ≤ u ∧ u ≤ β (m + 1)}

theorem omegaTwo_def (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) :
    omegaTwo p n d α β = {u : ℝ | ∃ m ∈ unionI p n d, α (m + 1) ≤ u ∧ u ≤ β (m + 1)} :=
  rfl

@[simp]
theorem mem_omegaTwo_iff {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ} {u : ℝ} :
    u ∈ omegaTwo p n d α β ↔ ∃ m ∈ unionI p n d, α (m + 1) ≤ u ∧ u ≤ β (m + 1) :=
  Iff.rfl

/-- Verbatim source value-range set indexing `m` only over `⋃_{k=0}^{p-1} I_k`
(`k ∈ Finset.Ico 0 p`), which omits the terminal step interval `I_p`. -/
@[expose] def sourceOmegaTwo (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {u : ℝ | ∃ m ∈ (Finset.Ico 0 p).biUnion (intervalI p n d), α (m + 1) ≤ u ∧ u ≤ β (m + 1)}

theorem sourceOmegaTwo_def (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) :
    sourceOmegaTwo p n d α β =
      {u : ℝ | ∃ m ∈ (Finset.Ico 0 p).biUnion (intervalI p n d), α (m + 1) ≤ u ∧ u ≤ β (m + 1)} :=
  rfl

@[simp]
theorem mem_sourceOmegaTwo_iff {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ} {u : ℝ} :
    u ∈ sourceOmegaTwo p n d α β ↔
      ∃ m ∈ (Finset.Ico 0 p).biUnion (intervalI p n d), α (m + 1) ≤ u ∧ u ≤ β (m + 1) :=
  Iff.rfl

/-- When `1 ≤ p`, membership in `sourceOmegaTwo` is equivalent to indexing over
`Finset.Icc 0 (p - 1)`. -/
theorem mem_sourceOmegaTwo_iff_Icc {p : ℕ} (hp : 1 ≤ p) {n d : ℕ → ℕ} {α β : ℕ → ℝ} {u : ℝ} :
    u ∈ sourceOmegaTwo p n d α β ↔
      ∃ m ∈ (Finset.Icc 0 (p - 1)).biUnion (intervalI p n d), α (m + 1) ≤ u ∧ u ≤ β (m + 1) := by
  have hIco : Finset.Ico 0 p = Finset.Icc 0 (p - 1) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [mem_sourceOmegaTwo_iff, hIco]

/-- The verbatim set `sourceOmegaTwo` is always contained in the repaired set `omegaTwo`. -/
theorem sourceOmegaTwo_subset_omegaTwo {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ} :
    sourceOmegaTwo p n d α β ⊆ omegaTwo p n d α β := by
  rintro u ⟨m, hm, hbounds⟩
  rw [Finset.mem_biUnion] at hm
  obtain ⟨k, hk, hmk⟩ := hm
  rw [Finset.mem_Ico] at hk
  exact ⟨m, mem_unionI_iff.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩, hmk⟩, hbounds⟩

/-- Value-range set `Λ(α, β) = {u ∈ ℝ | ∃ m ∈ unionJ p n d, α m ≤ u ∧ u ≤ β m}` for the active
impulse state argument of `g`. -/
@[expose] def lambdaSet (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {u : ℝ | ∃ m ∈ unionJ p n d, α m ≤ u ∧ u ≤ β m}

theorem lambdaSet_def (p : ℕ) (n d : ℕ → ℕ) (α β : ℕ → ℝ) :
    lambdaSet p n d α β = {u : ℝ | ∃ m ∈ unionJ p n d, α m ≤ u ∧ u ≤ β m} :=
  rfl

@[simp]
theorem mem_lambdaSet_iff {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ} {u : ℝ} :
    u ∈ lambdaSet p n d α β ↔ ∃ m ∈ unionJ p n d, α m ≤ u ∧ u ≤ β m :=
  Iff.rfl

/-- Value-range set `Γ(α, β) = {y ∈ ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k) ≤ y ∧ y ≤ β (n k)}` for the
impulse-point state argument of `g`. -/
@[expose] def gammaSet (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {y : ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k) ≤ y ∧ y ≤ β (n k)}

theorem gammaSet_def (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) :
    gammaSet p n α β = {y : ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k) ≤ y ∧ y ≤ β (n k)} :=
  rfl

@[simp]
theorem mem_gammaSet_iff {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ} {y : ℝ} :
    y ∈ gammaSet p n α β ↔ ∃ k ∈ Finset.Icc 1 p, α (n k) ≤ y ∧ y ≤ β (n k) :=
  Iff.rfl

/-- Value-range set `Υ(α, β) = {z ∈ ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k - 1) ≤ z ∧ z ≤ β (n k - 1)}`
for the pre-impulse state argument of `F`. -/
@[expose] def upsilonSet (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) : Set ℝ :=
  {z : ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k - 1) ≤ z ∧ z ≤ β (n k - 1)}

theorem upsilonSet_def (p : ℕ) (n : ℕ → ℕ) (α β : ℕ → ℝ) :
    upsilonSet p n α β =
      {z : ℝ | ∃ k ∈ Finset.Icc 1 p, α (n k - 1) ≤ z ∧ z ≤ β (n k - 1)} :=
  rfl

@[simp]
theorem mem_upsilonSet_iff {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ} {z : ℝ} :
    z ∈ upsilonSet p n α β ↔ ∃ k ∈ Finset.Icc 1 p, α (n k - 1) ≤ z ∧ z ≤ β (n k - 1) :=
  Iff.rfl

/-! ### Membership in order-box sets from `solInterval` and ordered bounds -/

/-- If `α ≤ β` pointwise on `domainGrid n p`, then `α ∈ solInterval p n α β`. -/
theorem lower_mem_solInterval {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    (hαβ : ∀ m ∈ domainGrid n p, α m ≤ β m) :
    α ∈ solInterval p n α β :=
  fun m hm ↦ ⟨le_rfl, hαβ m hm⟩

/-- If `α ≤ β` pointwise on `domainGrid n p`, then `β ∈ solInterval p n α β`. -/
theorem upper_mem_solInterval {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    (hαβ : ∀ m ∈ domainGrid n p, α m ≤ β m) :
    β ∈ solInterval p n α β :=
  fun m hm ↦ ⟨hαβ m hm, le_rfl⟩

/-- For `u ∈ solInterval p n α β` and `m ∈ unionI p n d`, `u m ∈ omegaOne p n d α β`. -/
theorem mem_omegaOne_of_mem_solInterval {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {m : ℕ} (hm : m ∈ unionI p n d) :
    u m ∈ omegaOne p n d α β :=
  ⟨m, hm, hu m (mem_domainGrid_of_mem_unionI h hm)⟩

/-- For `u ∈ solInterval p n α β` and `m ∈ unionI p n d`, `u (m + 1) ∈ omegaTwo p n d α β`. -/
theorem mem_omegaTwo_of_mem_solInterval {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {m : ℕ} (hm : m ∈ unionI p n d) :
    u (m + 1) ∈ omegaTwo p n d α β :=
  ⟨m, hm, hu (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm)⟩

/-- For `u ∈ solInterval p n α β` and `m ∈ unionJ p n d`, `u m ∈ lambdaSet p n d α β`. -/
theorem mem_lambdaSet_of_mem_solInterval {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {m : ℕ} (hm : m ∈ unionJ p n d) :
    u m ∈ lambdaSet p n d α β :=
  ⟨m, hm, hu m (mem_domainGrid_of_mem_unionJ h hm)⟩

/-- For `u ∈ solInterval p n α β` and `m ∈ intervalJ p n d k`, `u m ∈ lambdaSet p n d α β`. -/
theorem mem_lambdaSet_of_mem_solInterval_of_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {k m : ℕ} (hm : m ∈ intervalJ p n d k) :
    u m ∈ lambdaSet p n d α β := by
  obtain ⟨hk1, hkp, _, _⟩ := mem_intervalJ_iff.mp hm
  exact mem_lambdaSet_of_mem_solInterval h hu
    (mem_unionJ_iff.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkp⟩, hm⟩)

/-- For `u ∈ solInterval p n α β` and `k ∈ Finset.Icc 1 p`, `u (n k) ∈ gammaSet p n α β`. -/
theorem mem_gammaSet_of_mem_solInterval {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    u (n k) ∈ gammaSet p n α β :=
  ⟨k, hk, hu (n k) (n_mem_domainGrid_of_mem_Icc h hk)⟩

/-- For `u ∈ solInterval p n α β` and `k ∈ Finset.Icc 1 p`, `u (n k - 1) ∈ upsilonSet p n α β`. -/
theorem mem_upsilonSet_of_mem_solInterval {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {α β u : ℕ → ℝ}
    (hu : u ∈ solInterval p n α β) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    u (n k - 1) ∈ upsilonSet p n α β :=
  ⟨k, hk, hu (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk)⟩

/-- Lower-bound value `α m` belongs to `omegaOne p n d α β` when `m ∈ unionI p n d` and
`α m ≤ β m`. -/
theorem lower_mem_omegaOne {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionI p n d) (hle : α m ≤ β m) :
    α m ∈ omegaOne p n d α β :=
  ⟨m, hm, le_rfl, hle⟩

/-- Upper-bound value `β m` belongs to `omegaOne p n d α β` when `m ∈ unionI p n d` and
`α m ≤ β m`. -/
theorem upper_mem_omegaOne {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionI p n d) (hle : α m ≤ β m) :
    β m ∈ omegaOne p n d α β :=
  ⟨m, hm, hle, le_rfl⟩

/-- Lower-bound value `α (m + 1)` belongs to `omegaTwo p n d α β` when `m ∈ unionI p n d` and
`α (m + 1) ≤ β (m + 1)`. -/
theorem lower_mem_omegaTwo {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionI p n d) (hle : α (m + 1) ≤ β (m + 1)) :
    α (m + 1) ∈ omegaTwo p n d α β :=
  ⟨m, hm, le_rfl, hle⟩

/-- Upper-bound value `β (m + 1)` belongs to `omegaTwo p n d α β` when `m ∈ unionI p n d` and
`α (m + 1) ≤ β (m + 1)`. -/
theorem upper_mem_omegaTwo {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionI p n d) (hle : α (m + 1) ≤ β (m + 1)) :
    β (m + 1) ∈ omegaTwo p n d α β :=
  ⟨m, hm, hle, le_rfl⟩

/-- Lower-bound value `α m` belongs to `lambdaSet p n d α β` when `m ∈ unionJ p n d` and
`α m ≤ β m`. -/
theorem lower_mem_lambdaSet {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionJ p n d) (hle : α m ≤ β m) :
    α m ∈ lambdaSet p n d α β :=
  ⟨m, hm, le_rfl, hle⟩

/-- Upper-bound value `β m` belongs to `lambdaSet p n d α β` when `m ∈ unionJ p n d` and
`α m ≤ β m`. -/
theorem upper_mem_lambdaSet {p : ℕ} {n d : ℕ → ℕ} {α β : ℕ → ℝ}
    {m : ℕ} (hm : m ∈ unionJ p n d) (hle : α m ≤ β m) :
    β m ∈ lambdaSet p n d α β :=
  ⟨m, hm, hle, le_rfl⟩

/-- Lower-bound value `α (n k)` belongs to `gammaSet p n α β` when `k ∈ Finset.Icc 1 p` and
`α (n k) ≤ β (n k)`. -/
theorem lower_mem_gammaSet {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 p) (hle : α (n k) ≤ β (n k)) :
    α (n k) ∈ gammaSet p n α β :=
  ⟨k, hk, le_rfl, hle⟩

/-- Upper-bound value `β (n k)` belongs to `gammaSet p n α β` when `k ∈ Finset.Icc 1 p` and
`α (n k) ≤ β (n k)`. -/
theorem upper_mem_gammaSet {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 p) (hle : α (n k) ≤ β (n k)) :
    β (n k) ∈ gammaSet p n α β :=
  ⟨k, hk, hle, le_rfl⟩

/-- Lower-bound value `α (n k - 1)` belongs to `upsilonSet p n α β` when `k ∈ Finset.Icc 1 p` and
`α (n k - 1) ≤ β (n k - 1)`. -/
theorem lower_mem_upsilonSet {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 p) (hle : α (n k - 1) ≤ β (n k - 1)) :
    α (n k - 1) ∈ upsilonSet p n α β :=
  ⟨k, hk, le_rfl, hle⟩

/-- Upper-bound value `β (n k - 1)` belongs to `upsilonSet p n α β` when `k ∈ Finset.Icc 1 p` and
`α (n k - 1) ≤ β (n k - 1)`. -/
theorem upper_mem_upsilonSet {p : ℕ} {n : ℕ → ℕ} {α β : ℕ → ℝ}
    {k : ℕ} (hk : k ∈ Finset.Icc 1 p) (hle : α (n k - 1) ≤ β (n k - 1)) :
    β (n k - 1) ∈ upsilonSet p n α β :=
  ⟨k, hk, hle, le_rfl⟩

/-! ### Concrete two-impulse partition witness and `sourceOmegaTwo` separation -/

/-- Landmark sequence `[0, 3, 7, 10]` for a concrete two-impulse (`p = 2`) partition. -/
@[expose] def twoStepN : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 7
  | _ => 10

@[simp] theorem twoStepN_zero : twoStepN 0 = 0 := rfl
@[simp] theorem twoStepN_one : twoStepN 1 = 3 := rfl
@[simp] theorem twoStepN_two : twoStepN 2 = 7 := rfl
@[simp] theorem twoStepN_three : twoStepN 3 = 10 := rfl

/-- Impulse duration sequence `[0, 2, 1]` for the concrete two-impulse (`p = 2`) partition. -/
@[expose] def twoStepD : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | _ => 1

@[simp] theorem twoStepD_zero : twoStepD 0 = 0 := rfl
@[simp] theorem twoStepD_one : twoStepD 1 = 2 := rfl
@[simp] theorem twoStepD_two : twoStepD 2 = 1 := rfl

/-- Non-vacuity witness: `(2, twoStepN, twoStepD)` satisfies `IsImpulsePartition`, realizing
`I_0 = {0, 1}`, `J_1 = {4, 5}`, `I_1 = {5}`, `J_2 = {8}`, `I_2 = {8, 9}`, and
`domainGrid = {0, ..., 10}`. -/
theorem isImpulsePartition_twoStep_example : IsImpulsePartition 2 twoStepN twoStepD := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    interval_cases i <;> decide

/-- On the valid two-impulse partition `(2, twoStepN, twoStepD)` with ordered functions
`α m = m` and `β m = m + 1`, the terminal step index `9 ∈ unionI 2 twoStepN twoStepD` satisfies
`α (9 + 1) ∈ omegaTwo 2 twoStepN twoStepD α β` whereas
`α (9 + 1) ∉ sourceOmegaTwo 2 twoStepN twoStepD α β`. -/
theorem not_mem_sourceOmegaTwo_twoStep_example :
    let α : ℕ → ℝ := fun m ↦ (m : ℝ)
    let β : ℕ → ℝ := fun m ↦ (m : ℝ) + 1
    9 ∈ unionI 2 twoStepN twoStepD ∧
      α (9 + 1) ∈ omegaTwo 2 twoStepN twoStepD α β ∧
      α (9 + 1) ∉ sourceOmegaTwo 2 twoStepN twoStepD α β := by
  dsimp only
  have h9 : 9 ∈ unionI 2 twoStepN twoStepD := by
    rw [mem_unionI_iff]
    refine ⟨2, by decide, ?_⟩
    rw [mem_intervalI_iff]
    exact Or.inr ⟨rfl, by decide, by decide⟩
  refine ⟨h9, lower_mem_omegaTwo h9 (by norm_num), ?_⟩
  rw [mem_sourceOmegaTwo_iff]
  rintro ⟨m, hm, _, hhi⟩
  rw [Finset.mem_biUnion] at hm
  obtain ⟨k, hk, hmk⟩ := hm
  rw [Finset.mem_Ico] at hk
  have hk_cases : k = 0 ∨ k = 1 := by omega
  have hm_le : m ≤ 5 := by
    rcases hk_cases with rfl | rfl
    · rw [mem_intervalI_iff] at hmk
      rcases hmk with ⟨_, _, h2⟩ | ⟨h02, _, _⟩
      · change m ≤ 3 - 2 at h2; omega
      · omega
    · rw [mem_intervalI_iff] at hmk
      rcases hmk with ⟨_, _, h2⟩ | ⟨h12, _, _⟩
      · change m ≤ 7 - 2 at h2; omega
      · omega
  have hcast : ((m + 1 : ℕ) : ℝ) + 1 ≤ 7 := by exact_mod_cast (by omega : m + 1 + 1 ≤ 7)
  have h10 : (10 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by simpa using hhi
  linarith

end Papers.arxiv_1702_02770
end
