module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Hristova, "Monotone-iterative technique for an initial value problem for difference equations
with non--instantaneous impulses", arXiv:1702.02770v1 (2017-02-09),
https://arxiv.org/abs/1702.02770. Original paper copyright (c) 2017 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_1702_02770.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Non-Instantaneous Impulsive Difference Equations and Comparison Principle

Theory of initial value problems for linear difference equations with non-instantaneous impulses,
explicit closed-form solution representation, and discrete linear impulsive comparison inequalities,
formalized under standard Lean axioms from Section 3 of S. Hristova, *Monotone-iterative
technique for an initial value problem for difference equations with non--instantaneous impulses*
(`arXiv:1702.02770v1`, dated 2017-02-09).

## Main declarations

* `Papers.arxiv_1702_02770.IsLinearSol`, `Papers.arxiv_1702_02770.isLinearSol_iff_isSol`: solution
  predicate for the linear non-instantaneous impulsive difference equation and its specialization
  equivalence with `Papers.arxiv_1702_02770.IsSol`.
* `Papers.arxiv_1702_02770.sigmaExt`, `Papers.arxiv_1702_02770.qExt`,
  `Papers.arxiv_1702_02770.nExt`, `Papers.arxiv_1702_02770.tauExt`,
  `Papers.arxiv_1702_02770.rExt`, `Papers.arxiv_1702_02770.zetaExt`: extended coefficient sequences
  across the integer and natural grids together with regime-by-regime evaluation lemmas.
* `Papers.arxiv_1702_02770.linearSolFormula`, `Papers.arxiv_1702_02770.eqOn_of_isLinearSol`,
  `Papers.arxiv_1702_02770.isLinearSol_linearSolFormula`,
  `Papers.arxiv_1702_02770.eqOn_linearSolFormula_of_isLinearSol`,
  `Papers.arxiv_1702_02770.existsUniqueOn_isLinearSol`: closed-form solution formula, uniqueness on
  `domainGrid n p`, existence, and representation under `∀ m ∈ unionJ p n d, M m ≠ 1`.
* `Papers.arxiv_1702_02770.sourceLinearSolFormula`,
  `Papers.arxiv_1702_02770.exists_counterexample_source_lemma1`: verbatim closed-form expression
  from Eq. (3) and a concrete partition-admissible counterexample witnessing the post-impulse index
  shift at `n 1 + d 1 + 1`.
* `Papers.arxiv_1702_02770.nonpos_of_linear_ineq`,
  `Papers.arxiv_1702_02770.nonpos_of_linear_ineq_of_nonneg`: discrete comparison principle showing
  that any function satisfying homogeneous linear impulsive inequalities with `u (n 0) ≤ 0` is
  nonpositive throughout `domainGrid n p`.

## Source correspondence

* `main.tex` (`arXiv:1702.02770v1`), Section 3 (lines 122–132): linear non-instantaneous impulsive
  initial value problem Eq. (2) (`Papers.arxiv_1702_02770.IsLinearSol`). Note that unique
  solvability requires only `M m ≠ 1` on `unionJ p n d` (and imposes no restriction `L m ≠ 1`).
* `main.tex` (`arXiv:1702.02770v1`), Section 3, Lemma 1 (lines 133–221): extended auxiliary
  functions Eqs. (4)–(7) and unique closed-form solution representation Eq. (3)
  (`Papers.arxiv_1702_02770.linearSolFormula`,
  `Papers.arxiv_1702_02770.existsUniqueOn_isLinearSol`).
* `main.tex` (`arXiv:1702.02770v1`), Section 3, Lemma 2 (lines 225–242): homogeneous linear
  impulsive difference inequality Eq. (8) and nonpositivity on `domainGrid n p`
  (`Papers.arxiv_1702_02770.nonpos_of_linear_ineq`). Note that in line 236 the index union written
  as $\bigcup_{k=0}^p J_k$ coincides with `unionJ p n d` ($\bigcup_{k=1}^p J_k$) since
  `intervalJ p n d 0 = ∅` (`Papers.arxiv_1702_02770.biUnion_Icc_zero_intervalJ_eq_unionJ`).

## Formalization notes

In Lemma 1 (Eq. (3), lines 136–140 of `arXiv:1702.02770v1`, dated 2017-02-09), the product lower
bounds in the closed-form representation are written with $\prod_{i=j+1}^n R(i)$ in the first sum
and $\prod_{i=j}^{n-1} Q_i$ in the second sum. At each post-impulse transition point
$m = n_k + d_k + 1$ ($k \in \mathbb{Z}[1, p]$), the step equation
$u(n_k + d_k + 1) = Q_{n_k + d_k} u(n_k + d_k) + \sigma_{n_k + d_k}$ requires the step forcing
$\sigma_{n_k + d_k}$ ($j = n_k + d_k$) to enter with coefficient $1$ rather than
$R(n_k + d_k + 1) = N(n_k + d_k)$, and requires the active-impulse shift
$\zeta(n_k + d_k + 1) = \tau(n_k + d_k)$ ($j = n_k + d_k + 1$) to carry the step multiplier
$Q_{n_k + d_k}$ (cf. the transition from lines 198–199 to line 200 of `main.tex`). Replacing the
two lower product bounds by $i = j + 2$ in $\prod_{i=j+2}^m R(i)$ (first sum) and $i = j - 1$ in
$\prod_{i=j-1}^{m-1} Q_i$ (second sum) leaves all other nonzero summands unchanged (since
$R(j + 1) = 1$ for $j = n_0 - 1$ and for
$j \in \bigcup_{k=0}^p I_k \setminus \{n_1 + d_1, \dots, n_p + d_p\}$, and $Q_{n_k - 1} = 1$) while
yielding the exact solution across all of `domainGrid n p`. Both the repaired formula
`Papers.arxiv_1702_02770.linearSolFormula` and the verbatim expression
`Papers.arxiv_1702_02770.sourceLinearSolFormula` (together with the counterexample
`Papers.arxiv_1702_02770.exists_counterexample_source_lemma1`) are formalized below.
-/

public section

namespace Papers.arxiv_1702_02770

/-! ### Additional partition membership and exclusion helpers -/

/-- For every `k ∈ Finset.Icc 1 p`, the right endpoint `n k + d k` belongs to
`intervalJ p n d k`. -/
theorem n_add_d_mem_intervalJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k + d k ∈ intervalJ p n d k := by
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  have hd := h.one_le_d hk
  exact mem_intervalJ_iff.mpr ⟨hk1, hkp, by omega, le_rfl⟩

/-- For every `k ∈ Finset.Icc 1 p`, the right endpoint `n k + d k` belongs to `unionJ p n d`. -/
theorem n_add_d_mem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k + d k ∈ unionJ p n d :=
  mem_unionJ_iff.mpr ⟨k, hk, n_add_d_mem_intervalJ h hk⟩

/-- For every `k ∈ Finset.Icc 1 p`, the pre-impulse point `n k - 1` does not belong to
`unionJ p n d`. -/
theorem n_pred_notMem_unionJ {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    n k - 1 ∉ unionJ p n d := by
  rw [mem_unionJ_iff]
  rintro ⟨j, hj, hmem⟩
  obtain ⟨_, _, hlo, hhi⟩ := mem_intervalJ_iff.mp hmem
  obtain ⟨_, hkp⟩ := Finset.mem_Icc.mp hk
  rcases le_or_gt k j with hkj | hjk
  · have hle : n k ≤ n j := n_le_of_le h hkj (by omega)
    omega
  · have hnd : n j + d j + 2 ≤ n (j + 1) := h.n_add_d_add_two_le hj
    have hle : n (j + 1) ≤ n k := n_le_of_le h hjk (by omega)
    omega

/-- Any step point `r ∈ unionI p n d` distinct from every endpoint `n k + d k`
(`k ∈ Finset.Icc 1 p`) lies outside `unionJ p n d`. -/
theorem notMem_unionJ_of_mem_unionI_of_ne_n_add_d {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) {r : ℕ} (hr : r ∈ unionI p n d)
    (hne : ∀ k ∈ Finset.Icc 1 p, r ≠ n k + d k) :
    r ∉ unionJ p n d := by
  rw [mem_unionJ_iff]
  rintro ⟨k, hk, hrk⟩
  obtain ⟨_, _, _, hhi⟩ := mem_intervalJ_iff.mp hrk
  exact notMem_unionI_of_mem_intervalJ_lt_end h hrk (lt_of_le_of_ne hhi (hne k hk)) hr

/-- Indexing the union of `intervalJ p n d k` from `k = 0` to `p` coincides with `unionJ p n d`
since `intervalJ p n d 0 = ∅`. -/
theorem biUnion_Icc_zero_intervalJ_eq_unionJ (p : ℕ) (n d : ℕ → ℕ) :
    (Finset.Icc 0 p).biUnion (intervalJ p n d) = unionJ p n d := by
  ext m
  rw [Finset.mem_biUnion, mem_unionJ_iff]
  constructor
  · rintro ⟨k, hk, hmk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [intervalJ_zero] at hmk
      exact False.elim (Finset.notMem_empty m hmk)
    · exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, (Finset.mem_Icc.mp hk).2⟩, hmk⟩
  · rintro ⟨k, hk, hmk⟩
    exact ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, (Finset.mem_Icc.mp hk).2⟩, hmk⟩

/-! ### Linear non-instantaneous impulsive difference equation -/

/-- A discrete function `u : ℕ → ℝ` solves the initial value problem for the linear
non-instantaneous impulsive difference equation `(Q, σ, T, μ, M, L, γ, x₀)` on `(p, n, d)` if it
satisfies `u (m + 1) = Q m * u m + σ m` on `unionI p n d`, `u (n k) = T k * u (n k - 1) + μ k` for
`1 ≤ k ≤ p`, `u m = M m * u m + L m * u (n k) + γ m` on each `intervalJ p n d k` (`1 ≤ k ≤ p`),
and `u (n 0) = x₀`. -/
@[expose]
def IsLinearSol (p : ℕ) (n d : ℕ → ℕ) (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (u : ℕ → ℝ) : Prop :=
  (∀ m ∈ unionI p n d, u (m + 1) = Q m * u m + σ m) ∧
    (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + μ k) ∧
    (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, u m = M m * u m + L m * u (n k) + γ m) ∧
    u (n 0) = x₀

theorem isLinearSol_def (p : ℕ) (n d : ℕ → ℕ) (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (u : ℕ → ℝ) :
    IsLinearSol p n d Q σ T μ M L γ x₀ u =
      ((∀ m ∈ unionI p n d, u (m + 1) = Q m * u m + σ m) ∧
        (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + μ k) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
          u m = M m * u m + L m * u (n k) + γ m) ∧
        u (n 0) = x₀) :=
  rfl

theorem isLinearSol_iff {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ} :
    IsLinearSol p n d Q σ T μ M L γ x₀ u ↔
      (∀ m ∈ unionI p n d, u (m + 1) = Q m * u m + σ m) ∧
        (∀ k ∈ Finset.Icc 1 p, u (n k) = T k * u (n k - 1) + μ k) ∧
        (∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k,
          u m = M m * u m + L m * u (n k) + γ m) ∧
        u (n 0) = x₀ :=
  Iff.rfl

/-- Step-equation component of `IsLinearSol`. -/
theorem IsLinearSol.step_eq {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ}
    (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) {m : ℕ} (hm : m ∈ unionI p n d) :
    u (m + 1) = Q m * u m + σ m :=
  hu.1 m hm

/-- Impulse-point equation component of `IsLinearSol`. -/
theorem IsLinearSol.impulse_eq {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ}
    (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    u (n k) = T k * u (n k - 1) + μ k :=
  hu.2.1 k hk

/-- Active-impulse equation component of `IsLinearSol`. -/
theorem IsLinearSol.active_eq {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ}
    (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) {k m : ℕ}
    (hk : k ∈ Finset.Icc 1 p) (hm : m ∈ intervalJ p n d k) :
    u m = M m * u m + L m * u (n k) + γ m :=
  hu.2.2.1 k hk m hm

/-- Resolved active-impulse value `u m = L m / (1 - M m) * u (n k) + γ m / (1 - M m)` when
`M m ≠ 1`. -/
theorem IsLinearSol.active_eq_div {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    {u : ℕ → ℝ} (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) {k m : ℕ}
    (hk : k ∈ Finset.Icc 1 p) (hm : m ∈ intervalJ p n d k) (hMm : M m ≠ 1) :
    u m = L m / (1 - M m) * u (n k) + γ m / (1 - M m) := by
  have h1M : 1 - M m ≠ 0 := sub_ne_zero.mpr hMm.symm
  have hact := hu.active_eq hk hm
  have hmul : (1 - M m) * u m = L m * u (n k) + γ m := by linarith
  calc
    u m = (1 - M m) * u m / (1 - M m) := (mul_div_cancel_left₀ (u m) h1M).symm
    _ = (L m * u (n k) + γ m) / (1 - M m) := by rw [hmul]
    _ = L m / (1 - M m) * u (n k) + γ m / (1 - M m) := by ring

/-- Initial-condition component of `IsLinearSol`. -/
theorem IsLinearSol.init_eq {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u : ℕ → ℝ}
    (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) : u (n 0) = x₀ :=
  hu.2.2.2

/-- Linear solutions depend only on values on `domainGrid n p` under `IsImpulsePartition p n d`. -/
theorem IsLinearSol.congr {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ} {u v : ℕ → ℝ}
    (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u)
    (heq : ∀ m ∈ domainGrid n p, u m = v m) :
    IsLinearSol p n d Q σ T μ M L γ x₀ v := by
  refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, ?_⟩
  · rw [← heq m (mem_domainGrid_of_mem_unionI h hm),
      ← heq (m + 1) (succ_mem_domainGrid_of_mem_unionI h hm)]
    exact hu.step_eq hm
  · rw [← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk),
      ← heq (n k - 1) (pred_n_mem_domainGrid_of_mem_Icc h hk)]
    exact hu.impulse_eq hk
  · rw [← heq m (mem_domainGrid_of_mem_intervalJ h hm),
      ← heq (n k) (n_mem_domainGrid_of_mem_Icc h hk)]
    exact hu.active_eq hk hm
  · rw [← heq (n 0) (n_zero_mem_domainGrid h)]
    exact hu.init_eq

/-- Equivalence between `IsLinearSol` and the nonlinear solution predicate `IsSol` specialized to
affine-linear right-hand sides. -/
theorem isLinearSol_iff_isSol {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    {u : ℕ → ℝ} :
    IsLinearSol p n d Q σ T μ M L γ x₀ u ↔
      IsSol p n d (fun m x _ ↦ Q m * x + σ m) (fun k z ↦ T k * z + μ k)
        (fun m y w ↦ M m * y + L m * w + γ m) x₀ u := by
  rw [isLinearSol_iff, isSol_iff]

/-! ### Extended coefficient sequences and evaluation API -/

/-- Extended step-forcing sequence on `ℤ`: equals `x₀` at `(n 0 : ℤ) - 1`, `σ m` at integers
`(m : ℤ)` with `m ∈ unionI p n d` (distinct from `(n 0 : ℤ) - 1`), and `0` otherwise. -/
@[expose] def sigmaExt (p : ℕ) (n d : ℕ → ℕ) (σ : ℕ → ℝ) (x₀ : ℝ) (j : ℤ) : ℝ :=
  if j = (n 0 : ℤ) - 1 then x₀
  else if 0 ≤ j ∧ j.toNat ∈ unionI p n d then σ j.toNat
  else 0

theorem sigmaExt_def (p : ℕ) (n d : ℕ → ℕ) (σ : ℕ → ℝ) (x₀ : ℝ) (j : ℤ) :
    sigmaExt p n d σ x₀ j =
      if j = (n 0 : ℤ) - 1 then x₀
      else if 0 ≤ j ∧ j.toNat ∈ unionI p n d then σ j.toNat
      else 0 :=
  rfl

/-- At `(n 0 : ℤ) - 1`, `sigmaExt` evaluates to the initial value `x₀`. -/
@[simp]
theorem sigmaExt_init (p : ℕ) (n d : ℕ → ℕ) (σ : ℕ → ℝ) (x₀ : ℝ) :
    sigmaExt p n d σ x₀ ((n 0 : ℤ) - 1) = x₀ := by simp [sigmaExt]

/-- At any step index `m ∈ unionI p n d` under `IsImpulsePartition p n d`, `sigmaExt` evaluates to
`σ m`. -/
theorem sigmaExt_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (σ : ℕ → ℝ) (x₀ : ℝ) {m : ℕ} (hm : m ∈ unionI p n d) :
    sigmaExt p n d σ x₀ (m : ℤ) = σ m := by
  have hn0 : n 0 ≤ m := (mem_domainGrid_iff.mp (mem_domainGrid_of_mem_unionI h hm)).1
  have hne : (m : ℤ) ≠ (n 0 : ℤ) - 1 := by omega
  simp [sigmaExt, hne, hm]

/-- Outside `(n 0 : ℤ) - 1` and `(unionI p n d : Set ℕ)`, `sigmaExt` evaluates to `0`. -/
theorem sigmaExt_of_notMem {p : ℕ} {n d : ℕ → ℕ} (σ : ℕ → ℝ) (x₀ : ℝ) {j : ℤ}
    (hinit : j ≠ (n 0 : ℤ) - 1) (hI : ∀ m ∈ unionI p n d, j ≠ (m : ℤ)) :
    sigmaExt p n d σ x₀ j = 0 := by
  rw [sigmaExt_def]; split_ifs with h1 h2
  · exact absurd h1 hinit
  · exact absurd (Int.toNat_of_nonneg h2.1).symm (hI j.toNat h2.2)
  · rfl

/-- At a natural index `m ≥ n 0` outside `unionI p n d`, `sigmaExt` evaluates to `0`. -/
theorem sigmaExt_natCast_of_notMem {p : ℕ} {n d : ℕ → ℕ} (σ : ℕ → ℝ) (x₀ : ℝ) {m : ℕ}
    (hn0 : n 0 ≤ m) (hm : m ∉ unionI p n d) :
    sigmaExt p n d σ x₀ (m : ℤ) = 0 :=
  sigmaExt_of_notMem σ x₀ (by omega) (fun _ hr heq ↦ hm (Int.ofNat.inj heq ▸ hr))

/-- Extended step-multiplier sequence on `ℤ`: equals `Q m` at integers `(m : ℤ)` with
`m ∈ unionI p n d`, and `1` otherwise. -/
@[expose] def qExt (p : ℕ) (n d : ℕ → ℕ) (Q : ℕ → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ i ∧ i.toNat ∈ unionI p n d then Q i.toNat else 1

theorem qExt_def (p : ℕ) (n d : ℕ → ℕ) (Q : ℕ → ℝ) (i : ℤ) :
    qExt p n d Q i = if 0 ≤ i ∧ i.toNat ∈ unionI p n d then Q i.toNat else 1 := rfl

/-- At any step index `m ∈ unionI p n d`, `qExt` evaluates to `Q m`. -/
theorem qExt_of_mem_unionI {p : ℕ} {n d : ℕ → ℕ} (Q : ℕ → ℝ) {m : ℕ} (hm : m ∈ unionI p n d) :
    qExt p n d Q (m : ℤ) = Q m := by simp [qExt, hm]

/-- Outside `(unionI p n d : Set ℕ)`, `qExt` evaluates to `1`. -/
theorem qExt_of_notMem {p : ℕ} {n d : ℕ → ℕ} (Q : ℕ → ℝ) {i : ℤ}
    (hi : ∀ m ∈ unionI p n d, i ≠ (m : ℤ)) :
    qExt p n d Q i = 1 := by
  rw [qExt_def]; split_ifs with h1
  · exact absurd (Int.toNat_of_nonneg h1.1).symm (hi i.toNat h1.2)
  · rfl

/-- At a natural index `m ∉ unionI p n d`, `qExt` evaluates to `1`. -/
theorem qExt_natCast_of_notMem {p : ℕ} {n d : ℕ → ℕ} (Q : ℕ → ℝ) {m : ℕ}
    (hm : m ∉ unionI p n d) : qExt p n d Q (m : ℤ) = 1 :=
  qExt_of_notMem Q (fun _ hr heq ↦ hm (Int.ofNat.inj heq ▸ hr))

/-- Active-impulse multiplier `N(m)`: equals `L m / (1 - M m)` for `m ∈ unionJ p n d`, and `1`
otherwise. -/
@[expose] noncomputable def nExt (p : ℕ) (n d : ℕ → ℕ) (M L : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ unionJ p n d then L m / (1 - M m) else 1

theorem nExt_def (p : ℕ) (n d : ℕ → ℕ) (M L : ℕ → ℝ) (m : ℕ) :
    nExt p n d M L m = if m ∈ unionJ p n d then L m / (1 - M m) else 1 := rfl

/-- For `m ∈ unionJ p n d`, `nExt` evaluates to `L m / (1 - M m)`. -/
theorem nExt_of_mem_unionJ {p : ℕ} {n d : ℕ → ℕ} (M L : ℕ → ℝ) {m : ℕ}
    (hm : m ∈ unionJ p n d) : nExt p n d M L m = L m / (1 - M m) := by simp [nExt, hm]

/-- For `m ∉ unionJ p n d`, `nExt` evaluates to `1`. -/
theorem nExt_of_notMem {p : ℕ} {n d : ℕ → ℕ} (M L : ℕ → ℝ) {m : ℕ}
    (hm : m ∉ unionJ p n d) : nExt p n d M L m = 1 := by simp [nExt, hm]

/-- Active-impulse shift `τ(m)`: equals `γ m / (1 - M m)` for `m ∈ unionJ p n d`, and `0`
otherwise. -/
@[expose] noncomputable def tauExt (p : ℕ) (n d : ℕ → ℕ) (M γ : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ unionJ p n d then γ m / (1 - M m) else 0

theorem tauExt_def (p : ℕ) (n d : ℕ → ℕ) (M γ : ℕ → ℝ) (m : ℕ) :
    tauExt p n d M γ m = if m ∈ unionJ p n d then γ m / (1 - M m) else 0 := rfl

/-- For `m ∈ unionJ p n d`, `tauExt` evaluates to `γ m / (1 - M m)`. -/
theorem tauExt_of_mem_unionJ {p : ℕ} {n d : ℕ → ℕ} (M γ : ℕ → ℝ) {m : ℕ}
    (hm : m ∈ unionJ p n d) : tauExt p n d M γ m = γ m / (1 - M m) := by simp [tauExt, hm]

/-- For `m ∉ unionJ p n d`, `tauExt` evaluates to `0`. -/
theorem tauExt_of_notMem {p : ℕ} {n d : ℕ → ℕ} (M γ : ℕ → ℝ) {m : ℕ}
    (hm : m ∉ unionJ p n d) : tauExt p n d M γ m = 0 := by simp [tauExt, hm]

private lemma ite_eq_of_ne {α : Type*} {a b : ℤ} (h : a ≠ b) (t e : α) :
    (if a = b then t else e) = e := by
  split_ifs with heq; · exact absurd heq h
  rfl

private lemma n_add_d_succ_int_inj {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {k j : ℕ} (hk : k ∈ Finset.Icc 1 p) (hj : j ∈ Finset.Icc 1 p)
    (heq : ((n k + d k + 1 : ℕ) : ℤ) = ((n j + d j + 1 : ℕ) : ℤ)) : j = k := by
  have hnat : n j + d j = n k + d k := by omega
  exact n_add_d_injOn_Icc h (Finset.mem_Icc.mp hj) (Finset.mem_Icc.mp hk) hnat

private lemma n_add_d_succ_int_ne_n {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {k j : ℕ} (hk : k ∈ Finset.Icc 1 p) (hj : j ∈ Finset.Icc 1 p) :
    ((n k + d k + 1 : ℕ) : ℤ) ≠ (n j : ℤ) := fun heq ↦
  n_add_d_succ_ne_n h hk (Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2) (Int.ofNat.inj heq)

private lemma n_int_inj {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    {k j : ℕ} (hk : k ∈ Finset.Icc 1 p) (hj : j ∈ Finset.Icc 1 p)
    (heq : (n k : ℤ) = (n j : ℤ)) : j = k :=
  eq_of_n_eq_n h (Nat.le_succ_of_le (Finset.mem_Icc.mp hj).2)
    (Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2) (Int.ofNat.inj heq).symm

/-- Impulse-transition multiplier `R(i)` on `ℤ`: equals `nExt p n d M L (n k + d k)` at
`i = n k + d k + 1` (`1 ≤ k ≤ p`), `T k` at `i = n k` (`1 ≤ k ≤ p`), and `1` otherwise. -/
@[expose] noncomputable def rExt (p : ℕ) (n d : ℕ → ℕ) (T M L : ℕ → ℝ) (i : ℤ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 p,
    if i = ((n k + d k + 1 : ℕ) : ℤ) then nExt p n d M L (n k + d k) else 1) *
    (∏ k ∈ Finset.Icc 1 p, if i = (n k : ℤ) then T k else 1)

theorem rExt_def (p : ℕ) (n d : ℕ → ℕ) (T M L : ℕ → ℝ) (i : ℤ) :
    rExt p n d T M L i =
      (∏ k ∈ Finset.Icc 1 p,
        if i = ((n k + d k + 1 : ℕ) : ℤ) then nExt p n d M L (n k + d k) else 1) *
        (∏ k ∈ Finset.Icc 1 p, if i = (n k : ℤ) then T k else 1) :=
  rfl

/-- At each post-impulse point `n k + d k + 1` (`k ∈ Finset.Icc 1 p`), `rExt` evaluates to
`nExt p n d M L (n k + d k)`. -/
theorem rExt_n_add_d_succ {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (T M L : ℕ → ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    rExt p n d T M L ((n k + d k + 1 : ℕ) : ℤ) = nExt p n d M L (n k + d k) := by
  rw [rExt_def, Finset.prod_eq_single k
    (fun j hj hjne ↦ ite_eq_of_ne (mt (n_add_d_succ_int_inj h hk hj) hjne) _ _)
    (fun hnot ↦ absurd hk hnot), Finset.prod_eq_one
    (fun j hj ↦ ite_eq_of_ne (n_add_d_succ_int_ne_n h hk hj) _ _)]
  simp

/-- At each impulse point `n k` (`k ∈ Finset.Icc 1 p`), `rExt` evaluates to `T k`. -/
theorem rExt_n {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (T M L : ℕ → ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    rExt p n d T M L (n k : ℤ) = T k := by
  rw [rExt_def, Finset.prod_eq_one
    (fun j hj ↦ ite_eq_of_ne (n_add_d_succ_int_ne_n h hj hk).symm _ _),
    Finset.prod_eq_single k (fun j hj hjne ↦ ite_eq_of_ne (mt (n_int_inj h hk hj) hjne) _ _)
    (fun hnot ↦ absurd hk hnot)]
  simp

/-- At any integer distinct from all `n k + d k + 1` and `n k` (`k ∈ Finset.Icc 1 p`), `rExt`
evaluates to `1`. -/
theorem rExt_of_ne {p : ℕ} {n d : ℕ → ℕ} (T M L : ℕ → ℝ) {i : ℤ}
    (hnd : ∀ k ∈ Finset.Icc 1 p, i ≠ ((n k + d k + 1 : ℕ) : ℤ))
    (hn : ∀ k ∈ Finset.Icc 1 p, i ≠ (n k : ℤ)) :
    rExt p n d T M L i = 1 := by
  rw [rExt_def, Finset.prod_eq_one (fun k hk ↦ ite_eq_of_ne (hnd k hk) _ _),
    Finset.prod_eq_one (fun k hk ↦ ite_eq_of_ne (hn k hk) _ _), mul_one]

/-- Impulse-transition forcing `ζ(j)` on `ℤ`: equals `tauExt p n d M γ (n k + d k)` at
`j = n k + d k + 1` (`1 ≤ k ≤ p`), `μ k` at `j = n k` (`1 ≤ k ≤ p`), and `0` otherwise. -/
@[expose] noncomputable def zetaExt (p : ℕ) (n d : ℕ → ℕ) (μ M γ : ℕ → ℝ) (j : ℤ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 p,
    if j = ((n k + d k + 1 : ℕ) : ℤ) then tauExt p n d M γ (n k + d k) else 0) +
    (∑ k ∈ Finset.Icc 1 p, if j = (n k : ℤ) then μ k else 0)

theorem zetaExt_def (p : ℕ) (n d : ℕ → ℕ) (μ M γ : ℕ → ℝ) (j : ℤ) :
    zetaExt p n d μ M γ j =
      (∑ k ∈ Finset.Icc 1 p,
        if j = ((n k + d k + 1 : ℕ) : ℤ) then tauExt p n d M γ (n k + d k) else 0) +
        (∑ k ∈ Finset.Icc 1 p, if j = (n k : ℤ) then μ k else 0) :=
  rfl

/-- At each post-impulse point `n k + d k + 1` (`k ∈ Finset.Icc 1 p`), `zetaExt` evaluates to
`tauExt p n d M γ (n k + d k)`. -/
theorem zetaExt_n_add_d_succ {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (μ M γ : ℕ → ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    zetaExt p n d μ M γ ((n k + d k + 1 : ℕ) : ℤ) = tauExt p n d M γ (n k + d k) := by
  rw [zetaExt_def, Finset.sum_eq_single k
    (fun j hj hjne ↦ ite_eq_of_ne (mt (n_add_d_succ_int_inj h hk hj) hjne) _ _)
    (fun hnot ↦ absurd hk hnot), Finset.sum_eq_zero
    (fun j hj ↦ ite_eq_of_ne (n_add_d_succ_int_ne_n h hk hj) _ _)]
  simp

/-- At each impulse point `n k` (`k ∈ Finset.Icc 1 p`), `zetaExt` evaluates to `μ k`. -/
theorem zetaExt_n {p : ℕ} {n d : ℕ → ℕ} (h : IsImpulsePartition p n d)
    (μ M γ : ℕ → ℝ) {k : ℕ} (hk : k ∈ Finset.Icc 1 p) :
    zetaExt p n d μ M γ (n k : ℤ) = μ k := by
  rw [zetaExt_def, Finset.sum_eq_zero
    (fun j hj ↦ ite_eq_of_ne (n_add_d_succ_int_ne_n h hj hk).symm _ _),
    Finset.sum_eq_single k (fun j hj hjne ↦ ite_eq_of_ne (mt (n_int_inj h hk hj) hjne) _ _)
    (fun hnot ↦ absurd hk hnot)]
  simp

/-- At any integer distinct from all `n k + d k + 1` and `n k` (`k ∈ Finset.Icc 1 p`), `zetaExt`
evaluates to `0`. -/
theorem zetaExt_of_ne {p : ℕ} {n d : ℕ → ℕ} (μ M γ : ℕ → ℝ) {j : ℤ}
    (hnd : ∀ k ∈ Finset.Icc 1 p, j ≠ ((n k + d k + 1 : ℕ) : ℤ))
    (hn : ∀ k ∈ Finset.Icc 1 p, j ≠ (n k : ℤ)) :
    zetaExt p n d μ M γ j = 0 := by
  rw [zetaExt_def, Finset.sum_eq_zero (fun k hk ↦ ite_eq_of_ne (hnd k hk) _ _),
    Finset.sum_eq_zero (fun k hk ↦ ite_eq_of_ne (hn k hk) _ _), add_zero]

/-! ### Explicit closed-form solution and uniqueness for the linear NIDE -/

/-- Closed-form solution representation for the initial value problem of the linear
non-instantaneous impulsive difference equation `(Q, σ, T, μ, M, L, γ, x₀)` on `(p, n, d)`. -/
@[expose] noncomputable def linearSolFormula (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) : ℝ :=
  nExt p n d M L m *
    ∑ j ∈ Finset.Icc ((n 0 : ℤ) - 1) ((m : ℤ) - 1),
      (∏ i ∈ Finset.Icc (j + 2) (m : ℤ), rExt p n d T M L i) *
        sigmaExt p n d σ x₀ j *
        (∏ i ∈ Finset.Icc (j + 1) ((m : ℤ) - 1), qExt p n d Q i) +
  nExt p n d M L m *
    ∑ j ∈ Finset.Icc (n 0 : ℤ) (m : ℤ),
      (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
        zetaExt p n d μ M γ j *
        (∏ i ∈ Finset.Icc (j - 1) ((m : ℤ) - 1), qExt p n d Q i) +
  tauExt p n d M γ m

theorem linearSolFormula_def (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) :
    linearSolFormula p n d Q σ T μ M L γ x₀ m =
      nExt p n d M L m *
        ∑ j ∈ Finset.Icc ((n 0 : ℤ) - 1) ((m : ℤ) - 1),
          (∏ i ∈ Finset.Icc (j + 2) (m : ℤ), rExt p n d T M L i) *
            sigmaExt p n d σ x₀ j *
            (∏ i ∈ Finset.Icc (j + 1) ((m : ℤ) - 1), qExt p n d Q i) +
      nExt p n d M L m *
        ∑ j ∈ Finset.Icc (n 0 : ℤ) (m : ℤ),
          (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
            zetaExt p n d μ M γ j *
            (∏ i ∈ Finset.Icc (j - 1) ((m : ℤ) - 1), qExt p n d Q i) +
      tauExt p n d M γ m :=
  rfl

private noncomputable def sigmaSum (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T M L : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc ((n 0 : ℤ) - 1) ((m : ℤ) - 1),
    (∏ i ∈ Finset.Icc (j + 2) (m : ℤ), rExt p n d T M L i) *
      sigmaExt p n d σ x₀ j *
      (∏ i ∈ Finset.Icc (j + 1) ((m : ℤ) - 1), qExt p n d Q i)

private noncomputable def zetaSum (p : ℕ) (n d : ℕ → ℕ)
    (Q T μ M L γ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (n 0 : ℤ) (m : ℤ),
    (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
      zetaExt p n d μ M γ j *
      (∏ i ∈ Finset.Icc (j - 1) ((m : ℤ) - 1), qExt p n d Q i)

private lemma linearSolFormula_eq_sums (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) :
    linearSolFormula p n d Q σ T μ M L γ x₀ m =
      nExt p n d M L m * sigmaSum p n d Q σ T M L x₀ m +
        nExt p n d M L m * zetaSum p n d Q T μ M L γ m +
        tauExt p n d M γ m :=
  rfl

private lemma prod_Icc_add_one_right (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∏ i ∈ Finset.Icc a (b + 1), f i = (∏ i ∈ Finset.Icc a b, f i) * f (b + 1) := by
  have hset : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.prod_insert hnot, mul_comm]

private lemma sum_Icc_add_one_right (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b + 1) :
    ∑ i ∈ Finset.Icc a (b + 1), f i = (∑ i ∈ Finset.Icc a b, f i) + f (b + 1) := by
  have hset : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : b + 1 ∉ Finset.Icc a b := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hnot, add_comm]

private lemma sigmaSum_succ {p : ℕ} {n d : ℕ → ℕ} (Q σ T M L : ℕ → ℝ) (x₀ : ℝ)
    {r : ℕ} (hr0 : n 0 ≤ r) :
    sigmaSum p n d Q σ T M L x₀ (r + 1) =
      rExt p n d T M L ((r + 1 : ℕ) : ℤ) * qExt p n d Q (r : ℤ) *
        sigmaSum p n d Q σ T M L x₀ r +
      sigmaExt p n d σ x₀ (r : ℤ) := by
  unfold sigmaSum
  have hcast : ((r + 1 : ℕ) : ℤ) - 1 = ((r : ℤ) - 1) + 1 := by omega
  rw [hcast, sum_Icc_add_one_right _ (by omega)]
  have hlast :
      (∏ i ∈ Finset.Icc (((r : ℤ) - 1 + 1) + 2) ((r + 1 : ℕ) : ℤ), rExt p n d T M L i) *
        sigmaExt p n d σ x₀ ((r : ℤ) - 1 + 1) *
        (∏ i ∈ Finset.Icc (((r : ℤ) - 1 + 1) + 1) ((r : ℤ) - 1 + 1), qExt p n d Q i) =
      sigmaExt p n d σ x₀ (r : ℤ) := by
    rw [Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, Finset.prod_empty, sub_add_cancel]
    ring
  rw [hlast]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨_, hj_hi⟩ := Finset.mem_Icc.mp hj
  have hR : ∏ i ∈ Finset.Icc (j + 2) ((r + 1 : ℕ) : ℤ), rExt p n d T M L i =
      (∏ i ∈ Finset.Icc (j + 2) (r : ℤ), rExt p n d T M L i) *
        rExt p n d T M L ((r + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_succ, prod_Icc_add_one_right _ (by omega)]
  have hQ : ∏ i ∈ Finset.Icc (j + 1) ((r : ℤ) - 1 + 1), qExt p n d Q i =
      (∏ i ∈ Finset.Icc (j + 1) ((r : ℤ) - 1), qExt p n d Q i) *
        qExt p n d Q (r : ℤ) := by
    rw [prod_Icc_add_one_right _ (by omega), sub_add_cancel]
  rw [hR, hQ]
  ring

private lemma zetaSum_succ {p : ℕ} {n d : ℕ → ℕ} (Q T μ M L γ : ℕ → ℝ)
    {r : ℕ} (hr0 : n 0 ≤ r) :
    zetaSum p n d Q T μ M L γ (r + 1) =
      rExt p n d T M L ((r + 1 : ℕ) : ℤ) * qExt p n d Q (r : ℤ) *
        zetaSum p n d Q T μ M L γ r +
      zetaExt p n d μ M γ ((r + 1 : ℕ) : ℤ) * qExt p n d Q (r : ℤ) := by
  unfold zetaSum
  have hcast1 : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
  rw [hcast1]
  conv_lhs => rw [Nat.cast_succ]
  rw [sum_Icc_add_one_right _ (by omega)]
  have hlast :
      (∏ i ∈ Finset.Icc ((r : ℤ) + 1 + 1) ((r : ℤ) + 1), rExt p n d T M L i) *
        zetaExt p n d μ M γ ((r : ℤ) + 1) *
        (∏ i ∈ Finset.Icc ((r : ℤ) + 1 - 1) (r : ℤ), qExt p n d Q i) =
      zetaExt p n d μ M γ ((r + 1 : ℕ) : ℤ) * qExt p n d Q (r : ℤ) := by
    rw [Finset.Icc_eq_empty (by omega), add_sub_cancel_right, Finset.Icc_self,
      Finset.prod_empty, Finset.prod_singleton, ← Nat.cast_succ]
    ring
  rw [hlast]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨_, hj_hi⟩ := Finset.mem_Icc.mp hj
  have hR : ∏ i ∈ Finset.Icc (j + 1) ((r : ℤ) + 1), rExt p n d T M L i =
      (∏ i ∈ Finset.Icc (j + 1) (r : ℤ), rExt p n d T M L i) *
        rExt p n d T M L ((r + 1 : ℕ) : ℤ) := by
    rw [prod_Icc_add_one_right _ (by omega), ← Nat.cast_succ]
  have hQ : ∏ i ∈ Finset.Icc (j - 1) (r : ℤ), qExt p n d Q i =
      (∏ i ∈ Finset.Icc (j - 1) ((r : ℤ) - 1), qExt p n d Q i) * qExt p n d Q (r : ℤ) := by
    conv_lhs => rw [← sub_add_cancel (r : ℤ) 1]
    rw [prod_Icc_add_one_right _ (by omega), sub_add_cancel]
  rw [hR, hQ]; ring

private lemma sigmaSum_and_zetaSum_eq_on_Icc_n_add_d {p : ℕ} {n d : ℕ → ℕ}
    (h : IsImpulsePartition p n d) (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ)
    {k m : ℕ} (hk : k ∈ Finset.Icc 1 p) (hlo : n k ≤ m) (hhi : m ≤ n k + d k) :
    sigmaSum p n d Q σ T M L x₀ m = sigmaSum p n d Q σ T M L x₀ (n k) ∧
      zetaSum p n d Q T μ M L γ m = zetaSum p n d Q T μ M L γ (n k) := by
  induction m with
  | zero =>
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    have h3 := three_le_n_pos h hk1 (Nat.le_succ_of_le hkp)
    omega
  | succ r ih =>
    rcases eq_or_lt_of_le hlo with heq | hlt
    · rw [heq]; exact ⟨rfl, rfl⟩
    · obtain ⟨ih_sigma, ih_zeta⟩ := ih (by omega) (by omega)
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      have hn0_nk : n 0 ≤ n k := n_le_of_le h (Nat.zero_le k) (Nat.le_succ_of_le hkp)
      have hr0 : n 0 ≤ r := by omega
      have hr_not_I : r ∉ unionI p n d := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hnk_lt_r
        · exact n_notMem_unionI h hk
        · exact notMem_unionI_of_mem_intervalJ_lt_end h
            (mem_intervalJ_iff.mpr ⟨hk1, hkp, by omega, by omega⟩) (by omega)
      have hmJ : r + 1 ∈ intervalJ p n d k := mem_intervalJ_iff.mpr ⟨hk1, hkp, by omega, hhi⟩
      have hnd_ne : ∀ l ∈ Finset.Icc 1 p, ((r + 1 : ℕ) : ℤ) ≠ ((n l + d l + 1 : ℕ) : ℤ) :=
        fun l hl heq ↦ succ_notMem_intervalJ h (n_add_d_mem_unionI h hl) (Int.ofNat.inj heq ▸ hmJ)
      have hn_ne : ∀ l ∈ Finset.Icc 1 p, ((r + 1 : ℕ) : ℤ) ≠ (n l : ℤ) := fun l hl heq ↦
        n_notMem_intervalJ h (Nat.le_succ_of_le (Finset.mem_Icc.mp hl).2) (Int.ofNat.inj heq ▸ hmJ)
      rw [sigmaSum_succ Q σ T M L x₀ hr0, zetaSum_succ Q T μ M L γ hr0,
        rExt_of_ne T M L hnd_ne hn_ne, zetaExt_of_ne μ M γ hnd_ne hn_ne,
        qExt_natCast_of_notMem Q hr_not_I, sigmaExt_natCast_of_notMem σ x₀ hr0 hr_not_I,
        ih_sigma, ih_zeta]
      constructor <;> ring

/-- Uniqueness of solutions to the linear non-instantaneous impulsive initial value problem on
`domainGrid n p` whenever `M m ≠ 1` for all `m ∈ unionJ p n d`. -/
theorem eqOn_of_isLinearSol {p : ℕ} {n d : ℕ → ℕ} {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    (h : IsImpulsePartition p n d) (hM : ∀ m ∈ unionJ p n d, M m ≠ 1)
    {u v : ℕ → ℝ} (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u)
    (hv : IsLinearSol p n d Q σ T μ M L γ x₀ v) :
    ∀ m ∈ domainGrid n p, u m = v m := by
  intro m hm
  refine domainGrid_rec (P := fun s ↦ u s = v s) h ?_ ?_ ?_ ?_ hm
  · exact hu.init_eq.trans hv.init_eq.symm
  · intro r hr ih
    rw [hu.step_eq hr, hv.step_eq hr, ih r (Nat.lt_succ_self r) (mem_domainGrid_of_mem_unionI h hr)]
  · intro k hk ih
    rw [hu.impulse_eq hk, hv.impulse_eq hk,
      ih (n k - 1) (pred_n_lt_n h hk) (pred_n_mem_domainGrid_of_mem_Icc h hk)]
  · intro k hk s hs ih
    have hsJ : s ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hs⟩
    rw [hu.active_eq_div hk hs (hM s hsJ), hv.active_eq_div hk hs (hM s hsJ),
      ih (n k) (n_lt_of_mem_intervalJ hs) (n_mem_domainGrid_of_mem_Icc h hk)]

/-- The explicit closed-form sequence `linearSolFormula` solves the linear non-instantaneous
impulsive initial value problem whenever `M m ≠ 1` for all `m ∈ unionJ p n d`. -/
theorem isLinearSol_linearSolFormula {p : ℕ} {n d : ℕ → ℕ}
    {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    (h : IsImpulsePartition p n d) (hM : ∀ m ∈ unionJ p n d, M m ≠ 1) :
    IsLinearSol p n d Q σ T μ M L γ x₀ (linearSolFormula p n d Q σ T μ M L γ x₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Step equation on `unionI p n d`
    intro r hr
    have hr0 : n 0 ≤ r := (mem_domainGrid_iff.mp (mem_domainGrid_of_mem_unionI h hr)).1
    have hsucc_notJ : r + 1 ∉ unionJ p n d := succ_notMem_unionJ h hr
    rw [linearSolFormula_eq_sums, linearSolFormula_eq_sums,
      nExt_of_notMem M L hsucc_notJ, tauExt_of_notMem M γ hsucc_notJ,
      sigmaSum_succ Q σ T M L x₀ hr0, zetaSum_succ Q T μ M L γ hr0,
      qExt_of_mem_unionI Q hr, sigmaExt_of_mem_unionI h σ x₀ hr]
    by_cases hnd : ∃ k ∈ Finset.Icc 1 p, r = n k + d k
    · obtain ⟨k, hk, rfl⟩ := hnd
      rw [rExt_n_add_d_succ h T M L hk, zetaExt_n_add_d_succ h μ M γ hk]
      ring
    · push Not at hnd
      have hr_notJ : r ∉ unionJ p n d := notMem_unionJ_of_mem_unionI_of_ne_n_add_d h hr hnd
      have hnd_ne : ∀ k ∈ Finset.Icc 1 p, ((r + 1 : ℕ) : ℤ) ≠ ((n k + d k + 1 : ℕ) : ℤ) :=
        fun k hk heq ↦ hnd k hk (by omega)
      have hn_ne : ∀ k ∈ Finset.Icc 1 p, ((r + 1 : ℕ) : ℤ) ≠ (n k : ℤ) :=
        fun k hk heq ↦ succ_ne_n_of_mem_unionI h hr hk (Int.ofNat.inj heq)
      rw [rExt_of_ne T M L hnd_ne hn_ne, zetaExt_of_ne μ M γ hnd_ne hn_ne,
        nExt_of_notMem M L hr_notJ, tauExt_of_notMem M γ hr_notJ]
      ring
  · -- Impulse equation at `n k` (`k ∈ Finset.Icc 1 p`)
    intro k hk
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    have h3 : 3 ≤ n k := three_le_n_pos h hk1 (Nat.le_succ_of_le hkp)
    have hn0_lt : n 0 < n k := n_zero_lt_n_of_mem_Icc h hk
    have hsucc : n k - 1 + 1 = n k := by omega
    have hr0 : n 0 ≤ n k - 1 := by omega
    have hnk_notJ : n k ∉ unionJ p n d := n_notMem_unionJ h hk
    have hpred_notJ : n k - 1 ∉ unionJ p n d := n_pred_notMem_unionJ h hk
    have hpred_notI : n k - 1 ∉ unionI p n d := n_pred_notMem_unionI h hk
    conv_lhs => rw [← hsucc]
    rw [linearSolFormula_eq_sums, linearSolFormula_eq_sums, hsucc,
      nExt_of_notMem M L hnk_notJ, tauExt_of_notMem M γ hnk_notJ,
      nExt_of_notMem M L hpred_notJ, tauExt_of_notMem M γ hpred_notJ,
      ← hsucc, sigmaSum_succ Q σ T M L x₀ hr0, zetaSum_succ Q T μ M L γ hr0, hsucc,
      rExt_n h T M L hk, zetaExt_n h μ M γ hk,
      qExt_natCast_of_notMem Q hpred_notI, sigmaExt_natCast_of_notMem σ x₀ hr0 hpred_notI]
    ring
  · -- Active impulse equation on `intervalJ p n d k` (`k ∈ Finset.Icc 1 p`)
    intro k hk m hm
    obtain ⟨_, _, hlo, hhi⟩ := mem_intervalJ_iff.mp hm
    have hmJ : m ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hm⟩
    have hnk_notJ : n k ∉ unionJ p n d := n_notMem_unionJ h hk
    obtain ⟨hS, hZ⟩ :=
      sigmaSum_and_zetaSum_eq_on_Icc_n_add_d h Q σ T μ M L γ x₀ hk (by omega) hhi
    have h1M : 1 - M m ≠ 0 := sub_ne_zero.mpr (hM m hmJ).symm
    have hdiv :
        (L m * linearSolFormula p n d Q σ T μ M L γ x₀ (n k) + γ m) / (1 - M m) =
          linearSolFormula p n d Q σ T μ M L γ x₀ m := by
      rw [linearSolFormula_eq_sums, linearSolFormula_eq_sums, hS, hZ,
        nExt_of_mem_unionJ M L hmJ, tauExt_of_mem_unionJ M γ hmJ,
        nExt_of_notMem M L hnk_notJ, tauExt_of_notMem M γ hnk_notJ]
      ring
    have hmul := (div_eq_iff h1M).mp hdiv
    have hexpand :
        linearSolFormula p n d Q σ T μ M L γ x₀ m * (1 - M m) =
          linearSolFormula p n d Q σ T μ M L γ x₀ m -
            M m * linearSolFormula p n d Q σ T μ M L γ x₀ m := by ring
    linarith
  · -- Initial condition at `n 0`
    rw [linearSolFormula_eq_sums, nExt_of_notMem M L (n_zero_notMem_unionJ h),
      tauExt_of_notMem M γ (n_zero_notMem_unionJ h)]
    have hS0 : sigmaSum p n d Q σ T M L x₀ (n 0) = x₀ := by
      unfold sigmaSum
      rw [Finset.Icc_self, Finset.sum_singleton, Finset.Icc_eq_empty (by omega),
        Finset.Icc_eq_empty (by omega), Finset.prod_empty, Finset.prod_empty, sigmaExt_init]
      ring
    have hZ0 : zetaSum p n d Q T μ M L γ (n 0) = 0 := by
      unfold zetaSum
      have hz0 : zetaExt p n d μ M γ (n 0 : ℤ) = 0 :=
        zetaExt_of_ne μ M γ
          (fun k hk heq ↦ by have := n_zero_lt_n_of_mem_Icc h hk; omega)
          (fun k hk heq ↦ n_ne_n_zero h hk (Int.ofNat.inj heq).symm)
      rw [Finset.Icc_self, Finset.sum_singleton, hz0]
      ring
    rw [hS0, hZ0]
    ring

/-- Every solution `u` of the linear non-instantaneous impulsive initial value problem agrees on
`domainGrid n p` with `linearSolFormula` whenever `M m ≠ 1` for all `m ∈ unionJ p n d`. -/
theorem eqOn_linearSolFormula_of_isLinearSol {p : ℕ} {n d : ℕ → ℕ}
    {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    (h : IsImpulsePartition p n d) (hM : ∀ m ∈ unionJ p n d, M m ≠ 1)
    {u : ℕ → ℝ} (hu : IsLinearSol p n d Q σ T μ M L γ x₀ u) :
    ∀ m ∈ domainGrid n p, u m = linearSolFormula p n d Q σ T μ M L γ x₀ m :=
  eqOn_of_isLinearSol h hM hu (isLinearSol_linearSolFormula h hM)

/-- Existence, uniqueness on `domainGrid n p`, and closed-form representation for the linear
non-instantaneous impulsive initial value problem under `∀ m ∈ unionJ p n d, M m ≠ 1`. -/
theorem existsUniqueOn_isLinearSol {p : ℕ} {n d : ℕ → ℕ}
    {Q σ T μ M L γ : ℕ → ℝ} {x₀ : ℝ}
    (h : IsImpulsePartition p n d) (hM : ∀ m ∈ unionJ p n d, M m ≠ 1) :
    ∃ u, IsLinearSol p n d Q σ T μ M L γ x₀ u ∧
      (∀ v, IsLinearSol p n d Q σ T μ M L γ x₀ v → ∀ m ∈ domainGrid n p, v m = u m) ∧
      (∀ m ∈ domainGrid n p, u m = linearSolFormula p n d Q σ T μ M L γ x₀ m) :=
  ⟨linearSolFormula p n d Q σ T μ M L γ x₀,
    isLinearSol_linearSolFormula h hM,
    fun _ hv ↦ eqOn_linearSolFormula_of_isLinearSol h hM hv,
    fun _ _ ↦ rfl⟩

/-! ### Verbatim source closed-form formula and post-impulse counterexample -/

/-- Verbatim closed-form expression as written in the source paper, using lower product index
`i = j + 1` in the `rExt` product of the first sum and `i = j` in the `qExt` product of the second
sum. -/
@[expose] noncomputable def sourceLinearSolFormula (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) : ℝ :=
  nExt p n d M L m *
    ∑ j ∈ Finset.Icc ((n 0 : ℤ) - 1) ((m : ℤ) - 1),
      (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
        sigmaExt p n d σ x₀ j *
        (∏ i ∈ Finset.Icc (j + 1) ((m : ℤ) - 1), qExt p n d Q i) +
  nExt p n d M L m *
    ∑ j ∈ Finset.Icc (n 0 : ℤ) (m : ℤ),
      (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
        zetaExt p n d μ M γ j *
        (∏ i ∈ Finset.Icc j ((m : ℤ) - 1), qExt p n d Q i) +
  tauExt p n d M γ m

theorem sourceLinearSolFormula_def (p : ℕ) (n d : ℕ → ℕ)
    (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (m : ℕ) :
    sourceLinearSolFormula p n d Q σ T μ M L γ x₀ m =
      nExt p n d M L m *
        ∑ j ∈ Finset.Icc ((n 0 : ℤ) - 1) ((m : ℤ) - 1),
          (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
            sigmaExt p n d σ x₀ j *
            (∏ i ∈ Finset.Icc (j + 1) ((m : ℤ) - 1), qExt p n d Q i) +
      nExt p n d M L m *
        ∑ j ∈ Finset.Icc (n 0 : ℤ) (m : ℤ),
          (∏ i ∈ Finset.Icc (j + 1) (m : ℤ), rExt p n d T M L i) *
            zetaExt p n d μ M γ j *
            (∏ i ∈ Finset.Icc j ((m : ℤ) - 1), qExt p n d Q i) +
      tauExt p n d M γ m :=
  rfl

private def oneStepN : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | _ => 6

private def oneStepD : ℕ → ℕ
  | 0 => 0
  | _ => 1

private lemma isImpulsePartition_oneStep : IsImpulsePartition 1 oneStepN oneStepD := by
  rw [isImpulsePartition_iff]
  refine ⟨by decide, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi; decide
  · rw [Finset.Icc_self, Finset.mem_singleton] at hi; subst hi; decide

private lemma mem_unionI_oneStep_iff {m : ℕ} :
    m ∈ unionI 1 oneStepN oneStepD ↔ m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 := by
  rw [mem_unionI_iff]
  constructor
  · rintro ⟨k, hk, hmk⟩
    obtain ⟨_, hk1⟩ := Finset.mem_Icc.mp hk
    rw [mem_intervalI_iff] at hmk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rcases hmk with ⟨_, hlo, hhi⟩ | ⟨h01, _, _⟩
      · change 0 + 0 ≤ m at hlo; change m ≤ 3 - 2 at hhi; omega
      · omega
    · have rfl : k = 1 := by omega
      rcases hmk with ⟨h11, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · change 3 + 1 ≤ m at hlo; change m ≤ 6 - 1 at hhi; omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, mem_intervalI_iff.mpr (Or.inl ⟨by decide, by decide, by decide⟩)⟩
    · exact ⟨0, by decide, mem_intervalI_iff.mpr (Or.inl ⟨by decide, by decide, by decide⟩)⟩
    · exact ⟨1, by decide, mem_intervalI_iff.mpr (Or.inr ⟨rfl, by decide, by decide⟩)⟩
    · exact ⟨1, by decide, mem_intervalI_iff.mpr (Or.inr ⟨rfl, by decide, by decide⟩)⟩

private lemma mem_unionJ_oneStep_iff {m : ℕ} :
    m ∈ unionJ 1 oneStepN oneStepD ↔ m = 4 := by
  rw [mem_unionJ_iff]
  constructor
  · rintro ⟨k, hk, hmk⟩
    rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk
    obtain ⟨_, _, hlo, hhi⟩ := mem_intervalJ_iff.mp hmk
    change 3 + 1 ≤ m at hlo; change m ≤ 3 + 1 at hhi; omega
  · rintro rfl
    exact ⟨1, by decide, mem_intervalJ_iff.mpr ⟨by decide, by decide, by decide, by decide⟩⟩

/-- Concrete partition-admissible witness showing that `sourceLinearSolFormula` can disagree with
the unique solution of the linear non-instantaneous impulsive initial value problem at the
post-impulse point `n 1 + d 1 + 1 = 5` (evaluating to `8`, whereas the unique solution has value
`11`). -/
theorem exists_counterexample_source_lemma1 :
    ∃ (p : ℕ) (n d : ℕ → ℕ) (Q σ T μ M L γ : ℕ → ℝ) (x₀ : ℝ) (u : ℕ → ℝ),
      IsImpulsePartition p n d ∧
      (∀ m ∈ unionJ p n d, M m ≠ 1) ∧
      (∀ m ∈ unionJ p n d, L m ≠ 1) ∧
      IsLinearSol p n d Q σ T μ M L γ x₀ u ∧
      5 ∈ domainGrid n p ∧
      u 5 = 11 ∧
      sourceLinearSolFormula p n d Q σ T μ M L γ x₀ 5 = 8 ∧
      u 5 ≠ sourceLinearSolFormula p n d Q σ T μ M L γ x₀ 5 := by
  let Q : ℕ → ℝ := fun _ ↦ 2
  let σ : ℕ → ℝ := fun m ↦ if m = 4 then 1 else 0
  let T : ℕ → ℝ := fun _ ↦ 1
  let μ : ℕ → ℝ := fun _ ↦ 0
  let M : ℕ → ℝ := fun _ ↦ 0
  let L : ℕ → ℝ := fun _ ↦ 3
  let γ : ℕ → ℝ := fun _ ↦ 5
  let u : ℕ → ℝ := fun m ↦ if m = 4 then 5 else if m = 5 then 11 else if m = 6 then 22 else 0
  have hpart : IsImpulsePartition 1 oneStepN oneStepD := isImpulsePartition_oneStep
  have hM : ∀ m ∈ unionJ 1 oneStepN oneStepD, M m ≠ 1 := fun _ _ ↦ by norm_num [M]
  have hL : ∀ m ∈ unionJ 1 oneStepN oneStepD, L m ≠ 1 := fun _ _ ↦ by norm_num [L]
  have hu : IsLinearSol 1 oneStepN oneStepD Q σ T μ M L γ 0 u := by
    rw [isLinearSol_iff]
    refine ⟨fun m hm ↦ ?_, fun k hk ↦ ?_, fun k hk m hm ↦ ?_, by norm_num [u, oneStepN]⟩
    · rcases mem_unionI_oneStep_iff.mp hm with rfl | rfl | rfl | rfl <;> norm_num [u, Q, σ]
    · rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; norm_num [u, oneStepN, T, μ]
    · rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk
      obtain rfl : m = 4 := mem_unionJ_oneStep_iff.mp (mem_unionJ_iff.mpr ⟨1, by decide, hm⟩)
      norm_num [u, oneStepN, M, L, γ]
  have h5_grid : 5 ∈ domainGrid oneStepN 1 := mem_domainGrid_iff.mpr ⟨by decide, by decide⟩
  have hu5 : u 5 = 11 := by norm_num [u]
  have hsrc : sourceLinearSolFormula 1 oneStepN oneStepD Q σ T μ M L γ 0 5 = 8 := by
    rw [sourceLinearSolFormula_def]
    have h5_notJ : 5 ∉ unionJ 1 oneStepN oneStepD := by rw [mem_unionJ_oneStep_iff]; decide
    have h4_memJ : 4 ∈ unionJ 1 oneStepN oneStepD := mem_unionJ_oneStep_iff.mpr rfl
    have hk1 : 1 ∈ Finset.Icc 1 1 := Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
    rw [nExt_of_notMem M L h5_notJ, tauExt_of_notMem M γ h5_notJ]
    have hS1 : ∑ j ∈ Finset.Icc ((oneStepN 0 : ℤ) - 1) (((5 : ℕ) : ℤ) - 1),
        (∏ i ∈ Finset.Icc (j + 1) ((5 : ℕ) : ℤ), rExt 1 oneStepN oneStepD T M L i) *
          sigmaExt 1 oneStepN oneStepD σ 0 j *
          (∏ i ∈ Finset.Icc (j + 1) (((5 : ℕ) : ℤ) - 1), qExt 1 oneStepN oneStepD Q i) = 3 := by
      change ∑ j ∈ Finset.Icc (-1 : ℤ) 4, _ = 3
      rw [Finset.sum_eq_single (4 : ℤ)]
      · have hIcc55 : Finset.Icc ((4 : ℤ) + 1) ((5 : ℕ) : ℤ) = {(5 : ℤ)} := rfl
        have hIcc54 : Finset.Icc ((4 : ℤ) + 1) (((5 : ℕ) : ℤ) - 1) = ∅ := rfl
        have hr5 : rExt 1 oneStepN oneStepD T M L 5 = 3 := by
          have h5eq : (5 : ℤ) = ((oneStepN 1 + oneStepD 1 + 1 : ℕ) : ℤ) := rfl
          rw [h5eq, rExt_n_add_d_succ hpart T M L hk1]
          change nExt 1 oneStepN oneStepD M L 4 = 3
          rw [nExt_of_mem_unionJ M L h4_memJ]; norm_num [M, L]
        have hs4 : sigmaExt 1 oneStepN oneStepD σ 0 4 = 1 := by
          simpa [σ] using sigmaExt_of_mem_unionI hpart σ 0
            (mem_unionI_oneStep_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
        rw [hIcc55, hIcc54, Finset.prod_singleton, Finset.prod_empty, hr5, hs4]; ring
      · intro j hj hj4
        obtain ⟨_, hj_hi⟩ := Finset.mem_Icc.mp hj
        have hsz : sigmaExt 1 oneStepN oneStepD σ 0 j = 0 := by
          rw [sigmaExt_def]; split_ifs with h1 h2
          · rfl
          · have hne4 : j.toNat ≠ 4 := by omega
            simp [σ, hne4]
          · rfl
        rw [hsz]; ring
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    have hS2 : ∑ j ∈ Finset.Icc (oneStepN 0 : ℤ) ((5 : ℕ) : ℤ),
        (∏ i ∈ Finset.Icc (j + 1) ((5 : ℕ) : ℤ), rExt 1 oneStepN oneStepD T M L i) *
          zetaExt 1 oneStepN oneStepD μ M γ j *
          (∏ i ∈ Finset.Icc j (((5 : ℕ) : ℤ) - 1), qExt 1 oneStepN oneStepD Q i) = 5 := by
      change ∑ j ∈ Finset.Icc (0 : ℤ) 5, _ = 5
      rw [Finset.sum_eq_single (5 : ℤ)]
      · have hIcc65 : Finset.Icc ((5 : ℤ) + 1) ((5 : ℕ) : ℤ) = ∅ := rfl
        have hIcc54 : Finset.Icc (5 : ℤ) (((5 : ℕ) : ℤ) - 1) = ∅ := rfl
        have hz5 : zetaExt 1 oneStepN oneStepD μ M γ 5 = 5 := by
          have h5eq : (5 : ℤ) = ((oneStepN 1 + oneStepD 1 + 1 : ℕ) : ℤ) := rfl
          rw [h5eq, zetaExt_n_add_d_succ hpart μ M γ hk1]
          change tauExt 1 oneStepN oneStepD M γ 4 = 5
          rw [tauExt_of_mem_unionJ M γ h4_memJ]; norm_num [M, γ]
        rw [hIcc65, hIcc54, Finset.prod_empty, Finset.prod_empty, hz5]; ring
      · intro j _ hj5
        have hzz : zetaExt 1 oneStepN oneStepD μ M γ j = 0 := by
          by_cases hj3 : j = 3
          · subst hj3; simpa [oneStepN, μ] using zetaExt_n hpart μ M γ hk1
          · refine zetaExt_of_ne μ M γ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
            · rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; exact hj5
            · rw [Finset.Icc_self, Finset.mem_singleton] at hk; subst hk; exact hj3
        rw [hzz]; ring
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
    rw [hS1, hS2]; ring
  refine ⟨1, oneStepN, oneStepD, Q, σ, T, μ, M, L, γ, 0, u,
    hpart, hM, hL, hu, h5_grid, hu5, hsrc, ?_⟩
  rw [hu5, hsrc]; norm_num

/-! ### Discrete linear impulsive comparison principle -/

/-- Discrete comparison principle under nonnegative multipliers: if `u : ℕ → ℝ` satisfies
`u (m + 1) ≤ Q m * u m` on `unionI p n d`, `u (n k) ≤ T k * u (n k - 1)` for `1 ≤ k ≤ p`,
`u m ≤ M m * u m + L m * u (n k)` on each `intervalJ p n d k` (`1 ≤ k ≤ p`), and `u (n 0) ≤ 0`,
with `0 ≤ Q m`, `0 ≤ T k`, `M m < 1`, and `0 ≤ L m`, then `u m ≤ 0` for all
`m ∈ domainGrid n p`. -/
theorem nonpos_of_linear_ineq_of_nonneg {p : ℕ} {n d : ℕ → ℕ}
    {Q T M L u : ℕ → ℝ} (h : IsImpulsePartition p n d)
    (hQ : ∀ m ∈ unionI p n d, 0 ≤ Q m)
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 ≤ T k)
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 ≤ L m)
    (hstep : ∀ m ∈ unionI p n d, u (m + 1) ≤ Q m * u m)
    (himp : ∀ k ∈ Finset.Icc 1 p, u (n k) ≤ T k * u (n k - 1))
    (hact : ∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, u m ≤ M m * u m + L m * u (n k))
    (hinit : u (n 0) ≤ 0) :
    ∀ m ∈ domainGrid n p, u m ≤ 0 := by
  intro m hm
  refine domainGrid_rec (P := fun s ↦ u s ≤ 0) h hinit ?_ ?_ ?_ hm
  · intro r hr ih
    exact (hstep r hr).trans (mul_nonpos_of_nonneg_of_nonpos (hQ r hr)
      (ih r (Nat.lt_succ_self r) (mem_domainGrid_of_mem_unionI h hr)))
  · intro k hk ih
    exact (himp k hk).trans (mul_nonpos_of_nonneg_of_nonpos (hT k hk)
      (ih (n k - 1) (pred_n_lt_n h hk) (pred_n_mem_domainGrid_of_mem_Icc h hk)))
  · intro k hk s hs ih
    have hu_nk : u (n k) ≤ 0 :=
      ih (n k) (n_lt_of_mem_intervalJ hs) (n_mem_domainGrid_of_mem_Icc h hk)
    have hsJ : s ∈ unionJ p n d := mem_unionJ_iff.mpr ⟨k, hk, hs⟩
    have hL_nonpos : L s * u (n k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hL s hsJ) hu_nk
    by_contra! hs_pos
    have hprod_pos : 0 < (1 - M s) * u s := mul_pos (sub_pos.mpr (hM s hsJ)) hs_pos
    have hexpand : (1 - M s) * u s = u s - M s * u s := by ring
    linarith [hact k hk s hs]

/-- Discrete comparison principle for homogeneous linear non-instantaneous impulsive difference
inequalities: if `u : ℕ → ℝ` satisfies `u (m + 1) ≤ Q m * u m` on `unionI p n d`,
`u (n k) ≤ T k * u (n k - 1)` for `1 ≤ k ≤ p`, `u m ≤ M m * u m + L m * u (n k)` on each
`intervalJ p n d k` (`1 ≤ k ≤ p`), and `u (n 0) ≤ 0`, with `0 < Q m`, `0 < T k`, `M m < 1`, and
`0 < L m`, then `u m ≤ 0` for all `m ∈ domainGrid n p`. -/
theorem nonpos_of_linear_ineq {p : ℕ} {n d : ℕ → ℕ}
    {Q T M L u : ℕ → ℝ} (h : IsImpulsePartition p n d)
    (hQ : ∀ m ∈ unionI p n d, 0 < Q m)
    (hT : ∀ k ∈ Finset.Icc 1 p, 0 < T k)
    (hM : ∀ m ∈ unionJ p n d, M m < 1)
    (hL : ∀ m ∈ unionJ p n d, 0 < L m)
    (hstep : ∀ m ∈ unionI p n d, u (m + 1) ≤ Q m * u m)
    (himp : ∀ k ∈ Finset.Icc 1 p, u (n k) ≤ T k * u (n k - 1))
    (hact : ∀ k ∈ Finset.Icc 1 p, ∀ m ∈ intervalJ p n d k, u m ≤ M m * u m + L m * u (n k))
    (hinit : u (n 0) ≤ 0) :
    ∀ m ∈ domainGrid n p, u m ≤ 0 :=
  nonpos_of_linear_ineq_of_nonneg h
    (fun m hm ↦ (hQ m hm).le)
    (fun k hk ↦ (hT k hk).le)
    hM
    (fun m hm ↦ (hL m hm).le)
    hstep himp hact hinit

end Papers.arxiv_1702_02770
end
