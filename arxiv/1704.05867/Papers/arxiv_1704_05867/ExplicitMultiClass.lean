module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Casale, "A note on integrating
   products of linear forms over the unit simplex", arXiv:1704.05867 (v5),
   https://arxiv.org/abs/1704.05867. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_05867.Defs
public import Papers.arxiv_1704_05867.ExplicitSingleClass
import Papers.arxiv_1704_05867.SimplexIntegral

/-!
# Explicit Multi-Class ($d > 1$) Formulas for Normalizing Constants (Section 2.2.2, Eqs. 9–10)

This module formalizes Section 2.2.2 (`7359967.tex:139–149`, Eqs. 9 and 10) of Giuliano Casale,
*A note on integrating products of linear forms over the unit simplex* (`arXiv:1704.05867v5`),
under standard Lean axioms:

## Main results

1. **Polarization box and unconditional multivariate polarization identity**:
   - `Papers.arxiv_1704_05867.popBox`, `Papers.arxiv_1704_05867.mem_popBox_iff`,
     `Papers.arxiv_1704_05867.totalPop_le_of_mem_popBox`: the integer box
     $\{\boldsymbol{t} \in \mathbb{N}^d \mid \boldsymbol{0} \le \boldsymbol{t} \le
     \boldsymbol{N}\}$.
   - `Papers.arxiv_1704_05867.weightedRow`: the linear combination of columns
     $\tilde{\theta}_i(\boldsymbol{t}) = \sum_{j=1}^d t_j \theta_{ij}$.
   - `Papers.arxiv_1704_05867.sum_alternating_choose_mul_pow_of_lt` and
     `Papers.arxiv_1704_05867.sum_alternating_choose_mul_pow_self`: finite-difference identities
     $\sum_{t=0}^m (-1)^{m-t} \binom{m}{t} t^k = m! \, \delta_{k,m}$ for $k \le m$.
   - `Papers.arxiv_1704_05867.normalizingConstantOne_weightedRow`: homogeneous expansion of
     $G(\tilde{\boldsymbol{\theta}}(\boldsymbol{t}), M)$ over multi-indices summing to $M$.
   - `Papers.arxiv_1704_05867.normalizingConstant_eq_polarization`: unconditional multivariate
     polarization identity reducing $G(\boldsymbol{\theta}, \boldsymbol{N})$ to an alternating sum
     of single-class normalizing constants $G(\tilde{\boldsymbol{\theta}}(\boldsymbol{t}), N)$.

2. **Explicit multi-class formula (Eq. 9, `7359967.tex:141–145`)**:
   - `Papers.arxiv_1704_05867.explicit1RHS`: the right-hand side of Eq. (9).
   - `Papers.arxiv_1704_05867.eq_explicit1_col_distinct_insufficient`: proof that per-column
     distinctness of $\boldsymbol{\theta}$ is insufficient to prevent vanishing denominators
     $\sum_{j=1}^d t_j (\theta_{ij} - \theta_{kj}) = 0$ for nonzero $\boldsymbol{t}$ in the box.
   - `Papers.arxiv_1704_05867.normalizingConstant_eq_explicit1_erase_zero`,
     `Papers.arxiv_1704_05867.normalizingConstant_eq_explicit1`, and
     `Papers.arxiv_1704_05867.simplexIntegral_eq_explicit1`: Eq. (9) under the sharp
     weighted-row distinctness and $N > 0$ conditions for $G(\boldsymbol{\theta}, \boldsymbol{N})$
     and the simplex integral $J(\boldsymbol{\theta}, \boldsymbol{N})$.

3. **Confluent multi-class formula (Eq. 10, `7359967.tex:146–149`)**:
   - `Papers.arxiv_1704_05867.normalizingConstant_eq_confluentMultiClass_erase_zero` and
     `Papers.arxiv_1704_05867.normalizingConstant_eq_confluentMultiClass`: fixed-row confluent
     Eq. (10) via Bertozzi–McKenna when weighted row representatives remain distinct for nonzero
     $\boldsymbol{t} \le \boldsymbol{N}$.
   - `Papers.arxiv_1704_05867.weightedRowValues`,
     `Papers.arxiv_1704_05867.weightedRowRep`, `Papers.arxiv_1704_05867.weightedRowMult`,
     `Papers.arxiv_1704_05867.normalizingConstant_eq_confluentMultiClass_unconditional`, and
     `Papers.arxiv_1704_05867.simplexIntegral_eq_confluentMultiClass_unconditional`:
     unconditional per-$\boldsymbol{t}$ confluent Eq. (10) holding for arbitrary matrices
     $\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$ and arbitrary population vectors
     $\boldsymbol{N} \in \mathbb{N}^d$ without any distinctness assumption.

## Formalization notes

* `7359967.tex:145`: the stated validity condition that $\theta_{ij}$ are distinct for each fixed
  $j$ does not preclude ties $\sum_{j=1}^d t_j \theta_{ij} = \sum_{j=1}^d t_j \theta_{kj}$ for
  nonzero $\boldsymbol{t} \le \boldsymbol{N}$ (e.g., $\theta = \begin{pmatrix} 1 & 2 \\ 2 & 1
  \end{pmatrix}$, $\boldsymbol{N} = (1, 1)$, $\boldsymbol{t} = (1, 1)$); proved in
  `eq_explicit1_col_distinct_insufficient` and clarified by requiring $N > 0$ and injectivity of
  `weightedRow θ t` for all nonzero $\boldsymbol{t} \in \mathrm{popBox}(\boldsymbol{N})$ (or
  using the unconditional per-$\boldsymbol{t}$ confluent formula).
-/

public section

namespace Papers.arxiv_1704_05867

open Finset
open scoped Nat

/-! ### 1. Polarization Box and Multivariate Polarization Identity -/

/-- The finite integer box
$\{\boldsymbol{t} \in \mathbb{N}^d \mid \forall j, 0 \le t_j \le N_j\}$. -/
def popBox {d : ℕ} (N : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun j : Fin d ↦ Finset.range (N j + 1)

theorem popBox_def {d : ℕ} (N : Fin d → ℕ) :
    popBox N = Fintype.piFinset fun j : Fin d ↦ Finset.range (N j + 1) := by rfl

@[simp]
theorem mem_popBox_iff {d : ℕ} {N t : Fin d → ℕ} :
    t ∈ popBox N ↔ ∀ j : Fin d, t j ≤ N j := by
  rw [popBox_def, Fintype.mem_piFinset]
  simp

/-- The zero multi-index belongs to every population box `popBox N`. -/
theorem zero_mem_popBox {d : ℕ} (N : Fin d → ℕ) : (0 : Fin d → ℕ) ∈ popBox N := by
  rw [mem_popBox_iff]
  intro j
  exact Nat.zero_le _

/-- Every multi-index $\boldsymbol{t}$ in the box $\boldsymbol{0} \le \boldsymbol{t} \le
\boldsymbol{N}$ has total sum at most $\sum_{j=1}^d N_j$. -/
theorem totalPop_le_of_mem_popBox {d : ℕ} {N t : Fin d → ℕ} (ht : t ∈ popBox N) :
    totalPop t ≤ totalPop N := by
  rw [totalPop_def, totalPop_def]
  exact Finset.sum_le_sum fun j _ ↦ mem_popBox_iff.mp ht j

/-- The weighted row vector $i \mapsto \sum_{j=1}^d t_j \theta_{ij}$ associated with a coefficient
matrix $\boldsymbol{\theta}$ and multi-index $\boldsymbol{t}$. -/
def weightedRow {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin d, (t j : ℝ) * θ i j

theorem weightedRow_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) :
    weightedRow θ t = fun i ↦ ∑ j : Fin d, (t j : ℝ) * θ i j := by rfl

@[simp]
theorem weightedRow_apply {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) (i : Fin n) :
    weightedRow θ t i = ∑ j : Fin d, (t j : ℝ) * θ i j := by rfl

@[simp]
theorem weightedRow_zero {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) :
    weightedRow θ (0 : Fin d → ℕ) = 0 := by
  ext i
  simp

/-- Forward-difference recurrence for alternating binomial sums. -/
private theorem sum_alternating_choose_succ (m : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (m + 2), (-1 : ℝ) ^ (m + 1 - t) * (Nat.choose (m + 1) t : ℝ) * f t =
      ∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (f (t + 1) - f t) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hsplit :
      (∑ s ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m + 1 - (s + 1)) * (Nat.choose (m + 1) (s + 1) : ℝ) * f (s + 1)) =
      (∑ s ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - s) * (Nat.choose m s : ℝ) * f (s + 1)) +
      (∑ s ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - s) * (Nat.choose m (s + 1) : ℝ) * f (s + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
    ring
  have htail :
      (∑ s ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - s) * (Nat.choose m (s + 1) : ℝ) * f (s + 1)) +
        (-1 : ℝ) ^ (m + 1) * f 0 =
      -(∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * f t) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
      mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun t ↦ (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * f t)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, neg_add,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hslt : s < m := Finset.mem_range.mp hs
      have hsub : m - s = (m - (s + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · rw [pow_succ]
      ring
  have hrhs :
      (∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (f (t + 1) - f t)) =
      (∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * f (t + 1)) -
      (∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * f t) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hsplit, add_assoc, htail, hrhs, sub_eq_add_neg]

private theorem succ_pow_sub_pow (t k : ℕ) :
    ((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k =
      ∑ r ∈ Finset.range k, (Nat.choose k r : ℝ) * (t : ℝ) ^ r := by
  have hbinom := add_pow (t : ℝ) (1 : ℝ) k
  rw [Finset.sum_range_succ] at hbinom
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, Nat.cast_add] at hbinom ⊢
  rw [hbinom, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Vanishing of the $m$-th forward difference of $t \mapsto t^k$ for $k < m$:
$\sum_{t=0}^m (-1)^{m-t} \binom{m}{t} t^k = 0$. -/
theorem sum_alternating_choose_mul_pow_of_lt {m k : ℕ} (hkm : k < m) :
    ∑ t ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (t : ℝ) ^ k = 0 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rw [sum_alternating_choose_succ m (fun t ↦ (t : ℝ) ^ k)]
    have hstep :
        (∑ t ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (((t + 1 : ℕ) : ℝ) ^ k - (t : ℝ) ^ k)) =
        ∑ r ∈ Finset.range k,
          (Nat.choose k r : ℝ) *
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (t : ℝ) ^ r := by
      simp_rw [succ_pow_sub_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hstep]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrm : r < m := lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.lt_succ_iff.mp hkm)
    rw [ih hrm, mul_zero]

/-- Exact value of the $m$-th forward difference of $t \mapsto t^m$:
$\sum_{t=0}^m (-1)^{m-t} \binom{m}{t} t^m = m!$. -/
theorem sum_alternating_choose_mul_pow_self (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (t : ℝ) ^ m = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_alternating_choose_succ m (fun t ↦ (t : ℝ) ^ (m + 1))]
    have hstep :
        (∑ t ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) *
            (((t + 1 : ℕ) : ℝ) ^ (m + 1) - (t : ℝ) ^ (m + 1))) =
        ∑ r ∈ Finset.range (m + 1),
          (Nat.choose (m + 1) r : ℝ) *
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (t : ℝ) ^ r := by
      simp_rw [succ_pow_sub_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hstep, Finset.sum_range_succ]
    have hlow :
        (∑ r ∈ Finset.range m,
          (Nat.choose (m + 1) r : ℝ) *
            ∑ t ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (m - t) * (Nat.choose m t : ℝ) * (t : ℝ) ^ r) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [sum_alternating_choose_mul_pow_of_lt (Finset.mem_range.mp hr), mul_zero]
    rw [hlow, zero_add, ih, Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul]

/-- Homogeneous expansion of the single-class normalizing constant evaluated at the weighted row
vector $\tilde{\theta}_i(\boldsymbol{t}) = \sum_{j=1}^d t_j \theta_{ij}$:
$$G(\tilde{\boldsymbol{\theta}}(\boldsymbol{t}), M)
= \sum_{\sum_{j=1}^d N_j = M} G(\boldsymbol{\theta}, \boldsymbol{N}) \prod_{j=1}^d t_j^{N_j}.$$ -/
theorem normalizingConstantOne_weightedRow {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin d → ℕ) (M : ℕ) :
    normalizingConstantOne (weightedRow θ t) M =
      ∑ N ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) M,
        normalizingConstant θ N * ∏ j : Fin d, (t j : ℝ) ^ N j := by
  rw [normalizingConstantOne_eq_sum_piAntidiag]
  have hlhs :
      (∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) M,
        ∏ i : Fin n, weightedRow θ t i ^ k i) =
      ∑ p ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin n)) M).sigma
          (fun k ↦ Fintype.piFinset fun i : Fin n ↦
            Finset.piAntidiag (Finset.univ : Finset (Fin d)) (k i)),
        ∏ i : Fin n,
          (Nat.multinomial Finset.univ (p.2 i) : ℝ) *
            ∏ j : Fin d, ((t j : ℝ) * θ i j) ^ p.2 i j := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrow :
        (∏ i : Fin n, weightedRow θ t i ^ k i) =
          ∏ i : Fin n,
            ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (k i),
              (Nat.multinomial Finset.univ r : ℝ) * ∏ j : Fin d, ((t j : ℝ) * θ i j) ^ r j :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [weightedRow_apply]
        exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun j ↦ (t j : ℝ) * θ i j) (k i)
    rw [hrow, Finset.prod_univ_sum]
  have hrhs :
      (∑ N ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) M,
        normalizingConstant θ N * ∏ j : Fin d, (t j : ℝ) ^ N j) =
      ∑ q ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) M).sigma
          (fun N ↦ stateSpace n N),
        stateWeight θ q.2 * ∏ j : Fin d, (t j : ℝ) ^ q.1 j := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [normalizingConstant_def, Finset.sum_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ ↦ ⟨fun j ↦ ∑ i : Fin n, p.2 i j, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_piAntidiag, Fintype.mem_piFinset] at hp
    rw [Finset.mem_sigma, Finset.mem_piAntidiag, mem_stateSpace_iff]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun _ ↦ rfl⟩
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin n, ∑ j : Fin d, p.2 i j = ∑ i : Fin n, p.1 i :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mem_piAntidiag.mp (hp.2 i)).1
      _ = M := hp.1.1
  · intro p₁ hp₁ p₂ hp₂ h
    rw [Finset.mem_sigma, Fintype.mem_piFinset] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := by
      have := congrArg Sigma.snd h
      simpa using this
    have h1 : p₁.1 = p₂.1 := by
      ext i
      rw [← (Finset.mem_piAntidiag.mp (hp₁.2 i)).1, ← (Finset.mem_piAntidiag.mp (hp₂.2 i)).1, h2]
    exact Sigma.ext h1 (heq_of_eq h2)
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_piAntidiag, mem_stateSpace_iff] at hq
    refine ⟨⟨stationLoad q.2, q.2⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_piAntidiag, Fintype.mem_piFinset]
      refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, fun i ↦ ?_⟩
      · have hload := sum_stationLoad_eq_totalPop (mem_stateSpace_iff.mpr hq.2)
        rw [hload, totalPop_def]
        exact hq.1.1
      · rw [Finset.mem_piAntidiag]
        exact ⟨(stationLoad_def q.2 i).symm, fun _ _ ↦ Finset.mem_univ _⟩
    · have h1 : (fun j : Fin d ↦ ∑ i : Fin n, q.2 i j) = q.1 := funext hq.2
      exact Sigma.ext h1 (heq_of_eq rfl)
  · intro p _
    rw [stateWeight_eq_prod_multinomial]
    have hterm :
        (∏ i : Fin n,
          (Nat.multinomial Finset.univ (p.2 i) : ℝ) *
            ∏ j : Fin d, ((t j : ℝ) * θ i j) ^ p.2 i j) =
        (∏ i : Fin n,
          (Nat.multinomial Finset.univ (p.2 i) : ℝ) * ∏ j : Fin d, θ i j ^ p.2 i j) *
        (∏ i : Fin n, ∏ j : Fin d, (t j : ℝ) ^ p.2 i j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring
    rw [hterm]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum]

/-- **Unconditional Multivariate Polarization Identity**: for arbitrary $n, d \in \mathbb{N}$,
$\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$, and $\boldsymbol{N} \in \mathbb{N}^d$,
$$G(\boldsymbol{\theta}, \boldsymbol{N}) = \sum_{\boldsymbol{0} \le \boldsymbol{t} \le
\boldsymbol{N}} \frac{(-1)^{N - t}}{N_1! \cdots N_d!} \left(\prod_{j=1}^d \binom{N_j}{t_j}\right)
G(\tilde{\boldsymbol{\theta}}(\boldsymbol{t}), N).$$ -/
theorem normalizingConstant_eq_polarization {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) :
    normalizingConstant θ N =
      ∑ t ∈ popBox N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          normalizingConstantOne (weightedRow θ t) (totalPop N) := by
  have hfac_ne : (∏ j : Fin d, ((N j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hexpand :
      (∑ t ∈ popBox N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          normalizingConstantOne (weightedRow θ t) (totalPop N)) =
      (∏ j : Fin d, ((N j).factorial : ℝ))⁻¹ *
        ∑ M ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (totalPop N),
          normalizingConstant θ M *
            ∑ t ∈ popBox N,
              ∏ j : Fin d,
                (-1 : ℝ) ^ (N j - t j) * (Nat.choose (N j) (t j) : ℝ) * (t j : ℝ) ^ M j := by
    simp_rw [normalizingConstantOne_weightedRow]
    rw [Finset.mul_sum]
    have hswap :
        (∑ t ∈ popBox N,
          ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
            (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
            ∑ M ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (totalPop N),
              normalizingConstant θ M * ∏ j : Fin d, (t j : ℝ) ^ M j) =
        ∑ M ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (totalPop N),
          ∑ t ∈ popBox N,
            (∏ j : Fin d, ((N j).factorial : ℝ))⁻¹ *
              (normalizingConstant θ M *
                ∏ j : Fin d,
                  (-1 : ℝ) ^ (N j - t j) * (Nat.choose (N j) (t j) : ℝ) * (t j : ℝ) ^ M j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
      have hle : ∀ j : Fin d, t j ≤ N j := mem_popBox_iff.mp ht
      have hsub : totalPop N - totalPop t = ∑ j : Fin d, (N j - t j) := by
        rw [totalPop_def, totalPop_def]
        exact (Finset.sum_tsub_distrib Finset.univ fun j _ ↦ hle j).symm
      have hsign : (-1 : ℝ) ^ (totalPop N - totalPop t) = ∏ j : Fin d, (-1 : ℝ) ^ (N j - t j) := by
        rw [hsub, Finset.prod_pow_eq_pow_sum]
      rw [hsign, div_eq_mul_inv]
      simp only [Finset.prod_mul_distrib]
      ring
    rw [hswap]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hexpand]
  have hNmem : N ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (totalPop N) := by
    rw [Finset.mem_piAntidiag]
    exact ⟨(totalPop_def N).symm, fun _ _ ↦ Finset.mem_univ _⟩
  rw [Finset.sum_eq_single N]
  · have hfactor :
        (∑ t ∈ popBox N,
          ∏ j : Fin d, (-1 : ℝ) ^ (N j - t j) * (Nat.choose (N j) (t j) : ℝ) * (t j : ℝ) ^ N j) =
        ∏ j : Fin d,
          ∑ s ∈ Finset.range (N j + 1),
            (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ N j := by
      rw [popBox_def]
      exact (Finset.prod_univ_sum (t := fun j : Fin d ↦ Finset.range (N j + 1))
        (f := fun j s ↦ (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ N j)).symm
    have hprod :
        (∏ j : Fin d,
          ∑ s ∈ Finset.range (N j + 1),
            (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ N j) =
          ∏ j : Fin d, ((N j).factorial : ℝ) :=
      Finset.prod_congr rfl fun j _ ↦ sum_alternating_choose_mul_pow_self (N j)
    rw [hfactor, hprod, ← mul_assoc, mul_comm _ (normalizingConstant θ N), mul_assoc,
      inv_mul_cancel₀ hfac_ne, mul_one]
  · intro M hM hMN
    have hfactor :
        (∑ t ∈ popBox N,
          ∏ j : Fin d, (-1 : ℝ) ^ (N j - t j) * (Nat.choose (N j) (t j) : ℝ) * (t j : ℝ) ^ M j) =
        ∏ j : Fin d,
          ∑ s ∈ Finset.range (N j + 1),
            (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ M j := by
      rw [popBox_def]
      exact (Finset.prod_univ_sum (t := fun j : Fin d ↦ Finset.range (N j + 1))
        (f := fun j s ↦ (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ M j)).symm
    have hex : ∃ j : Fin d, M j < N j := by
      by_contra hall
      push Not at hall
      have hsumM : ∑ j : Fin d, M j = ∑ j : Fin d, N j := by
        rw [(Finset.mem_piAntidiag.mp hM).1, totalPop_def]
      apply hMN
      ext j
      by_contra hne
      have hlt : N j < M j := lt_of_le_of_ne (hall j) (Ne.symm hne)
      have hsumlt : ∑ l : Fin d, N l < ∑ l : Fin d, M l :=
        Finset.sum_lt_sum (fun l _ ↦ hall l) ⟨j, Finset.mem_univ j, hlt⟩
      omega
    rcases hex with ⟨j₀, hj₀⟩
    have hzero :
        (∏ j : Fin d,
          ∑ s ∈ Finset.range (N j + 1),
            (-1 : ℝ) ^ (N j - s) * (Nat.choose (N j) s : ℝ) * (s : ℝ) ^ M j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (sum_alternating_choose_mul_pow_of_lt hj₀)
    rw [hfactor, hzero, mul_zero]
  · intro hnot
    exact absurd hNmem hnot

/-! ### 2. Explicit Multi-Class Formula (Eq. 9, `7359967.tex:141–145`) -/

/-- The right-hand side of the multi-class explicit formula (Eq. 9, `7359967.tex:143`) with
denominator $\prod_{k \neq i} \sum_{j=1}^d t_j (\theta_{ij} - \theta_{kj})$. -/
noncomputable def explicit1RHS {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (N : Fin d → ℕ) : ℝ :=
  ∑ t ∈ popBox N,
    ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
      (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
      ∑ i : Fin n,
        (∑ j : Fin d, (t j : ℝ) * θ i j) ^ (totalPop N + n - 1) /
          ∏ k ∈ Finset.univ.erase i, ∑ j : Fin d, (t j : ℝ) * (θ i j - θ k j)

theorem explicit1RHS_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    explicit1RHS θ N =
      ∑ t ∈ popBox N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          ∑ i : Fin n,
            (∑ j : Fin d, (t j : ℝ) * θ i j) ^ (totalPop N + n - 1) /
              ∏ k ∈ Finset.univ.erase i, ∑ j : Fin d, (t j : ℝ) * (θ i j - θ k j) := by rfl

/-- The single-class normalizing constant at the zero vector vanishes for every positive
population $M > 0$. -/
private theorem normalizingConstantOne_zero_of_pos {n M : ℕ} (hM : 0 < M) :
    normalizingConstantOne (0 : Fin n → ℝ) M = 0 := by
  rw [normalizingConstantOne_eq_sum_piAntidiag]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsum : ∑ i : Fin n, k i = M := (Finset.mem_piAntidiag.mp hk).1
  have hex : ∃ i : Fin n, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i : Fin n, k i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    omega
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [zero_pow hi₀])

/-- The single-class Koenigsberg sum for `weightedRow θ t` written in difference-sum form. -/
private theorem weightedRow_sub_eq_sum {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin d → ℕ) (i k : Fin n) :
    weightedRow θ t i - weightedRow θ t k = ∑ j : Fin d, (t j : ℝ) * (θ i j - θ k j) := by
  simp only [weightedRow_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Explicit Multi-Class Formula (Eq. 9, division-by-zero-free form)**: for $n \ge 1$
stations, total population $N > 0$, and $\boldsymbol{\theta}$ such that the weighted rows
$\tilde{\boldsymbol{\theta}}(\boldsymbol{t})$ are pairwise distinct for every nonzero
$\boldsymbol{t} \in \mathrm{popBox}(\boldsymbol{N})$,
$$G(\boldsymbol{\theta}, \boldsymbol{N}) = \sum_{\boldsymbol{0} < \boldsymbol{t} \le
\boldsymbol{N}} \frac{(-1)^{N - t}}{N_1! \cdots N_d!} \left(\prod_{j=1}^d \binom{N_j}{t_j}\right)
\sum_{i=1}^n \frac{(\sum_{j=1}^d t_j \theta_{ij})^{N + n - 1}}{\prod_{k \neq i}
\sum_{j=1}^d t_j (\theta_{ij} - \theta_{kj})}.$$ -/
theorem normalizingConstant_eq_explicit1_erase_zero {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ)
    (hN : 0 < totalPop N)
    (hinj : ∀ t ∈ popBox N, t ≠ 0 → Function.Injective (weightedRow θ t)) :
    normalizingConstant θ N =
      ∑ t ∈ (popBox N).erase 0,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          ∑ i : Fin n,
            (∑ j : Fin d, (t j : ℝ) * θ i j) ^ (totalPop N + n - 1) /
              ∏ k ∈ Finset.univ.erase i, ∑ j : Fin d, (t j : ℝ) * (θ i j - θ k j) := by
  rw [normalizingConstant_eq_polarization θ N,
    ← Finset.add_sum_erase _ _ (zero_mem_popBox N), weightedRow_zero,
    normalizingConstantOne_zero_of_pos hN, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := Finset.ne_of_mem_erase ht
  have ht_mem : t ∈ popBox N := Finset.mem_of_mem_erase ht
  rw [normalizingConstantOne_eq_koenigsberg (weightedRow θ t) (hinj t ht_mem ht_ne) (totalPop N)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [weightedRow_sub_eq_sum, weightedRow_apply]

/-- **Explicit Multi-Class Formula (Eq. 9, full box sum)**: under the same hypotheses,
$G(\boldsymbol{\theta}, \boldsymbol{N}) = \mathrm{explicit1RHS}(\boldsymbol{\theta},
\boldsymbol{N})$ (the $\boldsymbol{t} = \boldsymbol{0}$ term vanishes since $N + n - 1 \ge 1$). -/
theorem normalizingConstant_eq_explicit1 {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ)
    (hN : 0 < totalPop N)
    (hinj : ∀ t ∈ popBox N, t ≠ 0 → Function.Injective (weightedRow θ t)) :
    normalizingConstant θ N = explicit1RHS θ N := by
  rw [normalizingConstant_eq_explicit1_erase_zero θ N hN hinj, explicit1RHS_def,
    ← Finset.add_sum_erase _ _ (zero_mem_popBox N)]
  have hexp : totalPop N + n - 1 ≠ 0 := by
    have hn : 0 < n := NeZero.pos n
    omega
  have hzero :
      (∑ i : Fin n,
        (∑ j : Fin d, (((0 : Fin d → ℕ) j : ℝ)) * θ i j) ^ (totalPop N + n - 1) /
          ∏ k ∈ Finset.univ.erase i,
            ∑ j : Fin d, (((0 : Fin d → ℕ) j : ℝ)) * (θ i j - θ k j)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow hexp]
  rw [hzero, mul_zero, zero_add]

/-- Explicit multi-class formula for the simplex integral $J(\boldsymbol{\theta}, \boldsymbol{N})$,
combining Eq. (3) with Eq. (9). -/
theorem simplexIntegral_eq_explicit1 {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ)
    (hN : 0 < totalPop N)
    (hinj : ∀ t ∈ popBox N, t ≠ 0 → Function.Injective (weightedRow θ t)) :
    simplexIntegral θ N =
      ((∏ j : Fin d, ((N j).factorial : ℝ)) / (((totalPop N + n - 1).factorial : ℝ))) *
        explicit1RHS θ N := by
  rw [simplexIntegral_eq_normalizingConstant, normalizingConstant_eq_explicit1 θ N hN hinj]

/-- **Insufficient-Hypothesis Counterexample for Eq. (9)** (`7359967.tex:145`): per-column
distinctness of $\boldsymbol{\theta}$ (even with strictly positive entries and positive total
population) does not prevent distinct stations from having identical weighted-row sums at a
nonzero $\boldsymbol{t} \in \mathrm{popBox}(\boldsymbol{N})$, causing the denominator to vanish
and the formula to fail. -/
theorem eq_explicit1_col_distinct_insufficient :
    ∃ (n d : ℕ) (_ : NeZero n) (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ),
      (∀ i j, 0 < θ i j) ∧ (0 < totalPop N) ∧
        (∀ j : Fin d, Function.Injective (fun i : Fin n ↦ θ i j)) ∧
        (∃ t ∈ popBox N, t ≠ 0 ∧ ¬ Function.Injective (weightedRow θ t)) ∧
        normalizingConstant θ N ≠ explicit1RHS θ N := by
  let θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]
  let N : Fin 2 → ℕ := ![1, 1]
  have hθpos : ∀ i j, 0 < θ i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [θ]
  have hNpos : 0 < totalPop N := by
    rw [totalPop_def, Fin.sum_univ_two]
    norm_num [N]
  have hcol : ∀ j : Fin 2, Function.Injective (fun i : Fin 2 ↦ θ i j) := by
    intro j i₁ i₂ h
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (norm_num [θ] at h)
  have hNmem : N ∈ popBox N := mem_popBox_iff.mpr fun _ ↦ le_rfl
  have hNne : N ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [N] at h0
  have hNnotinj : ¬ Function.Injective (weightedRow θ N) := by
    intro hinj
    have heq : weightedRow θ N (0 : Fin 2) = weightedRow θ N (1 : Fin 2) := by
      simp only [weightedRow_apply, Fin.sum_univ_two]
      norm_num [θ, N]
    exact absurd (hinj heq) (by decide)
  refine ⟨2, 2, inferInstance, θ, N, hθpos, hNpos, hcol, ⟨N, hNmem, hNne, hNnotinj⟩, ?_⟩
  have hG :
      normalizingConstant θ N =
        normalizingConstantOne (weightedRow θ N) (totalPop N) +
          ∑ t ∈ (popBox N).erase N,
            ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin 2, ((N j).factorial : ℝ)) *
              (∏ j : Fin 2, (Nat.choose (N j) (t j) : ℝ)) *
              normalizingConstantOne (weightedRow θ t) (totalPop N) := by
    rw [normalizingConstant_eq_polarization θ N, ← Finset.add_sum_erase _ _ hNmem]
    have hcoeff :
        ((-1 : ℝ) ^ (totalPop N - totalPop N) / ∏ j : Fin 2, ((N j).factorial : ℝ)) *
          (∏ j : Fin 2, (Nat.choose (N j) (N j) : ℝ)) = 1 := by
      simp [N, Fin.prod_univ_two]
    rw [hcoeff, one_mul]
  have hE :
      explicit1RHS θ N =
        ∑ t ∈ (popBox N).erase N,
          ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin 2, ((N j).factorial : ℝ)) *
            (∏ j : Fin 2, (Nat.choose (N j) (t j) : ℝ)) *
            ∑ i : Fin 2,
              (∑ j : Fin 2, (t j : ℝ) * θ i j) ^ (totalPop N + 2 - 1) /
                ∏ k ∈ Finset.univ.erase i, ∑ j : Fin 2, (t j : ℝ) * (θ i j - θ k j) := by
    rw [explicit1RHS_def, ← Finset.add_sum_erase _ _ hNmem]
    have hzeroN :
        (∑ i : Fin 2,
          (∑ j : Fin 2, (N j : ℝ) * θ i j) ^ (totalPop N + 2 - 1) /
            ∏ k ∈ Finset.univ.erase i, ∑ j : Fin 2, (N j : ℝ) * (θ i j - θ k j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hden :
          (∏ k ∈ Finset.univ.erase i, ∑ j : Fin 2, (N j : ℝ) * (θ i j - θ k j)) = 0 := by
        fin_cases i
        · have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
          change ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 0,
            ∑ j : Fin 2, (N j : ℝ) * (θ 0 j - θ k j) = 0
          rw [he, Finset.prod_singleton, Fin.sum_univ_two]
          norm_num [θ, N]
        · have he : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
          change ∏ k ∈ (Finset.univ : Finset (Fin 2)).erase 1,
            ∑ j : Fin 2, (N j : ℝ) * (θ 1 j - θ k j) = 0
          rw [he, Finset.prod_singleton, Fin.sum_univ_two]
          norm_num [θ, N]
      rw [hden, div_zero]
    rw [hzeroN, mul_zero, zero_add]
  have hrest_eq :
      (∑ t ∈ (popBox N).erase N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin 2, ((N j).factorial : ℝ)) *
          (∏ j : Fin 2, (Nat.choose (N j) (t j) : ℝ)) *
          normalizingConstantOne (weightedRow θ t) (totalPop N)) =
      ∑ t ∈ (popBox N).erase N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin 2, ((N j).factorial : ℝ)) *
          (∏ j : Fin 2, (Nat.choose (N j) (t j) : ℝ)) *
          ∑ i : Fin 2,
            (∑ j : Fin 2, (t j : ℝ) * θ i j) ^ (totalPop N + 2 - 1) /
              ∏ k ∈ Finset.univ.erase i, ∑ j : Fin 2, (t j : ℝ) * (θ i j - θ k j) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    congr 1
    by_cases ht0 : t = 0
    · subst ht0
      rw [weightedRow_zero, normalizingConstantOne_zero_of_pos hNpos]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp
    · have ht_mem : t ∈ popBox N := Finset.mem_of_mem_erase ht
      have ht_neN : t ≠ N := Finset.ne_of_mem_erase ht
      have ht_inj : Function.Injective (weightedRow θ t) := by
        have ht0le : t 0 ≤ 1 := by simpa [N] using mem_popBox_iff.mp ht_mem 0
        have ht1le : t 1 ≤ 1 := by simpa [N] using mem_popBox_iff.mp ht_mem 1
        have hne_coords : t 0 ≠ t 1 := by
          intro heq
          interval_cases h0 : t 0
          · apply ht0
            ext j; fin_cases j <;> simp [h0, ← heq]
          · apply ht_neN
            ext j; fin_cases j <;> simp [N, h0, ← heq]
        intro i₁ i₂ h
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exfalso
          simp only [weightedRow_apply, Fin.sum_univ_two] at h
          norm_num [θ] at h
          exact hne_coords (by exact_mod_cast (by linarith : (t 0 : ℝ) = (t 1 : ℝ)))
        · exfalso
          simp only [weightedRow_apply, Fin.sum_univ_two] at h
          norm_num [θ] at h
          exact hne_coords (by exact_mod_cast (by linarith : (t 0 : ℝ) = (t 1 : ℝ)))
        · rfl
      rw [normalizingConstantOne_eq_koenigsberg (weightedRow θ t) ht_inj (totalPop N)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [weightedRow_sub_eq_sum, weightedRow_apply]
  have hposN : 0 < normalizingConstantOne (weightedRow θ N) (totalPop N) := by
    rw [normalizingConstantOne_def]
    refine normalizingConstant_pos (fun i j ↦ ?_) _
    rw [oneClassMatrix_apply, weightedRow_apply, Fin.sum_univ_two]
    fin_cases i <;> norm_num [θ, N]
  linarith

/-! ### 3. Confluent Multi-Class Formula (Eq. 10) -/

/-- The Bertozzi–McKenna right-hand side vanishes at the zero parameter vector whenever the
population $M$ is positive. -/
theorem bertozziMcKennaRHS_zero_of_pos {n' : ℕ} (m : Fin n' → ℕ) {M : ℕ} (hM : 0 < M) :
    bertozziMcKennaRHS (0 : Fin n' → ℝ) m M = 0 := by
  rw [bertozziMcKennaRHS_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hle : m j ≤ ∑ l : Fin n', m l :=
    Finset.single_le_sum (fun l _ ↦ Nat.zero_le (m l)) (Finset.mem_univ j)
  have hpos : M + (∑ l : Fin n', m l) - m j ≠ 0 := by omega
  simp [zero_pow hpos]

/-- **Fixed-Row Confluent Multi-Class Formula (division-by-zero-free form)**: if the rows of
$\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$ are partitioned among $n' \ge 1$ representative
rows $\boldsymbol{\theta}_{\mathrm{rep}} \in \mathbb{R}^{n' \times d}$ with positive fiber
multiplicities $m_1, \dots, m_{n'}$, and the weighted representative rows
$\tilde{\boldsymbol{\theta}}_{\mathrm{rep}}(\boldsymbol{t})$ remain pairwise distinct for every
nonzero $\boldsymbol{t} \in \mathrm{popBox}(\boldsymbol{N})$, then
$$G(\boldsymbol{\theta}, \boldsymbol{N}) = \sum_{\boldsymbol{0} < \boldsymbol{t} \le
\boldsymbol{N}} \frac{(-1)^{N - t}}{N_1! \cdots N_d!} \left(\prod_{j=1}^d \binom{N_j}{t_j}\right)
\mathrm{bertozziMcKennaRHS}(\tilde{\boldsymbol{\theta}}_{\mathrm{rep}}(\boldsymbol{t}),
\boldsymbol{m}, N).$$ -/
theorem normalizingConstant_eq_confluentMultiClass_erase_zero {n' n d : ℕ} [NeZero n']
    (θ_rep : Matrix (Fin n') (Fin d) ℝ) (m : Fin n' → ℕ)
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ)
    (hm : ∀ j : Fin n', 0 < m j)
    (hmem : ∀ i : Fin n, ∃ j : Fin n', θ i = θ_rep j)
    (hcard : ∀ j : Fin n', Nat.card {i : Fin n // θ i = θ_rep j} = m j)
    (hN : 0 < totalPop N)
    (hinj : ∀ t ∈ popBox N, t ≠ 0 → Function.Injective (weightedRow θ_rep t)) :
    normalizingConstant θ N =
      ∑ t ∈ (popBox N).erase 0,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          bertozziMcKennaRHS (weightedRow θ_rep t) m (totalPop N) := by
  rw [normalizingConstant_eq_polarization θ N,
    ← Finset.add_sum_erase _ _ (zero_mem_popBox N), weightedRow_zero,
    normalizingConstantOne_zero_of_pos hN, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_ne : t ≠ 0 := Finset.ne_of_mem_erase ht
  have ht_mem : t ∈ popBox N := Finset.mem_of_mem_erase ht
  have ht_inj : Function.Injective (weightedRow θ_rep t) := hinj t ht_mem ht_ne
  congr 1
  refine normalizingConstantOne_eq_bertozziMcKenna (weightedRow θ_rep t) m (weightedRow θ t)
    (totalPop N) ht_inj hm ?_ ?_
  · intro i
    obtain ⟨j, hj⟩ := hmem i
    refine ⟨j, ?_⟩
    simp only [weightedRow_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [congrFun hj s]
  · intro j
    classical
    have hcard' : (Finset.univ.filter fun i : Fin n ↦ θ i = θ_rep j).card = m j := by
      rw [← hcard j, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hcard']
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      obtain ⟨j', hj'⟩ := hmem i
      have hrep : weightedRow θ_rep t j' = weightedRow θ_rep t j := by
        calc
          weightedRow θ_rep t j' = weightedRow θ t i := by
            simp only [weightedRow_apply]
            exact Finset.sum_congr rfl fun s' _ ↦ by rw [congrFun hj' s']
          _ = weightedRow θ_rep t j := hEq
      rw [ht_inj hrep] at hj'
      exact hj'
    · intro hi
      simp only [weightedRow_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [congrFun hi s]

/-- **Fixed-Row Confluent Multi-Class Formula (full box sum)**: under the same hypotheses,
including $\boldsymbol{t} = \boldsymbol{0}$ leaves the sum unchanged since
$\mathrm{bertozziMcKennaRHS}(\boldsymbol{0}, \boldsymbol{m}, N) = 0$ for $N > 0$. -/
theorem normalizingConstant_eq_confluentMultiClass {n' n d : ℕ} [NeZero n']
    (θ_rep : Matrix (Fin n') (Fin d) ℝ) (m : Fin n' → ℕ)
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ)
    (hm : ∀ j : Fin n', 0 < m j)
    (hmem : ∀ i : Fin n, ∃ j : Fin n', θ i = θ_rep j)
    (hcard : ∀ j : Fin n', Nat.card {i : Fin n // θ i = θ_rep j} = m j)
    (hN : 0 < totalPop N)
    (hinj : ∀ t ∈ popBox N, t ≠ 0 → Function.Injective (weightedRow θ_rep t)) :
    normalizingConstant θ N =
      ∑ t ∈ popBox N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          bertozziMcKennaRHS (weightedRow θ_rep t) m (totalPop N) := by
  rw [normalizingConstant_eq_confluentMultiClass_erase_zero θ_rep m θ N hm hmem hcard hN hinj,
    ← Finset.add_sum_erase _ _ (zero_mem_popBox N), weightedRow_zero,
    bertozziMcKennaRHS_zero_of_pos m hN, mul_zero, zero_add]

/-- The finite set of distinct weighted-row values
$\{\sum_{j=1}^d t_j \theta_{ij} \mid i \in \mathrm{Fin}\, n\}$ at multi-index $\boldsymbol{t}$. -/
noncomputable def weightedRowValues {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin d → ℕ) : Finset ℝ :=
  Finset.univ.image (weightedRow θ t)

theorem weightedRowValues_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) :
    weightedRowValues θ t = Finset.univ.image (weightedRow θ t) := by rfl

/-- Enumeration of the distinct weighted-row values in `weightedRowValues θ t`. -/
noncomputable def weightedRowRep {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin d → ℕ) : Fin (weightedRowValues θ t).card → ℝ :=
  fun j ↦ ((weightedRowValues θ t).equivFin.symm j : ℝ)

theorem weightedRowRep_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) :
    weightedRowRep θ t = fun j ↦ ((weightedRowValues θ t).equivFin.symm j : ℝ) := by rfl

/-- Multiplicity of the $j$-th distinct weighted-row value in `weightedRow θ t`. -/
noncomputable def weightedRowMult {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ)
    (t : Fin d → ℕ) : Fin (weightedRowValues θ t).card → ℕ :=
  fun j ↦ (Finset.univ.filter fun i : Fin n ↦ weightedRow θ t i = weightedRowRep θ t j).card

theorem weightedRowMult_def {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) :
    weightedRowMult θ t =
      fun j ↦ (Finset.univ.filter fun i : Fin n ↦ weightedRow θ t i = weightedRowRep θ t j).card :=
  by rfl

/-- The enumeration `weightedRowRep θ t` of distinct weighted-row values is injective. -/
theorem weightedRowRep_injective {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ) :
    Function.Injective (weightedRowRep θ t) := by
  intro j₁ j₂ h
  exact (weightedRowValues θ t).equivFin.symm.injective (Subtype.ext h)

/-- Every distinct weighted-row value occurs with strictly positive multiplicity. -/
theorem weightedRowMult_pos {n d : ℕ} (θ : Matrix (Fin n) (Fin d) ℝ) (t : Fin d → ℕ)
    (j : Fin (weightedRowValues θ t).card) :
    0 < weightedRowMult θ t j := by
  classical
  have hmem : weightedRowRep θ t j ∈ weightedRowValues θ t :=
    ((weightedRowValues θ t).equivFin.symm j).2
  rw [weightedRowValues_def, Finset.mem_image] at hmem
  rcases hmem with ⟨i, _, hi⟩
  rw [weightedRowMult_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- **Unconditional Per-$\boldsymbol{t}$ Confluent Multi-Class Formula**: for ANY $n \ge 1$,
$d \in \mathbb{N}$, ANY coefficient matrix $\boldsymbol{\theta} \in \mathbb{R}^{n \times d}$,
and ANY population vector $\boldsymbol{N} \in \mathbb{N}^d$ (with no distinctness assumption),
grouping the weighted-row values `weightedRow θ t` by their multiplicities at each
$\boldsymbol{t} \in \mathrm{popBox}(\boldsymbol{N})$ yields
$$G(\boldsymbol{\theta}, \boldsymbol{N}) = \sum_{\boldsymbol{0} \le \boldsymbol{t} \le
\boldsymbol{N}} \frac{(-1)^{N - t}}{N_1! \cdots N_d!} \left(\prod_{j=1}^d \binom{N_j}{t_j}\right)
\mathrm{bertozziMcKennaRHS}(\mathrm{weightedRowRep}(\boldsymbol{\theta}, \boldsymbol{t}),
\mathrm{weightedRowMult}(\boldsymbol{\theta}, \boldsymbol{t}), N).$$ -/
theorem normalizingConstant_eq_confluentMultiClass_unconditional {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    normalizingConstant θ N =
      ∑ t ∈ popBox N,
        ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
          (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
          bertozziMcKennaRHS (weightedRowRep θ t) (weightedRowMult θ t) (totalPop N) := by
  classical
  rw [normalizingConstant_eq_polarization θ N]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  have hcard_pos : 0 < (weightedRowValues θ t).card := by
    rw [weightedRowValues_def]
    exact Finset.card_pos.mpr ⟨weightedRow θ t 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have : NeZero (weightedRowValues θ t).card := ⟨hcard_pos.ne'⟩
  refine normalizingConstantOne_eq_bertozziMcKenna (weightedRowRep θ t) (weightedRowMult θ t)
    (weightedRow θ t) (totalPop N) (weightedRowRep_injective θ t) (weightedRowMult_pos θ t)
    ?_ (fun _ ↦ rfl)
  intro i
  have hi : weightedRow θ t i ∈ weightedRowValues θ t := by
    rw [weightedRowValues_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨(weightedRowValues θ t).equivFin ⟨weightedRow θ t i, hi⟩, ?_⟩
  simp [weightedRowRep_def]

/-- Unconditional confluent multi-class formula for the simplex integral
$J(\boldsymbol{\theta}, \boldsymbol{N})$. -/
theorem simplexIntegral_eq_confluentMultiClass_unconditional {n d : ℕ} [NeZero n]
    (θ : Matrix (Fin n) (Fin d) ℝ) (N : Fin d → ℕ) :
    simplexIntegral θ N =
      ((∏ j : Fin d, ((N j).factorial : ℝ)) / (((totalPop N + n - 1).factorial : ℝ))) *
        ∑ t ∈ popBox N,
          ((-1 : ℝ) ^ (totalPop N - totalPop t) / ∏ j : Fin d, ((N j).factorial : ℝ)) *
            (∏ j : Fin d, (Nat.choose (N j) (t j) : ℝ)) *
            bertozziMcKennaRHS (weightedRowRep θ t) (weightedRowMult θ t) (totalPop N) := by
  rw [simplexIntegral_eq_normalizingConstant,
    normalizingConstant_eq_confluentMultiClass_unconditional θ N]

end Papers.arxiv_1704_05867
