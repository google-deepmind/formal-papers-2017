module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rainville Double-Series Rearrangement and Even-Support Cauchy Products

This module formalizes Rainville's double-series rearrangement identity (Rainville, *Special
Functions*, Lemma 11, Eq. (7)) via an explicit bijection between `ℕ × ℕ` and
`Σ n : ℕ, Fin (n / 2 + 1)`, together with a counterexample to the literal RHS index typo in the
source preprint and the corresponding formal power series Cauchy product formulas when one or both
factors have vanishing odd-degree coefficients.

## Main declarations

- `Papers.arxiv_1701_02158.rainvilleEquiv`: explicit bijection
  `ℕ × ℕ ≃ Σ n : ℕ, Fin (n / 2 + 1)` sending `(n, k)` to `⟨n + 2 * k, ⟨k, _⟩⟩` and
  `⟨n, k⟩` to `(n - 2 * k, k)`.
- `Papers.arxiv_1701_02158.hasSum_rainville_rearrangement`: `HasSum` form of Rainville's
  rearrangement.
- `Papers.arxiv_1701_02158.tsum_rainville_rearrangement'`: double-series rearrangement in any
  `T3` topological commutative monoid given joint and rowwise summability.
- `Papers.arxiv_1701_02158.tsum_rainville_rearrangement`: double-series identity
  `∑' n, ∑' k, A n k = ∑' n, ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k` under joint
  summability in a complete Hausdorff uniform commutative group.
- `Papers.arxiv_1701_02158.tsum_rainville_rearrangement_swap`: swapped-argument form
  `∑' n, ∑' k, A k n = ∑' n, ∑ k ∈ Finset.range (n / 2 + 1), A k (n - 2 * k)`.
- `Papers.arxiv_1701_02158.tsum_rainville_geometric_example`: concrete witness on `ℝ` with
  `A n k = (1 / 2) ^ n * (1 / 4) ^ k`, evaluating both sides to `8 / 3`.
- `Papers.arxiv_1701_02158.not_lemmaRainville_literal`: counterexample refuting the literal RHS
  `A(n, n - 2k)` printed in the source statement.
- `Papers.arxiv_1701_02158.coeff_mul_of_odd_eq_zero`,
  `Papers.arxiv_1701_02158.coeff_even_mul_of_odd_eq_zero`,
  `Papers.arxiv_1701_02158.coeff_odd_mul_of_odd_eq_zero`,
  `Papers.arxiv_1701_02158.coeff_odd_mul_of_both_odd_eq_zero`:
  formal power series Cauchy product coefficient formulas when odd coefficients vanish.

## Source correspondence

- Lemma 1 (`arXiv:1701.02158v1`, Section 2, lines 343–350):
  repaired double-series rearrangement `tsum_rainville_rearrangement` /
  `tsum_rainville_rearrangement_swap`, counterexample `not_lemmaRainville_literal`, and formal
  power series analogue `coeff_mul_of_odd_eq_zero`.

## Formalization notes

- In Lemma 1, the compiled TeX writes `A(n, n - 2k)` on the right-hand side instead
  of `A(n - 2k, k)` (or `A(k, n - 2k)` when the left-hand side sums `A(k, n)`), and omits a
  summability hypothesis justifying the rearrangement of the infinite double series. Both the
  repaired identity (with `Summable (Function.uncurry A)`) and an explicit finitely supported
  counterexample to the printed RHS are proved below.
-/

public section

namespace Papers.arxiv_1701_02158

open scoped PowerSeries

/-- Explicit Rainville index bijection between `ℕ × ℕ` and `Σ n : ℕ, Fin (n / 2 + 1)`, sending
`(n, k)` to `⟨n + 2 * k, ⟨k, _⟩⟩` with inverse `⟨n, k⟩ ↦ (n - 2 * k, k)`. -/
def rainvilleEquiv : ℕ × ℕ ≃ Σ n : ℕ, Fin (n / 2 + 1) where
  toFun p := ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩
  invFun q := (q.1 - 2 * q.2.1, q.2.1)
  left_inv := by
    rintro ⟨n, k⟩
    exact Prod.ext (by dsimp; omega) rfl
  right_inv := by
    rintro ⟨n, ⟨k, hk⟩⟩
    refine Sigma.ext (by dsimp; omega) ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).2 rfl

/-- Unfolding identity for `rainvilleEquiv`. -/
theorem rainvilleEquiv_def :
    rainvilleEquiv =
      { toFun := fun p ↦ ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩
        invFun := fun q ↦ (q.1 - 2 * q.2.1, q.2.1)
        left_inv := by
          rintro ⟨n, k⟩
          exact Prod.ext (by dsimp; omega) rfl
        right_inv := by
          rintro ⟨n, ⟨k, hk⟩⟩
          refine Sigma.ext (by dsimp; omega) ?_
          exact (Fin.heq_ext_iff (by dsimp; omega)).2 rfl } := (rfl)

@[simp, grind =]
lemma rainvilleEquiv_apply (p : ℕ × ℕ) :
    rainvilleEquiv p = ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩ := (rfl)

@[simp, grind =]
lemma rainvilleEquiv_symm_apply (q : Σ n : ℕ, Fin (n / 2 + 1)) :
    rainvilleEquiv.symm q = (q.1 - 2 * q.2.1, q.2.1) := (rfl)

section DoubleSeries

/-- `HasSum` version of Rainville's double-series rearrangement: if `Function.uncurry A` has
unconditional sum `s`, then the grouped finite sums
`n ↦ ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k` also have sum `s`. -/
theorem hasSum_rainville_rearrangement {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [RegularSpace E] {A : ℕ → ℕ → E} {s : E}
    (hA : HasSum (Function.uncurry A) s) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k) s := by
  have hsigma : HasSum (fun q : Σ n : ℕ, Fin (n / 2 + 1) ↦ A (q.1 - 2 * q.2.1) q.2.1) s := by
    simpa [Function.comp_def, Function.uncurry_apply_pair] using
      (rainvilleEquiv.symm.hasSum_iff (f := Function.uncurry A) (a := s)).2 hA
  refine hsigma.sigma fun n ↦ ?_
  have hfin := hasSum_fintype (fun k : Fin (n / 2 + 1) ↦ A (n - 2 * k.1) k.1)
  rwa [Fin.sum_univ_eq_sum_range (fun k ↦ A (n - 2 * k) k)] at hfin

/-- Rainville's double-series rearrangement in a `T3` topological commutative monoid with continuous
addition, assuming both joint summability of `Function.uncurry A` and summability of each row
`A n`. -/
theorem tsum_rainville_rearrangement' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] [T3Space E] {A : ℕ → ℕ → E}
    (hA : Summable (Function.uncurry A)) (hrow : ∀ n : ℕ, Summable (A n)) :
    (∑' n : ℕ, ∑' k : ℕ, A n k) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k := by
  have hprod : (∑' p : ℕ × ℕ, Function.uncurry A p) = ∑' n : ℕ, ∑' k : ℕ, A n k :=
    hA.tsum_prod' hrow
  have hrain : (∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k) =
      ∑' p : ℕ × ℕ, Function.uncurry A p :=
    (hasSum_rainville_rearrangement hA.hasSum).tsum_eq
  rw [← hprod, hrain]

/-- Rainville's double-series rearrangement: for any jointly summable double sequence
`A : ℕ → ℕ → E` in a complete Hausdorff uniform commutative topological group,
`∑' n, ∑' k, A n k = ∑' n, ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k`. -/
theorem tsum_rainville_rearrangement {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] {A : ℕ → ℕ → E}
    (hA : Summable (Function.uncurry A)) :
    (∑' n : ℕ, ∑' k : ℕ, A n k) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A (n - 2 * k) k :=
  tsum_rainville_rearrangement' hA hA.prod_factor

/-- Swapped-argument form of Rainville's double-series rearrangement: for any jointly summable
double sequence `A : ℕ → ℕ → E` in a complete Hausdorff uniform commutative topological group,
`∑' n, ∑' k, A k n = ∑' n, ∑ k ∈ Finset.range (n / 2 + 1), A k (n - 2 * k)`. -/
theorem tsum_rainville_rearrangement_swap {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] {A : ℕ → ℕ → E}
    (hA : Summable (Function.uncurry A)) :
    (∑' n : ℕ, ∑' k : ℕ, A k n) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A k (n - 2 * k) := by
  have hswap : Summable (Function.uncurry fun n k ↦ A k n) := by
    simpa [Function.uncurry_def] using hA.prod_symm
  exact tsum_rainville_rearrangement hswap

/-- Concrete non-vacuity witness for `tsum_rainville_rearrangement` on `ℝ`: for
`A n k = (1 / 2) ^ n * (1 / 4) ^ k`, both sides of the rearrangement equal `8 / 3`. -/
theorem tsum_rainville_geometric_example :
    (∑' n : ℕ, ∑' k : ℕ, (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ k) = (8 / 3 : ℝ) ∧
      (∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1),
        (1 / 2 : ℝ) ^ (n - 2 * k) * (1 / 4 : ℝ) ^ k) = (8 / 3 : ℝ) := by
  have h1 : Summable (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) _)] using
      summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : Summable (fun k : ℕ ↦ ‖(1 / 4 : ℝ) ^ k‖) := by
    simpa [Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4) _)] using
      summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
  have hA : Summable (Function.uncurry fun n k : ℕ ↦ (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ k) :=
    summable_mul_of_summable_norm h1 h2
  have hlhs : (∑' n : ℕ, ∑' k : ℕ, (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ k) = (8 / 3 : ℝ) := by
    have hmul : ∀ n : ℕ,
        (∑' k : ℕ, (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ k) = (1 / 2 : ℝ) ^ n * (4 / 3 : ℝ) := by
      intro n
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
      norm_num
    simp_rw [hmul]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    norm_num
  refine ⟨hlhs, ?_⟩
  rw [← tsum_rainville_rearrangement hA, hlhs]

/-- Counterexample to the literal RHS `A(n, n - 2k)` printed in the source statement:
the finitely supported sequence `A n k = if n = 0 ∧ k = 1 then 1 else 0` is jointly summable,
has left-hand side `1`, and has literal right-hand side `0`. -/
theorem not_lemmaRainville_literal :
    ∃ A : ℕ → ℕ → ℝ, Summable (Function.uncurry A) ∧
      (∑' n : ℕ, ∑' k : ℕ, A n k) ≠
        ∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k) := by
  let A : ℕ → ℕ → ℝ := fun n k ↦ if n = 0 ∧ k = 1 then 1 else 0
  refine ⟨A, ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := {(0, 1)}) ?_
    rintro ⟨n, k⟩ hp
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and] at hp
    simp only [A, Function.uncurry_apply_pair, ite_eq_right_iff]
    rintro ⟨rfl, rfl⟩
    exact False.elim (hp rfl rfl)
  · have hlhs : (∑' n : ℕ, ∑' k : ℕ, A n k) = 1 := by
      have hinner : ∀ n : ℕ, (∑' k : ℕ, A n k) = if n = 0 then 1 else 0 := by
        intro n
        by_cases hn : n = 0
        · subst hn
          simp [A]
        · simp [A, hn]
      simp_rw [hinner]
      simp
    have hrhs : (∑' n : ℕ, ∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) = 0 := by
      have hterm : ∀ n : ℕ, (∑ k ∈ Finset.range (n / 2 + 1), A n (n - 2 * k)) = 0 := by
        intro n
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [A, ite_eq_right_iff]
        rintro ⟨rfl, hsub⟩
        omega
      simp_rw [hterm]
      simp
    rw [hlhs, hrhs]
    norm_num

end DoubleSeries

section FormalPowerSeries

/-- Cauchy product coefficient formula when the left factor has vanishing odd-degree coefficients:
for `f, g : R⟦X⟧` with `PowerSeries.coeff (2 * m + 1) f = 0` for all `m`, the `n`-th coefficient
of `f * g` equals
`∑ j ∈ Finset.range (n / 2 + 1), PowerSeries.coeff (2 * j) f * PowerSeries.coeff (n - 2 * j) g`. -/
theorem coeff_mul_of_odd_eq_zero {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (hodd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) f = 0) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        PowerSeries.coeff (2 * j) f * PowerSeries.coeff (n - 2 * j) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g) n]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun i ↦ i % 2 = 0)]
  have hodd_sum :
      ∑ i ∈ (Finset.range (n + 1)).filter (fun i ↦ ¬ i % 2 = 0),
        PowerSeries.coeff i f * PowerSeries.coeff (n - i) g = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_filter] at hi
    have hi_eq : i = 2 * (i / 2) + 1 := by omega
    rw [hi_eq, hodd (i / 2), zero_mul]
  rw [hodd_sum, add_zero]
  symm
  refine Finset.sum_nbij' (fun j ↦ 2 * j) (fun i ↦ i / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_filter] at hi
    omega
  · intro j _
    rfl

/-- Even-degree specialization of `coeff_mul_of_odd_eq_zero`: when
`PowerSeries.coeff (2 * k + 1) f = 0` for all `k`, `PowerSeries.coeff (2 * m) (f * g)` equals
`∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (2 * j) f * PowerSeries.coeff (2 * m - 2 * j) g`. -/
theorem coeff_even_mul_of_odd_eq_zero {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (hodd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) f = 0) (m : ℕ) :
    PowerSeries.coeff (2 * m) (f * g) =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (2 * j) f * PowerSeries.coeff (2 * m - 2 * j) g := by
  simpa [show 2 * m / 2 = m by omega] using coeff_mul_of_odd_eq_zero (g := g) hodd (2 * m)

/-- Odd-degree specialization of `coeff_mul_of_odd_eq_zero`: when
`PowerSeries.coeff (2 * k + 1) f = 0` for all `k`, `PowerSeries.coeff (2 * m + 1) (f * g)` equals
`∑ j ∈ Finset.range (m + 1),
  PowerSeries.coeff (2 * j) f * PowerSeries.coeff (2 * m + 1 - 2 * j) g`. -/
theorem coeff_odd_mul_of_odd_eq_zero {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (hodd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) f = 0) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (f * g) =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (2 * j) f * PowerSeries.coeff (2 * m + 1 - 2 * j) g := by
  simpa [show (2 * m + 1) / 2 = m by omega] using
    coeff_mul_of_odd_eq_zero (g := g) hodd (2 * m + 1)

/-- If both `f` and `g` have vanishing odd-degree coefficients, then every odd-degree coefficient
of `f * g` vanishes. -/
theorem coeff_odd_mul_of_both_odd_eq_zero {R : Type*} [Semiring R] {f g : R⟦X⟧}
    (hf : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) f = 0)
    (hg : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) g = 0) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (f * g) = 0 := by
  rw [coeff_odd_mul_of_odd_eq_zero hf m]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hsub : 2 * m + 1 - 2 * j = 2 * (m - j) + 1 := by omega
  rw [hsub, hg (m - j), mul_zero]

end FormalPowerSeries

end Papers.arxiv_1701_02158
