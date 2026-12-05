module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehal Shekatkar, Tian An Wong, "Shifts of
   the prime divisor function of Alladi and Erd\H{o}s", arXiv:1710.10875,
   https://arxiv.org/abs/1710.10875. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import PaperLib.NumberTheory.ArithmeticFunction.SquarefullPart
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.NumberTheory.Chebyshev

/-!
# Shifts of the Prime Divisor Function of Alladi and Erdős: Core Definitions

This module defines the shifted prime divisor functions $B_a(n)$ and $\beta_a(n)$ and modulo-$q$
uniform distribution for Shekatkar and Wong, *Shifts of the prime divisor function of Alladi and
Erdős* (`arXiv:1710.10875v1`), reusing the canonical `ArithmeticFunction.sumPrimeFactors`,
`ArithmeticFunction.sumDistinctPrimeFactors`, `Nat.IsSquarefull`, `Nat.squarefullPart`, and
`Nat.squarefreeCofactor` APIs from `PaperLib` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1710_10875.shiftedSumPrimeFactors`,
  `Papers.arxiv_1710_10875.shiftedSumDistinctPrimeFactors`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactorsNat`,
  `Papers.arxiv_1710_10875.shiftedSumDistinctPrimeFactorsNat`: integer- and natural-valued
  shifted prime divisor functions $B_a$ and $\beta_a$ (eq. `(1.1)`).
* `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors`:
  shift-invariance identity $B_a(n) - \beta_a(n) = B(n) - \beta(n)$.
* `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_pow_of_two_le`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_prime_pow`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_mul_eq_add_iff`,
  `Papers.arxiv_1710_10875.not_isAdditive_shiftedSumDistinctPrimeFactors`,
  `Papers.arxiv_1710_10875.shiftedSumDistinctPrimeFactors_zero_mul_of_coprime`: Section 2 power
  and restricted-additivity identities, paired with compiled-source counterexamples
  `Papers.arxiv_1710_10875.sumPrimeFactors_six_sq_ne`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_six_sq_ne`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_one_mul_two`,
  `Papers.arxiv_1710_10875.shiftedSumPrimeFactors_zero_mul_of_prime`, and
  `Papers.arxiv_1710_10875.shiftedSumDistinctPrimeFactors_two_mul_three`.
* `Papers.arxiv_1710_10875.IsUniformlyDistributedMod`,
  `Papers.arxiv_1710_10875.isUniformlyDistributedMod_congr_prime`,
  `Papers.arxiv_1710_10875.isUniformlyDistributedMod_of_weyl`: asymptotic uniform distribution
  modulo $q$, prime-perturbation invariance, and Weyl's criterion on `ZMod q`.

## Source correspondence

* Section 1, Introduction (`AlladiErdos.tex`, eq. `(1.1)`): `shiftedSumPrimeFactors`,
  `shiftedSumDistinctPrimeFactors`, `shiftedSumPrimeFactorsNat`,
  `shiftedSumDistinctPrimeFactorsNat`, `shiftedSumDistinctPrimeFactors_two_mul_three`,
  `not_isAdditive_shiftedSumDistinctPrimeFactors`,
  `shiftedSumDistinctPrimeFactors_zero_mul_of_coprime`.
* Section 2, Shifts (`AlladiErdos.tex`, paragraph 1):
  `shiftedSumPrimeFactors_pow_of_two_le`, `shiftedSumPrimeFactors_prime_pow`,
  `shiftedSumPrimeFactors_mul_eq_add_iff`, `sumPrimeFactors_six_sq_ne`,
  `shiftedSumPrimeFactors_six_sq_ne`, `shiftedSumPrimeFactors_one_mul_two`,
  `shiftedSumPrimeFactors_zero_mul_of_prime`.
* Section 2, Shifts (`AlladiErdos.tex`, distribution): `IsUniformlyDistributedMod`,
  `isUniformlyDistributedMod_iff_tendsto_nat`,
  `isUniformlyDistributedMod_iff_hasAsymptoticDensity`,
  `isUniformlyDistributedMod_congr_prime`, `sum_range_exp_zmod_eq_ite`,
  `isUniformlyDistributedMod_of_weyl_nat`, `isUniformlyDistributedMod_of_weyl`.

## Statement notes

* Section 2, paragraph 1 (`AlladiErdos.tex:121`): the paper writes $B(n^k) = k n$ (and hence
  $B_a(n^k) = k n$ for composite $n$). By complete additivity of $B$, the true identity is
  $B(n^k) = k B(n)$, which equals $k n$ when $n = p$ is prime (`shiftedSumPrimeFactors_prime_pow`),
  whereas for composite $n = 6$ and $k = 2$ one has $B(6^2) = 10 \neq 2 \cdot 6$
  (`sumPrimeFactors_six_sq_ne`, `shiftedSumPrimeFactors_six_sq_ne`). Moreover, the claim that
  $B_a(mn) = B_a(m) + B_a(n)$ if and only if $m, n$ are not prime holds under the standing
  assumptions $a \neq 0$ and $m, n > 1$ (`shiftedSumPrimeFactors_mul_eq_add_iff`), failing at
  $m = 1, n = 2$ (`shiftedSumPrimeFactors_one_mul_two`) and at $a = 0$
  (`shiftedSumPrimeFactors_zero_mul_of_prime`).
* Section 2 (`AlladiErdos.tex:172`): the text writes "$B_0(n)$ and $\beta_a(n)$ are additive",
  meaning $\beta_0(n) = \beta(n)$ (`shiftedSumDistinctPrimeFactors_zero_mul_of_coprime`), whereas
  for every $a \neq 0$ the shifted function $\beta_a$ is not additive on coprime integers
  (`shiftedSumDistinctPrimeFactors_two_mul_three`, `not_isAdditive_shiftedSumDistinctPrimeFactors`).
-/

public section

open ArithmeticFunction Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_1710_10875

/-! ### Shifted Prime Divisor Functions $B_a$ and $\beta_a$ -/

section Shifted

/-- The integer-valued shifted prime divisor function $B_a(n)$: equal to $n + a$ when $n$ is prime
and $B(n)$ otherwise. -/
@[expose] def shiftedSumPrimeFactors (a : ℤ) (n : ℕ) : ℤ :=
  if n.Prime then (n : ℤ) + a else (sumPrimeFactors n : ℤ)

/-- Definitional unfolding of `shiftedSumPrimeFactors`. -/
theorem shiftedSumPrimeFactors_def (a : ℤ) (n : ℕ) :
    shiftedSumPrimeFactors a n = if n.Prime then (n : ℤ) + a else (sumPrimeFactors n : ℤ) := rfl

/-- The integer-valued shifted distinct prime divisor function $\beta_a(n)$: equal to $n + a$ when
$n$ is prime and $\beta(n)$ otherwise. -/
@[expose] def shiftedSumDistinctPrimeFactors (a : ℤ) (n : ℕ) : ℤ :=
  if n.Prime then (n : ℤ) + a else (sumDistinctPrimeFactors n : ℤ)

/-- Definitional unfolding of `shiftedSumDistinctPrimeFactors`. -/
theorem shiftedSumDistinctPrimeFactors_def (a : ℤ) (n : ℕ) :
    shiftedSumDistinctPrimeFactors a n =
      if n.Prime then (n : ℤ) + a else (sumDistinctPrimeFactors n : ℤ) := rfl

/-- The natural-valued shifted prime divisor function $B_a(n)$ for nonnegative shifts
$a \in \mathbb{N}$. -/
@[expose] def shiftedSumPrimeFactorsNat (a n : ℕ) : ℕ :=
  if n.Prime then n + a else sumPrimeFactors n

/-- Definitional unfolding of `shiftedSumPrimeFactorsNat`. -/
theorem shiftedSumPrimeFactorsNat_def (a n : ℕ) :
    shiftedSumPrimeFactorsNat a n = if n.Prime then n + a else sumPrimeFactors n := rfl

/-- The natural-valued shifted distinct prime divisor function $\beta_a(n)$ for nonnegative shifts
$a \in \mathbb{N}$. -/
@[expose] def shiftedSumDistinctPrimeFactorsNat (a n : ℕ) : ℕ :=
  if n.Prime then n + a else sumDistinctPrimeFactors n

/-- Definitional unfolding of `shiftedSumDistinctPrimeFactorsNat`. -/
theorem shiftedSumDistinctPrimeFactorsNat_def (a n : ℕ) :
    shiftedSumDistinctPrimeFactorsNat a n =
      if n.Prime then n + a else sumDistinctPrimeFactors n := rfl

@[simp, grind =] theorem shiftedSumPrimeFactors_zero (a : ℤ) :
    shiftedSumPrimeFactors a 0 = 0 := by simp [shiftedSumPrimeFactors_def, Nat.not_prime_zero]

@[simp, grind =] theorem shiftedSumPrimeFactors_one (a : ℤ) :
    shiftedSumPrimeFactors a 1 = 0 := by simp [shiftedSumPrimeFactors_def, Nat.not_prime_one]

@[simp, grind =] theorem shiftedSumPrimeFactors_apply_prime (a : ℤ) {p : ℕ} (hp : p.Prime) :
    shiftedSumPrimeFactors a p = (p : ℤ) + a := by
  rw [shiftedSumPrimeFactors_def, ite_eq_left hp]

@[simp, grind =] theorem shiftedSumPrimeFactors_of_not_prime (a : ℤ) {n : ℕ} (hnp : ¬ n.Prime) :
    shiftedSumPrimeFactors a n = (sumPrimeFactors n : ℤ) := by
  rw [shiftedSumPrimeFactors_def, ite_eq_right hnp]

@[simp, grind =] theorem shiftedSumPrimeFactors_zero_left (n : ℕ) :
    shiftedSumPrimeFactors 0 n = (sumPrimeFactors n : ℤ) := by
  rw [shiftedSumPrimeFactors_def]; split_ifs with hp <;> simp [hp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactors_zero (a : ℤ) :
    shiftedSumDistinctPrimeFactors a 0 = 0 := by
  simp [shiftedSumDistinctPrimeFactors_def, Nat.not_prime_zero]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactors_one (a : ℤ) :
    shiftedSumDistinctPrimeFactors a 1 = 0 := by
  simp [shiftedSumDistinctPrimeFactors_def, Nat.not_prime_one]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactors_apply_prime (a : ℤ) {p : ℕ} (hp : p.Prime) :
    shiftedSumDistinctPrimeFactors a p = (p : ℤ) + a := by
  rw [shiftedSumDistinctPrimeFactors_def, ite_eq_left hp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactors_of_not_prime (a : ℤ) {n : ℕ}
    (hnp : ¬ n.Prime) : shiftedSumDistinctPrimeFactors a n = (sumDistinctPrimeFactors n : ℤ) := by
  rw [shiftedSumDistinctPrimeFactors_def, ite_eq_right hnp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactors_zero_left (n : ℕ) :
    shiftedSumDistinctPrimeFactors 0 n = (sumDistinctPrimeFactors n : ℤ) := by
  rw [shiftedSumDistinctPrimeFactors_def]; split_ifs with hp <;> simp [hp]

@[simp, grind =] theorem shiftedSumPrimeFactorsNat_zero (a : ℕ) :
    shiftedSumPrimeFactorsNat a 0 = 0 := by
  simp [shiftedSumPrimeFactorsNat_def, Nat.not_prime_zero]

@[simp, grind =] theorem shiftedSumPrimeFactorsNat_one (a : ℕ) :
    shiftedSumPrimeFactorsNat a 1 = 0 := by
  simp [shiftedSumPrimeFactorsNat_def, Nat.not_prime_one]

@[simp, grind =] theorem shiftedSumPrimeFactorsNat_apply_prime (a : ℕ) {p : ℕ} (hp : p.Prime) :
    shiftedSumPrimeFactorsNat a p = p + a := by
  rw [shiftedSumPrimeFactorsNat_def, ite_eq_left hp]

@[simp, grind =] theorem shiftedSumPrimeFactorsNat_of_not_prime (a : ℕ) {n : ℕ} (hnp : ¬ n.Prime) :
    shiftedSumPrimeFactorsNat a n = sumPrimeFactors n := by
  rw [shiftedSumPrimeFactorsNat_def, ite_eq_right hnp]

@[simp, grind =] theorem shiftedSumPrimeFactorsNat_zero_left (n : ℕ) :
    shiftedSumPrimeFactorsNat 0 n = sumPrimeFactors n := by
  rw [shiftedSumPrimeFactorsNat_def]; split_ifs with hp <;> simp [hp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactorsNat_zero (a : ℕ) :
    shiftedSumDistinctPrimeFactorsNat a 0 = 0 := by
  simp [shiftedSumDistinctPrimeFactorsNat_def, Nat.not_prime_zero]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactorsNat_one (a : ℕ) :
    shiftedSumDistinctPrimeFactorsNat a 1 = 0 := by
  simp [shiftedSumDistinctPrimeFactorsNat_def, Nat.not_prime_one]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactorsNat_apply_prime (a : ℕ) {p : ℕ}
    (hp : p.Prime) : shiftedSumDistinctPrimeFactorsNat a p = p + a := by
  rw [shiftedSumDistinctPrimeFactorsNat_def, ite_eq_left hp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactorsNat_of_not_prime (a : ℕ) {n : ℕ}
    (hnp : ¬ n.Prime) : shiftedSumDistinctPrimeFactorsNat a n = sumDistinctPrimeFactors n := by
  rw [shiftedSumDistinctPrimeFactorsNat_def, ite_eq_right hnp]

@[simp, grind =] theorem shiftedSumDistinctPrimeFactorsNat_zero_left (n : ℕ) :
    shiftedSumDistinctPrimeFactorsNat 0 n = sumDistinctPrimeFactors n := by
  rw [shiftedSumDistinctPrimeFactorsNat_def]; split_ifs with hp <;> simp [hp]

/-- Integer cast bridge `(shiftedSumPrimeFactorsNat a n : ℤ) = shiftedSumPrimeFactors (a : ℤ) n`. -/
@[simp, grind =] theorem coe_shiftedSumPrimeFactorsNat (a n : ℕ) :
    (shiftedSumPrimeFactorsNat a n : ℤ) = shiftedSumPrimeFactors (a : ℤ) n := by
  rw [shiftedSumPrimeFactorsNat_def, shiftedSumPrimeFactors_def]; split_ifs <;> simp

/-- Integer cast bridge
`(shiftedSumDistinctPrimeFactorsNat a n : ℤ) = shiftedSumDistinctPrimeFactors (a : ℤ) n`. -/
@[simp, grind =] theorem coe_shiftedSumDistinctPrimeFactorsNat (a n : ℕ) :
    (shiftedSumDistinctPrimeFactorsNat a n : ℤ) = shiftedSumDistinctPrimeFactors (a : ℤ) n := by
  rw [shiftedSumDistinctPrimeFactorsNat_def, shiftedSumDistinctPrimeFactors_def]; split_ifs <;> simp

/-- Shift cancellation `B_a(n) - β_a(n) = B(n) - β(n)` over `ℤ`. -/
@[simp, grind =] theorem shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors (a : ℤ) (n : ℕ) :
    shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n =
      (sumPrimeFactors n : ℤ) - (sumDistinctPrimeFactors n : ℤ) := by
  rw [shiftedSumPrimeFactors_def, shiftedSumDistinctPrimeFactors_def]
  split_ifs with hp <;> simp [hp]

/-- Shift cancellation `B_a(n) - β_a(n) = B(n) - β(n)` over `ℕ`. -/
@[simp, grind =]
theorem shiftedSumPrimeFactorsNat_sub_shiftedSumDistinctPrimeFactorsNat (a n : ℕ) :
    shiftedSumPrimeFactorsNat a n - shiftedSumDistinctPrimeFactorsNat a n =
      sumPrimeFactors n - sumDistinctPrimeFactors n := by
  rw [shiftedSumPrimeFactorsNat_def, shiftedSumDistinctPrimeFactorsNat_def]
  split_ifs with hp <;> simp [hp]

/-- Decomposition `B_a(n) = B(n) + a` at primes and `B(n)` at non-primes. -/
theorem shiftedSumPrimeFactors_eq_add_ite (a : ℤ) (n : ℕ) :
    shiftedSumPrimeFactors a n = (sumPrimeFactors n : ℤ) + if n.Prime then a else 0 := by
  rw [shiftedSumPrimeFactors_def]; split_ifs with hp <;> simp [hp]

/-- Decomposition `β_a(n) = β(n) + a` at primes and `β(n)` at non-primes. -/
theorem shiftedSumDistinctPrimeFactors_eq_add_ite (a : ℤ) (n : ℕ) :
    shiftedSumDistinctPrimeFactors a n =
      (sumDistinctPrimeFactors n : ℤ) + if n.Prime then a else 0 := by
  rw [shiftedSumDistinctPrimeFactors_def]; split_ifs with hp <;> simp [hp]

/-! ### Section 2 Basic Observations and Counterexamples -/

private lemma not_prime_pow_of_two_le (n : ℕ) {k : ℕ} (hk : 2 ≤ k) : ¬ (n ^ k).Prime := by
  rcases le_or_gt n 1 with hn1 | hn2
  · interval_cases n
    · rw [zero_pow (by omega)]; exact Nat.not_prime_zero
    · rw [one_pow]; exact Nat.not_prime_one
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [_root_.pow_succ]
    exact Nat.not_prime_mul (Nat.one_lt_pow (by omega) hn2).ne' hn2.ne'

/-- For every `n : ℕ` and exponent `k ≥ 2`, `n ^ k` is non-prime and hence
`B_a(n ^ k) = k * B(n)`. -/
theorem shiftedSumPrimeFactors_pow_of_two_le (a : ℤ) (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    shiftedSumPrimeFactors a (n ^ k) = (k : ℤ) * (sumPrimeFactors n : ℤ) := by
  rw [shiftedSumPrimeFactors_of_not_prime a (not_prime_pow_of_two_le n hk),
    sumPrimeFactors_pow, Nat.cast_mul]

/-- For a prime `p` and exponent `k ≥ 2`, `B_a(p ^ k) = k * p`. -/
theorem shiftedSumPrimeFactors_prime_pow (a : ℤ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    shiftedSumPrimeFactors a (p ^ k) = (k : ℤ) * (p : ℤ) := by
  rw [shiftedSumPrimeFactors_pow_of_two_le a p hk, sumPrimeFactors_apply_prime hp]

/-- Natural-valued prime-power formula: for prime `p` and `k ≥ 2`, `B_a(p ^ k) = k * p`. -/
theorem shiftedSumPrimeFactorsNat_prime_pow (a : ℕ) {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    shiftedSumPrimeFactorsNat a (p ^ k) = k * p := by
  rw [shiftedSumPrimeFactorsNat_of_not_prime a (not_prime_pow_of_two_le p hk),
    sumPrimeFactors_apply_prime_pow hp]

/-- Restricted additivity of `B_a`: for `a ≠ 0` and integers `m, n > 1`,
`B_a(m * n) = B_a(m) + B_a(n)` holds if and only if neither `m` nor `n` is prime. -/
theorem shiftedSumPrimeFactors_mul_eq_add_iff {a : ℤ} {m n : ℕ}
    (ha : a ≠ 0) (hm : 1 < m) (hn : 1 < n) :
    shiftedSumPrimeFactors a (m * n) =
      shiftedSumPrimeFactors a m + shiftedSumPrimeFactors a n ↔ ¬ m.Prime ∧ ¬ n.Prime := by
  have hmn_np : ¬ (m * n).Prime := Nat.not_prime_mul hm.ne' hn.ne'
  rw [shiftedSumPrimeFactors_of_not_prime a hmn_np, sumPrimeFactors_mul (by omega) (by omega),
    Nat.cast_add, shiftedSumPrimeFactors_eq_add_ite a m, shiftedSumPrimeFactors_eq_add_ite a n]
  by_cases hmp : m.Prime <;> by_cases hnp : n.Prime <;> simp [hmp, hnp] <;> omega

/-- Counterexample to $B(n^k) = k n$ for composite $n$: at $n = 6$ and $k = 2$,
$B(6^2) = 10 \neq 2 \cdot 6$. -/
theorem sumPrimeFactors_six_sq_ne : sumPrimeFactors (6 ^ 2) ≠ 2 * 6 := by
  have h6 : sumPrimeFactors 6 = 5 := by
    have hmul : (6 : ℕ) = 2 * 3 := rfl
    rw [hmul, sumPrimeFactors_mul (by decide) (by decide),
      sumPrimeFactors_apply_prime Nat.prime_two, sumPrimeFactors_apply_prime Nat.prime_three]
  rw [sumPrimeFactors_pow, h6]; decide

/-- Counterexample to $B_a(n^k) = k n$ for composite $n$: for every shift $a \in \mathbb{Z}$,
$B_a(6^2) = 10 \neq 2 \cdot 6$. -/
theorem shiftedSumPrimeFactors_six_sq_ne (a : ℤ) :
    shiftedSumPrimeFactors a (6 ^ 2) ≠ 2 * 6 := by
  rw [shiftedSumPrimeFactors_of_not_prime a (by decide)]
  exact_mod_cast sumPrimeFactors_six_sq_ne

/-- Counterexample showing that $m, n > 1$ is needed in
`shiftedSumPrimeFactors_mul_eq_add_iff`: at $m = 1$ and prime $n = 2$,
$B_a(1 \cdot 2) = B_a(1) + B_a(2)$ for every $a \in \mathbb{Z}$. -/
theorem shiftedSumPrimeFactors_one_mul_two (a : ℤ) :
    shiftedSumPrimeFactors a (1 * 2) =
      shiftedSumPrimeFactors a 1 + shiftedSumPrimeFactors a 2 ∧ Nat.Prime 2 :=
  ⟨by simp, Nat.prime_two⟩

/-- Explicit coprime counterexample to additivity of `β_a` when `a ≠ 0` (`AlladiErdos.tex:172`):
`2` and `3` are coprime, yet `β_a(2 * 3) = 5 ≠ (2 + a) + (3 + a) = β_a(2) + β_a(3)`. -/
theorem shiftedSumDistinctPrimeFactors_two_mul_three {a : ℤ} (ha : a ≠ 0) :
    Nat.Coprime 2 3 ∧
      shiftedSumDistinctPrimeFactors a (2 * 3) ≠
        shiftedSumDistinctPrimeFactors a 2 + shiftedSumDistinctPrimeFactors a 3 := by
  refine ⟨by decide, ?_⟩
  have h6 : sumDistinctPrimeFactors 6 = 5 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl,
      sumDistinctPrimeFactors_mul_of_coprime (by decide : Nat.Coprime 2 3),
      sumDistinctPrimeFactors_apply_prime Nat.prime_two,
      sumDistinctPrimeFactors_apply_prime Nat.prime_three]
  rw [shiftedSumDistinctPrimeFactors_of_not_prime a (by decide : ¬ (2 * 3).Prime),
    show 2 * 3 = 6 by rfl, h6,
    shiftedSumDistinctPrimeFactors_apply_prime a Nat.prime_two,
    shiftedSumDistinctPrimeFactors_apply_prime a Nat.prime_three]
  omega

/-- For every `a ≠ 0`, `shiftedSumDistinctPrimeFactors a` is not additive on coprime integers. -/
theorem not_isAdditive_shiftedSumDistinctPrimeFactors {a : ℤ} (ha : a ≠ 0) :
    ¬ (∀ m n : ℕ, m.Coprime n →
      shiftedSumDistinctPrimeFactors a (m * n) =
        shiftedSumDistinctPrimeFactors a m + shiftedSumDistinctPrimeFactors a n) := by
  intro h
  obtain ⟨hcop, hne⟩ := shiftedSumDistinctPrimeFactors_two_mul_three ha
  exact hne (h 2 3 hcop)

/-- For `a = 0`, `shiftedSumDistinctPrimeFactors 0` equals `(sumDistinctPrimeFactors · : ℤ)` and is
additive on coprime integers (`AlladiErdos.tex:172`). -/
theorem shiftedSumDistinctPrimeFactors_zero_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    shiftedSumDistinctPrimeFactors 0 (m * n) =
      shiftedSumDistinctPrimeFactors 0 m + shiftedSumDistinctPrimeFactors 0 n := by
  simp only [shiftedSumDistinctPrimeFactors_zero_left]
  exact_mod_cast sumDistinctPrimeFactors_mul_of_coprime hmn

/-- Sharpness counterexample showing `a ≠ 0` is necessary in
`shiftedSumPrimeFactors_mul_eq_add_iff`: at `a = 0`, `m = 2`, and `n = 3`, both factors are
prime yet `B_0(2 * 3) = B_0(2) + B_0(3)`. -/
theorem shiftedSumPrimeFactors_zero_mul_of_prime :
    shiftedSumPrimeFactors 0 (2 * 3) =
      shiftedSumPrimeFactors 0 2 + shiftedSumPrimeFactors 0 3 ∧
      Nat.Prime 2 ∧ Nat.Prime 3 := by
  refine ⟨?_, Nat.prime_two, Nat.prime_three⟩
  simp only [shiftedSumPrimeFactors_zero_left]
  exact_mod_cast sumPrimeFactors_mul (by decide) (by decide)

end Shifted

/-! ### Uniform Distribution Modulo `q` and Weyl's Criterion -/

section UniformDistribution

/-- An integer-valued sequence `f : ℕ → ℤ` is *uniformly distributed modulo `q`* if every residue
class `r : ZMod q` has asymptotic natural density `1 / q` on `[1, x]`. -/
@[expose] def IsUniformlyDistributedMod (f : ℕ → ℤ) (q : ℕ) : Prop :=
  ∀ r : ZMod q,
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (f n : ZMod q) = r)).card : ℝ) / x)
      Filter.atTop (nhds (1 / (q : ℝ)))

/-- Definitional unfolding of `IsUniformlyDistributedMod`. -/
theorem isUniformlyDistributedMod_def (f : ℕ → ℤ) (q : ℕ) :
    IsUniformlyDistributedMod f q =
      ∀ r : ZMod q,
        Filter.Tendsto
          (fun x : ℝ ↦
            (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ (f n : ZMod q) = r)).card : ℝ) / x)
          Filter.atTop (nhds (1 / (q : ℝ))) := rfl

private lemma tendsto_natFloor_div_self :
    Filter.Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ ↦ 1 - 1 / x) (h := fun _ : ℝ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · have hinv : Filter.Tendsto (fun x : ℝ ↦ 1 / x) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.congr fun x ↦ (one_div x).symm
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [one_sub_div hx0.ne']
    exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor x).le hx0.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    exact (div_le_one hx0).mpr (Nat.floor_le hx0.le)

private lemma tendsto_natFloor_atTop :
    Filter.Tendsto (fun x : ℝ ↦ ⌊x⌋₊) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun N ↦ by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
    exact Nat.le_floor hx

/-- Equivalence between `IsUniformlyDistributedMod` along real cutoffs `x → ∞` and along integer
cutoffs `N → ∞`. -/
theorem isUniformlyDistributedMod_iff_tendsto_nat {f : ℕ → ℤ} {q : ℕ} :
    IsUniformlyDistributedMod f q ↔
      ∀ r : ZMod q,
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (1 / (q : ℝ))) := by
  rw [isUniformlyDistributedMod_def]
  refine forall_congr' fun r ↦ ⟨fun hx ↦ ?_, fun hN ↦ ?_⟩
  · refine (hx.comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
    simp only [Function.comp_apply, Nat.floor_natCast]
  · have hcomp := (hN.comp tendsto_natFloor_atTop).mul tendsto_natFloor_div_self
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    simp only [Function.comp_apply]
    rw [div_mul_div_cancel₀ hfl_pos.ne']

/-- Equivalence between `IsUniformlyDistributedMod f q` and asymptotic natural density `1 / q`
(`ProbabilityTheory.HasAsymptoticDensity`) for every residue class `r : ZMod q`. -/
theorem isUniformlyDistributedMod_iff_hasAsymptoticDensity {f : ℕ → ℤ} {q : ℕ} :
    IsUniformlyDistributedMod f q ↔
      ∀ r : ZMod q,
        ProbabilityTheory.HasAsymptoticDensity {n : ℕ | (f n : ZMod q) = r} (1 / (q : ℝ)) := by
  rw [isUniformlyDistributedMod_iff_tendsto_nat]
  refine forall_congr' fun r ↦ ?_
  rw [ProbabilityTheory.hasAsymptoticDensity_iff]
  set B : Set ℕ := {n : ℕ | (f n : ZMod q) = r}
  let u : ℕ → ℝ := fun N ↦
    (((Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)).card : ℝ) / (N : ℝ)
  let v : ℕ → ℝ := ProbabilityTheory.natInitialDensity B
  have hdiff : Filter.Tendsto (fun N : ℕ ↦ v N - u N) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_ge_atTop 1] with N hN
    classical
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    dsimp only [u, v]
    rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_eq_card_filter]
    set Sr := (Finset.range N).filter (· ∈ B)
    set Si := (Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)
    have hsub1 : Sr ⊆ insert 0 Si := fun n hn ↦ by
      simp only [Sr, Si, mem_filter, mem_range, mem_insert, mem_Icc, B, Set.mem_ofPred_eq] at hn ⊢
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
    have hsub2 : Si ⊆ insert N Sr := fun n hn ↦ by
      simp only [Sr, Si, mem_filter, mem_range, mem_insert, mem_Icc, B, Set.mem_ofPred_eq] at hn ⊢
      rcases eq_or_lt_of_le hn.1.2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hn.2⟩
    have hcard_diff : |(Sr.card : ℝ) - (Si.card : ℝ)| ≤ 1 := by
      have h1 : (Sr.card : ℝ) ≤ (Si.card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
      have h2 : (Si.card : ℝ) ≤ (Sr.card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hcard_diff hNpos.le
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · exact (by simpa only [add_zero] using hu.add hdiff :
      Filter.Tendsto (fun N ↦ u N + (v N - u N)) Filter.atTop _).congr fun N ↦ by ring
  · exact (by simpa only [sub_zero] using hv.sub hdiff :
      Filter.Tendsto (fun N ↦ v N - (v N - u N)) Filter.atTop _).congr fun N ↦ by ring

private lemma tendsto_primeCounting_div_atTop :
    Filter.Tendsto (fun N : ℕ ↦ (Nat.primeCounting N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun N : ℕ ↦ 2 * Real.log 4 / Real.log (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsqrt : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.sqrt (N : ℝ))
      Filter.atTop (nhds 0) := by
    have h_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]; intro B
      rcases le_or_gt B 0 with hB | hB
      · filter_upwards with N; exact hB.trans (Real.sqrt_nonneg _)
      · obtain ⟨M, hM⟩ := exists_nat_ge (B ^ 2)
        filter_upwards [eventually_ge_atTop M] with N hN
        calc B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB.le).symm
          _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hM
          _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hN)
    exact (tendsto_inv_atTop_zero.comp h_atTop).congr fun N ↦ (one_div _).symm
  have hsum : Filter.Tendsto
      (fun N : ℕ ↦ 2 * Real.log 4 / Real.log (N : ℝ) + 1 / Real.sqrt (N : ℝ))
      Filter.atTop (nhds 0) := by simpa only [add_zero] using hlog.add hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards with N; positivity
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN1
    have hpi := Chebyshev.pi_le_log4_mul_div hN1
    rw [Nat.floor_natCast] at hpi
    calc
      (Nat.primeCounting N : ℝ) / (N : ℝ)
          ≤ (Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) +
              Real.sqrt (N : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hpi hN0.le
      _ = 2 * Real.log 4 / Real.log (N : ℝ) + Real.sqrt (N : ℝ) / (N : ℝ) := by
            rw [add_div, Real.log_sqrt hN0.le]
            field_simp [hN0.ne', (Real.log_pos hN1).ne']
      _ = 2 * Real.log 4 / Real.log (N : ℝ) + 1 / Real.sqrt (N : ℝ) := by
            congr 1
            have hsq_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN0
            rw [div_eq_div_iff hN0.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hN0.le]

private lemma card_filter_le_add_primeCounting {u v : ℕ → ℤ} {q : ℕ}
    (huv : ∀ n : ℕ, ¬ n.Prime → u n = v n) (r : ZMod q) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n ↦ (v n : ZMod q) = r)).card ≤
      ((Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)).card + Nat.primeCounting N := by
  set Sv := (Finset.Icc 1 N).filter (fun n ↦ (v n : ZMod q) = r)
  set Su := (Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)
  have hsub : Sv \ Su ⊆ Nat.primesLE N := fun n hn ↦ by
    rw [Finset.mem_sdiff, mem_filter, mem_filter] at hn
    rw [Nat.primesLE_eq_filter_Icc_one, mem_filter]
    refine ⟨hn.1.1, ?_⟩
    by_contra hnp
    exact hn.2 ⟨hn.1.1, by rw [huv n hnp, hn.1.2]⟩
  have hunion : Sv ⊆ Su ∪ (Sv \ Su) := fun x hx ↦ by
    by_cases hxu : x ∈ Su <;> simp [Finset.mem_union, hx, hxu]
  calc Sv.card ≤ (Su ∪ (Sv \ Su)).card := card_le_card hunion
    _ ≤ Su.card + (Sv \ Su).card := card_union_le _ _
    _ ≤ Su.card + (Nat.primesLE N).card := Nat.add_le_add_left (card_le_card hsub) _
    _ = Su.card + Nat.primeCounting N := by rw [Nat.primesLE_card_eq_primeCounting]

/-- Modifying a sequence `f` only at primes does not alter `IsUniformlyDistributedMod f q`, since
`π(N) / N → 0` by Chebyshev's upper bound. -/
theorem isUniformlyDistributedMod_congr_prime {f g : ℕ → ℤ} {q : ℕ}
    (hfg : ∀ n : ℕ, ¬ n.Prime → f n = g n) :
    IsUniformlyDistributedMod f q ↔ IsUniformlyDistributedMod g q := by
  have haux : ∀ {u v : ℕ → ℤ}, (∀ n : ℕ, ¬ n.Prime → u n = v n) →
      IsUniformlyDistributedMod u q → IsUniformlyDistributedMod v q := fun {u v} huv hu ↦ by
    rw [isUniformlyDistributedMod_iff_tendsto_nat] at hu ⊢
    intro r
    let diff : ℕ → ℝ := fun N ↦
      ((((Finset.Icc 1 N).filter (fun n ↦ (v n : ZMod q) = r)).card : ℝ) -
        (((Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)).card : ℝ)) / (N : ℝ)
    have hdiff_abs : Filter.Tendsto (fun N : ℕ ↦ |diff N|) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_) tendsto_primeCounting_div_atTop
      dsimp only [diff]
      have hN0 : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      rw [abs_div, hN0]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
      have h1 : (((Finset.Icc 1 N).filter (fun n ↦ (v n : ZMod q) = r)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)).card : ℝ) +
            (Nat.primeCounting N : ℝ) := by
        exact_mod_cast card_filter_le_add_primeCounting huv r N
      have h2 : (((Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ (v n : ZMod q) = r)).card : ℝ) +
            (Nat.primeCounting N : ℝ) := by
        exact_mod_cast card_filter_le_add_primeCounting (fun n hn ↦ (huv n hn).symm) r N
      rw [abs_le]; constructor <;> linarith
    have hdiff : Filter.Tendsto diff Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_abs
    have hadd : Filter.Tendsto
        (fun N : ℕ ↦
          (((Finset.Icc 1 N).filter (fun n ↦ (u n : ZMod q) = r)).card : ℝ) / (N : ℝ) + diff N)
        Filter.atTop (nhds (1 / (q : ℝ))) := by simpa only [add_zero] using (hu r).add hdiff
    refine hadd.congr fun N ↦ ?_
    dsimp only [diff]; ring
  exact ⟨haux hfg, haux fun n hn ↦ (hfg n hn).symm⟩

/-- Finite additive-character orthogonality on `ZMod q` (`1 ≤ q`):
$$\sum_{k = 0}^{q - 1} \exp\!\left(\frac{2\pi i\, k (x - r.\mathrm{val})}{q}\right)
  = \begin{cases} q & \text{if } (x : \mathrm{ZMod}\,q) = r, \\ 0 & \text{otherwise.} \end{cases}$$
-/
theorem sum_range_exp_zmod_eq_ite {q : ℕ} (hq : 1 ≤ q) (x : ℤ) (r : ZMod q) :
    ∑ k ∈ Finset.range q,
        Complex.exp
          (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (x - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) =
      if (x : ZMod q) = r then (q : ℂ) else 0 := by
  have hne_q : NeZero q := ⟨by omega⟩
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set m : ℤ := x - (r.val : ℤ)
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ))
  have hpow : ∀ k : ℕ,
      Complex.exp (2 * ↑Real.pi * Complex.I * (((k : ℤ) * m : ℤ) : ℂ) / (q : ℂ)) = ζ ^ k := by
    intro k; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hdvd_iff : (x : ZMod q) = r ↔ (q : ℤ) ∣ m := by
    have hr : ((r.val : ℤ) : ZMod q) = r := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hr, sub_eq_zero]
  by_cases hxr : (x : ZMod q) = r
  · rw [ite_eq_left hxr]
    obtain ⟨t, ht⟩ := hdvd_iff.mp hxr
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      have harg : 2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ) =
          (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by rw [ht]; push_cast; field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right hxr]
    have hndvd : ¬ ((q : ℤ) ∣ m) := mt hdvd_iff.mpr hxr
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rcases Complex.exp_eq_one_iff.mp h1 with ⟨t, ht⟩
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hmul : 2 * ↑Real.pi * Complex.I * (m : ℂ) =
          2 * ↑Real.pi * Complex.I * ((q : ℂ) * (t : ℂ)) := by
        have := (div_eq_iff hqC).mp ht; linear_combination this
      have hmZ : m = (q : ℤ) * t := by exact_mod_cast mul_left_cancel₀ h2pi hmul
      exact hndvd ⟨t, hmZ⟩
    have hζq : ζ ^ q = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (q : ℂ)) =
          (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp [hqC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζq, sub_self, zero_div]

private lemma tendsto_finset_sum_zero {ι α : Type*} {s : Finset ι} {l : Filter α}
    {F : ι → α → ℂ} (hF : ∀ i ∈ s, Filter.Tendsto (F i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, F i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hF i (mem_insert_self i s)
    have h2 := ih fun j hj ↦ hF j (mem_insert_of_mem hj)
    have hadd : Filter.Tendsto (fun a ↦ F i a + ∑ j ∈ s, F j a) l (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    exact hadd.congr fun a ↦ (sum_insert hi).symm

/-- Weyl's criterion on `ZMod q` (`1 ≤ q`) along integer cutoffs `N → ∞`: if all nontrivial
exponential sums `N⁻¹ ∑_{1 ≤ n ≤ N} exp(2πi k f(n) / q)` (`1 ≤ k < q`) tend to `0`, then `f` is
uniformly distributed modulo `q`. -/
theorem isUniformlyDistributedMod_of_weyl_nat {f : ℕ → ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hweyl : ∀ k : ℕ, 1 ≤ k → k < q →
      Filter.Tendsto
        (fun N : ℕ ↦
          (∑ n ∈ Finset.Icc 1 N,
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (f n : ℂ) / (q : ℂ))) / (N : ℂ))
        Filter.atTop (nhds 0)) :
    IsUniformlyDistributedMod f q := by
  rw [isUniformlyDistributedMod_iff_tendsto_nat]; intro r
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c : ℕ → ℂ := fun k ↦
    Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) * (r.val : ℂ) / (q : ℂ)))
  let W : ℕ → ℕ → ℂ := fun k N ↦
    (∑ n ∈ Finset.Icc 1 N,
      Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (f n : ℂ) / (q : ℂ))) / (N : ℂ)
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q, c k * W k N)
      Filter.atTop (nhds 0) := by
    have hsum := tendsto_finset_sum_zero (s := Finset.Ico 1 q) fun k hk ↦ by
      simpa only [mul_zero] using (hweyl k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).const_mul (c k)
    simpa only [mul_zero] using hsum.const_mul (1 / (q : ℂ))
  have hC : Filter.Tendsto
      (fun N : ℕ ↦
        ((((Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)).card : ℝ) / (N : ℝ) : ℂ))
      Filter.atTop (nhds ((1 / (q : ℝ) : ℝ) : ℂ)) := by
    have hlim : Filter.Tendsto
        (fun N : ℕ ↦ (1 / (q : ℂ)) + (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q, c k * W k N)
        Filter.atTop (nhds ((1 / (q : ℝ) : ℝ) : ℂ)) := by
      convert (by simpa only [add_zero] using tendsto_const_nhds.add htail :
        Filter.Tendsto _ Filter.atTop (nhds (1 / (q : ℂ)))) using 2
      push_cast; rfl
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpt : ∀ n : ℕ, (if (f n : ZMod q) = r then (1 : ℂ) else 0) =
        (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, Complex.exp
          (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) := by
      intro n; rw [sum_range_exp_zmod_eq_ite hq (f n) r]; split_ifs <;> simp [hqC]
    have hcard : ((((Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)).card : ℕ) : ℂ) =
        (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, ∑ n ∈ Finset.Icc 1 N, Complex.exp
          (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) := by
      calc ((((Finset.Icc 1 N).filter (fun n ↦ (f n : ZMod q) = r)).card : ℕ) : ℂ)
          = ∑ n ∈ Finset.Icc 1 N, (if (f n : ZMod q) = r then (1 : ℂ) else 0) := by rw [sum_boole]
        _ = ∑ n ∈ Finset.Icc 1 N, (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, Complex.exp
              (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) :=
            sum_congr rfl fun n _ ↦ hpt n
        _ = (1 / (q : ℂ)) * ∑ k ∈ Finset.range q, ∑ n ∈ Finset.Icc 1 N, Complex.exp
              (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) := by
            rw [← mul_sum, sum_comm]
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hk0 : ∑ n ∈ Finset.Icc 1 N, Complex.exp
        (2 * ↑Real.pi * Complex.I * ((((0 : ℕ) : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ)) =
        (N : ℂ) := by simp [Nat.card_Icc]
    have hsplit : ∀ k : ℕ, (∑ n ∈ Finset.Icc 1 N, Complex.exp
        (2 * ↑Real.pi * Complex.I * (((k : ℤ) * (f n - (r.val : ℤ)) : ℤ) : ℂ) / (q : ℂ))) /
        (N : ℂ) = c k * W k N := by
      intro k; dsimp only [c, W]; rw [← mul_div_assoc, mul_sum]; congr 1
      refine sum_congr rfl fun n _ ↦ ?_
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    push_cast
    rw [hcard, hrange, sum_insert (by simp : (0 : ℕ) ∉ Finset.Ico 1 q), hk0, mul_add, add_div,
      mul_div_assoc, div_self hNC, mul_one, mul_div_assoc, sum_div]
    congr 2; exact sum_congr rfl fun k _ ↦ (hsplit k).symm
  exact (Complex.continuous_re.continuousAt.tendsto.comp hC).congr fun N ↦ by simp

/-- Weyl's criterion on `ZMod q` (`1 ≤ q`) along real cutoffs `x → ∞`: if every nontrivial character
average `x⁻¹ ∑_{1 ≤ n ≤ ⌊x⌋₊} exp(2πi k f(n) / q)` (`1 ≤ k < q`) tends to `0`, then `f` is
uniformly distributed modulo `q`. -/
theorem isUniformlyDistributedMod_of_weyl {f : ℕ → ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hweyl : ∀ k : ℕ, 1 ≤ k → k < q →
      Filter.Tendsto
        (fun x : ℝ ↦
          (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (f n : ℂ) / (q : ℂ))) / (x : ℂ))
        Filter.atTop (nhds 0)) :
    IsUniformlyDistributedMod f q := by
  refine isUniformlyDistributedMod_of_weyl_nat hq fun k hk1 hkq ↦ ?_
  refine ((hweyl k hk1 hkq).comp tendsto_natCast_atTop_atTop).congr fun N ↦ ?_
  simp only [Function.comp_apply, Nat.floor_natCast, Complex.ofReal_natCast]

end UniformDistribution

end Papers.arxiv_1710_10875
