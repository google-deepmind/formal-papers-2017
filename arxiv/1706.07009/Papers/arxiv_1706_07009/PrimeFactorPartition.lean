module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zelinsky, "An improvement of an
   inequality of Ochem and Rao concerning odd perfect numbers", arXiv:1706.07009 (v3),
   https://arxiv.org/abs/1706.07009. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_07009.CyclotomicPrimes
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddPrimeFactor
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Prime-Factor Partition and Multiplicity Inequalities for Odd Perfect Numbers

Formalization under standard Lean axioms of the prime-factor partition, Euler-decomposition
bridges, greatest-prime-factor injectivity bounds, divisibility and multiplicity inequalities,
and $3$-divisibility case splits for odd perfect numbers from Joshua Zelinsky's *An improvement of
an inequality of Ochem and Rao concerning odd perfect numbers* (`arXiv:1706.07009v3`), together
with a concrete witness on $29645 = 5 \cdot 7^2 \cdot 11^2$.

## Main declarations

- Partition and multiplicity definitions: `exactSqPrimes`, `exactSqProd`, `higherPowPrimes`,
  `higherPowProd`, `splitPrimes`, `splitProd`, `modSplitPrimes`, `modSplitProd`,
  `threeMultiplicity`, `higherPowMultiplicity`, with `_def` lemmas, `@[simp]` evaluations at $0$
  and $1$, `cardDistinctFactors_*Prod` identities, and product decompositions.
- Euler decomposition bridges: `eulerSpecialPrime_eq_of_eq_prime_pow_mul_sq`,
  `mem_exactSqPrimes_iff_of_eq_prime_pow_mul_sq`,
  `mem_higherPowPrimes_iff_of_eq_prime_pow_mul_sq`,
  `two_mul_cardDistinctFactors_sub_one_le_cardFactors`.
- Partition and counting identities: `modSplitPrimes_one_one_eq_empty`,
  `one_le_specialExponent`, `card_exactSqPrimes_eq`, `card_splitPrimes_two_eq`,
  `card_splitPrimes_three_eq`,
  `specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_eq`,
  `specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_le`.
- Greatest-prime-factor injectivity bounds:
  `card_splitPrimes_one_add_modSplitPrimes_two_two_le`, `card_splitPrimes_one_le`.
- Divisibility and multiplicity inequalities:
  `card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity`,
  `card_splitPrimes_one_add_two_mul_two_two_add_three_mul_three_two_le`,
  `four_mul_card_higherPowPrimes_le_higherPowMultiplicity`.
- Case split on $3 \mid N$: `threeMultiplicity_eq_zero_of_not_three_dvd`,
  `card_modSplitPrimes_two_one_eq_zero_of_not_three_dvd`,
  `card_modSplitPrimes_three_one_eq_zero_of_not_three_dvd`,
  `cardDistinctFactors_eq_of_odd_perfect_not_three_dvd`,
  `two_le_threeMultiplicity_of_odd_perfect_three_dvd`,
  `cardDistinctFactors_eq_of_odd_perfect_three_dvd`.
- Concrete witness: `primeFactorPartition_witness_29645` and component lemmas on $29645$.

## Source correspondence

- `main.tex` (`arXiv:1706.07009v3`), Section 2, Equations (5)–(9): `exactSqPrimes`,
  `exactSqProd`, `higherPowPrimes`, `higherPowProd`, `splitPrimes`, `splitProd`, `modSplitPrimes`,
  `modSplitProd`, `threeMultiplicity`, `higherPowMultiplicity`,
  `two_mul_cardDistinctFactors_sub_one_le_cardFactors`, `modSplitPrimes_one_one_eq_empty`,
  `one_le_specialExponent`, `card_exactSqPrimes_eq`, `card_splitPrimes_two_eq`,
  `card_splitPrimes_three_eq`, and
  `specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_le`.
- `main.tex` (`arXiv:1706.07009v3`), Section 2, Lemma 4 (`\label{ts1s2}`, Equations (10)–(11)):
  `card_splitPrimes_one_add_modSplitPrimes_two_two_le` and `card_splitPrimes_one_le`.
- `main.tex` (`arXiv:1706.07009v3`), Section 2, Equations (12)–(16) (`\label{3lower}`,
  `\label{sbruteupper}`, `\label{4tf4}`, `\label{omegabreakdownwithout3}`,
  `\label{omegabreakdownwith3}`):
  `card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity`,
  `card_splitPrimes_one_add_two_mul_two_two_add_three_mul_three_two_le`,
  `four_mul_card_higherPowPrimes_le_higherPowMultiplicity`,
  `cardDistinctFactors_eq_of_odd_perfect_not_three_dvd`,
  `two_le_threeMultiplicity_of_odd_perfect_three_dvd`, and
  `cardDistinctFactors_eq_of_odd_perfect_three_dvd`.
-/

@[expose] public section

namespace Papers.arxiv_1706_07009

open Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.omega ArithmeticFunction.Omega

section PartitionDefinitions

/-- The set of prime factors $p \ne 3$ of $N$ distinct from `N.eulerSpecialPrime` whose
exponent in $N$ equals $2$. -/
def exactSqPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun p ↦ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ N.factorization p = 2

/-- Definitional unfolding of `exactSqPrimes`. -/
theorem exactSqPrimes_def (N : ℕ) : exactSqPrimes N =
    N.primeFactors.filter fun p ↦ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ N.factorization p = 2 := rfl

/-- `exactSqPrimes 0 = ∅`. -/
@[simp] theorem exactSqPrimes_zero : exactSqPrimes 0 = ∅ := by simp [exactSqPrimes]
/-- `exactSqPrimes 1 = ∅`. -/
@[simp] theorem exactSqPrimes_one : exactSqPrimes 1 = ∅ := by simp [exactSqPrimes]

/-- Membership characterization for `exactSqPrimes N`. -/
theorem mem_exactSqPrimes {N p : ℕ} :
    p ∈ exactSqPrimes N ↔
      p ∈ N.primeFactors ∧ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ N.factorization p = 2 := by
  simp [exactSqPrimes]

/-- The product of all primes in `exactSqPrimes N`. -/
def exactSqProd (N : ℕ) : ℕ := ∏ p ∈ exactSqPrimes N, p

/-- Definitional unfolding of `exactSqProd`. -/
theorem exactSqProd_def (N : ℕ) : exactSqProd N = ∏ p ∈ exactSqPrimes N, p := rfl

/-- `exactSqProd 0 = 1`. -/
@[simp] theorem exactSqProd_zero : exactSqProd 0 = 1 := by simp [exactSqProd]
/-- `exactSqProd 1 = 1`. -/
@[simp] theorem exactSqProd_one : exactSqProd 1 = 1 := by simp [exactSqProd]

/-- The set of prime factors $p \ne 3$ of $N$ distinct from `N.eulerSpecialPrime` whose
exponent in $N$ is at least $4$. -/
def higherPowPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter fun p ↦ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ 4 ≤ N.factorization p

/-- Definitional unfolding of `higherPowPrimes`. -/
theorem higherPowPrimes_def (N : ℕ) : higherPowPrimes N =
    N.primeFactors.filter fun p ↦ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ 4 ≤ N.factorization p := rfl

/-- `higherPowPrimes 0 = ∅`. -/
@[simp] theorem higherPowPrimes_zero : higherPowPrimes 0 = ∅ := by simp [higherPowPrimes]
/-- `higherPowPrimes 1 = ∅`. -/
@[simp] theorem higherPowPrimes_one : higherPowPrimes 1 = ∅ := by simp [higherPowPrimes]

/-- Membership characterization for `higherPowPrimes N`. -/
theorem mem_higherPowPrimes {N p : ℕ} :
    p ∈ higherPowPrimes N ↔
      p ∈ N.primeFactors ∧ p ≠ 3 ∧ p ≠ N.eulerSpecialPrime ∧ 4 ≤ N.factorization p := by
  simp [higherPowPrimes]

/-- The product of all primes in `higherPowPrimes N`. -/
def higherPowProd (N : ℕ) : ℕ := ∏ p ∈ higherPowPrimes N, p

/-- Definitional unfolding of `higherPowProd`. -/
theorem higherPowProd_def (N : ℕ) : higherPowProd N = ∏ p ∈ higherPowPrimes N, p := rfl

/-- `higherPowProd 0 = 1`. -/
@[simp] theorem higherPowProd_zero : higherPowProd 0 = 1 := by simp [higherPowProd]
/-- `higherPowProd 1 = 1`. -/
@[simp] theorem higherPowProd_one : higherPowProd 1 = 1 := by simp [higherPowProd]

/-- The subset of `exactSqPrimes N` classified by $\Omega(\sigma_1(p^2))$: $i = 1$ selects
$\Omega(\sigma_1(p^2)) = 1$, $i = 2$ selects $\Omega(\sigma_1(p^2)) = 2$, $i = 3$ selects
$3 \le \Omega(\sigma_1(p^2))$, and all other indices return $\emptyset$. -/
def splitPrimes (N i : ℕ) : Finset ℕ :=
  if i = 1 then (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 1
  else if i = 2 then (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 2
  else if i = 3 then (exactSqPrimes N).filter fun p ↦ 3 ≤ Ω (σ 1 (p ^ 2))
  else ∅

/-- Definitional unfolding of `splitPrimes`. -/
theorem splitPrimes_def (N i : ℕ) : splitPrimes N i =
    if i = 1 then (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 1
    else if i = 2 then (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 2
    else if i = 3 then (exactSqPrimes N).filter fun p ↦ 3 ≤ Ω (σ 1 (p ^ 2))
    else ∅ := rfl

/-- `splitPrimes 0 i = ∅`. -/
@[simp] theorem splitPrimes_zero (i : ℕ) : splitPrimes 0 i = ∅ := by simp [splitPrimes]
/-- `splitPrimes 1 i = ∅`. -/
@[simp] theorem splitPrimes_one (i : ℕ) : splitPrimes 1 i = ∅ := by simp [splitPrimes]

/-- The product of all primes in `splitPrimes N i`. -/
def splitProd (N i : ℕ) : ℕ := ∏ p ∈ splitPrimes N i, p

/-- Definitional unfolding of `splitProd`. -/
theorem splitProd_def (N i : ℕ) : splitProd N i = ∏ p ∈ splitPrimes N i, p := rfl

/-- `splitProd 0 i = 1`. -/
@[simp] theorem splitProd_zero (i : ℕ) : splitProd 0 i = 1 := by simp [splitProd]
/-- `splitProd 1 i = 1`. -/
@[simp] theorem splitProd_one (i : ℕ) : splitProd 1 i = 1 := by simp [splitProd]

/-- The subset of primes in `splitPrimes N i` satisfying $p \equiv j \pmod{3}$. -/
def modSplitPrimes (N i j : ℕ) : Finset ℕ := (splitPrimes N i).filter fun p ↦ p % 3 = j

/-- Definitional unfolding of `modSplitPrimes`. -/
theorem modSplitPrimes_def (N i j : ℕ) :
    modSplitPrimes N i j = (splitPrimes N i).filter fun p ↦ p % 3 = j := rfl

/-- `modSplitPrimes 0 i j = ∅`. -/
@[simp] theorem modSplitPrimes_zero (i j : ℕ) : modSplitPrimes 0 i j = ∅ := by simp [modSplitPrimes]
/-- `modSplitPrimes 1 i j = ∅`. -/
@[simp] theorem modSplitPrimes_one (i j : ℕ) : modSplitPrimes 1 i j = ∅ := by simp [modSplitPrimes]

/-- The product of all primes in `modSplitPrimes N i j`. -/
def modSplitProd (N i j : ℕ) : ℕ := ∏ p ∈ modSplitPrimes N i j, p

/-- Definitional unfolding of `modSplitProd`. -/
theorem modSplitProd_def (N i j : ℕ) :
    modSplitProd N i j = ∏ p ∈ modSplitPrimes N i j, p := rfl

/-- `modSplitProd 0 i j = 1`. -/
@[simp] theorem modSplitProd_zero (i j : ℕ) : modSplitProd 0 i j = 1 := by simp [modSplitProd]
/-- `modSplitProd 1 i j = 1`. -/
@[simp] theorem modSplitProd_one (i j : ℕ) : modSplitProd 1 i j = 1 := by simp [modSplitProd]

/-- The $3$-adic valuation $v_3(N)$ of $N$. -/
def threeMultiplicity (N : ℕ) : ℕ := N.factorization 3

/-- Definitional unfolding of `threeMultiplicity`. -/
theorem threeMultiplicity_def (N : ℕ) : threeMultiplicity N = N.factorization 3 := rfl

/-- `threeMultiplicity 0 = 0`. -/
@[simp] theorem threeMultiplicity_zero : threeMultiplicity 0 = 0 := by simp [threeMultiplicity]
/-- `threeMultiplicity 1 = 0`. -/
@[simp] theorem threeMultiplicity_one : threeMultiplicity 1 = 0 := by simp [threeMultiplicity]

/-- The total multiplicity $\sum_{p \in \mathrm{higherPowPrimes}(N)} v_p(N)$ of prime factors of
$N$ distinct from $3$ and `N.eulerSpecialPrime` appearing to at least the fourth power. -/
def higherPowMultiplicity (N : ℕ) : ℕ := ∑ p ∈ higherPowPrimes N, N.factorization p

/-- Definitional unfolding of `higherPowMultiplicity`. -/
theorem higherPowMultiplicity_def (N : ℕ) :
    higherPowMultiplicity N = ∑ p ∈ higherPowPrimes N, N.factorization p := rfl

/-- `higherPowMultiplicity 0 = 0`. -/
@[simp] theorem higherPowMultiplicity_zero :
    higherPowMultiplicity 0 = 0 := by simp [higherPowMultiplicity]
/-- `higherPowMultiplicity 1 = 0`. -/
@[simp] theorem higherPowMultiplicity_one :
    higherPowMultiplicity 1 = 0 := by simp [higherPowMultiplicity]

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p ^ 2 + p + 1 := by
  simp [ArithmeticFunction.sigma_one_apply_prime_pow hp, Finset.sum_range_succ]; ring

private lemma sigma_one_sq_gt_one {p : ℕ} (hp : p.Prime) : 1 < σ 1 (p ^ 2) :=
  (sigma_one_prime_sq hp).symm ▸ by have := hp.two_le; nlinarith

private lemma splitPrimes_one_eq (N : ℕ) :
    splitPrimes N 1 = (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 1 := by simp [splitPrimes]
private lemma splitPrimes_two_eq (N : ℕ) :
    splitPrimes N 2 = (exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) = 2 := by simp [splitPrimes]
private lemma splitPrimes_three_eq (N : ℕ) :
    splitPrimes N 3 = (exactSqPrimes N).filter fun p ↦ 3 ≤ Ω (σ 1 (p ^ 2)) := by simp [splitPrimes]

private lemma splitPrimes_subset_exactSqPrimes (N i : ℕ) : splitPrimes N i ⊆ exactSqPrimes N := by
  rw [splitPrimes]; split_ifs <;> simp [Finset.filter_subset]

private lemma modSplitPrimes_subset_splitPrimes (N i j : ℕ) :
    modSplitPrimes N i j ⊆ splitPrimes N i := Finset.filter_subset _ _

private lemma cardDistinctFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ω (∏ p ∈ S, p) = S.card := by
  rw [ArithmeticFunction.cardDistinctFactors_prod]
  · exact (Finset.sum_congr rfl fun p hp ↦
      ArithmeticFunction.cardDistinctFactors_apply_prime (hS p hp)).trans (by simp)
  · exact fun p hp q hq hpq ↦ (hS p hp).coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq (hS p hp) (hS q hq)).mp hd)

/-- The number of distinct prime factors of `exactSqProd N` equals `(exactSqPrimes N).card`. -/
theorem cardDistinctFactors_exactSqProd (N : ℕ) : ω (exactSqProd N) = (exactSqPrimes N).card :=
  cardDistinctFactors_prod_of_primes fun _ hp ↦
    Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp).1

/-- The number of distinct prime factors of `higherPowProd N` equals
`(higherPowPrimes N).card`. -/
theorem cardDistinctFactors_higherPowProd (N : ℕ) :
    ω (higherPowProd N) = (higherPowPrimes N).card :=
  cardDistinctFactors_prod_of_primes fun _ hp ↦
    Nat.prime_of_mem_primeFactors (mem_higherPowPrimes.mp hp).1

/-- The number of distinct prime factors of `splitProd N i` equals `(splitPrimes N i).card`. -/
theorem cardDistinctFactors_splitProd (N i : ℕ) : ω (splitProd N i) = (splitPrimes N i).card :=
  cardDistinctFactors_prod_of_primes fun _ hp ↦
    Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp (splitPrimes_subset_exactSqPrimes N i hp)).1

/-- The number of distinct prime factors of `modSplitProd N i j` equals
`(modSplitPrimes N i j).card`. -/
theorem cardDistinctFactors_modSplitProd (N i j : ℕ) :
    ω (modSplitProd N i j) = (modSplitPrimes N i j).card :=
  cardDistinctFactors_prod_of_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors
    (mem_exactSqPrimes.mp
      (splitPrimes_subset_exactSqPrimes N i (modSplitPrimes_subset_splitPrimes N i j hp))).1

private lemma splitPrimes_partition_eq (N : ℕ) :
    splitPrimes N 1 =
      ((exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) ≤ 2).filter
        (fun p ↦ Ω (σ 1 (p ^ 2)) = 1) ∧
    splitPrimes N 2 =
      ((exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) ≤ 2).filter
        (fun p ↦ ¬ Ω (σ 1 (p ^ 2)) = 1) ∧
    splitPrimes N 3 = (exactSqPrimes N).filter (fun p ↦ ¬ Ω (σ 1 (p ^ 2)) ≤ 2) := by
  rw [splitPrimes_one_eq, splitPrimes_two_eq, splitPrimes_three_eq]; refine ⟨?_, ?_, ?_⟩
  · ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, by omega⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩⟩
  · ext p; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, h2⟩ ↦ ⟨⟨hp, by omega⟩, by omega⟩, fun ⟨⟨hp, hle⟩, hne⟩ ↦ ?_⟩
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      (sigma_one_sq_gt_one (Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp).1))
    exact ⟨hp, by omega⟩
  · ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨a, by omega⟩, fun ⟨a, b⟩ ↦ ⟨a, by omega⟩⟩

/-- Product decomposition `exactSqProd N = splitProd N 1 * splitProd N 2 * splitProd N 3`. -/
theorem exactSqProd_eq_mul_splitProd (N : ℕ) :
    exactSqProd N = splitProd N 1 * splitProd N 2 * splitProd N 3 := by
  obtain ⟨hs1, hs2, hs3⟩ := splitPrimes_partition_eq N
  rw [exactSqProd, splitProd, splitProd, splitProd, hs1, hs2, hs3,
    Finset.prod_filter_mul_prod_filter_not, Finset.prod_filter_mul_prod_filter_not]

private lemma mod_three_eq_one_or_two_of_mem_exactSqPrimes {N p : ℕ} (hp : p ∈ exactSqPrimes N) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  obtain ⟨hp_mem, hp3, _, _⟩ := mem_exactSqPrimes.mp hp
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hmod0 : p % 3 ≠ 0 := fun h0 ↦ by
    rcases hp_pr.eq_one_or_self_of_dvd 3 ⟨p / 3, by omega⟩ with h1 | h3 <;> omega
  omega

private lemma modSplitPrimes_two_eq_filter_not (N i : ℕ) :
    modSplitPrimes N i 2 = (splitPrimes N i).filter fun p ↦ ¬ p % 3 = 1 :=
  Finset.ext fun p ↦ ⟨fun h ↦ let ⟨hp, hp2⟩ := Finset.mem_filter.mp h
      Finset.mem_filter.mpr ⟨hp, by omega⟩,
    fun h ↦ let ⟨hp, hp1⟩ := Finset.mem_filter.mp h
      Finset.mem_filter.mpr ⟨hp, (mod_three_eq_one_or_two_of_mem_exactSqPrimes
        (splitPrimes_subset_exactSqPrimes N i hp)).resolve_left hp1⟩⟩

/-- Product decomposition `splitProd N i = modSplitProd N i 1 * modSplitProd N i 2`. -/
theorem splitProd_eq_mul_modSplitProd (N i : ℕ) :
    splitProd N i = modSplitProd N i 1 * modSplitProd N i 2 := by
  rw [splitProd, modSplitProd, modSplitProd, modSplitPrimes,
    modSplitPrimes_two_eq_filter_not N i, Finset.prod_filter_mul_prod_filter_not]

end PartitionDefinitions

section EulerBridges

/-- In an odd-exponent decomposition $N = q^e m^2$ with $q$ prime and $\gcd(q, m) = 1$,
`N.eulerSpecialPrime` equals $q$. -/
theorem eulerSpecialPrime_eq_of_eq_prime_pow_mul_sq {N q e m : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : Odd e) (hn : N = q ^ e * m ^ 2) :
    N.eulerSpecialPrime = q := by
  have hm0 := Nat.ne_zero_of_prime_of_coprime hq hcop
  have hfilt : N.primeFactors.filter (fun p ↦ Odd (N.factorization p)) = {q} := by
    ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hp_odd⟩ ↦ by_contra fun hpq ↦ (Nat.not_even_iff_odd.mpr hp_odd)
        (Nat.even_factorization_of_eq_prime_pow_mul_sq hq hm0 hn hpq),
      fun hp ↦ hp ▸ ⟨Nat.mem_primeFactors_of_eq_prime_pow_mul_sq hq hm0 he.pos.ne' hn,
        (Nat.factorization_eq_of_eq_prime_pow_mul_sq hq hcop hm0 hn) ▸ he⟩⟩
  rw [Nat.eulerSpecialPrime_def, hfilt, Finset.sum_singleton]

private lemma factorization_eq_two_mul_of_eq_prime_pow_mul_sq {N q e m p : ℕ}
    (hq : q.Prime) (hm0 : m ≠ 0) (hn : N = q ^ e * m ^ 2) (hpq : p ≠ q) :
    N.factorization p = 2 * m.factorization p := by
  rw [hn, Nat.factorization_mul (pow_ne_zero e hq.ne_zero) (pow_ne_zero 2 hm0),
    Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_of_ne hpq, zero_add,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma mem_primeFactors_and_ne_of_factorization_ne {N q e m p : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he0 : e ≠ 0) (hn : N = q ^ e * m ^ 2)
    (hm_ne : m.factorization p ≠ 0) : p ∈ N.primeFactors ∧ p ≠ q := by
  have hp_m : p ∈ m.primeFactors := Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hm_ne
  rw [Nat.primeFactors_eq_insert_of_eq_prime_pow_mul_sq hq hcop he0 hn]
  exact ⟨Finset.mem_insert_of_mem hp_m, fun h ↦ hq.notMem_primeFactors_of_coprime hcop (h ▸ hp_m)⟩

/-- Under $N = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$, and $e$ odd,
$p \in \mathrm{exactSqPrimes}(N)$ if and only if $p \ne 3$ and $p \parallel m$
(i.e. $v_p(m) = 1$). -/
theorem mem_exactSqPrimes_iff_of_eq_prime_pow_mul_sq {N q e m p : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : Odd e) (hn : N = q ^ e * m ^ 2) :
    p ∈ exactSqPrimes N ↔ p ≠ 3 ∧ m.factorization p = 1 := by
  have hm0 := Nat.ne_zero_of_prime_of_coprime hq hcop
  rw [mem_exactSqPrimes, eulerSpecialPrime_eq_of_eq_prime_pow_mul_sq hq hcop he hn]
  refine ⟨fun ⟨_, hp3, hpq, hfac⟩ ↦ ?_, fun ⟨hp3, hm_fac⟩ ↦ ?_⟩
  · rw [factorization_eq_two_mul_of_eq_prime_pow_mul_sq hq hm0 hn hpq] at hfac
    exact ⟨hp3, by omega⟩
  · obtain ⟨hp_N, hpq⟩ := mem_primeFactors_and_ne_of_factorization_ne
      hq hcop he.pos.ne' hn (by rw [hm_fac]; decide)
    exact ⟨hp_N, hp3, hpq,
      by rw [factorization_eq_two_mul_of_eq_prime_pow_mul_sq hq hm0 hn hpq, hm_fac]⟩

/-- Under $N = q^e m^2$ with $q$ prime, $\gcd(q, m) = 1$, and $e$ odd,
$p \in \mathrm{higherPowPrimes}(N)$ if and only if $p \ne 3$ and $p^2 \mid m$
(i.e. $2 \le v_p(m)$). -/
theorem mem_higherPowPrimes_iff_of_eq_prime_pow_mul_sq {N q e m p : ℕ}
    (hq : q.Prime) (hcop : q.Coprime m) (he : Odd e) (hn : N = q ^ e * m ^ 2) :
    p ∈ higherPowPrimes N ↔ p ≠ 3 ∧ 2 ≤ m.factorization p := by
  have hm0 := Nat.ne_zero_of_prime_of_coprime hq hcop
  rw [mem_higherPowPrimes, eulerSpecialPrime_eq_of_eq_prime_pow_mul_sq hq hcop he hn]
  refine ⟨fun ⟨_, hp3, hpq, hfac⟩ ↦ ?_, fun ⟨hp3, hm_fac⟩ ↦ ?_⟩
  · rw [factorization_eq_two_mul_of_eq_prime_pow_mul_sq hq hm0 hn hpq] at hfac
    exact ⟨hp3, by omega⟩
  · obtain ⟨hp_N, hpq⟩ := mem_primeFactors_and_ne_of_factorization_ne
      hq hcop he.pos.ne' hn (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hm_fac))
    exact ⟨hp_N, hp3, hpq,
      by rw [factorization_eq_two_mul_of_eq_prime_pow_mul_sq hq hm0 hn hpq]; omega⟩

/-- Euler's prime-factor multiplicity lower bound: every odd perfect number $N$ satisfies
$2 \omega(N) - 1 \le \Omega(N)$. -/
theorem two_mul_cardDistinctFactors_sub_one_le_cardFactors {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    2 * ω N - 1 ≤ Ω N := by
  set q := N.eulerSpecialPrime; have hq_mem := hp.eulerSpecialPrime_mem_primeFactors ho
  have hq_pos : 1 ≤ N.factorization q := (hp.odd_factorization_eulerSpecialPrime ho).pos
  have hsum_er :
      2 * (N.primeFactors.card - 1) ≤ ∑ p ∈ N.primeFactors.erase q, N.factorization p :=
    calc 2 * (N.primeFactors.card - 1)
        = ∑ _ ∈ N.primeFactors.erase q, 2 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hq_mem, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors.erase q, N.factorization p := Finset.sum_le_sum fun p hp_er ↦ by
            have hp_mem := Finset.mem_of_mem_erase hp_er
            have := (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hp.2.ne'
              (Nat.dvd_of_mem_primeFactors hp_mem)
            obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho (Finset.ne_of_mem_erase hp_er); omega
  have hOm : Ω N = N.factorization q + ∑ p ∈ N.primeFactors.erase q, N.factorization p := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      ← Finset.add_sum_erase N.primeFactors N.factorization hq_mem]
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]; omega

end EulerBridges

section PartitionCounting

private lemma five_le_of_prime_odd_ne_three {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hp3 : p ≠ 3) :
    5 ≤ p := by have := hp.two_le; obtain ⟨k, rfl⟩ := hp_odd; omega

/-- For every odd integer $N$, `modSplitPrimes N 1 1 = ∅` (no prime $p \equiv 1 \pmod{3}$
dividing $N$ has $\sigma_1(p^2)$ prime). -/
theorem modSplitPrimes_one_one_eq_empty {N : ℕ} (ho : Odd N) : modSplitPrimes N 1 1 = ∅ := by
  ext p; simp only [modSplitPrimes, splitPrimes_one_eq, exactSqPrimes, Finset.mem_filter,
    Finset.notMem_empty, iff_false, not_and]
  rintro ⟨⟨hp_mem, hp3, _, _⟩, hOm⟩ hp_mod
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hp5 := five_le_of_prime_odd_ne_three hp_pr
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hp_mem).1 hp3
  have h3_dvd : 3 ∣ σ 1 (p ^ 2) := by
    rw [sigma_one_prime_sq hp_pr]; obtain ⟨m, rfl⟩ : ∃ m, p = 3 * m + 1 := ⟨p / 3, by omega⟩
    exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩
  have h3_eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three
    (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hOm)).mp h3_dvd
  rw [sigma_one_prime_sq hp_pr] at h3_eq; nlinarith

/-- For every odd perfect number $N$, the exponent $v_q(N)$ of `N.eulerSpecialPrime` is at
least $1$. -/
theorem one_le_specialExponent {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    1 ≤ N.factorization N.eulerSpecialPrime := (hp.odd_factorization_eulerSpecialPrime ho).pos

/-- For every odd integer $N$, `(exactSqPrimes N).card` decomposes as the sum of the
cardinalities of `splitPrimes N 1`, `splitPrimes N 2`, and `splitPrimes N 3`. -/
theorem card_exactSqPrimes_eq {N : ℕ} (ho : Odd N) :
    (exactSqPrimes N).card =
      (splitPrimes N 1).card + (splitPrimes N 2).card + (splitPrimes N 3).card := by
  have hs2 : splitPrimes N 2 =
      ((exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) ≤ 2).filter
        (fun p ↦ ¬ Ω (σ 1 (p ^ 2)) = 1) := by
    rw [splitPrimes_two_eq]; ext p; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, h2⟩ ↦ ⟨⟨hp, by omega⟩, by omega⟩, fun ⟨⟨hp, hle⟩, hne⟩ ↦ ?_⟩
    have := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho (mem_exactSqPrimes.mp hp).1).2
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr
      (sigma_one_sq_gt_one (Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp).1))
    exact ⟨hp, by omega⟩
  obtain ⟨hs1, _, hs3⟩ := splitPrimes_partition_eq N
  rw [hs1, hs2, hs3, Finset.card_filter_add_card_filter_not,
    Finset.card_filter_add_card_filter_not]

private lemma card_splitPrimes_eq (N i : ℕ) :
    (splitPrimes N i).card = (modSplitPrimes N i 1).card + (modSplitPrimes N i 2).card := by
  rw [modSplitPrimes, modSplitPrimes_two_eq_filter_not N i, Finset.card_filter_add_card_filter_not]

/-- Cardinality decomposition `(splitPrimes N 2).card = (modSplitPrimes N 2 1).card +
(modSplitPrimes N 2 2).card`. -/
theorem card_splitPrimes_two_eq {N : ℕ} :
    (splitPrimes N 2).card = (modSplitPrimes N 2 1).card + (modSplitPrimes N 2 2).card :=
  card_splitPrimes_eq N 2

/-- Cardinality decomposition `(splitPrimes N 3).card = (modSplitPrimes N 3 1).card +
(modSplitPrimes N 3 2).card`. -/
theorem card_splitPrimes_three_eq {N : ℕ} :
    (splitPrimes N 3).card = (modSplitPrimes N 3 1).card + (modSplitPrimes N 3 2).card :=
  card_splitPrimes_eq N 3

private lemma primeFactors_partition_of_odd_perfect {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    N.primeFactors =
      insert N.eulerSpecialPrime
        ((N.primeFactors.filter (· = 3)) ∪ (exactSqPrimes N ∪ higherPowPrimes N)) := by
  set q := N.eulerSpecialPrime; ext p
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, mem_exactSqPrimes,
    mem_higherPowPrimes]
  refine ⟨fun hp_mem ↦ ?_, fun h ↦ ?_⟩
  · by_cases hpq : p = q; · exact Or.inl hpq
    right; by_cases hp3 : p = 3; · exact Or.inl ⟨hp_mem, hp3⟩
    right; have := (Nat.prime_of_mem_primeFactors hp_mem).factorization_pos_of_dvd hp.2.ne'
      (Nat.dvd_of_mem_primeFactors hp_mem)
    obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho hpq
    rcases (by omega : N.factorization p = 2 ∨ 4 ≤ N.factorization p) with h2 | h4
    · exact Or.inl ⟨hp_mem, hp3, hpq, h2⟩
    · exact Or.inr ⟨hp_mem, hp3, hpq, h4⟩
  · rcases h with rfl | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact hp.eulerSpecialPrime_mem_primeFactors ho; exact h; exact h; exact h]

private lemma eulerSpecialPrime_ne_three_of_odd_perfect {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    N.eulerSpecialPrime ≠ 3 :=
  have hmod := hp.prime_mod_four_eq_one_of_odd_factorization ho
    (hp.odd_factorization_eulerSpecialPrime ho)
  by omega

private lemma sum_filter_eq_three_factorization (N : ℕ) :
    ∑ p ∈ N.primeFactors.filter (· = 3), N.factorization p = threeMultiplicity N := by
  by_cases hN0 : N = 0; · subst hN0; simp [threeMultiplicity]
  by_cases h3 : 3 ∈ N.primeFactors
  · have hfilt : N.primeFactors.filter (· = 3) = {3} := Finset.ext fun p ↦
      ⟨fun h ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
       fun h ↦ Finset.mem_filter.mpr
         ⟨(Finset.mem_singleton.mp h) ▸ h3, Finset.mem_singleton.mp h⟩⟩
    rw [hfilt, Finset.sum_singleton, threeMultiplicity_def]
  · have hfilt : N.primeFactors.filter (· = 3) = ∅ :=
      Finset.filter_false_of_mem fun p hp hp3 ↦ h3 (hp3 ▸ hp)
    rw [hfilt, Finset.sum_empty, threeMultiplicity_def, Nat.factorization_eq_zero_of_not_dvd
      fun hd ↦ h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hN0⟩)]

/-- Exact multiplicity identity for an odd perfect number $N$:
$v_q(N) + v_3(N) + 2 \lvert \mathrm{exactSqPrimes}(N) \rvert + \mathrm{higherPowMultiplicity}(N) =
\Omega(N)$. -/
theorem specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_eq
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    N.factorization N.eulerSpecialPrime + threeMultiplicity N +
      2 * (exactSqPrimes N).card + higherPowMultiplicity N = Ω N := by
  set q := N.eulerSpecialPrime; have hq3 := eulerSpecialPrime_ne_three_of_odd_perfect ho hp
  have hdisj_sq_hp : Disjoint (exactSqPrimes N) (higherPowPrimes N) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_exactSqPrimes.mp h1).2.2.2; have := (mem_higherPowPrimes.mp h2).2.2.2; omega
  have hdisj_3 :
      Disjoint (N.primeFactors.filter (· = 3)) (exactSqPrimes N ∪ higherPowPrimes N) :=
    Finset.disjoint_left.mpr fun p hp3 hpu ↦ by
      rcases Finset.mem_union.mp hpu with h1 | h2
      · exact (mem_exactSqPrimes.mp h1).2.1 (Finset.mem_filter.mp hp3).2
      · exact (mem_higherPowPrimes.mp h2).2.1 (Finset.mem_filter.mp hp3).2
  have hq_not :
      q ∉ (N.primeFactors.filter (· = 3)) ∪ (exactSqPrimes N ∪ higherPowPrimes N) := by
    simp only [Finset.mem_union, Finset.mem_filter, mem_exactSqPrimes, mem_higherPowPrimes]
    rintro (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) <;> [exact hq3 h; exact h rfl; exact h rfl]
  have hsum_sq : ∑ p ∈ exactSqPrimes N, N.factorization p = 2 * (exactSqPrimes N).card :=
    (Finset.sum_congr rfl fun p hp_mem ↦ (mem_exactSqPrimes.mp hp_mem).2.2.2).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    primeFactors_partition_of_odd_perfect ho hp, Finset.sum_insert hq_not, Finset.sum_union hdisj_3,
    Finset.sum_union hdisj_sq_hp, sum_filter_eq_three_factorization, hsum_sq,
    ← higherPowMultiplicity_def]; ring

/-- Multiplicity inequality for an odd perfect number $N$:
$v_q(N) + v_3(N) + 2 \lvert \mathrm{exactSqPrimes}(N) \rvert + \mathrm{higherPowMultiplicity}(N) \le
\Omega(N)$. -/
theorem specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_le
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    N.factorization N.eulerSpecialPrime + threeMultiplicity N +
      2 * (exactSqPrimes N).card + higherPowMultiplicity N ≤ Ω N :=
  (specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_eq ho hp).le

end PartitionCounting

section GreatestPrimeFactorBounds

private lemma sigma_one_sq_ge_thirty_one {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hp3 : p ≠ 3) :
    31 ≤ σ 1 (p ^ 2) := by
  have hp5 := five_le_of_prime_odd_ne_three hp hp_odd hp3
  rw [sigma_one_prime_sq hp]; nlinarith

private lemma greatestPrimeFactor_sigma_one_sq_mem {N p : ℕ} (ho : Odd N) (hp : N.Perfect)
    (hp_sq : p ∈ exactSqPrimes N) :
    (σ 1 (p ^ 2)).greatestPrimeFactor ∈ N.primeFactors.filter (· % 3 = 1) := by
  obtain ⟨hp_mem, hp3, _, hfac⟩ := mem_exactSqPrimes.mp hp_sq
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd := (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hp_mem).1
  have hsig_ge := sigma_one_sq_ge_thirty_one hp_pr hp_odd hp3
  have hsig_gt1 : 1 < σ 1 (p ^ 2) := by omega
  set r := (σ 1 (p ^ 2)).greatestPrimeFactor
  have hr_pr := Nat.greatestPrimeFactor_prime hsig_gt1
  have hr_dvd : r ∣ σ 1 (p ^ 2) := Nat.greatestPrimeFactor_dvd hsig_gt1
  have hsig_odd : Odd (σ 1 (p ^ 2)) := sigma_one_prime_sq hp_pr ▸ odd_sq_add_add_one hp_odd
  have hr_odd : Odd r := hsig_odd.of_dvd_nat hr_dvd; rw [sigma_one_prime_sq hp_pr] at hr_dvd
  have hr_mem : r ∈ N.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr_pr, hp.odd_dvd_of_factorization_eq_two hp_pr hfac hr_odd hr_dvd, hp.2.ne'⟩
  have hr3 : r ≠ 3 := fun h3 ↦ by
    have hsub : (σ 1 (p ^ 2)).primeFactors ⊆ {3} := fun q hq ↦ by
      have hq_le : q ≤ 3 := h3 ▸ Nat.le_greatestPrimeFactor_of_mem_primeFactors hq
      have hq2 := (Nat.prime_of_mem_primeFactors hq).two_le
      obtain ⟨k, rfl⟩ := hsig_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
      exact Finset.mem_singleton.mpr (by omega)
    have hprod : ∏ q ∈ (σ 1 (p ^ 2)).primeFactors,
        q ^ (σ 1 (p ^ 2)).factorization q = σ 1 (p ^ 2) := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self (by omega : σ 1 (p ^ 2) ≠ 0)
    have hpow_dvd : σ 1 (p ^ 2) ∣ 3 ^ (σ 1 (p ^ 2)).factorization 3 := by
      conv_lhs => rw [← hprod]
      rw [← Finset.prod_singleton (fun q ↦ q ^ (σ 1 (p ^ 2)).factorization q) 3]
      exact Finset.prod_dvd_prod_of_subset _ {3} _ hsub
    have hv3 := sigma_one_prime_sq hp_pr ▸ factorization_three_sq_add_add_one_le_one p
    have := (Nat.le_of_dvd (by positivity) hpow_dvd).trans
      (Nat.pow_le_pow_right (by decide) hv3); omega
  exact Finset.mem_filter.mpr
    ⟨hr_mem, prime_mod_three_eq_one_of_dvd_sq_add_add_one hr_pr hr3 hr_dvd⟩

private lemma two_prime_cofactor_of_cardFactors_eq_two {n r : ℕ}
    (hOm : Ω n = 2) (hr : r.Prime) (hdvd : r ∣ n) : ∃ r' : ℕ, r'.Prime ∧ n = r * r' := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hOm
  refine ⟨n / r, ?_, (Nat.mul_div_cancel' hdvd).symm⟩
  have hdiv0 : n / r ≠ 0 :=
    fun h0 ↦ hn0 (by have := (Nat.mul_div_cancel' hdvd).symm; rwa [h0, mul_zero] at this)
  have hmul : Ω n = Ω r + Ω (n / r) := (congrArg Ω (Nat.mul_div_cancel' hdvd).symm).trans
    (ArithmeticFunction.cardFactors_mul hr.ne_zero hdiv0)
  rw [hOm, ArithmeticFunction.cardFactors_apply_prime hr] at hmul
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by omega)

private lemma lt_cofactor_of_mul_le {a b r r' k : ℕ} (hk : 3 ≤ k) (hba : b < a)
    (hkr : k * r ≤ a + b + 1) (hprod : a ^ 2 + a + 1 = r * r') : r < r' := by
  have h1 : (k * r) ^ 2 ≤ (2 * a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hk2 : 9 ≤ k ^ 2 := by nlinarith
  have h2 : (2 * a) ^ 2 < k ^ 2 * (a ^ 2 + a + 1) := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left <| by
    calc (k ^ 2 * r) * r = (k * r) ^ 2 := by ring
      _ ≤ (2 * a) ^ 2 := h1
      _ < k ^ 2 * (a ^ 2 + a + 1) := h2
      _ = (k ^ 2 * r) * r' := by rw [hprod]; ring

private lemma not_greatestPrimeFactor_of_cardFactors_eq_two {a b r : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hba : b < a)
    (hOm_a : Ω (σ 1 (a ^ 2)) = 2) (hr : r.Prime)
    (hr_dvd_a : r ∣ a ^ 2 + a + 1) (hr_dvd_b : r ∣ b ^ 2 + b + 1) (hmod : a % 3 = b % 3) :
    (σ 1 (a ^ 2)).greatestPrimeFactor ≠ r := by
  intro hgpf; have hsig_a := sigma_one_prime_sq ha
  obtain ⟨r', hr'_pr, hprod⟩ :=
    two_prime_cofactor_of_cardFactors_eq_two (hsig_a ▸ hOm_a) hr hr_dvd_a
  have hlt : r < r' := by
    obtain ⟨rem, hrem, _⟩ : ∃ rem, a % 3 = rem ∧ rem < 3 := ⟨a % 3, rfl, Nat.mod_lt a (by norm_num)⟩
    rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl
    · have ha3 := (ha.eq_one_or_self_of_dvd 3 ⟨a / 3, by omega⟩).resolve_left (by norm_num)
      have hb3 := (hb.eq_one_or_self_of_dvd 3 ⟨b / 3, by omega⟩).resolve_left (by norm_num); omega
    · exact lt_cofactor_of_mul_le (by decide) hba
        (shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one
          ha hb ha_odd hb_odd hba.ne' hr hr_dvd_a hr_dvd_b hrem (hmod.symm.trans hrem)) hprod
    · exact lt_cofactor_of_mul_le (by decide) hba
        (shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two
          ha hb ha_odd hb_odd hba.ne' hr hr_dvd_a hr_dvd_b hrem (hmod.symm.trans hrem)) hprod
  have hr'_mem : r' ∈ (σ 1 (a ^ 2)).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr'_pr, hsig_a ▸ ⟨r, by rw [hprod, mul_comm]⟩, by rw [hsig_a]; omega⟩
  have hle := hgpf ▸ Nat.le_greatestPrimeFactor_of_mem_primeFactors hr'_mem; omega

private lemma greatestPrimeFactor_eq_of_mem_splitPrimes_one {N a : ℕ} (ha : a ∈ splitPrimes N 1) :
    (σ 1 (a ^ 2)).greatestPrimeFactor = a ^ 2 + a + 1 := by
  rw [splitPrimes_one_eq] at ha
  have ha_pr := Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp (Finset.mem_filter.mp ha).1).1
  have hsig_pr := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (Finset.mem_filter.mp ha).2
  rw [hsig_pr.greatestPrimeFactor, sigma_one_prime_sq ha_pr]

private lemma mod_three_eq_two_of_mem_splitPrimes_one {N a : ℕ} (ho : Odd N)
    (ha : a ∈ splitPrimes N 1) : a % 3 = 2 := by
  rcases mod_three_eq_one_or_two_of_mem_exactSqPrimes
      (splitPrimes_subset_exactSqPrimes N 1 ha) with h1 | h2
  · have hmem : a ∈ modSplitPrimes N 1 1 := Finset.mem_filter.mpr ⟨ha, h1⟩
    rw [modSplitPrimes_one_one_eq_empty ho] at hmem; simp at hmem
  · exact h2

private lemma mem_modSplitPrimes_two_props {N j x : ℕ} (ho : Odd N)
    (hx : x ∈ modSplitPrimes N 2 j) :
    x.Prime ∧ Odd x ∧ Ω (σ 1 (x ^ 2)) = 2 ∧ x % 3 = j := by
  have hx2 := modSplitPrimes_subset_splitPrimes N 2 j hx
  have hx_mem := (mem_exactSqPrimes.mp (splitPrimes_subset_exactSqPrimes N 2 hx2)).1
  rw [splitPrimes_two_eq] at hx2
  exact ⟨Nat.prime_of_mem_primeFactors hx_mem,
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hx_mem).1,
    (Finset.mem_filter.mp hx2).2, (Finset.mem_filter.mp hx).2⟩

private lemma mem_splitPrimes_one_props {N y : ℕ} (ho : Odd N) (hy : y ∈ splitPrimes N 1) :
    y.Prime ∧ Odd y ∧ y ≠ 3 ∧ Ω (σ 1 (y ^ 2)) = 1 := by
  obtain ⟨hy_mem, hy3, _, _⟩ := mem_exactSqPrimes.mp (splitPrimes_subset_exactSqPrimes N 1 hy)
  rw [splitPrimes_one_eq] at hy
  exact ⟨Nat.prime_of_mem_primeFactors hy_mem,
    (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hy_mem).1,
    hy3, (Finset.mem_filter.mp hy).2⟩

private lemma inj_splitPrimes_one {N x y : ℕ} (hx : x ∈ splitPrimes N 1) (hy : y ∈ splitPrimes N 1)
    (hxy : (σ 1 (x ^ 2)).greatestPrimeFactor = (σ 1 (y ^ 2)).greatestPrimeFactor) : x = y := by
  rw [greatestPrimeFactor_eq_of_mem_splitPrimes_one hx,
    greatestPrimeFactor_eq_of_mem_splitPrimes_one hy] at hxy
  rcases lt_trichotomy x y with h | rfl | h <;> nlinarith

private lemma inj_modSplitPrimes_two_splitPrimes_one {N j x y : ℕ} (ho : Odd N)
    (hj : j = 1 ∨ j = 2) (hx : x ∈ modSplitPrimes N 2 j) (hy : y ∈ splitPrimes N 1)
    (hxy : (σ 1 (x ^ 2)).greatestPrimeFactor = (σ 1 (y ^ 2)).greatestPrimeFactor) : False := by
  obtain ⟨hx_pr, hx_odd, hOm_x, hx_mod⟩ := mem_modSplitPrimes_two_props ho hx
  obtain ⟨hy_pr, hy_odd, hy3, hOm_y⟩ := mem_splitPrimes_one_props ho hy
  have hgx : (σ 1 (x ^ 2)).greatestPrimeFactor = y ^ 2 + y + 1 :=
    hxy.trans (greatestPrimeFactor_eq_of_mem_splitPrimes_one hy)
  set r := y ^ 2 + y + 1
  have hr_pr : r.Prime := by
    rw [sigma_one_prime_sq hy_pr] at hOm_y
    exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hOm_y
  have hr_dvd_x : r ∣ x ^ 2 + x + 1 :=
    hgx ▸ sigma_one_prime_sq hx_pr ▸ Nat.greatestPrimeFactor_dvd (sigma_one_sq_gt_one hx_pr)
  rcases hj with rfl | rfl
  · obtain ⟨r', hr'_pr, hprod⟩ := two_prime_cofactor_of_cardFactors_eq_two
      (sigma_one_prime_sq hx_pr ▸ hOm_x) hr_pr hr_dvd_x
    have h3_dvd_x : 3 ∣ x ^ 2 + x + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, x = 3 * m + 1 := ⟨x / 3, by omega⟩
      exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩
    rw [hprod] at h3_dvd_x
    have hr_ne3 : r ≠ 3 := fun hr3 ↦ by
      have hy5 := five_le_of_prime_odd_ne_three hy_pr hy_odd hy3; dsimp [r] at hr3; nlinarith
    rcases Nat.prime_three.dvd_mul.mp h3_dvd_x with hr3 | hr'3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp hr3).symm hr_ne3
    · rw [((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr'_pr).mp hr'3).symm, mul_comm] at hprod
      exact not_odd_prime_of_sq_add_add_one_eq_three_mul hy_pr.pos hx_pr.pos hr_pr.pos
        rfl hprod ⟨hy_odd, hy_pr⟩
  · have hyx : y < x := by
      have hle := Nat.le_of_dvd (by omega) hr_dvd_x; by_contra! hxy_le
      have hlt_xy := lt_of_le_of_ne hxy_le (fun h ↦ by rw [h] at hOm_x; omega)
      dsimp [r] at hle; nlinarith
    exact not_greatestPrimeFactor_of_cardFactors_eq_two hx_pr hy_pr hx_odd hy_odd hyx hOm_x
      hr_pr hr_dvd_x (dvd_refl r)
      (hx_mod.trans (mod_three_eq_two_of_mem_splitPrimes_one ho hy).symm) hgx

private lemma injOn_greatestPrimeFactor_splitPrimes_one_union_modSplitPrimes_two
    {N j : ℕ} (ho : Odd N) (hj : j = 1 ∨ j = 2) :
    Set.InjOn (fun p ↦ (σ 1 (p ^ 2)).greatestPrimeFactor)
      (splitPrimes N 1 ∪ modSplitPrimes N 2 j : Finset ℕ) := by
  intro a ha b hb hab_eq; dsimp only at hab_eq; by_contra hab
  simp only [Finset.coe_union, Finset.mem_coe, Set.mem_union] at ha hb
  rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
  · exact hab (inj_splitPrimes_one ha1 hb1 hab_eq)
  · exact inj_modSplitPrimes_two_splitPrimes_one ho hj hb2 ha1 hab_eq.symm
  · exact inj_modSplitPrimes_two_splitPrimes_one ho hj ha2 hb1 hab_eq
  · obtain ⟨ha_pr, ha_odd, hOm_a, ha_mod⟩ := mem_modSplitPrimes_two_props ho ha2
    obtain ⟨hb_pr, hb_odd, hOm_b, hb_mod⟩ := mem_modSplitPrimes_two_props ho hb2
    set r := (σ 1 (a ^ 2)).greatestPrimeFactor
    have hr_pr := Nat.greatestPrimeFactor_prime (sigma_one_sq_gt_one ha_pr)
    have hr_dvd_a : r ∣ a ^ 2 + a + 1 :=
      sigma_one_prime_sq ha_pr ▸ Nat.greatestPrimeFactor_dvd (sigma_one_sq_gt_one ha_pr)
    have hr_dvd_b : r ∣ b ^ 2 + b + 1 := by
      dsimp [r] at hab_eq ⊢; rw [hab_eq, ← sigma_one_prime_sq hb_pr]
      exact Nat.greatestPrimeFactor_dvd (sigma_one_sq_gt_one hb_pr)
    rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
    · exact not_greatestPrimeFactor_of_cardFactors_eq_two hb_pr ha_pr hb_odd ha_odd hab_lt hOm_b
        hr_pr hr_dvd_b hr_dvd_a (hb_mod.trans ha_mod.symm) hab_eq.symm
    · exact not_greatestPrimeFactor_of_cardFactors_eq_two ha_pr hb_pr ha_odd hb_odd hba_lt hOm_a
        hr_pr hr_dvd_a hr_dvd_b (ha_mod.trans hb_mod.symm) rfl

private lemma primeFactors_mod_three_eq_one_subset {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    N.primeFactors.filter (· % 3 = 1) ⊆
      insert N.eulerSpecialPrime
        (higherPowPrimes N ∪ (modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1)) := by
  intro r hr; rcases Finset.mem_filter.mp hr with ⟨hr_mem, hr_mod⟩
  have hr3 : r ≠ 3 := by omega
  simp only [Finset.mem_insert, Finset.mem_union, mem_higherPowPrimes, modSplitPrimes,
    Finset.mem_filter]
  by_cases hrq : r = N.eulerSpecialPrime; · exact Or.inl hrq
  right; have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
  have hr_pos := hr_pr.factorization_pos_of_dvd hp.2.ne' (Nat.dvd_of_mem_primeFactors hr_mem)
  obtain ⟨k, hk⟩ := hp.even_factorization_of_ne ho hrq
  rcases (by omega : N.factorization r = 2 ∨ 4 ≤ N.factorization r) with h2 | h4
  · right; have hr_sq : r ∈ exactSqPrimes N := mem_exactSqPrimes.mpr ⟨hr_mem, hr3, hrq, h2⟩
    have := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (sigma_one_sq_gt_one hr_pr)
    rcases (by omega : Ω (σ 1 (r ^ 2)) = 1 ∨ Ω (σ 1 (r ^ 2)) = 2 ∨ 3 ≤ Ω (σ 1 (r ^ 2)))
      with hOm1 | hOm2 | hOm3
    · exfalso; exact absurd (mod_three_eq_two_of_mem_splitPrimes_one ho
        (by rw [splitPrimes_one_eq]; exact Finset.mem_filter.mpr ⟨hr_sq, hOm1⟩)) (by omega)
    · left; rw [splitPrimes_two_eq]; exact ⟨Finset.mem_filter.mpr ⟨hr_sq, hOm2⟩, hr_mod⟩
    · right; rw [splitPrimes_three_eq]; exact ⟨Finset.mem_filter.mpr ⟨hr_sq, hOm3⟩, hr_mod⟩
  · exact Or.inl ⟨hr_mem, hr3, hrq, h4⟩

private lemma card_primeFactors_mod_three_eq_one_le {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (N.primeFactors.filter (· % 3 = 1)).card ≤
      (higherPowPrimes N).card + (modSplitPrimes N 2 1).card +
        (modSplitPrimes N 3 1).card + 1 := by
  have := Finset.card_le_card (primeFactors_mod_three_eq_one_subset ho hp)
  have := Finset.card_insert_le N.eulerSpecialPrime
    (higherPowPrimes N ∪ (modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1))
  have := Finset.card_union_le (higherPowPrimes N) (modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1)
  have := Finset.card_union_le (modSplitPrimes N 2 1) (modSplitPrimes N 3 1); omega

private lemma card_splitPrimes_one_add_modSplitPrimes_two_le {N j : ℕ}
    (ho : Odd N) (hp : N.Perfect) (hj : j = 1 ∨ j = 2) :
    (splitPrimes N 1).card + (modSplitPrimes N 2 j).card ≤
      (higherPowPrimes N).card + (modSplitPrimes N 2 1).card +
        (modSplitPrimes N 3 1).card + 1 := by
  have hdisj : Disjoint (splitPrimes N 1) (modSplitPrimes N 2 j) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      have hp2' := modSplitPrimes_subset_splitPrimes N 2 j hp2
      rw [splitPrimes_one_eq] at hp1; rw [splitPrimes_two_eq] at hp2'
      have := (Finset.mem_filter.mp hp1).2; have := (Finset.mem_filter.mp hp2').2; omega
  have hmaps : ∀ p ∈ splitPrimes N 1 ∪ modSplitPrimes N 2 j,
      (σ 1 (p ^ 2)).greatestPrimeFactor ∈ N.primeFactors.filter (· % 3 = 1) := fun p hp_u ↦
    (Finset.mem_union.mp hp_u).elim
      (fun h ↦ greatestPrimeFactor_sigma_one_sq_mem ho hp (splitPrimes_subset_exactSqPrimes N 1 h))
      (fun h ↦ greatestPrimeFactor_sigma_one_sq_mem ho hp
        (splitPrimes_subset_exactSqPrimes N 2 (modSplitPrimes_subset_splitPrimes N 2 j h)))
  exact (Finset.card_le_card_of_injOn (fun p ↦ (σ 1 (p ^ 2)).greatestPrimeFactor) hmaps
    (injOn_greatestPrimeFactor_splitPrimes_one_union_modSplitPrimes_two ho hj)).trans_eq'
    (by rw [Finset.card_union_of_disjoint hdisj]) |>.trans
    (card_primeFactors_mod_three_eq_one_le ho hp)

/-- Greatest-prime-factor injectivity bound for $p \equiv 2 \pmod{3}$: for every odd perfect
number $N$,
$\lvert \mathrm{splitPrimes}(N, 1) \rvert + \lvert \mathrm{modSplitPrimes}(N, 2, 2) \rvert \le
\lvert \mathrm{higherPowPrimes}(N) \rvert + \lvert \mathrm{modSplitPrimes}(N, 2, 1) \rvert +
\lvert \mathrm{modSplitPrimes}(N, 3, 1) \rvert + 1$. -/
theorem card_splitPrimes_one_add_modSplitPrimes_two_two_le {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (splitPrimes N 1).card + (modSplitPrimes N 2 2).card ≤
      (higherPowPrimes N).card + (modSplitPrimes N 2 1).card +
        (modSplitPrimes N 3 1).card + 1 :=
  card_splitPrimes_one_add_modSplitPrimes_two_le ho hp (Or.inr rfl)

/-- Greatest-prime-factor injectivity bound for $\mathrm{splitPrimes}(N, 1)$: for every odd
perfect number $N$,
$\lvert \mathrm{splitPrimes}(N, 1) \rvert \le \lvert \mathrm{higherPowPrimes}(N) \rvert +
\lvert \mathrm{modSplitPrimes}(N, 3, 1) \rvert + 1$. -/
theorem card_splitPrimes_one_le {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (splitPrimes N 1).card ≤ (higherPowPrimes N).card + (modSplitPrimes N 3 1).card + 1 := by
  have := card_splitPrimes_one_add_modSplitPrimes_two_le ho hp (Or.inl rfl); omega

end GreatestPrimeFactorBounds

section MultiplicityInequalities

private lemma pow_card_dvd_prod {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ) :
    (∀ x ∈ s, c ∣ f x) → c ^ s.card ∣ ∏ x ∈ s, f x :=
  Finset.cons_induction_on s (fun _ ↦ by simp) fun a t hat ih h ↦ by
    rw [Finset.card_cons, pow_succ', Finset.prod_cons]
    exact mul_dvd_mul (h a (Finset.mem_cons_self a t))
      (ih fun x hx ↦ h x (Finset.mem_cons_of_mem hx))

private lemma three_dvd_sigma_one_sq_of_mod_one {p : ℕ} (hp : p.Prime) (hp_mod : p % 3 = 1) :
    3 ∣ σ 1 (p ^ 2) := by
  rw [sigma_one_prime_sq hp]; obtain ⟨m, rfl⟩ : ∃ m, p = 3 * m + 1 := ⟨p / 3, by omega⟩
  exact ⟨3 * m ^ 2 + 3 * m + 1, by ring⟩

/-- Divisibility lower bound for $v_3(N)$: for every odd perfect number $N$,
$\lvert \mathrm{modSplitPrimes}(N, 2, 1) \rvert + \lvert \mathrm{modSplitPrimes}(N, 3, 1) \rvert
\le \mathrm{threeMultiplicity}(N)$. -/
theorem card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (modSplitPrimes N 2 1).card + (modSplitPrimes N 3 1).card ≤ threeMultiplicity N := by
  set S₁ := modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1
  have hdisj : Disjoint (modSplitPrimes N 2 1) (modSplitPrimes N 3 1) :=
    Finset.disjoint_left.mpr fun p hp2 hp3 ↦ by
      have hp2' := modSplitPrimes_subset_splitPrimes N 2 1 hp2
      have hp3' := modSplitPrimes_subset_splitPrimes N 3 1 hp3
      rw [splitPrimes_two_eq] at hp2'; rw [splitPrimes_three_eq] at hp3'
      have := (Finset.mem_filter.mp hp2').2; have := (Finset.mem_filter.mp hp3').2; omega
  have hS₁_mem : ∀ p ∈ S₁, p ∈ N.primeFactors ∧ p % 3 = 1 ∧ N.factorization p = 2 := by
    intro p hp_mem; rcases Finset.mem_union.mp hp_mem with hp2 | hp3
    · obtain ⟨hp_N, _, _, hfac⟩ := mem_exactSqPrimes.mp
        (splitPrimes_subset_exactSqPrimes N 2 (modSplitPrimes_subset_splitPrimes N 2 1 hp2))
      exact ⟨hp_N, (Finset.mem_filter.mp hp2).2, hfac⟩
    · obtain ⟨hp_N, _, _, hfac⟩ := mem_exactSqPrimes.mp
        (splitPrimes_subset_exactSqPrimes N 3 (modSplitPrimes_subset_splitPrimes N 3 1 hp3))
      exact ⟨hp_N, (Finset.mem_filter.mp hp3).2, hfac⟩
  have h3_dvd_prod : 3 ^ S₁.card ∣ ∏ p ∈ S₁, σ 1 (p ^ N.factorization p) :=
    pow_card_dvd_prod S₁ 3 _ fun p hp ↦ (hS₁_mem p hp).2.2 ▸
      three_dvd_sigma_one_sq_of_mod_one (Nat.prime_of_mem_primeFactors (hS₁_mem p hp).1)
        (hS₁_mem p hp).2.1
  have hprod_odd : Odd (∏ p ∈ S₁, σ 1 (p ^ N.factorization p)) :=
    Nat.odd_finset_prod fun p hp_mem ↦ by
      obtain ⟨hp_N, _, hfac⟩ := hS₁_mem p hp_mem
      rw [hfac, sigma_one_prime_sq (Nat.prime_of_mem_primeFactors hp_N)]
      exact odd_sq_add_add_one (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hp_N).1
  have hprod_dvd_2N : (∏ p ∈ S₁, σ 1 (p ^ N.factorization p)) ∣ 2 * N := by
    rw [← hp.sigma_one_eq_two_mul, Nat.sigma_one_eq_prod_primeFactors hp.2.ne']
    exact Finset.prod_dvd_prod_of_subset S₁ N.primeFactors _ fun p hp ↦ (hS₁_mem p hp).1
  have hcop := Nat.coprime_two_right.mpr (hprod_odd.of_dvd_nat h3_dvd_prod)
  rw [threeMultiplicity_def, ← Finset.card_union_of_disjoint hdisj]
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hp.2.ne').mp
    (hcop.dvd_of_dvd_mul_left (h3_dvd_prod.trans hprod_dvd_2N))

private lemma sum_insert_le_nat {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x :=
  if ha : a ∈ s then by rw [Finset.insert_eq_of_mem ha]; exact Nat.le_add_left _ _
  else by rw [Finset.sum_insert ha]

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x :=
  Finset.cons_induction_on s (by simp) fun a s' ha ih ↦ by
    rw [Finset.cons_eq_insert, Finset.insert_union, Finset.sum_insert ha]
    exact (sum_insert_le_nat a (s' ∪ t) f).trans (by omega)

private lemma sum_factorization_modSplitPrimes_eq (N i : ℕ) :
    ∑ r ∈ modSplitPrimes N i 1, N.factorization r = 2 * (modSplitPrimes N i 1).card :=
  (Finset.sum_congr rfl fun r hr ↦ (mem_exactSqPrimes.mp (splitPrimes_subset_exactSqPrimes
    N i (modSplitPrimes_subset_splitPrimes N i 1 hr))).2.2.2).trans
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

private lemma sum_factorization_mod_three_eq_one_le {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    ∑ r ∈ N.primeFactors.filter (· % 3 = 1), N.factorization r ≤
      higherPowMultiplicity N + N.factorization N.eulerSpecialPrime +
        2 * (modSplitPrimes N 2 1).card + 2 * (modSplitPrimes N 3 1).card := by
  have := Finset.sum_le_sum_of_subset (f := N.factorization)
    (primeFactors_mod_three_eq_one_subset ho hp)
  have := sum_insert_le_nat N.eulerSpecialPrime
    (higherPowPrimes N ∪ (modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1)) N.factorization
  have := sum_union_le_nat (higherPowPrimes N)
    (modSplitPrimes N 2 1 ∪ modSplitPrimes N 3 1) N.factorization
  have h3 := sum_union_le_nat (modSplitPrimes N 2 1) (modSplitPrimes N 3 1) N.factorization
  rw [sum_factorization_modSplitPrimes_eq N 2, sum_factorization_modSplitPrimes_eq N 3] at h3
  have : ∑ r ∈ higherPowPrimes N, N.factorization r = higherPowMultiplicity N := rfl; omega

private lemma cardFactors_le_sum_mod_three_eq_one_add_three {N p : ℕ} (hp : N.Perfect)
    (hp_sq : p ∈ exactSqPrimes N) (hg_dvd_N : σ 1 (p ^ 2) ∣ N) :
    Ω (σ 1 (p ^ 2)) ≤
      (∑ r ∈ N.primeFactors.filter (· % 3 = 1), (σ 1 (p ^ 2)).factorization r) +
        (σ 1 (p ^ 2)).factorization 3 := by
  set g := σ 1 (p ^ 2); have hp_pr := Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp_sq).1
  have hsub1 := Finset.filter_subset_filter (· % 3 = 1) (Nat.primeFactors_mono hg_dvd_N hp.2.ne')
  have hsub3 : g.primeFactors.filter (· % 3 ≠ 1) ⊆ {3} := fun r hr ↦ by
    rw [Finset.mem_filter] at hr; rw [Finset.mem_singleton]; by_contra hr3
    have hr_dvd : r ∣ p ^ 2 + p + 1 := by
      dsimp [g] at hr; rw [sigma_one_prime_sq hp_pr] at hr; exact Nat.dvd_of_mem_primeFactors hr.1
    exact hr.2 (prime_mod_three_eq_one_of_dvd_sq_add_add_one
      (Nat.prime_of_mem_primeFactors hr.1) hr3 hr_dvd)
  have hOm : Ω g = (∑ r ∈ g.primeFactors.filter (· % 3 = 1), g.factorization r) +
      (∑ r ∈ g.primeFactors.filter (· % 3 ≠ 1), g.factorization r) := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
      ← Finset.sum_filter_add_sum_filter_not g.primeFactors (· % 3 = 1)]
  have := Finset.sum_le_sum_of_subset (f := g.factorization) hsub1
  have := (Finset.sum_le_sum_of_subset (f := g.factorization) hsub3).trans_eq
    (Finset.sum_singleton _ _); omega

private lemma le_sum_mod_three_eq_one_of_mod_two {N p : ℕ} (hp : N.Perfect)
    (hp_sq : p ∈ exactSqPrimes N) (hg_dvd_N : σ 1 (p ^ 2) ∣ N) (hp_mod : p % 3 = 2) :
    Ω (σ 1 (p ^ 2)) ≤ ∑ r ∈ N.primeFactors.filter (· % 3 = 1), (σ 1 (p ^ 2)).factorization r := by
  have hp_pr := Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp_sq).1
  have hnot3 : ¬ 3 ∣ σ 1 (p ^ 2) := by
    rw [sigma_one_prime_sq hp_pr]; obtain ⟨m, rfl⟩ : ∃ m, p = 3 * m + 2 := ⟨p / 3, by omega⟩
    have : (3 * m + 2) ^ 2 + (3 * m + 2) + 1 = 3 * (3 * m ^ 2 + 5 * m + 2) + 1 := by ring
    omega
  have := Nat.factorization_eq_zero_of_not_dvd hnot3
  have := cardFactors_le_sum_mod_three_eq_one_add_three hp hp_sq hg_dvd_N; omega

private lemma sub_one_le_sum_mod_three_eq_one {N p : ℕ} (hp : N.Perfect)
    (hp_sq : p ∈ exactSqPrimes N) (hg_dvd_N : σ 1 (p ^ 2) ∣ N) :
    Ω (σ 1 (p ^ 2)) - 1 ≤
      ∑ r ∈ N.primeFactors.filter (· % 3 = 1), (σ 1 (p ^ 2)).factorization r := by
  have hp_pr := Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp_sq).1
  have := sigma_one_prime_sq hp_pr ▸ factorization_three_sq_add_add_one_le_one p
  have := cardFactors_le_sum_mod_three_eq_one_add_three hp hp_sq hg_dvd_N; omega

private lemma card_mul_le_sum_of_forall {α : Type*} (s : Finset α) (c : ℕ) (w : α → ℕ)
    (h : ∀ x ∈ s, c ≤ w x) : c * s.card ≤ ∑ x ∈ s, w x := by
  calc c * s.card = ∑ _ ∈ s, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ s, w x := Finset.sum_le_sum h

private lemma sum_modSplitPrimes_mod_one_lb {N i : ℕ} (w : ℕ → ℕ)
    (hw : ∀ p ∈ exactSqPrimes N, Ω (σ 1 (p ^ 2)) - 1 ≤ w p)
    (hi : ∀ p ∈ splitPrimes N i, i ≤ Ω (σ 1 (p ^ 2))) :
    (i - 1) * (modSplitPrimes N i 1).card ≤ ∑ p ∈ modSplitPrimes N i 1, w p :=
  card_mul_le_sum_of_forall _ _ w fun p hp1 ↦ by
    have hpi := modSplitPrimes_subset_splitPrimes N i 1 hp1
    have := hw p (splitPrimes_subset_exactSqPrimes N i hpi); have := hi p hpi; omega

private lemma sum_modSplitPrimes_mod_two_lb {N i : ℕ} (w : ℕ → ℕ)
    (hw : ∀ p ∈ exactSqPrimes N, p % 3 = 2 → Ω (σ 1 (p ^ 2)) ≤ w p)
    (hi : ∀ p ∈ splitPrimes N i, i ≤ Ω (σ 1 (p ^ 2))) :
    i * (modSplitPrimes N i 2).card ≤ ∑ p ∈ modSplitPrimes N i 2, w p :=
  card_mul_le_sum_of_forall _ _ w fun p hp2 ↦ by
    have hpi := modSplitPrimes_subset_splitPrimes N i 2 hp2
    have := hw p (splitPrimes_subset_exactSqPrimes N i hpi) (Finset.mem_filter.mp hp2).2
    have := hi p hpi; omega

private lemma sum_exactSqPrimes_split (N : ℕ) (w : ℕ → ℕ) :
    ∑ p ∈ exactSqPrimes N, w p =
      (∑ p ∈ splitPrimes N 1, w p) +
        ((∑ p ∈ modSplitPrimes N 2 1, w p) + (∑ p ∈ modSplitPrimes N 2 2, w p)) +
        ((∑ p ∈ modSplitPrimes N 3 1, w p) + (∑ p ∈ modSplitPrimes N 3 2, w p)) := by
  obtain ⟨hs1, hs2, hs3⟩ := splitPrimes_partition_eq N
  have h2 : ∑ p ∈ splitPrimes N 2, w p =
      (∑ p ∈ modSplitPrimes N 2 1, w p) + (∑ p ∈ modSplitPrimes N 2 2, w p) :=
    (Finset.sum_filter_add_sum_filter_not (splitPrimes N 2) (· % 3 = 1) w).symm.trans
      (by rw [modSplitPrimes, modSplitPrimes_two_eq_filter_not])
  have h3 : ∑ p ∈ splitPrimes N 3, w p =
      (∑ p ∈ modSplitPrimes N 3 1, w p) + (∑ p ∈ modSplitPrimes N 3 2, w p) :=
    (Finset.sum_filter_add_sum_filter_not (splitPrimes N 3) (· % 3 = 1) w).symm.trans
      (by rw [modSplitPrimes, modSplitPrimes_two_eq_filter_not])
  have := Finset.sum_filter_add_sum_filter_not
    ((exactSqPrimes N).filter fun p ↦ Ω (σ 1 (p ^ 2)) ≤ 2) (fun p ↦ Ω (σ 1 (p ^ 2)) = 1) w
  have := Finset.sum_filter_add_sum_filter_not (exactSqPrimes N) (fun p ↦ Ω (σ 1 (p ^ 2)) ≤ 2) w
  rw [← h2, ← h3, hs1, hs2, hs3]; omega

/-- Counting $1 \pmod{3}$ prime factors contributed by `exactSqPrimes N` yields
$\lvert \mathrm{splitPrimes}(N, 1) \rvert + 2 \lvert \mathrm{modSplitPrimes}(N, 2, 2) \rvert +
3 \lvert \mathrm{modSplitPrimes}(N, 3, 2) \rvert \le
\mathrm{higherPowMultiplicity}(N) + v_q(N) + \lvert \mathrm{modSplitPrimes}(N, 2, 1) \rvert$. -/
theorem card_splitPrimes_one_add_two_mul_two_two_add_three_mul_three_two_le
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (splitPrimes N 1).card + 2 * (modSplitPrimes N 2 2).card +
      3 * (modSplitPrimes N 3 2).card ≤
      higherPowMultiplicity N + N.factorization N.eulerSpecialPrime +
        (modSplitPrimes N 2 1).card := by
  set D := ∏ p ∈ exactSqPrimes N, σ 1 (p ^ 2); set P₁ := N.primeFactors.filter (· % 3 = 1)
  have hD_dvd_2N : D ∣ 2 * N := by
    rw [← hp.sigma_one_eq_two_mul, Nat.sigma_one_eq_prod_primeFactors hp.2.ne',
      show D = ∏ p ∈ exactSqPrimes N, σ 1 (p ^ N.factorization p) from
        Finset.prod_congr rfl fun p hp_sq ↦ by rw [(mem_exactSqPrimes.mp hp_sq).2.2.2]]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hD_odd : Odd D := Nat.odd_finset_prod fun p hp_sq ↦ by
    have hp_mem := (mem_exactSqPrimes.mp hp_sq).1
    rw [sigma_one_prime_sq (Nat.prime_of_mem_primeFactors hp_mem)]
    exact odd_sq_add_add_one (Nat.odd_and_three_le_of_odd_of_mem_primeFactors ho hp_mem).1
  have hD_dvd_N : D ∣ N := Nat.coprime_two_right.mpr hD_odd |>.dvd_of_dvd_mul_left hD_dvd_2N
  let w : ℕ → ℕ := fun p ↦ ∑ r ∈ P₁, (σ 1 (p ^ 2)).factorization r
  have hD_fac_sum : ∑ p ∈ exactSqPrimes N, w p ≤ ∑ r ∈ P₁, N.factorization r := by
    have hprod_fac : D.factorization = ∑ p ∈ exactSqPrimes N, (σ 1 (p ^ 2)).factorization :=
      Nat.factorization_prod fun p hp_sq ↦ by
        rw [sigma_one_prime_sq (Nat.prime_of_mem_primeFactors (mem_exactSqPrimes.mp hp_sq).1)]
        positivity
    have := Finset.sum_le_sum (s := P₁) fun r _ ↦
      (Nat.factorization_le_iff_dvd hD_odd.pos.ne' hp.2.ne').mpr hD_dvd_N r
    rw [hprod_fac] at this; simp_rw [Finsupp.finsetSum_apply] at this; rwa [Finset.sum_comm]
  have hw_dvd : ∀ p ∈ exactSqPrimes N, σ 1 (p ^ 2) ∣ N :=
    fun p hp_sq ↦ (Finset.dvd_prod_of_mem _ hp_sq).trans hD_dvd_N
  have hw1 : ∀ p ∈ exactSqPrimes N, Ω (σ 1 (p ^ 2)) - 1 ≤ w p :=
    fun p hp_sq ↦ sub_one_le_sum_mod_three_eq_one hp hp_sq (hw_dvd p hp_sq)
  have hw2 : ∀ p ∈ exactSqPrimes N, p % 3 = 2 → Ω (σ 1 (p ^ 2)) ≤ w p :=
    fun p hp_sq hmod ↦ le_sum_mod_three_eq_one_of_mod_two hp hp_sq (hw_dvd p hp_sq) hmod
  have hsp2 : ∀ p ∈ splitPrimes N 2, 2 ≤ Ω (σ 1 (p ^ 2)) :=
    fun p hp2 ↦ (Finset.mem_filter.mp (splitPrimes_two_eq N ▸ hp2)).2.ge
  have hsp3 : ∀ p ∈ splitPrimes N 3, 3 ≤ Ω (σ 1 (p ^ 2)) := fun p hp3 ↦ by
    rw [splitPrimes_three_eq] at hp3; exact (Finset.mem_filter.mp hp3).2
  have hs1_lb : 1 * (splitPrimes N 1).card ≤ ∑ p ∈ splitPrimes N 1, w p :=
    card_mul_le_sum_of_forall (splitPrimes N 1) 1 w fun p hp1 ↦ by
      have := hw2 p (splitPrimes_subset_exactSqPrimes N 1 hp1)
        (mod_three_eq_two_of_mem_splitPrimes_one ho hp1)
      rw [splitPrimes_one_eq] at hp1
      have : Ω (σ 1 (p ^ 2)) = 1 := (Finset.mem_filter.mp hp1).2; omega
  have := sum_modSplitPrimes_mod_one_lb (i := 2) w hw1 hsp2
  have := sum_modSplitPrimes_mod_two_lb (i := 2) w hw2 hsp2
  have := sum_modSplitPrimes_mod_one_lb (i := 3) w hw1 hsp3
  have := sum_modSplitPrimes_mod_two_lb (i := 3) w hw2 hsp3
  have := sum_exactSqPrimes_split N w; have := sum_factorization_mod_three_eq_one_le ho hp
  dsimp [P₁] at hD_fac_sum; omega

/-- Every prime $p \in \mathrm{higherPowPrimes}(N)$ contributes at least $4$ to
`higherPowMultiplicity N`, so $4 \lvert \mathrm{higherPowPrimes}(N) \rvert \le
\mathrm{higherPowMultiplicity}(N)$. -/
theorem four_mul_card_higherPowPrimes_le_higherPowMultiplicity {N : ℕ} :
    4 * (higherPowPrimes N).card ≤ higherPowMultiplicity N :=
  card_mul_le_sum_of_forall (higherPowPrimes N) 4 N.factorization
    fun _ hp ↦ (mem_higherPowPrimes.mp hp).2.2.2

end MultiplicityInequalities

section ThreeDivisibilityCases

/-- If $3 \nmid N$, then `threeMultiplicity N = 0`. -/
theorem threeMultiplicity_eq_zero_of_not_three_dvd {N : ℕ} (h3 : ¬ 3 ∣ N) :
    threeMultiplicity N = 0 := Nat.factorization_eq_zero_of_not_dvd h3

/-- If $N$ is an odd perfect number with $3 \nmid N$, then `(modSplitPrimes N 2 1).card = 0`. -/
theorem card_modSplitPrimes_two_one_eq_zero_of_not_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) : (modSplitPrimes N 2 1).card = 0 := by
  have := card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity ho hp
  rw [threeMultiplicity_eq_zero_of_not_three_dvd h3] at this; omega

/-- If $N$ is an odd perfect number with $3 \nmid N$, then `(modSplitPrimes N 3 1).card = 0`. -/
theorem card_modSplitPrimes_three_one_eq_zero_of_not_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) : (modSplitPrimes N 3 1).card = 0 := by
  have := card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity ho hp
  rw [threeMultiplicity_eq_zero_of_not_three_dvd h3] at this; omega

private lemma card_exactSq_union_higherPow (N : ℕ) :
    (exactSqPrimes N ∪ higherPowPrimes N).card =
      (exactSqPrimes N).card + (higherPowPrimes N).card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have := (mem_exactSqPrimes.mp h1).2.2.2; have := (mem_higherPowPrimes.mp h2).2.2.2; omega)

private lemma eulerSpecialPrime_notMem_exactSq_union_higherPow {N : ℕ} :
    N.eulerSpecialPrime ∉ exactSqPrimes N ∪ higherPowPrimes N := by
  simp only [Finset.mem_union, mem_exactSqPrimes, mem_higherPowPrimes]
  rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) <;> exact h rfl

/-- Distinct prime factor count when $3 \nmid N$: for every odd perfect number $N$ with
$3 \nmid N$, $\omega(N) = \lvert \mathrm{exactSqPrimes}(N) \rvert +
\lvert \mathrm{higherPowPrimes}(N) \rvert + 1$. -/
theorem cardDistinctFactors_eq_of_odd_perfect_not_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) :
    ω N = (exactSqPrimes N).card + (higherPowPrimes N).card + 1 := by
  have hfilt : N.primeFactors.filter (· = 3) = ∅ := Finset.filter_false_of_mem
    fun _ hp_mem hp_eq ↦ h3 (hp_eq ▸ Nat.dvd_of_mem_primeFactors hp_mem)
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    primeFactors_partition_of_odd_perfect ho hp, hfilt, Finset.empty_union,
    Finset.card_insert_of_notMem eulerSpecialPrime_notMem_exactSq_union_higherPow,
    card_exactSq_union_higherPow]

/-- If $N$ is an odd perfect number with $3 \mid N$, then $2 \le \mathrm{threeMultiplicity}(N)$. -/
theorem two_le_threeMultiplicity_of_odd_perfect_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : 3 ∣ N) :
    2 ≤ threeMultiplicity N :=
  (Nat.prime_three.pow_dvd_iff_le_factorization hp.2.ne').mp
    (hp.sq_dvd_of_mod_four_ne_one ho Nat.prime_three h3 (by decide))

/-- Distinct prime factor count when $3 \mid N$: for every odd perfect number $N$ with
$3 \mid N$, $\omega(N) = \lvert \mathrm{exactSqPrimes}(N) \rvert +
\lvert \mathrm{higherPowPrimes}(N) \rvert + 2$. -/
theorem cardDistinctFactors_eq_of_odd_perfect_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : 3 ∣ N) :
    ω N = (exactSqPrimes N).card + (higherPowPrimes N).card + 2 := by
  have h3_mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hp.2.ne'⟩
  have hfilt : N.primeFactors.filter (· = 3) = {3} := Finset.ext fun p ↦
    ⟨fun h ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
     fun h ↦ Finset.mem_filter.mpr
       ⟨(Finset.mem_singleton.mp h) ▸ h3_mem, Finset.mem_singleton.mp h⟩⟩
  have h3_notMem : 3 ∉ exactSqPrimes N ∪ higherPowPrimes N :=
    Finset.notMem_union.mpr ⟨fun h ↦ (mem_exactSqPrimes.mp h).2.1 rfl,
      fun h ↦ (mem_higherPowPrimes.mp h).2.1 rfl⟩
  have hq_notMem : N.eulerSpecialPrime ∉ insert 3 (exactSqPrimes N ∪ higherPowPrimes N) :=
    Finset.mem_insert.not.mpr (not_or.mpr ⟨eulerSpecialPrime_ne_three_of_odd_perfect ho hp,
      eulerSpecialPrime_notMem_exactSq_union_higherPow⟩)
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    primeFactors_partition_of_odd_perfect ho hp, hfilt, Finset.singleton_union,
    Finset.card_insert_of_notMem hq_notMem, Finset.card_insert_of_notMem h3_notMem,
    card_exactSq_union_higherPow]

end ThreeDivisibilityCases

section ConcreteWitness

private lemma eq_prime_pow_mul_sq_29645 : (29645 : ℕ) = 5 ^ 1 * (7 * 11) ^ 2 := by norm_num

private lemma factorization_77_apply (p : ℕ) :
    (7 * 11 : ℕ).factorization p =
      (Finsupp.single 7 1 : ℕ →₀ ℕ) p + (Finsupp.single 11 1 : ℕ →₀ ℕ) p := by
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.prime_seven.factorization, Nat.prime_eleven.factorization]

private lemma cardFactors_prime_mul_nineteen {p : ℕ} (hp : p.Prime) : Ω (p * 19) = 2 := by
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by decide),
    ArithmeticFunction.cardFactors_apply_prime hp,
    ArithmeticFunction.cardFactors_apply_prime (by norm_num : Nat.Prime 19)]

/-- Concrete witness evaluation: `(29645 : ℕ).eulerSpecialPrime = 5` for
$29645 = 5 \cdot 7^2 \cdot 11^2$. -/
theorem eulerSpecialPrime_29645 : (29645 : ℕ).eulerSpecialPrime = 5 :=
  eulerSpecialPrime_eq_of_eq_prime_pow_mul_sq
    Nat.prime_five (by decide) ⟨0, rfl⟩ eq_prime_pow_mul_sq_29645

/-- Concrete witness evaluation: `exactSqPrimes 29645 = {7, 11}`. -/
theorem exactSqPrimes_29645 : exactSqPrimes 29645 = {7, 11} := Finset.ext fun p ↦ by
  rw [mem_exactSqPrimes_iff_of_eq_prime_pow_mul_sq Nat.prime_five (by decide) ⟨0, rfl⟩
    eq_prime_pow_mul_sq_29645, factorization_77_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Finset.mem_insert, Finset.mem_singleton]; split_ifs <;> simp_all <;> omega

/-- Concrete witness evaluation: `modSplitPrimes 29645 2 1 = {7}`. -/
theorem modSplitPrimes_29645_two_one : modSplitPrimes 29645 2 1 = {7} := Finset.ext fun p ↦ by
  simp only [modSplitPrimes, splitPrimes_two_eq, exactSqPrimes_29645, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  have h7 : Ω (σ 1 (7 ^ 2)) = 2 := (congrArg Ω (sigma_one_prime_sq Nat.prime_seven)).trans
    (cardFactors_prime_mul_nineteen Nat.prime_three)
  exact ⟨fun ⟨h, hp⟩ ↦ h.1.elim id (fun h11 ↦ by subst h11; norm_num at hp),
    fun h ↦ by subst h; exact ⟨⟨Or.inl rfl, h7⟩, by norm_num⟩⟩

/-- Concrete witness evaluation: `modSplitPrimes 29645 2 2 = {11}`. -/
theorem modSplitPrimes_29645_two_two : modSplitPrimes 29645 2 2 = {11} := Finset.ext fun p ↦ by
  simp only [modSplitPrimes, splitPrimes_two_eq, exactSqPrimes_29645, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_singleton]
  have h11 : Ω (σ 1 (11 ^ 2)) = 2 := (congrArg Ω (sigma_one_prime_sq Nat.prime_eleven)).trans
    (cardFactors_prime_mul_nineteen Nat.prime_seven)
  exact ⟨fun ⟨h, hp⟩ ↦ h.1.elim (fun h7 ↦ by subst h7; norm_num at hp) id,
    fun h ↦ by subst h; exact ⟨⟨Or.inr rfl, h11⟩, by norm_num⟩⟩

/-- Concrete witness evaluation: `higherPowPrimes 29645 = ∅`. -/
theorem higherPowPrimes_29645 : higherPowPrimes 29645 = ∅ := Finset.ext fun p ↦ by
  rw [mem_higherPowPrimes_iff_of_eq_prime_pow_mul_sq Nat.prime_five (by decide) ⟨0, rfl⟩
    eq_prime_pow_mul_sq_29645, factorization_77_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Finset.notMem_empty, iff_false, not_and, not_le]; split_ifs <;> simp_all; omega

/-- Concrete witness evaluation: `threeMultiplicity 29645 = 0`. -/
theorem threeMultiplicity_29645 : threeMultiplicity 29645 = 0 :=
  threeMultiplicity_eq_zero_of_not_three_dvd (by decide)

/-- Concrete witness evaluation: `higherPowMultiplicity 29645 = 0`. -/
theorem higherPowMultiplicity_29645 : higherPowMultiplicity 29645 = 0 :=
  by rw [higherPowMultiplicity_def, higherPowPrimes_29645, Finset.sum_empty]

/-- Concrete non-vacuity witness on $29645 = 5 \cdot 7^2 \cdot 11^2$ verifying all
prime-factor partition sets and multiplicity functions. -/
theorem primeFactorPartition_witness_29645 :
    exactSqPrimes 29645 = {7, 11} ∧ modSplitPrimes 29645 2 1 = {7} ∧
    modSplitPrimes 29645 2 2 = {11} ∧ higherPowPrimes 29645 = ∅ ∧
    threeMultiplicity 29645 = 0 ∧ higherPowMultiplicity 29645 = 0 :=
  ⟨exactSqPrimes_29645, modSplitPrimes_29645_two_one, modSplitPrimes_29645_two_two,
    higherPowPrimes_29645, threeMultiplicity_29645, higherPowMultiplicity_29645⟩

end ConcreteWitness

end Papers.arxiv_1706_07009
