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

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors

import Papers.arxiv_1706_07009.PrimeFactorPartition
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zelinsky's Lower Bounds on $\Omega(N)$ in Terms of $\omega(N)$ for Odd Perfect Numbers

Formalization of Zelinsky's linear lower bounds relating the total number of prime factors
$\Omega(N)$ (with multiplicity) and the number of distinct prime factors $\omega(N)$ of an odd
perfect number $N$, split according to whether $3 \nmid N$ or $3 \mid N$, proved under standard
Lean axioms together with the comparison against Ochem and Rao's bound $(18 \omega(N) - 31) / 7$
for $\omega(N) \ge 9$, and the unconditional improvement for all odd perfect numbers via
Nielsen's bound $\omega(N) \ge 10$
(`PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect`), from Joshua Zelinsky's
*An improvement of an inequality of Ochem and Rao concerning odd perfect numbers*
(`arXiv:1706.07009v3`).

## Main declarations

- First inequality ($3 \nmid N$):
  `eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven`,
  `cardFactors_ge_of_odd_perfect_not_three_dvd`,
  `cast_cardFactors_ge_of_odd_perfect_not_three_dvd_real`.
- Second inequality ($3 \mid N$):
  `twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine`,
  `cardFactors_ge_of_odd_perfect_three_dvd`,
  `cast_cardFactors_ge_of_odd_perfect_three_dvd_real`.
- Combined main inequalities and unconditional bound:
  `zelinsky_odd_perfect_omega_inequalities`,
  `zelinsky_odd_perfect_omega_inequalities_real`,
  `cardFactors_ge_twentyOne_eighths_of_odd_perfect`.
- Comparison with Ochem–Rao's bound:
  `ochemRao_lt_zelinsky_not_three_dvd`,
  `ochemRao_lt_zelinsky_three_dvd_of_nine_le`,
  `ochemRao_strictly_improved_of_odd_perfect_of_nine_le`,
  `ochemRao_strictly_improved_of_odd_perfect`.
- Sharpness witness at $\omega = 8$:
  `ochemRao_zelinsky_sharpness_at_eight`,
  `not_forall_ochemRao_lt_zelinsky_three_dvd`.

## Source correspondence

- `main.tex` (`arXiv:1706.07009v3`), Section 1, Theorem 1 (Equation (3))
  and Section 2:
  `eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven`,
  `cardFactors_ge_of_odd_perfect_not_three_dvd`, and
  `cast_cardFactors_ge_of_odd_perfect_not_three_dvd_real`.
- `main.tex` (`arXiv:1706.07009v3`), Section 1, Theorem 1 (Equation (4))
  and Section 2:
  `twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine`,
  `cardFactors_ge_of_odd_perfect_three_dvd`, and
  `cast_cardFactors_ge_of_odd_perfect_three_dvd_real`.
- `main.tex` (`arXiv:1706.07009v3`), Section 1, Theorem 1:
  `zelinsky_odd_perfect_omega_inequalities`,
  `zelinsky_odd_perfect_omega_inequalities_real`, and
  `cardFactors_ge_twentyOne_eighths_of_odd_perfect`.
- `main.tex` (`arXiv:1706.07009v3`), Section 1 (Equation (1)):
  `ochemRao_lt_zelinsky_not_three_dvd`,
  `ochemRao_lt_zelinsky_three_dvd_of_nine_le`,
  `ochemRao_strictly_improved_of_odd_perfect_of_nine_le`,
  `ochemRao_strictly_improved_of_odd_perfect`,
  `ochemRao_zelinsky_sharpness_at_eight`, and
  `not_forall_ochemRao_lt_zelinsky_three_dvd`.
-/

public section

namespace Papers.arxiv_1706_07009

open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

section NotThreeDvd

/-- Integral form of Zelinsky's first inequality: if $N$ is an odd perfect number not divisible
by $3$, then $8 \omega(N) \le 3 \Omega(N) + 7$. -/
theorem eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) :
    8 * ω N ≤ 3 * Ω N + 7 := by
  have he := one_le_specialExponent ho hp
  have hs := card_exactSqPrimes_eq ho
  have hs2 := @card_splitPrimes_two_eq N
  have hs3 := @card_splitPrimes_three_eq N
  have hOm :=
    specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_le ho hp
  have hinj := card_splitPrimes_one_add_modSplitPrimes_two_two_le ho hp
  have hcnt := card_splitPrimes_one_add_two_mul_two_two_add_three_mul_three_two_le ho hp
  have hhp := @four_mul_card_higherPowPrimes_le_higherPowMultiplicity N
  have hf3 := threeMultiplicity_eq_zero_of_not_three_dvd h3
  have hs21 := card_modSplitPrimes_two_one_eq_zero_of_not_three_dvd ho hp h3
  have hs31 := card_modSplitPrimes_three_one_eq_zero_of_not_three_dvd ho hp h3
  have hom := cardDistinctFactors_eq_of_odd_perfect_not_three_dvd ho hp h3
  omega

/-- Rational form of Zelinsky's first inequality: if $N$ is an odd perfect number not divisible
by $3$, then $\frac{8}{3} \omega(N) - \frac{7}{3} \le \Omega(N)$. -/
theorem cardFactors_ge_of_odd_perfect_not_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) :
    (8 : ℚ) / 3 * (ω N : ℚ) - 7 / 3 ≤ (Ω N : ℚ) := by
  have hnat : (8 : ℚ) * (ω N : ℚ) ≤ 3 * (Ω N : ℚ) + 7 := by
    exact_mod_cast eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven ho hp h3
  linarith

/-- Real-valued form of Zelinsky's first inequality: if $N$ is an odd perfect number not divisible
by $3$, then $\frac{8}{3} \omega(N) - \frac{7}{3} \le \Omega(N)$. -/
theorem cast_cardFactors_ge_of_odd_perfect_not_three_dvd_real
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : ¬ 3 ∣ N) :
    (8 : ℝ) / 3 * (ω N : ℝ) - 7 / 3 ≤ (Ω N : ℝ) := by
  have hnat : (8 : ℝ) * (ω N : ℝ) ≤ 3 * (Ω N : ℝ) + 7 := by
    exact_mod_cast eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven ho hp h3
  linarith

end NotThreeDvd

section ThreeDvd

/-- Integral form of Zelinsky's second inequality: if $N$ is an odd perfect number divisible
by $3$, then $21 \omega(N) \le 8 \Omega(N) + 39$. -/
theorem twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : 3 ∣ N) :
    21 * ω N ≤ 8 * Ω N + 39 := by
  have he := one_le_specialExponent ho hp
  have hs := card_exactSqPrimes_eq ho
  have hs2 := @card_splitPrimes_two_eq N
  have hs3 := @card_splitPrimes_three_eq N
  have hOm :=
    specialExponent_add_threeMultiplicity_add_two_mul_add_higherPowMultiplicity_le ho hp
  have hinj2 := card_splitPrimes_one_add_modSplitPrimes_two_two_le ho hp
  have hinj1 := card_splitPrimes_one_le ho hp
  have h3lb := card_modSplitPrimes_two_one_add_three_one_le_threeMultiplicity ho hp
  have hcnt := card_splitPrimes_one_add_two_mul_two_two_add_three_mul_three_two_le ho hp
  have hhp := @four_mul_card_higherPowPrimes_le_higherPowMultiplicity N
  have hom := cardDistinctFactors_eq_of_odd_perfect_three_dvd ho hp h3
  omega

/-- Rational form of Zelinsky's second inequality: if $N$ is an odd perfect number divisible
by $3$, then $\frac{21}{8} \omega(N) - \frac{39}{8} \le \Omega(N)$. -/
theorem cardFactors_ge_of_odd_perfect_three_dvd
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : 3 ∣ N) :
    (21 : ℚ) / 8 * (ω N : ℚ) - 39 / 8 ≤ (Ω N : ℚ) := by
  have hnat : (21 : ℚ) * (ω N : ℚ) ≤ 8 * (Ω N : ℚ) + 39 := by
    exact_mod_cast
      twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine ho hp h3
  linarith

/-- Real-valued form of Zelinsky's second inequality: if $N$ is an odd perfect number divisible
by $3$, then $\frac{21}{8} \omega(N) - \frac{39}{8} \le \Omega(N)$. -/
theorem cast_cardFactors_ge_of_odd_perfect_three_dvd_real
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (h3 : 3 ∣ N) :
    (21 : ℝ) / 8 * (ω N : ℝ) - 39 / 8 ≤ (Ω N : ℝ) := by
  have hnat : (21 : ℝ) * (ω N : ℝ) ≤ 8 * (Ω N : ℝ) + 39 := by
    exact_mod_cast
      twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine ho hp h3
  linarith

end ThreeDvd

section MainTheorem

/-- Zelinsky's main theorem on prime-factor counts of odd perfect numbers (over $\mathbb{Q}$):
if $N$ is an odd perfect number, then $\frac{8}{3} \omega(N) - \frac{7}{3} \le \Omega(N)$ when
$3 \nmid N$, and $\frac{21}{8} \omega(N) - \frac{39}{8} \le \Omega(N)$ when $3 \mid N$. -/
theorem zelinsky_odd_perfect_omega_inequalities
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (¬ 3 ∣ N → (8 : ℚ) / 3 * (ω N : ℚ) - 7 / 3 ≤ (Ω N : ℚ)) ∧
      (3 ∣ N → (21 : ℚ) / 8 * (ω N : ℚ) - 39 / 8 ≤ (Ω N : ℚ)) :=
  ⟨fun h3 ↦ cardFactors_ge_of_odd_perfect_not_three_dvd ho hp h3,
   fun h3 ↦ cardFactors_ge_of_odd_perfect_three_dvd ho hp h3⟩

/-- Zelinsky's main theorem on prime-factor counts of odd perfect numbers (over $\mathbb{R}$):
if $N$ is an odd perfect number, then $\frac{8}{3} \omega(N) - \frac{7}{3} \le \Omega(N)$ when
$3 \nmid N$, and $\frac{21}{8} \omega(N) - \frac{39}{8} \le \Omega(N)$ when $3 \mid N$. -/
theorem zelinsky_odd_perfect_omega_inequalities_real
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (¬ 3 ∣ N → (8 : ℝ) / 3 * (ω N : ℝ) - 7 / 3 ≤ (Ω N : ℝ)) ∧
      (3 ∣ N → (21 : ℝ) / 8 * (ω N : ℝ) - 39 / 8 ≤ (Ω N : ℝ)) :=
  ⟨fun h3 ↦ cast_cardFactors_ge_of_odd_perfect_not_three_dvd_real ho hp h3,
   fun h3 ↦ cast_cardFactors_ge_of_odd_perfect_three_dvd_real ho hp h3⟩

/-- Unconditional lower bound across both $3$-divisibility cases: every odd perfect number $N$
satisfies $\frac{21}{8} \omega(N) - \frac{39}{8} \le \Omega(N)$. -/
theorem cardFactors_ge_twentyOne_eighths_of_odd_perfect
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (21 : ℚ) / 8 * (ω N : ℚ) - 39 / 8 ≤ (Ω N : ℚ) := by
  by_cases h3 : 3 ∣ N
  · exact cardFactors_ge_of_odd_perfect_three_dvd ho hp h3
  · have h1 := cardFactors_ge_of_odd_perfect_not_three_dvd ho hp h3
    have hnonneg : (0 : ℚ) ≤ (ω N : ℚ) := Nat.cast_nonneg (ω N)
    linarith

end MainTheorem

section OchemRaoComparison

/-- Algebraic comparison in the $3 \nmid N$ regime: for every $k \in \mathbb{N}$, Ochem and Rao's
bound $(18 k - 31) / 7$ is strictly smaller than $\frac{8}{3} k - \frac{7}{3}$. -/
theorem ochemRao_lt_zelinsky_not_three_dvd (k : ℕ) :
    (18 * (k : ℚ) - 31) / 7 < 8 / 3 * (k : ℚ) - 7 / 3 := by
  have hnonneg : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  linarith

/-- Algebraic comparison in the $3 \mid N$ regime: for every $k \in \mathbb{N}$ with $9 \le k$,
Ochem and Rao's bound $(18 k - 31) / 7$ is strictly smaller than $\frac{21}{8} k - \frac{39}{8}$. -/
theorem ochemRao_lt_zelinsky_three_dvd_of_nine_le {k : ℕ} (hk : 9 ≤ k) :
    (18 * (k : ℚ) - 31) / 7 < 21 / 8 * (k : ℚ) - 39 / 8 := by
  have hk9 : (9 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  linarith

/-- Conditional strict improvement over Ochem and Rao's bound under standard Lean axioms: every
odd perfect number $N$ with $9 \le \omega(N)$ satisfies
$(18 \omega(N) - 31) / 7 < \Omega(N)$. -/
theorem ochemRao_strictly_improved_of_odd_perfect_of_nine_le
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) (hω : 9 ≤ ω N) :
    (18 * (ω N : ℚ) - 31) / 7 < (Ω N : ℚ) := by
  by_cases h3 : 3 ∣ N
  · exact lt_of_lt_of_le (ochemRao_lt_zelinsky_three_dvd_of_nine_le hω)
      (cardFactors_ge_of_odd_perfect_three_dvd ho hp h3)
  · exact lt_of_lt_of_le (ochemRao_lt_zelinsky_not_three_dvd (ω N))
      (cardFactors_ge_of_odd_perfect_not_three_dvd ho hp h3)

/-- Unconditional strict improvement over Ochem and Rao's bound via Nielsen's theorem
($10 \le \omega(N)$): every odd perfect number $N$ satisfies
$(18 \omega(N) - 31) / 7 < \Omega(N)$. -/
theorem ochemRao_strictly_improved_of_odd_perfect
    {N : ℕ} (ho : Odd N) (hp : N.Perfect) :
    (18 * (ω N : ℚ) - 31) / 7 < (Ω N : ℚ) := by
  have h10 := Nat.ten_le_cardDistinctFactors_of_odd_perfect ho hp
  exact ochemRao_strictly_improved_of_odd_perfect_of_nine_le ho hp (by omega)

end OchemRaoComparison

section SharpnessWitness

/-- Sharpness witness at $k = 8$: for $k = 8$, the $3 \mid N$ lower bound
$\frac{21}{8} \cdot 8 - \frac{39}{8} = \frac{129}{8}$ is strictly smaller than Ochem and Rao's
bound $(18 \cdot 8 - 31) / 7 = \frac{113}{7}$. -/
theorem ochemRao_zelinsky_sharpness_at_eight :
    (21 : ℚ) / 8 * ((8 : ℕ) : ℚ) - 39 / 8 < (18 * ((8 : ℕ) : ℚ) - 31) / 7 := by
  norm_num

/-- Hypothesis-sharpness counterexample: the threshold $9 \le k$ in
`ochemRao_lt_zelinsky_three_dvd_of_nine_le` cannot be dropped, as the strict inequality fails at
$k = 8$. -/
theorem not_forall_ochemRao_lt_zelinsky_three_dvd :
    ¬ ∀ k : ℕ, (18 * (k : ℚ) - 31) / 7 < 21 / 8 * (k : ℚ) - 39 / 8 :=
  fun h ↦ ochemRao_zelinsky_sharpness_at_eight.not_gt (h 8)

end SharpnessWitness

end Papers.arxiv_1706_07009
