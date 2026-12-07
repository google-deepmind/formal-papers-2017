# An Improvement of an Inequality of Ochem and Rao Concerning Odd Perfect Numbers (`arXiv:1706.07009v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joshua Zelinsky's preprint *An improvement of an inequality of Ochem and Rao concerning odd perfect numbers* (`arXiv:1706.07009v3`, submitted 2017-06-21, revised 2017-10-29).

## Source & Attribution

- **Title**: *An improvement of an inequality of Ochem and Rao concerning odd perfect numbers*
- **Author(s)**: Joshua Zelinsky
- **Copyright**: Copyright © 2017 Joshua Zelinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1706.07009 (`arXiv:1706.07009v3`); arXiv math.NT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Let $\Omega(N)$ denote the total number of prime factors of $N$ counted with multiplicity (`ArithmeticFunction.cardFactors`) and $\omega(N)$ denote the number of distinct prime factors of $N$ (`ArithmeticFunction.cardDistinctFactors`). All results below except the Nielsen-assisted unconditional Ochem–Rao corollary are proved under standard Lean axioms.

- **Main Theorem (Theorem 1, Equations (3)–(4))**: For every odd perfect number $N$:
  - if $3 \nmid N$, then $\Omega(N) \ge \frac{8}{3}\omega(N) - \frac{7}{3}$ (`cardFactors_ge_of_odd_perfect_not_three_dvd`, `cast_cardFactors_ge_of_odd_perfect_not_three_dvd_real`, and `eight_mul_cardDistinctFactors_le_three_mul_cardFactors_add_seven`);
  - if $3 \mid N$, then $\Omega(N) \ge \frac{21}{8}\omega(N) - \frac{39}{8}$ (`cardFactors_ge_of_odd_perfect_three_dvd`, `cast_cardFactors_ge_of_odd_perfect_three_dvd_real`, and `twentyOne_mul_cardDistinctFactors_le_eight_mul_cardFactors_add_thirtyNine`);
  - unconditionally across both $3$-divisibility regimes, $\Omega(N) \ge \frac{21}{8}\omega(N) - \frac{39}{8}$ (`cardFactors_ge_twentyOne_eighths_of_odd_perfect`).
- **All Section 2 Lemmas and Inequalities (Lemmas 2–4, Equations (5)–(16))**:
  - **Lemma 2**: Shared prime-divisor upper bounds $p \le (a + b + 1) / 5$ for $a \equiv b \equiv 2 \pmod{3}$ and $p \le (a + b + 1) / 3$ for $a \equiv b \equiv 1 \pmod{3}$ when $a \ne b$ are odd primes with $p \mid (a^2 + a + 1)$ and $p \mid (b^2 + b + 1)$ (`shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two`, `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one`, `shared_prime_dvd_sq_add_add_one_lt_max`), together with the mixed-residue sharpness example $(a, b, p) = (7, 11, 19)$ (`shared_prime_mixed_mod_sharpness`).
  - **Lemma 3**: Ochem and Rao's lemma that $p^2 + p + 1 = r$ and $q^2 + q + 1 = 3r$ have no positive integer solution with $p$ an odd prime (`not_odd_prime_of_sq_add_add_one_eq_three_mul`), together with sharpness witnesses $(2, 4, 7)$ and $(9, 16, 91)$.
  - **Lemma 4 and Section 2 Inequalities**: The Euler decomposition $N = q^e m^2$ (`q = N.eulerSpecialPrime`), the partition $S = S_1 S_2 S_3$, $S_i = S_{i,1} S_{i,2}$, and $T$, the vanishing $S_{1,1} = \emptyset$, Equations (5)–(9), the greatest-prime-factor injectivity bounds (Equations (10)–(11)) $s_1 + s_{2,2} \le t + s_{2,1} + s_{3,1} + 1$ and $s_1 \le t + s_{3,1} + 1$, the $3$-adic bound (Equation (12)) $s_{2,1} + s_{3,1} \le f_3$, the $1 \pmod{3}$ multiplicity bound (Equation (13)) $s_1 + 2s_{2,2} + 3s_{3,2} \le f_4 + e + s_{2,1}$, the fourth-power bound (Equation (14)) $4t \le f_4$, and the $\omega(N)$ breakdowns for $3 \nmid N$ and $3 \mid N$ (Equations (15)–(16)).
- **Comparison with Ochem and Rao's Bound (Equation (1))**:
  - Strict improvement over $(18\omega(N) - 31) / 7$ for all $k \in \mathbb{N}$ in the $3 \nmid N$ case (`ochemRao_lt_zelinsky_not_three_dvd`) and for all $k \ge 9$ in the $3 \mid N$ case (`ochemRao_lt_zelinsky_three_dvd_of_nine_le`, with sharpness counterexample at $k = 8$ in `ochemRao_zelinsky_sharpness_at_eight`), yielding `(18 * (ω N : ℚ) - 31) / 7 < (Ω N : ℚ)` for every odd perfect number with $9 \le \omega(N)$ (`ochemRao_strictly_improved_of_odd_perfect_of_nine_le`), and unconditionally for every odd perfect number (`ochemRao_strictly_improved_of_odd_perfect`) via Pace P. Nielsen's bound $\omega(N) \ge 10$ (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect`).

*(Note: The uncompiled `\begin{comment}...\end{comment}` draft block in `main.tex` is excluded from the compiled text and not formalized.)*

## Module Structure

All declarations live in `namespace Papers.arxiv_1706_07009`:

- `Papers/arxiv_1706_07009/CyclotomicPrimes.lean`: Divisibility, $3$-adic valuation, shared prime-divisor bounds for $x^2 + x + 1$ (Lemma 2), Ochem–Rao's cubic-factor lemma (Lemma 3), and numerical sharpness witnesses.
- `Papers/arxiv_1706_07009/PrimeFactorPartition.lean`: Canonical prime-factor sets and products (`exactSqPrimes`, `higherPowPrimes`, `splitPrimes`, `modSplitPrimes`, `threeMultiplicity`, `higherPowMultiplicity`), Euler decomposition bridges, greatest-prime-factor injectivity bounds (Lemma 4), multiplicity inequalities (Equations (5)–(14)), $3$-divisibility $\omega(N)$ formulas (Equations (15)–(16)), and a concrete partition witness on $29645 = 5 \cdot 7^2 \cdot 11^2$.
- `Papers/arxiv_1706_07009/MainInequalities.lean`: Integral, rational, and real forms of Zelinsky's $\Omega(N)$ lower bounds (Theorem 1, Equations (3)–(4)), comparison against Ochem and Rao's bound (Equation (1)), sharpness at $\omega = 8$, and the Nielsen-assisted corollary.

## Formalization Notes

- **Implicit exclusion of $p = 3$ in $f_4$ (Section 2, `main.tex`, line 134; Equations (9) and (14))**: The prose definition on line 134 describes $f_4$ as the number of prime divisors (counting multiplicity) of $N$ distinct from the special prime $q$ that are raised to at least the fourth power, while Equations (9) ($e + f_3 + 2s + f_4 \le \Omega$) and (14) ($4t \le f_4$, with $T = \prod_{p^2 \mid m,\, p \ne 3} p$) track $f_3 = v_3(N)$ separately and exclude $p = 3$ from $f_4$ (consistent with the exclusion of $3$ from $S$ and $T$). Accordingly, `higherPowPrimes N` and `higherPowMultiplicity N` exclude $p = 3$.

## Axioms

- **Standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`): All definitions, Lemmas 2–4, Section 2 partition and multiplicity inequalities (Equations (5)–(16)), Theorem 1 in both $3$-divisibility regimes (Equations (3)–(4)), the unconditional $\frac{21}{8}\omega(N) - \frac{39}{8}$ bound, sharpness witnesses, and the Ochem–Rao comparison for $\omega(N) \ge 9$ (`ochemRao_strictly_improved_of_odd_perfect_of_nine_le`).
- **Literature megatheorem (`Nat.nielsenOddPerfectPrimeFactorBound`)**: The unconditional Ochem–Rao improvement corollary (`ochemRao_strictly_improved_of_odd_perfect`) additionally depends on the canonical `PaperLib` megatheorem `Nat.nielsenOddPerfectPrimeFactorBound` (`PaperLib.NumberTheory.ExplicitPrimeAbundancy.NielsenOddPerfect`), formalizing Pace P. Nielsen's cited theorem $\omega(N) \ge 10$ for odd perfect numbers (*Math. Comp.* **84** (2015), 2549–2567).

## Building

```bash
lake build
```
