# Shifts of the Prime Divisor Function of Alladi and Erdős (`arXiv:1710.10875v1`)

Lean 4 formalization of Snehal Shekatkar and Tian An Wong, *Shifts of the prime divisor function of Alladi and Erdős* (`arXiv:1710.10875v1`), in `namespace Papers.arxiv_1710_10875`.

## Source & Attribution

- **Title**: *Shifts of the prime divisor function of Alladi and Erdős*
- **Author(s)**: Snehal Shekatkar, Tian An Wong
- **Copyright**: Copyright © 2017 Snehal Shekatkar, Tian An Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.10875 (`arXiv:1710.10875`, version `arXiv:1710.10875v1`); arXiv math.NT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes the shifted prime divisor functions $B_a(n)$ and $\beta_a(n)$ (`AlladiErdos.tex`, `arXiv:1710.10875v1`), their average orders, local densities, modulo-$q$ distribution, Dirichlet series, dynamical orbits, finite cycles, Table 1 cycle verifications, ascending chains, extensions to $\mathbb{Z}$ and $\mathbb{Q}$, and prime-divisor-sum fibres. Note that in `AlladiErdos.tex` (`\newtheorem{rem}[thm]{Remark}`), remarks share the section counter, so Section 3 items compile as Lemma 3.1, Proposition 3.2, Remark 3.3, Proposition 3.4, Remark 3.5, Theorem 3.6 (restated in the introduction as Theorem 1.1), Corollary 3.7, Remark 3.8, Proposition 3.9, Remark 3.10, Theorem 3.11 (restated in the introduction as Theorem 1.2), and Remark 3.12.
- **Refuted key claim & statement notes**: Literal Theorem 3.11 (and its introduction restatement, Theorem 1.2) is false for every $\varepsilon(x) \to 0$ and is formally refuted under standard Lean axioms in `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS` (see `## Refuted Key Results` and `## Formalization Notes` below), alongside two sharp repaired fibre theorems (`card_sumPrimeFactors_mem_gt_sqrt_isLittleO` and `card_sumPrimeFactors_mem_subpoly_isLittleO`). Nine repairable statement discrepancies in Section 2, Section 3, and Table 1 are also documented in `## Formalization Notes` below with formal counterexamples and sharp repaired theorems.

## Refuted Key Results

- **Theorem 3.11 (and its introduction restatement, Theorem 1.2)** (`AlladiErdos.tex:383-390` and `AlladiErdos.tex:107-113`, `arXiv:1710.10875v1`): Refuted under standard Lean axioms in `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS` (along with `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_strict`, `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_of_pos_eps`, `Papers.arxiv_1710_10875.exists_counterexample_family_theorem_3_11`, `Papers.arxiv_1710_10875.exists_counterexample_family_shifted_theorem_3_11`, and joint non-vacuity witness `Papers.arxiv_1710_10875.theorem_3_11_EGPS_hypotheses_nonvacuous`; see `## Formalization Notes` below). Because the $x^{1/2 + o(1)}$-smooth integers $n \le x$ have positive lower density $1 - \log 2 \approx 0.3069$ while their average value of $B(n)$ is $O(x^{1/2} / \log x)$, choosing $\mathscr{A}(x) = [1, \lfloor x^{1/2 + \min(0, \varepsilon(x))} \rfloor]$ yields $\#\{n \le x : B(n) \in \mathscr{A}(x)\} \ge \frac{1}{4} x$ for all sufficiently large $x$; two sharp repaired theorems (`Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_gt_sqrt_isLittleO` for $B(n) > \sqrt{x}$ and `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_subpoly_isLittleO` for $|\mathscr{A}| \le x^{\delta(x)}$ with $\delta(x) \to 0$) are also proved in `Papers/arxiv_1710_10875/Fibres.lean`.

No downstream results in `AlladiErdos.tex` depend on Theorem 3.11 (or its introduction restatement, Theorem 1.2); it is the final theorem of the paper, and all other results in `AlladiErdos.tex` are formalized in full.

## Formalization Notes

All counterexamples and disproofs below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_1710_10875`.

### 1. Theorem 3.11 and Introduction Restatement Theorem 1.2 (`AlladiErdos.tex:383-390, 107-113`, `arXiv:1710.10875v1`)

- **Printed statement**: For any fixed function $\varepsilon(x) \to 0$ as $x \to \infty$ and any set $\mathscr{A}$ of at most $x^{1/2 + \varepsilon(x)}$ positive integers, $\#\{n \le x : B(n) \in \mathscr{A}\} = o_\varepsilon(x)$ as $x \to \infty$, uniformly in $\mathscr{A}$.
- **Note**: Unlike the aliquot divisor-sum function $s(n)$ in Pollack–Pomerance–Thompson (`[PPT17]`), the prime divisor sum $B(n)$ takes small values on $x^{1/2}$-smooth integers. For any $\varepsilon(x) \to 0$, setting $y(x) = x^{1/2 + \min(0, \varepsilon(x))}$ and $\mathscr{A}(x) = [1, \lfloor y(x) \rfloor]$ satisfies $|\mathscr{A}(x)| \le x^{1/2 + \varepsilon(x)}$, while the $y(x)$-smooth integers in $[1, x]$ have asymptotic density $1 - \log 2 \approx 0.3069$ and average $B$-value $O(y(x) / \log y(x))$, forcing $\#\{n \le x : B(n) \in \mathscr{A}(x)\} \ge \frac{1}{4} x$ for all sufficiently large $x$.
- **Lean formalization (`Papers/arxiv_1710_10875/Fibres.lean`)**:
  - Faithful statement carriers: `Papers.arxiv_1710_10875.LiteralEGPSFibreClaim` and `Papers.arxiv_1710_10875.LiteralEGPSFibreClaimStrict`.
  - Disproofs and counterexample families: `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS`, `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_strict`, `Papers.arxiv_1710_10875.not_theorem_3_11_EGPS_of_pos_eps`, `Papers.arxiv_1710_10875.exists_counterexample_family_theorem_3_11`, `Papers.arxiv_1710_10875.exists_counterexample_family_shifted_theorem_3_11`.
  - Hypothesis non-vacuity witness: `Papers.arxiv_1710_10875.theorem_3_11_EGPS_hypotheses_nonvacuous`.
  - Sharp repaired theorems: `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_gt_sqrt_isLittleO` and `Papers.arxiv_1710_10875.card_shiftedSumPrimeFactors_mem_gt_sqrt_isLittleO` (restricting to $B(n) > \sqrt{x}$ / $B_a(n) > \sqrt{x}$), and `Papers.arxiv_1710_10875.card_sumPrimeFactors_mem_subpoly_isLittleO` and `Papers.arxiv_1710_10875.card_shiftedSumPrimeFactors_mem_subpoly_isLittleO` (for subpolynomial sets $|\mathscr{A}| \le x^{\delta(x)}$ with $\delta(x) \to 0$).

### 2. Section 2, paragraph 1 (`AlladiErdos.tex:121`, `arXiv:1710.10875v1`)

- **Printed statement**: "First, from the fact that $B(n^k)=kn$ it follows that if $n$ is composite then $B_a(n^k)=kn$."
- **Note**: Complete additivity gives $B(n^k) = k B(n)$, which equals $k n$ when $n = p$ is prime (for $k \ge 2$, $p^k$ is composite so $B_a(p^k) = k p$), whereas for composite $n = 6$ and $k = 2$ one has $B_a(6^2) = B(36) = 10 \neq 12$.
- **Lean formalization (`Papers/arxiv_1710_10875/Defs.lean`)**: Counterexamples `sumPrimeFactors_six_sq_ne` and `shiftedSumPrimeFactors_six_sq_ne`; repaired identities `shiftedSumPrimeFactors_pow_of_two_le` and `shiftedSumPrimeFactors_prime_pow`.

### 3. Proposition 2.1(c) (`AlladiErdos.tex:137-140`, `arXiv:1710.10875v1`)

- **Printed statement**: "For any fixed integer $N$, the set $\#|B_a(n) - \beta_a(n) = N|$ has positive natural density. In other words, $\lim_{n\to\infty} \frac{n}{B_a(n) - \beta_a(n)} > 0$."
- **Note**: Because $B_a(n) - \beta_a(n) = \sum_{p \mid n} (v_p(n) - 1) p$, the fibre is empty (density $0$) whenever $N < 0$ or $N = 1$, and has strictly positive natural density for every $N \in \mathbb{N}$ with $N \neq 1$. Moreover, the displayed pointwise limit $\lim_{n \to \infty} n / (B_a(n) - \beta_a(n))$ in eq. `(2.3)` does not exist in $\mathbb{R}$ (along $n = 2^{k+1}$ the ratio equals $2^k / k \to \infty$).
- **Lean formalization (`Papers/arxiv_1710_10875/AverageOrder.lean`, `LocalDensity.lean`)**: Counterexamples `shiftedSumPrimeFactors_sub_eq_empty_of_lt_zero_or_eq_one`, `hasAsymptoticDensity_shiftedSumPrimeFactors_sub_zero_of_lt_zero_or_eq_one`, and `not_tendsto_self_div_shiftedSumPrimeFactors_sub`; repaired positive-density theorem `exists_pos_density_shiftedSumPrimeFactors_sub`.

### 4. Section 2, distribution paragraph (`AlladiErdos.tex:172`, `arXiv:1710.10875v1`)

- **Printed statement**: "Recall that in the case of $a=0$, we have that $B_0(n)$ and $\beta_a(n)$ are additive..."
- **Note**: Typographical subscript $\beta_a(n)$ for $\beta_0(n)$: for every $a \neq 0$, $\beta_a(2 \cdot 3) = 5 \neq 5 + 2a = \beta_a(2) + \beta_a(3)$.
- **Lean formalization (`Papers/arxiv_1710_10875/Defs.lean`)**: Counterexamples `shiftedSumDistinctPrimeFactors_two_mul_three` and `not_isAdditive_shiftedSumDistinctPrimeFactors`; repaired statement `shiftedSumDistinctPrimeFactors_zero_mul_of_coprime`.

### 5. Theorem 2.3(a), eqs. `(2.8)` and `(2.9)` (`AlladiErdos.tex:177-179, 187-190`, `arXiv:1710.10875v1`)

- **Printed statement**: Eq. `(2.8)` writes $\sum_{n=1}^\infty (-1)^{B_a(n)} = O(x\exp(c_0(\log x)^{2/3}))$ for even $a$, and eq. `(2.9)` writes $\sum_{n=1}^\infty (-1)^{B_a(n)} n^{-s} = \frac{2^s+1}{2^s-1}\frac{\zeta(2s)}{\zeta(s)} - 2P(s)$ for odd $a$.
- **Note**: In eq. `(2.8)`, the infinite sum diverges (`|(-1)^{B_a(n)}| = 1`) and Alladi–Erdős Theorem 3.1 gives the finite-sum bound $\sum_{n \le x} (-1)^{B_a(n)} = O(x \exp(-c_0 \sqrt{\log x}))$ for even $a$ (which fails for odd $a$). In eq. `(2.9)`, for odd $a$ and odd primes $p$, $(-1)^{B_a(p)} - (-1)^{B(p)} = +1 - (-1) = +2$ (and $-2$ at $p = 2$), so the prime-zeta correction is $+2(P(s) - 2 \cdot 2^{-s})$ rather than $-2 P(s)$.
- **Lean formalization (`Papers/arxiv_1710_10875/Distribution.lean`)**: Counterexamples `not_summable_neg_one_pow_shiftedSumPrimeFactors`, `not_exists_exp_sqrt_log_bound_shiftedSumPrimeFactors_of_odd`, `LSeries_neg_one_pow_shiftedSumPrimeFactors_ne_sub_two_primeZeta`, and `LSeries_neg_one_pow_shiftedSumPrimeFactors_one_at_two_ne`; repaired statements `exists_abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_of_even` and `LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd`.

### 6. Remark 3.5 (`AlladiErdos.tex:266-268`, `arXiv:1710.10875v1`)

- **Printed statement**: Choosing the largest prime dividing $p - q$ (where $q$ is the largest prime below $p$) produces the smallest composite solution $n$ to $B(n) = p$.
- **Note**: At $p = 37$ ($q = 31$, $p - q = 6$), choosing the largest prime $3 \mid 6$ gives $31 \cdot 3^2 = 279$, whereas $31 \cdot 2^3 = 248 < 279$ satisfies $B(248) = 37$.
- **Lean formalization (`Papers/arxiv_1710_10875/Iterates.lean`)**: `smallest_composite_sumPrimeFactors_eq_37`.

### 7. Theorem 3.6 and Introduction Restatement Theorem 1.1 (`AlladiErdos.tex:279-282, 101-103`, `arXiv:1710.10875v1`)

- **Printed statement**: "There exists finitely many cycles for each $a$, and all integers iterate to cycles."
- **Note**: For $a = 0$, $B_0 = B$ fixes every prime number, so there are infinitely many fixed points (trivial cycles); finiteness of cycles and periodic points holds for every nonzero shift $a \neq 0$.
- **Lean formalization (`Papers/arxiv_1710_10875/CyclesAndExtensions.lean`)**: Counterexamples `infinite_fixedPoints_shiftedSumPrimeFactors_zero`, `infinite_periodicPts_shiftedSumPrimeFactorsEndo_zero`, and `infinite_cycles_shiftedSumPrimeFactorsInt_zero`; repaired theorems `finite_cycles_shiftedSumPrimeFactorsNat` ($a \ge 1$), `finite_periodicPts_shiftedSumPrimeFactors_of_ne_zero` ($a \neq 0$), and `finite_cycles_shiftedSumPrimeFactorsInt_of_ne_zero` ($a \neq 0$).

### 8. Section 3.1.3, Table 1 (`AlladiErdos.tex:313, 315, 321`, `arXiv:1710.10875v1`)

- **Printed statement**: Table 1 lists `(5, 15, 9, 6)` at $a = 9$, `(5, 15, 8, 6)` at $a = 11$, and `(5, 16, 8, 6)` at $a = 13$.
- **Note**: Since $5$ is prime, $B_a(5) = 5 + a$ equals $14, 16, 18$ for $a = 9, 11, 13$, giving the cycles `(5, 14, 9, 6)`, `(5, 16, 8, 6)`, and `(5, 18, 8, 6)`.
- **Lean formalization (`Papers/arxiv_1710_10875/CyclesAndExtensions.lean`)**: Counterexample `not_isShiftedCycle_table1_errata`; corrected verifications `table1_cycles_1_to_10` and `table1_cycles_11_to_20`.

### 9. Section 3.2, ascending-step condition (`AlladiErdos.tex:346`, `arXiv:1710.10875v1`)

- **Printed statement**: "Our $B_a(n)$ are simpler in the sense that $B_a(n)>n$ if and only if $n$ is prime and $a>1$..."
- **Note**: For every positive integer $n \ge 1$ and $a \in \mathbb{Z}$, $B_a(n) > n$ holds if and only if $n$ is prime and $a \ge 1$ (since $B_1(p) = p + 1 > p$ for every prime $p$, e.g., $B_1(2) = 3 > 2$).
- **Lean formalization (`Papers/arxiv_1710_10875/CyclesAndExtensions.lean`)**: Sharp characterization `shiftedSumPrimeFactors_gt_self_iff` and counterexample `shiftedSumPrimeFactors_one_two_gt` at $a = 1, n = 2$.

### 10. Section 3.3, prime-divisor fibres (`AlladiErdos.tex:363`, `arXiv:1710.10875v1`)

- **Printed statement**: "In fact, the solutions to $B_a(n) = m$ for a fixed $m$ are given precisely by the prime partitions $\kappa(m)$ of $m$..."
- **Note**: As noted in the preceding paragraph of Section 3.3, shifting at primes replaces a prime solution $m$ by $m - a$ (when prime), so for $a \neq 0$ the fibre cardinality $\#\{n \ge 1 : B_a(n) = m\}$ can differ from $\kappa(m)$ by $\pm 1$ (e.g., at $a = 1$, $\#\{n \ge 1 : B_1(n) = 2\} = 0 \neq 1 = \kappa(2)$ and $\#\{n \ge 1 : B_1(n) = 4\} = 2 \neq 1 = \kappa(4)$).
- **Lean formalization (`Papers/arxiv_1710_10875/PrimePartitions.lean`)**: Counterexamples `card_shiftedFibre_one_two_ne` and `card_shiftedFibre_one_four_ne`; exact identity `card_shiftedFibre_add_ite_eq` and bound `abs_card_shiftedFibre_sub_primePartitionCount_le_one`, from which Proposition 3.9 (`isEquivalent_log_card_shiftedFibre`) follows for every $a \in \mathbb{Z}$.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_1710_10875.lean` | Umbrella module exporting all submodules in `Papers.arxiv_1710_10875`. |
| `Papers/arxiv_1710_10875/Defs.lean` | Shifted functions $B_a, \beta_a$ (`shiftedSumPrimeFactors`, `shiftedSumDistinctPrimeFactors`), Section 2 power and restricted-additivity properties + counterexamples, and `IsUniformlyDistributedMod` + Weyl's criterion on `ZMod q`. |
| `Papers/arxiv_1710_10875/DistinctPrimeOrder.lean` | Classical Alladi–Erdős asymptotic $\sum_{n \le x} \beta(n) \sim \frac{\pi^2 x^2}{12 \log x}$ (`tendsto_sum_sumDistinctPrimeFactors_div`) proved from PNT and $\zeta(2) = \pi^2/6$. |
| `Papers/arxiv_1710_10875/AverageOrder.lean` | Proposition 2.1(a),(b) (`isEquivalent_sum_shiftedSumPrimeFactors`, `isEquivalent_sum_shiftedSumDistinctPrimeFactors`, `sum_shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors_isBigO`) and Proposition 2.1(c) counterexamples. |
| `Papers/arxiv_1710_10875/LocalDensity.lean` | Repaired Proposition 2.1(c) (`exists_pos_density_shiftedSumPrimeFactors_sub`) and Corollary 2.2 (`card_shiftedSumPrimeFactors_sub_eq_isBigO`, `card_shiftedSumPrimeFactors_sub_ge_le`). |
| `Papers/arxiv_1710_10875/Distribution.lean` | Theorem 2.3(a),(b) (`exists_abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_of_even`, `isUniformlyDistributedMod_shiftedSumPrimeFactors`), Dirichlet series identities (`LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd`), and Corollary 2.4 (`tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_even`). |
| `Papers/arxiv_1710_10875/Iterates.lean` | Periodic points, cycles, stopping times, Lemma 3.1, Proposition 3.2 (`a = 1`), Remark 3.3, Proposition 3.4, and Remark 3.5 counterexample at `p = 37`. |
| `Papers/arxiv_1710_10875/CyclesAndExtensions.lean` | Theorem 3.6 (intro restatement: Theorem 1.1), `a = 39` cycles, Table 1 (`a = 1..20`) + corrections, sign patterns, Corollary 3.7, and Remark 3.8 extensions to `ℤ` and `ℚ`. |
| `Papers/arxiv_1710_10875/PrimePartitions.lean` | Section 1 unshifted fixed-point convergence, Section 3.3 prime-partition bijection, shifted fibre $\pm 1$ comparison, Proposition 3.9 (`isEquivalent_log_card_shiftedFibre`), and Remark 3.10 recurrence. |
| `Papers/arxiv_1710_10875/SmoothFibreBounds.lean` | Smooth-number, Mertens-sum, Markov, and injective largest-prime-factor bounds supporting Section 3.3. |
| `Papers/arxiv_1710_10875/Fibres.lean` | Refutation (`not_theorem_3_11_EGPS`) and sharp repairs of Theorem 3.11 (intro restatement: Theorem 1.2), plus Remark 3.12 (`B_a(n) > s(n)` witnesses). |
