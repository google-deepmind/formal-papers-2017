# Generalized Cosecant Numbers and the Hurwitz Zeta Function (`arXiv:1702.04090`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta Function*
(`arXiv:1702.04090`, submitted 2017-02-14, updated 2018-08-09) in Lean 4 (`v4.36.0`), under
standard Lean axioms.

## Formalization Notes

All notes below refer strictly to the compiled text of Victor Kowalenko, *Generalized Cosecant
Numbers and the Hurwitz Zeta Function* (`arXiv:1702.04090`, submitted 2017-02-14, updated
2018-08-09; `main.tex` lines 1–765), using compiled equation numbers (1)–(50) and compiled Table
numbers 1–4. All formal statements and counterexamples live inside
`namespace Papers.arxiv_1702_04090`.

1. **Section 1, line 99 ($c_4$ vs. $c_3$)**:
   - *Source text*: `"$c_0=1$, $c_1=1/6$, $c_2=7/360$, $c_4=31/3\cdot 7!$"`.
   - *Clarification & adjustment*: The sequence skips $c_3$: the value $\frac{31}{3 \cdot 7!} =
     \frac{31}{15120}$ equals $c_3$, whereas $c_4 = \frac{127}{604800}$.
   - *Lean witness / adjusted form*: `cosecantNumber_three`, `cosecantNumber_four`, and
     `cosecantNumber_four_ne_paper_example` (`Defs.lean`).

2. **Section 2, Eq. (8) (lines 193–200, unspecialized $(\rho)_{N_k}$ at $\rho = -1$)**:
   - *Source text*: After specializing to $\rho = -1$, Eq. (8) prints
     $\sum (-1)^{N_k} (\rho)_{N_k} \prod_{i=1}^k \bigl(\frac{1}{(2i+1)!}\bigr)^{\lambda_i}
     \frac{1}{\lambda_i!} = \frac{1}{(2k+1)!}$ with $(\rho)_{N_k}$ unspecialized.
   - *Clarification & adjustment*: Specializing $(\rho)_{N_k}$ to $(-1)_{N_k}$ as indicated in the
     preceding prose yields the exact reciprocal odd-factorial identity for all $k \ge 0$ (whereas
     for general $\rho \ne -1$, e.g. $\rho = 1$ and $k = 1$, the left-hand side equals
     $-1/6 \ne 1/6$).
   - *Lean declarations*: `genCosecant_neg_one` and `sum_partitionMult_neg_one` (`Defs.lean`).

3. **Section 2, partition sign-alternation rule (lines 229–232)**:
   - *Source text*: Following Eq. (9), the prose states that for even $k$, partition contributions
     of even length $N_k$ are positive and those of odd length are negative (and conversely for odd
     $k$), without specifying a sign restriction on $\rho$.
   - *Clarification & adjustment*: Because each summand carries the rising Pochhammer factor
     $(\rho)_{N_k}$, the sign alternation requires $\rho > 0$ (where $(\rho)_{N_k} > 0$). For
     $\rho < 0$, the factor $(\rho)_{N_k}$ can change sign (for example, at $k = 2$, $\rho = -1/2$,
     and the partition $\{1, 1\}$ of length $N_2 = 2$, $k + N_2 = 4$ is even yet
     $(-1/2)_2 = -1/4 < 0$, making the contribution negative). The Lean theorems explicitly assume
     $0 < \rho$.
   - *Lean declarations*: `partitionContribution`, `genCosecant_eq_sum_partitionContribution`,
     `partitionContribution_pos_of_even`, and `partitionContribution_neg_of_odd`
     (`GeneratingSeries.lean`).

4. **Section 2, Table 2 ($k = 6$, line 253)**:
   - *Source text*: In Table 2 ($k = 6$), the $\rho^2$ coefficient inside
     $\frac{2}{9 \cdot 15!}(\dots)$ is printed as `3327594`.
   - *Clarification & adjustment*: Comparing against Eq. (10) (`1/(5884534656000) * (... +
     3327584 \rho^2 + ...)`) and direct series expansion, the exact coefficient is `3327584`.
   - *Lean witness / adjusted form*: `genCosecant_table2_six` and
     `genCosecantPoly_six_coeff_two_ne_table2` (`GeneratingSeries.lean`).

5. **Section 3, Eq. (13) (lines 362–367)**:
   - *Source text*: The intermediate display in Eq. (13) writes $C_{k, k-1} = \frac{1}{(3!)^k k!}
     \sum_{i=1}^{k-1} i - \frac{1}{5 \cdot (3!)^{k-2} (k-2)!} = \frac{1}{5 \cdot (3!)^k (k-2)!}$
     (and line 362 prose prints $(3!)^{k-1}$ in place of $(3!)^{k-2}$).
   - *Clarification & adjustment*: The subtracted term omits the factorial on $5!$; the exact middle
     term is $\frac{1}{5! \cdot (3!)^{k-2} (k-2)!}$, after which the right-hand side
     $\frac{1}{5 \cdot (3!)^k (k-2)!}$ holds for all $k \ge 2$.
   - *Lean witness / adjusted form*: `cosecantPolyCoeff_sub_one_eq_two_partitions`,
     `cosecantPolyCoeff_sub_one`, and `cosecantPolyCoeff_sub_one_ne_paper_mid`
     (`PolynomialAsymptotics.lean`).

6. **Section 3, Eq. (16) (lines 386–389, nested-sum Stirling formula)**:
   - *Source text*: Eq. (16) prints $s_k^{(k-j)} = (-1)^j \sum_{i_j=j}^{k-1} i_j
     \sum_{i_{j-1}=j-1}^{i_j-1} \sum_{i_{j-2}=j-2}^{i_{j-1}-1} i_{j-2} \cdots
     \sum_{i_1=1}^{i_2-1} i_1$.
   - *Clarification & adjustment*: The inner index factor $i_{j-1}$ is omitted immediately after
     $\sum_{i_{j-1}=j-1}^{i_j-1}$. Including every factor $i_j i_{j-1} \cdots i_1$ yields the exact
     elementary symmetric sum over $1 \le i_1 < \dots < i_j \le k - 1$ for all $j < k$.
   - *Lean declarations*: `stirlingNestedSum`, `signedStirlingFirst_sub_eq_nestedSum`, and
     `signedStirlingFirst_sub_eq_sum_strictMono` (`PolynomialCoeffs.lean`).

7. **Section 3, odd-$\ell$ divisibility of $r_\ell(k)$ (lines 404–405)**:
   - *Source text*: "For odd values of $\ell$ the polynomials [in Table 3] possess a common external
     factor of $k(k-1)$."
   - *Clarification & adjustment*: Divisibility by $k(k-1)$ holds for all odd $\ell \ge 3$, but does
     not apply to $\ell = 1$, where $r_1(k) = 1$ (degree $0$) is not divisible by $k(k-1)$. The Lean
     theorem explicitly assumes $3 \le \ell$.
   - *Lean declarations*: `stirlingRatioPoly_one` and
     `X_mul_X_sub_one_dvd_stirlingRatioPoly_of_odd` (`PolynomialCoeffs.lean`).

8. **Section 3, Table 3 ($\ell = 8$ and $\ell = 9$, lines 408–434)**:
   - *Source text*: In compiled Table 3 (the Stirling ratio polynomials $r_\ell(k)$; source TeX
     label `table4`):
     - Row $\ell = 8$ prints $\frac{1}{3840}(135 k^7 - 1260 k^6 + 3150 k^5 - 840 k^4 - 2345 k^3 -
       540 k^2 - 66262636 k + 596367504)$.
     - Row $\ell = 9$ prints $\frac{1}{768} k(k-1)(15 k^7 - 180 k^6 + 630 k^5 - 448 k^4 - 665 k^3 +
       100 k^2 + 404 k - 144)$.
   - *Clarification & adjustment*:
     - For $\ell = 8$, the linear and constant terms in the numerator are $+404 k + 144$ (the
       printed expression agrees only at $k = 9$ and differs for all $k \ge 10$, e.g. at $k = 10$).
     - For $\ell = 9$, `stirlingRatioPoly 9` has degree $8 = 9 - 1$, namely
       $\frac{1}{768} k(k-1)(15 k^6 - 165 k^5 + 465 k^4 + 17 k^3 - 648 k^2 - 548 k - 144)$, rather
       than the printed degree-$9$ polynomial.
   - *Lean witness / adjusted form*: `stirlingRatioPoly_eight`, `stirlingRatioPoly_nine`,
     `table4_row8_counterexample`, and `table4_row9_counterexample` (`PolynomialAsymptotics.lean`;
     counterexample names follow the source TeX label `table4`).

9. **Section 3, Table 4 (lines 501–525)**:
   - *Source text*: Compiled Table 4 (the ratio $\beta(\rho, k)$; source TeX label `table3`) reports
     $\beta(10, 12) = 0.801477$, $\beta(100, 12) = 0.999676$, and $\beta(100, 15) = 0.992370$ (and
     line 502 states all 35 entries are truncated to six decimal places "with no rounding-off").
   - *Clarification & adjustment*: Exact rational evaluation gives
     $\beta(10, 12) \in (0.801417, 0.801418)$ (`0.801417045...`),
     $\beta(100, 12) \in (0.999875, 0.999876)$ (`0.999875927...`), and
     $\beta(100, 15) \in (0.999236, 0.999237)$ (`0.999236528...`), so all three printed values
     differ from the true ratio even under 6-decimal rounding. (Ten additional entries are rounded
     rather than truncated.)
   - *Lean witness / adjusted form*: `genCosecantRatio_table3_k6`..`genCosecantRatio_table3_k15` and
     `table3_errata_counterexamples` (`PolynomialAsymptotics.lean`; declaration names follow the
     source TeX label `table3`).

10. **Section 4, Eq. (29) (line 543)**:
    - *Source text*: $s(v, n) = \sum_{1 \le i_1 < i_2 < \dots < i_n < v - 1} x_{i_1} \cdots x_{i_n}$.
    - *Clarification & adjustment*: The strict inequality $i_n < v - 1$ drops the term $(v - 1)^2$
      and yields $s(v - 1, n)$ instead of $s(v, n)$; the intended upper bound is $i_n \le v - 1$.
    - *Lean witness / adjusted form*: `quadEsymm_eq_sum_strictMono` and
      `sum_strictMono_lt_sub_one_ne_quadEsymm` (`SymmetricSums.lean`).

11. **Section 4, Eq. (33) (lines 575–578)**:
    - *Source text*: $s(v, v-4) = \frac{1}{2} \Gamma(v)^2 (\dots)$.
    - *Clarification & adjustment*: The outer prefactor carried from Eq. (32) is $1/6$, not $1/2$
      (which evaluates to $3$ instead of $s(4, 0) = 1$ at $v = 4$). (In Eq. (34), line 584 also
      prints a stray closing delimiter `\Bigr)` before the final term.)
    - *Lean witness / adjusted form*: `quadEsymm_sub_four_eq_triple_sum` and
      `quadEsymm_sub_four_ne_paper_eq14` (`SymmetricSumsLowOrder.lean`).

12. **Section 4, Eq. (35) and partition-prose prefactor (lines 589–593, 600–603)**:
    - *Source text*: Eq. (35) writes $\prod_{i=1}^{v-1} \prod_{k=1}^{\ell-1} i^2 / j_k^2$ and then
      factors out $\frac{\Gamma(v)^2}{(\ell - 1)!}$; the prose on lines 600–603 expands the
      distinct-index sum inside $\frac{\Gamma(v)^2}{(\ell - 1)!}$ with sign $(-1)^{N_k + 1}$ and
      prefactor $N_k! / \prod_r (r^{m_r} m_r!)$.
    - *Clarification & adjustment*: In Eq. (35), $\prod_{k=1}^{\ell-1} 1/j_k^2$ belongs outside
      $\prod_{i=1}^{v-1} i^2 = \Gamma(v)^2$. Inside $\frac{\Gamma(v)^2}{(\ell - 1)!}$, each
      multiplicity tuple $m \vdash \ell - 1$ carries sign $(-1)^{\ell - 1 - N_m}$ (not
      $(-1)^{N_m + 1}$) and numerator $(\ell - 1)!$ (not $N_m!$), which cancels the outer
      $1/(\ell - 1)!$ to yield $\Gamma(v)^2 \sum_{m \vdash \ell - 1} (-1)^{\ell - 1 - N_m}
      \prod_r P_r^{m_r} / (r^{m_r} m_r!)$. At $(v, \ell) = (4, 3)$ the literal combined formula
      evaluates to $-3409/144 \ne 14$, and at $(v, \ell) = (5, 4)$ (where $(-1)^{N+1} = (-1)^{3-N}$
      matches) it still disagrees because of $N!$ versus $3!$.
    - *Lean witness / adjusted form*: `quadEsymm_sub_eq_prod_mul_sum_strictMono`,
      `quadEsymm_sub_ne_nested_prod_eq14b`, `quadEsymm_sub_eq_sum_partitionMult`,
      `quadEsymm_sub_ne_paper_prose_partition`, and `quadEsymm_sub_four_ne_paper_prose_partition`
      (`SymmetricSums.lean`).

13. **Section 4, Eqs. (42) and (44) (lines 651–665)**:
    - *Source text*: The truncated expansion Eq. (42) and its evaluation Eq. (44) state an
      $O(1/v^2)$ error for $c_{2v, v-1} / (2^{2-2v} \binom{2v-1}{v})$.
    - *Clarification & adjustment*: Because the product $\prod_{j=1}^k (1 - j/v)/(1 + j/v)$ is
      truncated termwise in $1/v$ for fixed $k$ and summed to $k = v - 1$, the omitted higher-order
      terms contribute an $O(1)$ oscillating bias along even $v$ (converging to $\pi/4 + 1/4$ in
      Eq. (42) and $\pi/4 - 1/4$ in Eq. (44), where the alternating floor term also has the opposite
      sign). Using two-sided Wallis bounds establishes the leading limit $\pi/4$ and the sharp
      asymptotic $\pi/4 + \pi/(16v) + O(1/v^2)$.
    - *Lean witness / adjusted form*: `tendsto_centralCosecantScaled`,
      `isBigO_centralCosecantScaled_sub`, `not_isBigO_paper_eq15f`, and `not_isBigO_paper_eq15h`
      (`CentralCosecant.lean`).

## Source & Attribution

- **Title**: *Generalized Cosecant Numbers and the Hurwitz Zeta Function*
- **Author(s)**: Victor Kowalenko
- **Copyright**: Copyright © 2017 Victor Kowalenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1702.04090 (`arXiv:1702.04090v2`, submitted 2017-02-14, updated 2018-08-09); arXiv math.NT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live strictly inside `namespace Papers.arxiv_1702_04090` and are proved from
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open conjectures. Every compiled
section (Sections 1–4, Eqs. (1)–(50), Tables 1–4, Mathematica `DS[6]` / `Out[2]` checks, and
Wolstenholme evaluations) is covered; typographical, domain-condition, and asymptotic discrepancies
identified in the preprint are documented with compiling witnesses and adjusted statements in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_1702_04090/Defs.lean` — partition-multiplicity bijection with `Nat.Partition`,
  Table 1 partition enumeration and multinomial check, Gamma/Pochhammer identities, formal
  generating series (`sincEvenSeries`, `cosEvenSeries`, `negLogSincEvenSeries`), `genCosecantPoly`,
  `genCosecant`, `cosecantNumber`, second-order shift recurrence in $\rho$, `genSecant` (Eq. (11)),
  `brcpPartitionSum` (`DS[6]`), the $\rho = -1$ identity (Eq. (8)), and $c_0, \dots, c_4$.
- `Papers/arxiv_1702_04090/GeneratingSeries.lean` — Bernoulli and Riemann zeta formulas (Eqs. (3)–(4)),
  positivity and large-$k$ asymptotic $c_k \pi^{2k} \to 2$, cosecant-squared identities (Eq. (7)),
  complex and real analytic convergence on $\|z\| < \pi$ and $(0, \pi)$ with complex/real divergence
  on $\|z\| \ge \pi$ (Eqs. (1), (5)–(6)), partition sign parity for $\rho > 0$, explicit evaluations
  up to $k = 15$ (Eqs. (9)–(10), Table 2), and `Out[2]` at $k = 7$.
- `Papers/arxiv_1702_04090/PolynomialCoeffs.lean` — polynomial coefficients $C_{k, i}$, exact degree
  $k$, strict positivity $C_{k, i} > 0$, signed Stirling numbers of the first kind (Eqs. (14)–(16)),
  and the ratio polynomial recurrence determining Table 3 (`stirlingRatioPoly`, odd-$\ell$
  divisibility for $\ell \ge 3$).
- `Papers/arxiv_1702_04090/PolynomialAsymptotics.lean` — explicit Table 3 polynomials
  $r_2, \dots, r_{10}$ (with counterexamples to rows $\ell = 8, 9$), closed-form Stirling formulas
  (Eq. (17)), top leading coefficients $C_{k, k-\ell}$ for $\ell = 0, \dots, 4$ (Eqs. (12)–(13),
  (18)–(26)), four-term large-$|\rho|$ approximation `genCosecantApprox` (Eq. (27)),
  $O(\|\rho\|^{k-4})$ remainder, $\beta(\rho, k) \to 1$, strict bounds $0 < \beta(\rho, k) < 1$
  ($k \ge 5$), exact 6-decimal verification of all 35 Table 4 entries, and counterexamples to the
  three misprinted Table 4 entries.
- `Papers/arxiv_1702_04090/SymmetricSums.lean` — shifted Hurwitz zeta (`lerchZeta 0 a s`),
  quadratic elementary symmetric polynomials $s(v, n)$, central Gamma identity (Eq. (28)),
  repaired Eq. (29), low-$n$ closed forms (Eq. (30)), Newton's recurrence for reciprocal square
  sums, and general partition-multiplicity expansion of $s(v, v - \ell)$ (Eq. (35)).
- `Papers/arxiv_1702_04090/SymmetricSumsLowOrder.lean` — explicit formulas for $s(v, v-3)$,
  $s(v, v-4)$, and $s(v, v-5)$ (Eqs. (31) and (34)), distinct-index triple sum (Eq. (32)), and
  adjusted inclusion-exclusion formula (Eq. (33)).
- `Papers/arxiv_1702_04090/CentralCosecant.lean` — central cosecant numbers $c_{2v, v-1}$:
  Gamma/Beta identities (Eq. (36)), odd trigonometric power integrals and binomial expansions
  (Eqs. (37)–(40)), digamma $\beta$ relation (Eq. (43)), sharp Wallis asymptotic
  $\pi/4 + \pi/(16v) + O(1/v^2)$, and asymptotic counterexamples to Eqs. (42) and (44).
- `Papers/arxiv_1702_04090/HurwitzZeta.lean` — exact values $\zeta(6), \zeta(8), \zeta(10)$,
  generalized harmonic bridge (`Harmonic.genHarmonic`), Eqs. (45)–(49), Riemann zeta limits
  (Eq. (50) and even-order counterparts), Wolstenholme checks, and joint intended-domain check at
  $v = 6$.
