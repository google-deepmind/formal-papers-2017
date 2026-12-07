# Formalization of arXiv:1701.06194v1 — *$I$-prime ideals*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`I-prime_ideal.tex` (`arXiv:1701.06194v1`, Ismael Akray, *$I$-prime
ideals*). Each entry gives the exact source location and version, a factual explanation, a compiling
Lean 4 counterexample on genuine commutative rings satisfying all standing assumptions of the paper,
and the sharp amended theorem formalized in `Papers/arxiv_1701_06194/Structure.lean` or
`Papers/arxiv_1701_06194/Characterizations.lean` under `namespace Papers.arxiv_1701_06194`.

### 1. Theorem 2.11(3) (`arXiv:1701.06194v1`, `I-prime_ideal.tex`, lines 171–182): missing nonzero hypothesis `a ≠ 0`

- **Source statement (`arXiv:1701.06194v1`, `I-prime_ideal.tex`, lines 171–177)**:
  > Let $a$ be a non-unit element in $R$. ... Let $(R, m)$ be quasi-local ring. Then (3) $(a)$ is
  > $m$-prime if and only if $a$ is irreducible.
- **Note**: The source does not exclude $a = 0$. When $a = 0$ in any quasi-local commutative
  ring $(R, m)$, $0$ is a non-unit and $(0) - m(0) = \emptyset$, so $(0)$ is vacuously $m$-prime.
  However, $0$ is not irreducible:
  - Under standard irreducibility (`Irreducible`, requiring $a = xy \implies x \in R^\times \lor y \in R^\times$),
    $0 = 0 \cdot 0$ factors into two non-units in every quasi-local ring.
  - Even under the associate-irreducibility condition stated inline in the proof on line 181
    ("$a = xy$ implies that $x \in (a)$ or $y \in (a)$", following Anderson and Valdez-Leon for rings
    with zero divisors), $0$ fails to be associate-irreducible in any non-domain quasi-local ring:
    for example, in $R = \mathbb{Z}/4\mathbb{Z}$ with nonzero proper maximal ideal $m = (2)$,
    $0 = 2 \cdot 2$ while $2 \notin (0)$.
  In the proof (line 181), the equivalence "$xy \in (a) - m(a) \iff xy = za$ for some unit $z \in R$"
  breaks down at $a = 0$ because $(0) - m(0) = \emptyset$ whereas $0 = 1 \cdot 0$ (and $2 \cdot 2 = 1 \cdot 0$
  in $\mathbb{Z}/4\mathbb{Z}$).
- **Lean counterexample**: `Papers.arxiv_1701_06194.isIPrime_maximalIdeal_span_zero_zmod4_counterexample` in
  `Papers/arxiv_1701_06194/Structure.lean` proves that in the quasi-local ring `ZMod (2 ^ 2)`
  ($\mathbb{Z}/4\mathbb{Z}$, whose maximal ideal $(2)$ is nonzero and proper), `0` is a non-unit and
  `(0)` is `maximalIdeal`-prime, while both `¬ Irreducible (0 : ZMod (2 ^ 2))` and the negation of
  associate-irreducibility (`0 = 2 * 2` with `2 ∉ (0)`) hold.
- **Sharp amended statements**: Adding `a ≠ 0`,
  `Papers.arxiv_1701_06194.isIPrime_maximalIdeal_span_singleton_iff_irreducible` and
  `Papers.arxiv_1701_06194.isIPrime_maximalIdeal_span_singleton_iff_forall_mul_mem` in
  `Papers/arxiv_1701_06194/Structure.lean` prove that in any quasi-local commutative ring `(R, m)`,
  for every nonzero non-unit `a : R`, `IsIPrime (span {a}) (IsLocalRing.maximalIdeal R)` is
  equivalent both to `Irreducible a` and to `∀ x y : R, a = x * y → x ∈ span {a} ∨ y ∈ span {a}`.

### 2. Theorem 2.15 (`arXiv:1701.06194v1`, `I-prime_ideal.tex`, lines 226–238): omitted prime-factor branch in Types (2) and (3)

- **Source statement (`arXiv:1701.06194v1`, `I-prime_ideal.tex`, lines 226–231)**:
  > For $i = 1, 2$ let $R_i$ be ring and $I_i$ ideal of $R_i$. Let $I = I_1 \times I_2$. Then the
  > $I$-prime ideals of $R_1 \times R_2$ have exactly one of the following three types:
  > (1) $P_1 \times P_2$, where $P_i$ is a proper ideal of $R_i$ with $I_i P_i = P_i$.
  > (2) $P_1 \times R_2$ where $P_1$ is an $I_1$-prime of $R_1$ and $I_2 R_2 = R_2$.
  > (3) $R_1 \times P_2$, where $P_2$ is an $I_2$-prime of $R_2$ and $I_1 R_1 = R_1$.
- **Note**: Every prime ideal of $R_1 \times R_2$ is $I$-prime for every ideal
  $I = I_1 \times I_2$, including when $I_1$ and $I_2$ are proper ideals. In particular, if $P_1$ is
  a prime ideal of $R_1$ and $I_2 \subsetneq R_2$ is proper (so $I_2 R_2 = I_2 \ne R_2$), then
  $P_1 \times R_2$ is prime in $R_1 \times R_2$ and hence $(I_1 \times I_2)$-prime, yet:
  - it is not of Type (1) (since $R_2$ is not a proper ideal of $R_2$, and $I_1 P_1 \ne P_1$ in
    general);
  - it is not of Type (2) as stated (since $I_2 R_2 \ne R_2$);
  - it is not of Type (3) as stated (since $P_1 \ne R_1$).
  In the proof (line 237), after deducing $P_2 = R_2$ and that $P_1$ is $I_1$-prime, the argument
  concludes without establishing $I_2 R_2 = R_2$: when $I_2 \ne R_2$, the $(I_1 \times I_2)$-primality
  of $P_1 \times R_2$ instead forces $P_1$ to be prime (since
  $(a, 1)(b, 1) = (ab, 1) \in (P_1 \times R_2) - (I_1 P_1 \times I_2)$ for every $ab \in P_1$).
- **Lean counterexample**: `Papers.arxiv_1701_06194.isIPrime_prod_top_not_top_counterexample` in
  `Papers/arxiv_1701_06194/Characterizations.lean` proves that in $\mathbb{Z} \times \mathbb{Z}$
  with proper ideals $I_1 = I_2 = (0)$ and $P_1 = (2)$, the ideal $(2) \times \mathbb{Z}$ is
  $(0 \times 0)$-prime, while $I_1 P_1 \ne P_1$, $I_2 \mathbb{Z} \ne \mathbb{Z}$, and
  $P_1 \ne \mathbb{Z}$.
- **Sharp amended statement**: `Papers.arxiv_1701_06194.isIPrime_prod_iff` and
  `Papers.arxiv_1701_06194.isIPrime_prod_exclusivity` in
  `Papers/arxiv_1701_06194/Characterizations.lean` establish the exact mutually exclusive
  three-type classification: an ideal $P$ of $R_1 \times R_2$ is $(I_1 \times I_2)$-prime if and
  only if it belongs to **exactly one** of:
  1. $P = P_1 \times P_2$ where $P_1 \ne R_1$, $P_2 \ne R_2$, $I_1 P_1 = P_1$, and $I_2 P_2 = P_2$;
  2. $P = P_1 \times R_2$ where $P_1$ is $I_1$-prime and either $I_2 = R_2$ or $P_1$ is prime;
  3. $P = R_1 \times P_2$ where $P_2$ is $I_2$-prime and either $I_1 = R_1$ or $P_2$ is prime.
  The three sufficiency directions of the paper's stated Types (1)–(3) hold unconditionally and are
  also provided separately as `Papers.arxiv_1701_06194.isIPrime_prod_of_mul_eq`,
  `Papers.arxiv_1701_06194.isIPrime_prod_top_of_isIPrime_of_top`, and
  `Papers.arxiv_1701_06194.isIPrime_top_prod_of_isIPrime_of_top`.

### Minor proof-text notes (non-statement)

The following minor typographical slips in proof text do not affect the truth of the corresponding
statements and were formalized cleanly without altering the statements:

- **Theorem 2.8(2) proof (`arXiv:1701.06194v1`, line 158)**: writes "Let $ab \in J^2 - 0$" where
  $ab \in J - 0$ is intended (since $J^2 = 0$, $J^2 - 0 = \emptyset$).
- **Theorem 2.15 proof (`arXiv:1701.06194v1`, line 237)**: writes
  "$(x, 1)(1, y) = (x, y) \in P_1 \times P_2$" for $x \in P_1 - I_1 P_1$, where choosing $y = 0 \in P_2$
  ensures $(x, 0) \in (P_1 \times P_2) - (I_1 P_1 \times I_2 P_2)$.

## Source & Attribution

- **Title**: *$I$-prime ideals*
- **Author**: Ismael Akray
- **Source**: [arXiv:1701.06194](https://arxiv.org/abs/1701.06194) (`arXiv:1701.06194v1`,
  submitted 2017-01-22; published in *Journal of Algebra and Related Topics* Vol. 4, No. 2 (2016),
  pp. 41–47)
- **Source TeX**: `I-prime_ideal.tex`
- **Copyright / Dedication**: Public-domain dedication by the author under CC0 1.0 Universal
  (no copyright reserved).
- **Source Paper License**: CC0 1.0 Universal (Public Domain Dedication) —
  [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/)
  ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work is offered as-is and without warranties of any kind
  (see Section 4(b) of the CC0 1.0 legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_1701_06194/Basic.lean`, `Papers/arxiv_1701_06194/Structure.lean`,
  `Papers/arxiv_1701_06194/Characterizations.lean`) and accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated Lean 4 formalization adapted from the source
  preprint. No endorsement by or affiliation with the original author is implied.

## Scope & Verification Summary

- **Lean module root**: `Papers.arxiv_1701_06194` (`Basic`, `Structure`, `Characterizations`)
- **Mathematical scope**: Every definition, example, remark, lemma, proposition, theorem, and
  corollary in the compiled source `I-prime_ideal.tex` (`arXiv:1701.06194v1`) is formalized in
  Lean 4 (`v4.36.0`, `module` system) under `namespace Papers.arxiv_1701_06194` on Mathlib's
  canonical `Ideal R`, `Ideal.Quotient`, `IsLocalization` / `Localization`, `IsLocalRing`,
  `PrimeSpectrum`, `IsIdempotentElem.Corner`, and `Ideal.prod` carriers, together with
  `TauCeti.IsIndecomposableModule` and `TauCeti`'s corner compression API, with zero `sorry`s,
  proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement discrepancies**: Two statement discrepancies in `arXiv:1701.06194v1` (Theorem 2.11(3)
  requires `a ≠ 0`, and Theorem 2.15's Types (2)–(3) also allow prime ideals `P₁` or `P₂` without
  `I₂ = ⊤` or `I₁ = ⊤`) are formally shown not to hold as stated via counterexample and repaired
  with sharp equivalences; see `## Formalization Notes`.

## Mathematical Overview

1. **Core Definitions, Quotient Reduction, Monotonicity, and Radical Properties (`Basic.lean`)**:
   - Introduces `IsIPrime`, `IsWeaklyPrime`, `IsAlmostPrime`, and `IsNAlmostPrime` in
     `namespace Papers.arxiv_1701_06194`, with equivalences to `0`-prime, `P`-prime, and
     `P ^ (n - 1)`-prime ideals and invariance under ring equivalences.
   - Proves the quotient characterization `IsIPrime P I ↔ IsWeaklyPrime (P / IP)` (Lemma 2.1),
     monotonicity in `I` and the square criterion `P ^ 2 ≤ I * P` for non-prime `I`-prime ideals
     (Theorem 2.2), the `⋂_{i=1}^∞ P^i`-primality corollary when `I * P ≤ P ^ 3` (Corollary 2.4),
     the radical dichotomy and equality `√P = √(IP)` for non-prime `I`-prime ideals (Remark 2.5,
     Corollary 2.6), and the idempotency of `P ^ 2` when `I * P ≤ P ^ 3` (Remark 2.7).
   - Verifies the separating examples in `ZMod 12` (Example 1.1) and `(ZMod 12)[X]` (Example 2.3).
2. **Idempotent Splittings, Indecomposable Rings, and Principal Ideals (`Structure.lean`)**:
   - Proves direct-product lifting of weakly prime ideals and the Nakayama/Peirce splitting
     theorem for finitely generated `I`-prime ideals with `I * P ≤ P ^ 3` into
     `R ≃+* (1 - e)R × eR` via `peirceRingEquiv` (Theorem 2.8), together with the
     indecomposable-ring and Noetherian-domain corollaries (Corollaries 2.9 and 2.10) and a
     non-degenerate benchmark witness in `TrivSqZeroExt (ZMod 4) (ZMod 4 ⧸ (2)) × ℤ` with strict
     containment `I * P < P`.
   - Proves the principal-ideal criteria (Theorem 2.11), including both the standard
     `Irreducible` and associate-irreducible equivalences for `(a)` being `m`-prime when `a ≠ 0` in
     a quasi-local ring `(R, m)`, plus the `a = 0` counterexample in `ZMod (2 ^ 2)` (`ℤ/4ℤ`).
3. **Colon/Product Characterizations, Quotients, Localizations, and Products
   (`Characterizations.lean`)**:
   - Proves the four-way `List.TFAE` colon-ideal and ideal-product characterization (Theorem 2.12)
     and `P * √(IP) ≤ IP` for non-prime `I`-prime ideals (Corollary 2.13).
   - Proves permanence under quotients `R ⧸ J` (`J ≤ P`) and general localizations `Rₛ` at a
     submonoid `S` disjoint from `P`, with contraction equality `(S⁻¹ P) ∩ R = P` when
     `S⁻¹ P ≠ S⁻¹ (I * P)` (Proposition 2.14).
   - Proves the sharp mutually exclusive classification of `(I₁ × I₂)`-prime ideals in `R₁ × R₂`
     (amended Theorem 2.15) together with the counterexample `(2) × ℤ` in `ℤ × ℤ` with
     `I = (0) × (0)`.

## Source-to-Lean Correspondence

All declarations below live in `namespace Papers.arxiv_1701_06194`.

| Paper Item (`I-prime_ideal.tex`, `arXiv:1701.06194v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Introduction (lines 72–73) | `Basic.lean` | `IsIPrime`, `IsWeaklyPrime`, `IsAlmostPrime`, `IsNAlmostPrime`, `isWeaklyPrime_iff_isIPrime_bot`, `isAlmostPrime_iff_isIPrime_self`, `isNAlmostPrime_iff_isIPrime_pow_sub_one`, `isAlmostPrime_iff_isWeaklyPrime_map_mk`, `isAlmostPrime_of_isIdempotentElem`, `isIPrime_top_of_ne_top` |
| Sec. 1, Example 1.1 (lines 82–85) | `Basic.lean` | `isIPrime_span_four_zmod12`, `not_isPrime_span_four_zmod12`, `not_isWeaklyPrime_span_four_zmod12` |
| Sec. 2, Lemma 2.1 (lines 94–101) | `Basic.lean` | `isIPrime_iff_isWeaklyPrime_map_mk` |
| Sec. 2, Theorem 2.2 (lines 106–114) | `Basic.lean` | `IsIPrime.mono`, `IsIPrime.sq_le_mul_of_not_isPrime`, `IsIPrime.isPrime_of_not_sq_le_mul` |
| Sec. 2, Example 2.3 (lines 116–120) | `Basic.lean` | `isIPrime_span_four_X_zmod12_poly`, `not_isIPrime_bot_span_four_X_zmod12_poly`, `not_isWeaklyPrime_span_four_X_zmod12_poly` |
| Sec. 2, Corollary 2.4 (lines 122–127) | `Basic.lean` | `IsIPrime.isIPrime_iInf_pow_of_mul_le_cube` |
| Sec. 2, Remark 2.5 (lines 130–132) | `Basic.lean` | `IsIPrime.le_radical_mul_or_radical_mul_le`, `not_isPrime_of_lt_radical_mul`, `IsIPrime.isPrime_of_radical_mul_lt` |
| Sec. 2, Corollary 2.6 (lines 134–142) | `Basic.lean` | `IsIPrime.radical_eq_radical_mul_of_not_isPrime` |
| Sec. 2, Remark 2.7 (lines 147–149) | `Basic.lean` | `IsIPrime.sq_eq_mul_of_not_isPrime_of_mul_le_sq`, `IsWeaklyPrime.sq_eq_bot_of_not_isPrime`, `IsIPrime.sq_eq_cube_of_not_isPrime_of_mul_le_cube`, `IsIPrime.isIdempotentElem_sq_of_not_isPrime_of_mul_le_cube` |
| Sec. 2, Theorem 2.8 (lines 151–159) | `Structure.lean` | `peirceRingEquiv`, `isIPrime_prod_top_of_isWeaklyPrime`, `IsIPrime.isWeaklyPrime_or_exists_idempotent_splitting`, `IsIPrime.isIPrime_of_iInf_pow_le_mul`, `isIPrime_splitting_nontrivial_witness` |
| Sec. 2, Corollary 2.9 (lines 161–163) | `Structure.lean` | `IsIPrime.isWeaklyPrime_of_isIndecomposableModule_of_fg`, `IsIPrime.isWeaklyPrime_of_connectedSpace_of_fg` |
| Sec. 2, Corollary 2.10 (lines 166–168) | `Structure.lean` | `isPrime_iff_isIPrime_sq_of_isNoetherianRing_isDomain` |
| Sec. 2, Theorem 2.11 (lines 171–182) | `Structure.lean` | `isIPrime_span_singleton_iff_isPrime_of_colon_le`, `isIPrime_span_singleton_iff_isWeaklyPrime_of_isLocalRing`, `isIPrime_maximalIdeal_span_singleton_iff_irreducible`, `isIPrime_maximalIdeal_span_singleton_iff_forall_mul_mem`, `isIPrime_maximalIdeal_span_zero_zmod4_counterexample` |
| Sec. 2, Theorem 2.12 (lines 187–199) | `Characterizations.lean` | `isIPrime_tfae` |
| Sec. 2, Corollary 2.13 (lines 201–206) | `Characterizations.lean` | `IsIPrime.mul_radical_mul_le_of_not_isPrime` |
| Sec. 2, Proposition 2.14 (lines 209–219) | `Characterizations.lean` | `map_quotientMk_mul_map_quotientMk`, `IsIPrime.map_quotientMk`, `IsIPrime.map_isLocalization`, `IsIPrime.comap_map_isLocalization_eq_of_ne`, `IsIPrime.map_localization`, `IsIPrime.comap_map_localization_eq_of_ne` |
| Sec. 2, Theorem 2.15 (lines 226–238) | `Characterizations.lean` | `isIPrime_prod_of_mul_eq`, `isIPrime_prod_top_of_isIPrime_of_top`, `isIPrime_top_prod_of_isIPrime_of_top`, `isIPrime_prod_iff`, `isIPrime_prod_exclusivity`, `isIPrime_prod_top_not_top_counterexample` |
