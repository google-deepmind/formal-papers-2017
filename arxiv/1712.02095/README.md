# On binomial coefficients modulo squares of primes (`arXiv:1712.02095v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg's paper *"On binomial coefficients modulo squares of primes"*.

## Source & Attribution

- **Title**: *On binomial coefficients modulo squares of primes*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1712.02095 (`arXiv:1712.02095v2`); *Integers* 19 (2019), article #A14 (the published version is shorter and editorialized)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: Formalizes all 37 active compiled items (3 definitions and 34 statements: propositions, lemmas, corollaries, and theorems) from `azbincong.tex` under the preprint's active comment configuration (`\excludecomment{verlong}`, `\includecomment{vershort}`, `\excludecomment{noncompile}`, stopping at `\end{document}`, last revised October 7, 2018; posted October 8, 2018 as `arXiv:1712.02095v2`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_1712_02095` across the four modules under `Papers/arxiv_1712_02095/`.
- **Canonical carriers**: Built directly on Mathlib's `Ring.choose`, `PowerSeries.binomialSeries`, `@legendreSym 3`, `ℤ[X]` (`Polynomial ℤ`), `Int.ModEq`, `ZMod p`, and `FiniteField.sum_pow_units`, proved solely under standard Lean axioms. Following the source's citation of Grinberg's companion note `anc/lucascong.tex`, Theorem 1.5 (`thm.lucas`) and Theorem 1.6 (`thm.p2cong`) are proved using the elementary Pascal-recurrence method of `anc/lucascong.tex` (Lemma 2.5 and Corollary 2.4).
- **Formalization notes**: None (see [Formalization Notes](#formalization-notes)).

## Section-to-Module Mapping

| Source Section | Module | Main Contents |
|:--- |:--- |:--- |
| Sections 1.1, 1.3, 2.1, 2.2 | `Papers.arxiv_1712_02095.BinomialBasic` | Definitions 1.1–1.2, 1.7 (`intChoose`, `ratBinom`, `eta`), Propositions 1.3–1.4, Propositions 2.1–2.7 & 2.9, Corollaries 2.11–2.12, Lemmas 2.13–2.15 |
| Sections 1.2, 2.1, 2.3 (`anc/lucascong.tex`) | `Papers.arxiv_1712_02095.ClassicalCongruences` | Companion Lemma 2.5 & Corollary 2.4 (`anc/lucascong.tex`), Theorems 1.5–1.6 (Lucas, Babbage), Corollary 2.8, Theorem 2.10, Theorem 2.16 (Bailey) |
| Sections 1.3, 2.4, 2.5 | `Papers.arxiv_1712_02095.PolynomialAndFirstTheorem` | Lemmas 2.17–2.21, Theorem 1.8 (`thm.Z1`) |
| Sections 1.3, 2.6, 2.7 | `Papers.arxiv_1712_02095.MainCongruences` | `alpha`, `epsilon`, Lemmas 2.22–2.23, Theorem 1.9 (`thm.Z2`), Lemmas 2.24–2.27, Theorem 1.10 (`thm.Z3`) |

## Statement Index

### Foundations and Identities (`BinomialBasic.lean`)
- Definitions 1.1–1.2 (`def.binom`, `def.binom.negative`): `intChoose`, `ratBinom`
- Proposition 1.3 (`prop.binom.int`): `ratBinom_mem_int`, `ratCast_intChoose_eq_ratBinom`
- Proposition 1.4 (`prop.binom.newton`): `powerSeriesIntCoeff_oneAddXUnit_zpow`, `oneAddXUnit_zpow_eq_binomialSeries`
- Definition 1.7 (Legendre symbol $\eta_p$): `eta`, `eta_eq_ite`
- Propositions 2.1–2.4 (`prop.binom.00`, `prop.binom.0`, `prop.binom.symm`, `prop.binom.mm`): `intChoose_zero_right`, `intChoose_ofNat_eq_zero_of_lt`, `intChoose_ofNat_symm`, `intChoose_self_ofNat`
- Propositions 2.5–2.6, 2.9 (`prop.binom.upper-neg`, `prop.binom.rec.neg`, `prop.binom.absorb`): `intChoose_upper_neg`, `intChoose_eq_add`, `mul_intChoose_eq`
- Proposition 2.7, Corollaries 2.11–2.12 (`prop.vandermonde.consequences`, `cor.vandermonde.2`, `cor.vandermonde.1`): `intChoose_add_eq`, `sum_intChoose_add_mul_choose`, `intChoose_add_natCast_eq`
- Lemmas 2.13–2.15 (`lem.A1a`, `lem.vandermonde.3`, `lem.vandermonde.4`): `intChoose_add_two_mul_eq`, `intChoose_mul_add_two_mul`, `sum_choose_mul_choose_two_mul`

### Classical Congruences (`ClassicalCongruences.lean`)
- Companion Lemma 2.5 (`lem.cong-lem`) and Corollary 2.4 (`cor.vandermonde.p`) of `anc/lucascong.tex`: `modEq_mul_intChoose_of_recurrence`, `intChoose_add_prime_modEq`
- Theorem 1.5 (`thm.lucas`): `intChoose_lucas_modEq`
- Theorem 1.6 (`thm.p2cong`): `intChoose_babbage_modEq`
- Corollary 2.8 (`cor.ps2.2.S.-1`): `altSum_choose_sub_self`, `altSum_intChoose_sub_self`
- Theorem 2.10 (`thm.powersums.p`): `sum_pow_modEq_zero`
- Theorem 2.16 (`thm.bailey`) (a), (b), (c): `bailey_add_modEq`, `bailey_sub_modEq`, `bailey_add_add_sub_modEq`, `thm_bailey`

### Polynomial Congruences and First Main Theorem (`PolynomialAndFirstTheorem.lean`)
- Lemmas 2.17–2.19 (`lem.A3`, `lem.Aab`, `lem.A4`): `sum_poly_eval_sub_modEq`, `sq_sub_sq_modEq`, `sum_poly_eval_sub_mul_modEq`
- Lemmas 2.20–2.21 (`lem.A5`, `lem.A6`): `sum_intChoose_sub_mul_modEq`, `sum_intChoose_add_two_mul_sub_modEq`
- Theorem 1.8 (`thm.Z1`): `sum_centralBinom_modEq_eta`

### Second and Third Main Theorems (`MainCongruences.lean`)
- Auxiliary sums (in Theorems 1.9–1.10): `alpha`, `epsilon`
- Lemmas 2.22–2.23 (`lem.A1`, `lem.C1`): `intChoose_mul_add_two_mul_sub_modEq`, `sum_intChoose_mul_add_two_mul_modEq`
- Theorem 1.9 (`thm.Z2`): `sum_centralBinom_mul_modEq_eta_mul_alpha`
- Lemmas 2.24–2.27 (`lem.A7`, `lem.A8`, `lem.A9a`, `lem.A9`): `sum_sum_intChoose_sub_mul_modEq`, `sum_sum_intChoose_sq_modEq`, `prime_dvd_intChoose_add_add`, `sum_sum_intChoose_add_add_sq_modEq`
- Theorem 1.10 (`thm.Z3`): `sum_sum_choose_add_sq_modEq_eta_mul_epsilon`

## Formalization Notes

None.
