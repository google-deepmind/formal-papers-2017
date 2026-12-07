# A New Form of Williamson's Product Theorem (`arXiv:1711.07056v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Curtis Bright, *A New Form of Williamson's Product Theorem* (`arXiv:1711.07056v1`, submitted 2017-11-19 as `arXiv:1711.07056v1`; source: `williamson-product-theorem.tex`). All definitions, identities, theorems, corollaries, and proofs from the paper are formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with explicit non-degenerate odd-order (`n = 5`) and even-order (`n = 6`) Williamson sequence and Hadamard matrix witnesses.

## Source & Attribution

- **Title**: *A New Form of Williamson's Product Theorem*
- **Author(s)**: Curtis Bright
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1711.07056 (`arXiv:1711.07056v1`); arXiv math.CO (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside strictly inside `namespace Papers.arxiv_1711_07056`:

- `Papers/arxiv_1711_07056/Defs.lean`: `±1` sequences (`IsPmOneSeq`), characterizations and bridges for `Matrix.IsWilliamsonCirculant`, `Matrix.IsWilliamsonSeq`, `Matrix.IsSymmSeq`, and `Matrix.circulant`, the `2`-compression operator (`twoCompression`, `IsTwoCompression`) built on `Matrix.seqCompress`, and explicit `n = 5` and `n = 6` witnesses.
- `Papers/arxiv_1711_07056/Hadamard.lean`: bridge from `Matrix.IsWilliamsonCirculant` and `Matrix.IsWilliamsonSeq` to `Matrix.IsWilliamsonType`, Williamson's order-`4n` Hadamard matrix constructions (`Matrix.williamsonArray`, `Matrix.williamsonMatrix`, `Matrix.williamsonBlockMatrixFin`), the row-sum four-squares identity, and concrete order-`20` and order-`24` Hadamard matrix checks.
- `Papers/arxiv_1711_07056/GroupRing.lean`: cyclic group ring `ℤ[C_n]` (`MonoidAlgebra ℤ (Multiplicative (ZMod n))`) equivalence, Hall's positive-support identity (Equation `(1)`), modulo-`2` Frobenius reduction (Equation `(2)`), and Williamson's odd-order product theorem (Theorem 1) with `n = 5` checks.
- `Papers/arxiv_1711_07056/ProductTheorem.lean`: even-order (`n = 2m`) reduction of Equations `(1)` and `(2)`, odd-index coefficient vanishing and two-solution decomposition at `k = 2i`, Williamson's even-order product theorem (Theorem 2), the `2`-compression modulo-`4` congruence (Corollary 1), and `n = 6` checks.

## Source Correspondence

| Source item (`williamson-product-theorem.tex`) | Lean declarations (`Papers.arxiv_1711_07056`) |
|:--- |:--- |
| Williamson matrices (lines 62–65) | `isWilliamsonCirculant_iff_symm_rowCirculant_pmOne_sum_sq`, `isWilliamsonCirculant_iff_symm_circulant_pmOne_sum_sq` |
| Order-`4n` Hadamard construction (lines 65–68) | `isHadamard_williamsonArray_of_isWilliamsonCirculant`, `isHadamard_williamsonMatrix_of_isWilliamsonCirculant`, `isHadamard_williamsonBlockMatrixFin_of_isWilliamsonCirculant` |
| Williamson sequences (lines 69–74) | `IsPmOneSeq`, `isWilliamsonSeq_iff_rowCirculant_sum_sq`, `exists_isWilliamsonSeq_of_isWilliamsonCirculant` |
| Theorem 1 (lines 79–82) | `williamson_product_odd_fin`, `williamson_product_odd`, `williamson_product_odd_real`, `williamson_product_odd_matrices` |
| Group ring formulation over `ℤ[C_n]` (lines 92–98) | `cyclGen`, `seqToGroupRing`, `seqToGroupRing_mul_conv`, `isWilliamsonSeq_iff_groupRing` |
| Equation `(1)` (lines 99–103) | `posSupportElem`, `posCount`, `allOnesElem`, `hall_posSupportElem_sum_sq` |
| Equation `(2)` (lines 104–107) | `mod2Hom`, `mod2Hom_posSupportElem_sq`, `mod2Hom_posSupportElem_sum_sq`, `coeff_posSupportElem_sum_sq_modEq_two` |
| Even-order reduction & two solutions (lines 108–123) | `mod2Hom_posSupportElem_sum_sq_even`, `coeff_mod2Hom_posSupportElem_sum_sq_eq_zero_even`, `zmod_two_mul_eq_two_mul_even_iff`, `williamson_eight_prod_eq_one_even` |
| Theorem 2 (lines 86–89) | `williamson_product_even_fin`, `williamson_product_even`, `williamson_product_even_of_eq`, `williamson_product_even_matrices` |
| `2`-compression definition (lines 125–128) | `seqCompress_two_apply`, `twoCompression`, `IsTwoCompression`, `isTwoCompression_iff_eq_seqCompress` |
| Corollary 1 (lines 130–144) | `twoCompression_sum_modEq_four_fin`, `twoCompression_sum_modEq_four`, `seqCompress_two_sum_modEq_four`, `twoCompression_sum_modEq_four_of_isTwoCompression`, `twoCompression_sum_dvd_four` |

## Building and Checking

```bash
lake build --no-ansi -q Papers_arxiv_1711_07056
```
