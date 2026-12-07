# Studies on the Pea Pattern Sequence (`arXiv:1708.06452v9`)

> This formalization is of v9 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of `arXiv:1708.06452v9`.

### 1. Omitted base-6 fixed point in Table 1 (`main.tex`, line 32 and lines 223–252)

- **Compiled source**: Section 2 (line 32) describes the paper's tables as compiling every fixed point in bases `2` to `10`. Table 1 (lines 223–252) lists `2, 7, 7, 12, 18` words for $k = 2, 3, 4, 5, 6$, respectively.
- **Note**: The columns for $k = 2, 3, 4, 5$ are complete and exact, and all `18` words listed in the $k = 6$ column are valid fixed points (`tableFixedPoints6_all_valid`). However, the $k = 6$ column omits one nonempty fixed point: `15141211110` (containing one `5`, one `4`, one `2`, seven `1`s $= (11)_6$, and one `0`, so $\mathcal{P}_6(15141211110) = 15141211110$).
- **Witness**: `Papers.arxiv_1708_06452.table1_base6_missing_fixedPt` in `Papers/arxiv_1708_06452/FixedPoints.lean` proves that `missingFixedPt6 = [1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0]` is a nonempty fixed point of `peaPattern 6` not contained in `tableFixedPoints6`.
- **Formalized statement**: The complete set of nonempty fixed points of $\mathcal{P}_6$ has exact cardinality `19` (`card_fixedPoints6`, `nodup_fixedPoints6`) and is characterized by `Papers.arxiv_1708_06452.isFixedPt_base6_iff`.

### 2. Fixed-point omissions and table entry discrepancy in Tables 2–4 (`main.tex`, lines 253–398)

- **Compiled source**: Tables 2–4 tabulate nonempty fixed points for bases $k = 7, 8, 9, 10$ (`21`, `44`, `69`, and `108` entries, respectively).
- **Note**:
  - For $k = 7$, all `21` published words are valid, while `8` additional nonempty fixed points are omitted (`1514131211110`, `1614131211110`, `1615131211110`, `1615141211110`, `1615141311110`, `1615141312111`, `16152423324110`, `161514132211110`), giving `29` fixed points in total.
  - For $k = 8$, all `44` published entries match the complete set of nonempty fixed points.
  - For $k = 9$, `68` published entries are valid fixed points, while `181716251433325110` (line 340) is not fixed because digit `2` occurs once (`|w|_2 = 1 ≠ 3`).
  - For $k = 10$, all `108` published entries are valid, while `23322110` is omitted, giving `109` fixed points in total.
- **Witnesses**: `table2_base7_missing_fixedPts`, `table3_base9_invalid_entry`, and `table4_base10_missing_fixedPt` in `Papers/arxiv_1708_06452/FixedPointsExtended.lean`.
- **Formalized statements**: `isFixedPt_base7_iff`, `isFixedPt_base8_iff`, `isFixedPt_base9_iff`, and `isFixedPt_base10_iff` give exact complete classifications (`29`, `44`, `68`, and `109` nonempty fixed points).

### 3. Out-of-alphabet entry and omitted base-8 cycle in Table 6 (`main.tex`, lines 421–435)

- **Compiled source**: Table 6 lists `2`-cycles for bases $k = 7, 8$ up to length $\lceil \alpha_k \rceil / 2$, including `{192423224110, 192413423110}` in the $k = 8$ column (line 429).
- **Note**: The digit `9` does not belong to $\Sigma_8 = \{0, \dots, 7\}$, so `{192423224110, 192413423110}` is not a word over $\Sigma_8$. In addition, Table 6 omits valid base-8 period-2 cycles such as `{1716252413226110, 1726151413425110}` (length `16` within $\lceil \alpha_8 \rceil = 28$).
- **Witnesses**: `table6_base8_invalid_entry` and `base8_extra_cycle_two` in `Papers/arxiv_1708_06452/BaseTwoAndCycles.lean`.

## Source & Attribution

- **Title**: *Studies on the Pea Pattern Sequence*
- **Author(s)**: André Pedroso Kowacs
- **Copyright**: Copyright © 2017–2024 André Pedroso Kowacs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1708.06452 (`arXiv:1708.06452v9`); arXiv math.HO (2017, revised 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, Theorem 1, Lemma 1, Theorem 2, Theorem 3, Corollaries 1 and 2, the Section 3 anagram quotient class-count formula, Tables 1–4 (`k = 2..10` fixed points), and Tables 5–9 (`k = 2..10` 2-cycles and 3-cycles) from `arXiv:1708.06452v9`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjectures.

In keeping with the paper's identification of words over $\Sigma_k = \{0, 1, \dots, k-1\}$ with nonempty base-$k$ digit strings (which underlies the length formula $|x| = \lfloor \log_k x \rfloor + 1$ and the nonempty word counts $k^1 + \dots + k^B$), the base assumption `2 ≤ k` is stated explicitly throughout, and fixed-point classifications are stated for nonempty words `x ≠ []` (the empty word `[]` is trivially fixed by `peaPattern k`). Theorems 1–3 hold for all words `x : List (Fin k)`, including `[]`.

Three table discrepancies in `arXiv:1708.06452v9` (the omitted base-6 entry in Table 1, fixed-point omissions/typos in Tables 2–4, and the out-of-alphabet entry in Table 6) are documented with verified witnesses in `## Formalization Notes`.

## Mathematical Carriers

- Alphabet $\Sigma_k = \{0, \dots, k-1\}$: `Fin k`
- Words $\Sigma_k^*$: `List (Fin k)` (with fixed-length word sets `wordsOfLength k ℓ` and quotient `Quotient (anagramSetoid k)`)
- Digit multiplicity $|x|_i$ and word length $|x|$: `x.count i` and `x.length`
- Base-$k$ representation and integer logarithm: `Nat.digits`, `Nat.ofDigits`, `Nat.log`, and big-endian word `baseDigits`
- Fixed points, periodic points, and minimal period: `Function.IsFixedPt`, `Function.IsPeriodicPt`, `Function.periodicPts`, `Function.minimalPeriod`

All declarations reside in `namespace Papers.arxiv_1708_06452` across `Papers/arxiv_1708_06452/*.lean`.

## Section-to-Module Mapping

| Source (`main.tex`, `arXiv:1708.06452v9`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3, lines 34–42 & 68–69 (definitions of $\Sigma_k$, $\mathcal{P}_k$, $\alpha_k$, base-10 example `123 → 14233221`) | `Papers/arxiv_1708_06452/Defs.lean` | `baseDigits`, `peaBlock`, `peaFromCounts`, `peaPattern`, `activeDigits`, `activeDigitSet`, `lengthBoundFloor`, `alphaBoundCeil`, `example_base10_step1`, `example_base10_step2`, `example_base10_converges` |
| Section 3, lines 43–94 & 157–166 (Theorem 1, Eq. (1), Lemma 1, Eq. (2), trapping bound $\alpha_k$, word counts `510` and `564221981490`, anagram quotient class count) | `Papers/arxiv_1708_06452/Convergence.lean` | `log_le_div_sq_add_one`, `length_peaPattern_le_mul_natLog_add`, `length_peaPattern_le_mul_logb_add`, `length_peaPattern_le_div_add`, `exists_iterate_length_le_alphaBoundCeil`, `peaPattern_eventually_periodic`, `card_nonemptyWordsUpTo_base2`, `card_nonemptyWordsUpTo_base6`, `card_nonemptyNonzeroCounts`, `nonemptyNonzeroCounts_equiv_anagramQuotient` |
| Section 3, lines 95–153 & 169–219 (block decomposition, Theorem 2, Theorem 3, Corollaries 1–2, structural fixed-point bounds) | `Papers/arxiv_1708_06452/CycleBounds.lean` | `activeDigitSet_iterate_eq_of_isPeriodicPt`, `isFixedPt_block_decomposition`, `fixedPt_exponent_ineq`, `fixedPt_exponent_ineq_int`, `periodicPt_exponent_ineq`, `cycle_exponent_ineq_int`, `length_lt_two_mul_add_two_of_isFixedPt`, `two_mul_sub_two_le_length_of_isFixedPt_odd`, `fixedPt_of_exists_ge_base`, `fixedPt_singleDigit_bounds_general` |
| Section 4 Table 1, lines 223–252 (complete fixed points for $k = 2..6$) | `Papers/arxiv_1708_06452/FixedPoints.lean` | `fixedPoints2`, `fixedPoints3`, `fixedPoints4`, `fixedPoints5`, `tableFixedPoints6`, `missingFixedPt6`, `fixedPoints6`, `isFixedPt_base2_iff`, `isFixedPt_base3_iff`, `isFixedPt_base4_iff`, `isFixedPt_base5_iff`, `isFixedPt_base6_iff`, `tableFixedPoints6_all_valid`, `table1_base6_missing_fixedPt` |
| Section 4 Tables 2–4, lines 253–398 (complete fixed points for $k = 7..10$) | `Papers/arxiv_1708_06452/FixedPointsExtended.lean` | `tableFixedPoints7`, `missingFixedPts7`, `fixedPoints7`, `fixedPoints8`, `validTableFixedPoints9`, `invalidTableEntry9`, `fixedPoints9`, `tableFixedPoints10`, `missingFixedPt10`, `fixedPoints10`, `isFixedPt_base7_iff`, `isFixedPt_base8_iff`, `isFixedPt_base9_iff`, `isFixedPt_base10_iff`, `table2_base7_missing_fixedPts`, `table3_base9_invalid_entry`, `table4_base10_missing_fixedPt` |
| Section 5 Tables 5–9, lines 404–490 (base-2 convergence, cycle classifications for $k = 2..6$, Tables 6–7 for $k = 7..10$, Table 9 universal 3-cycle for $k \ge 7$) | `Papers/arxiv_1708_06452/BaseTwoAndCycles.lean` | `base2_eventually_eq_fixedPt`, `base2_no_nontrivial_cycle`, `base3_cycle_three`, `base3_no_two_cycle`, `base3_cycle_three_unique`, `base4_no_nontrivial_cycle`, `base5_no_nontrivial_cycle`, `base6_no_three_cycle`, `base6_cycle_two_unique`, `base_ge_six_exists_cycle_two`, `table6Cycles7_all_valid`, `table6Cycles8Valid_all_valid`, `table6_base8_invalid_entry`, `base8_extra_cycle_two`, `table7Cycles9_all_valid`, `table7Cycles10_all_valid`, `base_ge_seven_exists_cycle_three`, `exists_nontrivial_cycle_iff` |
