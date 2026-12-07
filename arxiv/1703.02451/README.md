# A Novel Approach of Pseudorandomly Sorted List-Based Steganography (`arXiv:1703.02451`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of René Ndoundam and Stéphane Gael R. Ekodeck, *"A Novel Approach of Pseudorandomly sorted list-based Steganography"* (`arXiv:1703.02451`).

All declarations live in `namespace Papers.arxiv_1703_02451`, compile with zero `sorry`s, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled definition, algorithm, remark, proposition, and corollary in `main.tex` is formalized. Where a literal compiled claim in the source preprint does not hold as printed—specifically Second Approach Recovery Step 3.5, the string-average cover denominator in Proposition 1, and the algebraic Stirling simplification in Corollary 1—this package provides both a compiling disproof under standard Lean axioms and a sharp repaired theorem (detailed in [Formalization Notes](#formalization-notes)). Experimental plots and empirical comparison tables (Section 7, Experiments 2–3 and Table 15) are outside theorem scope, while the concrete block encodings and Table 2 / Table 11 computations of Experiment 1 are formally verified.

## Source & Attribution

- **Title**: *A Novel Approach of Pseudorandomly sorted list-based Steganography*
- **Author(s)**: Rene Ndoundam, Stephane Gael R. Ekodeck
- **Copyright**: Copyright © 2017 Rene Ndoundam, Stephane Gael R. Ekodeck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1703.02451 (`arXiv:1703.02451v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1703_02451.Defs` | Cover lists (Definition 1), schema-level column independence (Definition 2), relational functional dependencies and Armstrong's axioms (Definition 3), row/column sorting via `Tuple.sort`, MSB control-bit block encoding via `Cslib.BitString.binaryValue`, and `GetIndexOf` with comparison bound. |
| `Papers.arxiv_1703_02451.PermRank` | Myrvold–Ruskey (2001) linear-time `unrank` and two-array `(π, π⁻¹)` `rank` algorithms (Section 3) and explicit bijection `myrvoldRuskeyEquiv : Fin (n!) ≃ Equiv.Perm (Fin n)`. |
| `Papers.arxiv_1703_02451.FirstApproach` | First Approach columnwise hiding and recovery (Section 6.1), round-trip correctness, distortion-free column preservation, row-sorting vulnerability (Remark 6.1.3), and Experiment 1 First Approach verification. |
| `Papers.arxiv_1703_02451.SecondApproach` | Second Approach critical-column hiding (Section 6.2), universal disproof of literal Recovery Step 3.5, Experiment 1 Table 11 verification, and sharply repaired recovery with round-trip correctness and full row-permutation invariance (Remark 6.2.3). |
| `Papers.arxiv_1703_02451.Capacity` | Embedding capacity evaluation (Section 6.3), disproofs and sharp repairs of Proposition 1 and Corollary 1 via `Mathlib.Analysis.SpecialFunctions.Stirling`, Robbins's `1 / (12 n)` error bound, asymptotic equivalence vs. `3 / 2` divergence ratio, and a joint non-vacuity witness on a `4 × 3` `StringCoverList`. |
| `Papers.arxiv_1703_02451` | Top-level umbrella re-exporting all five modules. |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1703_02451.*`) | Status |
| :--- | :--- | :--- |
| Section 3.1 (`main.tex:95`): `\|S_n\| = n!` | `card_perm_fin` | Proved |
| Section 3.2.1–3.2.2 (`main.tex:109-138`): Myrvold–Ruskey `unrank` / `rank` bijection | `unrankPerm`, `rankArrayLoop`, `rankPerm`, `rankArrayLoop_top_eq_rankPerm`, `rankPerm_unrankPerm`, `unrankPerm_rankPerm`, `myrvoldRuskeyEquiv`, `unrankSwapCount_eq` | Proved |
| Definition 1 (`main.tex:157-160`): cover list `L` (`n × m` matrix of strings) | `CoverList`, `StringCoverList`, `HasDistinctColumns` | Formalized |
| Definition 2 (`main.tex:164-167`): low/no pairwise column dependency | `HasNoPairwiseColumnFD`, `hasNoPairwiseColumnFD_pi`, `hasDistinctColumns_functionallyDetermines` | Formalized (see Note 1) |
| Definition 3 (`main.tex:175-178`): functional dependency `X → Y` | `FunctionallyDetermines`, `functionallyDetermines_refl`, `functionallyDetermines_aug`, `functionallyDetermines_trans` | Proved |
| Section 6.1 (`main.tex:189-290`): First Approach Hiding, Recovery, `GetIndexOf` | `encodeControlBlock`, `decodeControlBlock`, `decodeControlBlock_encodeControlBlock`, `encodeControlBlock_lt_factorial`, `getIndexOf`, `getIndexOf_apply_of_injective`, `total_getIndexOfSteps_le`, `firstApproachHide`, `firstApproachRecover`, `firstApproachHideBlocks_col_perm`, `firstApproachRecover_firstApproachHide` | Proved (see Note 2) |
| Remark 6.1.3 (`main.tex:295`): First Approach loses message under row sorting | `firstApproach_vulnerable_to_row_sort` | Proved |
| Section 6.2 (`main.tex:305-419`): Second Approach Hiding, Recovery, Remark 6.2.3 | `secondApproachHide`, `secondApproachRecoverLiteralRanks`, `secondApproachRecoverLiteral_fails_universally`, `secondApproachRecover`, `secondApproachRecover_secondApproachHide`, `secondApproachRecover_permuteRows`, `secondApproachRecover_sortRowsByCol` | Repaired with disproof (see Note 3) |
| Section 6.3 (`main.tex:427`): comparison with Hioki's `log₂(n!)` capacity | `hioki_capacity_comparison` | Proved |
| Proposition 1 (`main.tex:430-435`): embedding capacity formula | `proposition1_literal_ne_trueCapacity`, `proposition1_literal_exceeds_one`, `proposition1_repaired_stringAvg`, `proposition1_of_rowAvg`, `firstApproach_trueStringCapacity_indep_of_m` | Repaired with disproof (see Note 4) |
| Corollary 1 (`main.tex:438-452`): Stirling capacity formula | `stirling_log_factorial_bounds`, `stirlingCapacity_eq_split`, `trueStringStirlingCapacity_eq_split`, `prop1Capacity_sub_stirlingCapacity_bounds`, `prop1Capacity_isEquivalent_stirlingCapacity`, `corollary1_gt_stirlingCapacity`, `corollary1_gt_prop1Capacity`, `corollary1_div_prop1Capacity_tendsto` | Repaired with disproof (see Note 5) |
| Abstract & Experiment 2 (`main.tex:32, 747-757`): capacity growth for `n ≫ l` | `capacity_tendsto_atTop`, `distinct_fixedLen_bitstrings_le_two_pow` | Proved (see Note 6) |
| Experiment 1 (`main.tex:459, 498-501, 532-533, 723-744`) | `firstApproach_exp1_verification`, `secondApproach_exp1_blocks_verification`, `secondApproach_exp1_table11_literal_recovery_fails` | Verified |
| Joint intended-domain non-vacuity witness | `witnessStringCover`, `witnessSchema`, `joint_nonvacuity_stringCoverList` | Proved |

## Formalization Notes

All notes below refer strictly to compiled lines of `main.tex` (`arXiv:1703.02451`).

1. **Schema-level vs. snapshot-level functional dependency (Definitions 2–3, `main.tex:164-182, 491`).**
   Every column of a cover list contains `n` distinct entries (`HasDistinctColumns`), so on the single snapshot relation `listRowRelation L`, any column `{j₁}` acts as a candidate key and extensionally determines every column `{j₂}` (`hasDistinctColumns_functionallyDetermines`). The column-independence condition of Definition 2 and the hiding preconditions (`main.tex:191, 306`) therefore hold at the level of the ambient relational schema `R ⊇ listRowRelation L` (`HasNoPairwiseColumnFD`, inhabited by non-degenerate product schemas via `hasNoPairwiseColumnFD_pi`).

2. **First Approach capacity parenthesization (`main.tex:190`) and control-bit placement wording (`main.tex:499, 532`).**
   Line 190 prints `|s| ≤ m * ⌊log₂(n!)⌋ - 1` without parentheses around `⌊log₂(n!)⌋ - 1`, whereas Steps 1–2 (`main.tex:195-197`), Section 6.2 (`main.tex:298`), and Section 6.3 (`main.tex:427`) use `m * (⌊log₂(n!)⌋ - 1)`. Theorem `firstApproach_line190_bound_counterexample` notes that for `n = 3, m = 2`, `2 * ⌊log₂(3!)⌋ - 1 = 3 > 2 = 2 * (⌊log₂(3!)⌋ - 1)` and `encodeControlBlock [true, true] = 7 ≥ 3!`. In Experiment 1 (`main.tex:499, 532`), the prose says "at the end of each block", while the printed bitstrings and decimal values (`2578, 3027, 3220, 3317, 5490` and `20627, 29924, 26941, 21874`) prepend the control bit `1` at the most significant bit, matching Steps 2 and 3 of Section 6 (`firstApproach_exp1_verification`, `secondApproach_exp1_blocks_verification`).

3. **Second Approach Recovery Step 3.5 (`main.tex:377-401`) and Experiment 1 Table 11 (`main.tex:723-744`).**
   In Second Approach Hiding Steps 6.1–6.7 (`main.tex:320-360`), iteration `j` copies columns `j .. nb` into `M`, sorts `M` by column `j`, and permutes only column `j`, leaving columns `0 .. j - 1` untouched. Consequently, after sorting by critical column `0` in Recovery Step 2 (`main.tex:375`), every non-critical column `j ∈ {1, ..., m - 1}` already exhibits its embedded permutation `σ_j`. Executing literal Recovery Step 3.5 (`main.tex:400`, sorting all rows by the permuted column `j` after reading column `j`) applies `σ_j⁻¹` to all remaining columns, transforming column `j - 1` from `σ_{j-1}` to `σ_{j-1} * σ_j⁻¹` (`secondApproachRecoverLiteral_last_two_ranks`). Because `rankPerm n 1 = n! - 1` (`rankPerm_one`) and every valid control-bit block satisfies `encodeControlBlock b < 2^⌊log₂(n!)⌋ < n!` for `n ≥ 3` (`two_pow_log_factorial_lt`, `unrankPerm_encodeControlBlock_ne_one`), we always have `σ_j ≠ 1`. Theorem `secondApproachRecoverLiteral_fails_universally` therefore proves that literal Step 3.5 recovery fails for *every* `n ≥ 3`, `m + 1 ≥ 3`, distinct-column cover list, valid message, and row permutation `ρ`. Moreover, on the paper's own Table 11 (`tab:2ndApproach`, `main.tex:723-744`), `secondApproach_exp1_table11_literal_recovery_fails` proves literal Step 3.5 recovery yields `[23128, 13358, 33354, 21874]` rather than `[20627, 29924, 26941, 21874]`.
   - **Sharp repair:** Omitting Step 3.5 (and fixing the Step 3.2 `T2[j]` typo to `T2[i]` and indexing non-critical columns `1 .. m` in Steps 4–5) yields `secondApproachRecover`, which satisfies exact round-trip invertibility (`secondApproachRecover_secondApproachHide`) and full invariance under arbitrary adversary row permutations and row sortings (`secondApproachRecover_permuteRows`, `secondApproachRecover_sortRowsByCol`), establishing Remark 6.2.3 (`main.tex:419`).

4. **Proposition 1 cover bit-length denominator (`main.tex:429-435`).**
   Proposition 1 defines capacity as `secret bits / cover bits` (`main.tex:424`) and states that `l` is the average bit length of *a string* in the `n × m` cover list `L` (`main.tex:431`, matching `247 / 40` in `main.tex:502, 535`), yet uses `n * l` instead of `m * n * l` as the cover bit length (`main.tex:429, 433`). Theorem `proposition1_literal_ne_trueCapacity` proves that for all `n ≥ 3, m ≥ 2, l > 0`, the printed formula `prop1Capacity n m l` strictly exceeds `trueStringCapacity n m l` by a factor of `m` (`prop1Capacity_eq_mul_trueStringCapacity`), and `proposition1_literal_exceeds_one` shows it exceeds `1` (100%) for sufficiently large `m`.
   - **Sharp repairs:** Under string-average bit length `l = avgStringBitLength bitLen L`, total cover size is `m * n * l`, giving `trueStringCapacity n m l` (`proposition1_repaired_stringAvg`), while for the First Approach the factor `m` cancels (`firstApproach_trueStringCapacity_indep_of_m`). Alternatively, if `l` denotes the average bit length of a *row* (`avgRowBitLength bitLen L`), total cover size is `n * l` and Proposition 1's formula holds identically (`proposition1_of_rowAvg`).

5. **Corollary 1 Stirling algebraic simplification (`main.tex:438-452`).**
   Starting from `main.tex:444`, `((m - 1) * (log₂(n^n e^{-n} √(2πn)) - 1)) / (n * l)`, dividing `log₂(n^n e^{-n} √(2πn))` by `n` yields `log₂(n e⁻¹) + (1 / n) * log₂(√(2πn))` (`stirlingCapacity_eq_split`, `trueStringStirlingCapacity_eq_split`). Corollary 1 (`main.tex:450`) instead places `√(2πn)` inside the `1 / l` term without dividing by `n` and writes exact equality `=` rather than asymptotic equivalence `~`. Theorems `corollary1_gt_stirlingCapacity` and `corollary1_gt_prop1Capacity` prove that for every `n ≥ 2, m ≥ 2, l > 0`, `corollary1Capacity n m l` strictly exceeds both `stirlingCapacity n m l` and `prop1Capacity n m l`, and `corollary1_div_prop1Capacity_tendsto` proves that `corollary1Capacity n m l / prop1Capacity n m l → 3 / 2 ≠ 1` as `n → ∞`.
   - **Sharp repair:** Using `Mathlib.Analysis.SpecialFunctions.Stirling`, `stirling_log_factorial_bounds` proves Robbins's bound `0 ≤ log(n!) - log(n^n e^{-n} √(2πn)) ≤ 1 / (12 n)` for all `n ≥ 1`, giving `0 ≤ prop1Capacity n m l - stirlingCapacity n m l ≤ (m - 1) / (12 n² l log 2)` (`prop1Capacity_sub_stirlingCapacity_bounds`) and true asymptotic equivalence `prop1Capacity_isEquivalent_stirlingCapacity` together with the exact split `stirlingCapacity_eq_split`.

6. **Fixed-`l`, large-`n` regime (`main.tex:32, 747-757`).**
   For fixed `m ≥ 2` and `l > 0`, both `prop1Capacity` and `trueStringCapacity` diverge to `+∞` as `n → ∞` (`capacity_tendsto_atTop`). However, any column of `n` pairwise distinct fixed-length `l`-bit strings obeys `n ≤ 2^l` (`distinct_fixedLen_bitstrings_le_two_pow`), constraining how large `n` can grow relative to fixed `l`.

## Upstream Libraries Reused

- **Mathlib**: `Matrix`, `Tuple.sort` (`Mathlib.Data.Fin.Tuple.Sort`), `Equiv.Perm` & `Fintype.card_perm`, `Nat.log` & `Nat.factorial`, `Real.logb` (`Mathlib.Analysis.SpecialFunctions.Log.Base`), `Stirling.stirlingSeq` / `Stirling.log_stirlingSeq_sdiff_le` / `Stirling.tendsto_stirlingSeq_sqrt_pi` (`Mathlib.Analysis.SpecialFunctions.Stirling`), `Asymptotics.IsEquivalent`, and lexicographical `LinearOrder (List Char)` (`Mathlib.Data.Char`, `Mathlib.Data.List.Lex`).
- **CslibFrontier**: `Cslib.BitString.binaryValue`, `Cslib.BitString.binaryValue_snoc`, `Cslib.BitString.binaryValue_reverse_bits`, `Cslib.BitString.binaryValue_lt_two_pow`, and `Cslib.BitString.binaryValue_injective_of_length_eq` (`CslibFrontier.Foundations.Data.BitString.List.Binary`).
