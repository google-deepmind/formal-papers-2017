# Sudoku Rectangle Completion (`arXiv:1704.08136v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system)
formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Mohammad Mahdian and Ebadollah S. Mahmoodian, *Sudoku Rectangle Completion* (`arXiv:1704.08136v1`),
under namespace `Papers.arxiv_1704_08136`.

## Formalization Notes

Every formalizable statement in the compiled body of `main.tex` (*Sudoku Rectangle Completion*,
Mohammad Mahdian and Ebadollah S. Mahmoodian, `arXiv:1704.08136v1`) holds as stated. In Case (b) of
Theorem 3, the general block-permutation construction described in the proof assumes even $k \ge 6$;
the remaining even case $k = 4$, $l = 2$, $r \in \{1, 2, 3\}$ satisfies the theorem statement as
claimed and is established by an explicit $11 \times 4$ matrix witness in
`Papers/arxiv_1704_08136/Necessity.lean` feeding into the public theorem
`Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable`.

## Source & Attribution

- **Title**: *Sudoku Rectangle Completion*
- **Authors**: Mohammad Mahdian (Google Research) and Ebadollah S. Mahmoodian (Department of
  Mathematical Sciences, Sharif University of Technology; partially supported by a grant from the
  INSF, per source TeX)
- **Source**: [https://arxiv.org/abs/1704.08136](https://arxiv.org/abs/1704.08136)
  (`arXiv:1704.08136v1`, publication date `2017-04-26`, `main.tex`)
- **License & Public-Domain Dedication**: CC0 1.0 Universal (`CC0 1.0`),
  [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/)
  (legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
  Under CC0 1.0, the source preprint is dedicated to the public domain; no copyright is claimed by
  the authors on the waived work.
- **Disclaimer of Warranties**: The source work and this formalization are offered as-is, without
  representations or warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_1704_08136/` and the accompanying
  `README.md` are an AI-generated formalization adapted from the source preprint `main.tex`.
- **Non-Endorsement Notice**: The original authors have not endorsed this Lean 4 formalization.

## Scope

Every formalizable definition, lemma, theorem, corollary, equation, and concrete witness in the
compiled body of `main.tex` (`arXiv:1704.08136v1`) is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — including
the external combinatorial ingredients cited in the paper (Hall's capacitated matching theorem,
Kőnig's bipartite edge-coloring theorem, the Egorychev–Falikman / van der Waerden permanent lower
bound, the Brégman–Minc upper bound, and the van Lint–Wilson Latin square asymptotic
`L(n)^{1/n²} ~ e⁻² n`), all of which are formally proved without custom axioms or `sorry`.

For Case (b) of Theorem 3 (`2l ≥ k`, `k` even), the paper's general block-permutation formula in
the proof assumes `k ≥ 6` (using indices up to `G₂`); the statement remains true at `k = 4`
(`l = 2`, `r ∈ {1, 2, 3}`), which is verified separately via an explicit `11 × 4` construction in
`Papers/arxiv_1704_08136/Necessity.lean` feeding into the public theorem
`Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable`.

## Module Overview

| Section / Topic | Compiled Source Reference | Lean Module(s) | Main Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 — Definitions & Figure 1 | Section 1, Figure 1, `Sud(n)` | `Papers.arxiv_1704_08136.Defs` | `Papers.arxiv_1704_08136.IsPartialSudokuSquare`, `Papers.arxiv_1704_08136.IsPartialSudokuRectangle`, `Papers.arxiv_1704_08136.IsSudokuRectangle`, `Papers.arxiv_1704_08136.IsSudokuCompletable`, `Papers.arxiv_1704_08136.sudokuSquareCount`, `Papers.arxiv_1704_08136.figureOneSudokuRect`, `Papers.arxiv_1704_08136.not_isSudokuCompletable_figureOneSudokuRect` |
| Secs. 1–2 — Stage 2 Peeling & Sufficient Conditions | Section 1 (Theorem A), Section 2 (Theorems 1–2) | `Papers.arxiv_1704_08136.StageTwoCompletion`, `Papers.arxiv_1704_08136.Sufficient` | `Papers.arxiv_1704_08136.IsRowBlockAssignment`, `Papers.arxiv_1704_08136.extendRowBlockOfAssignment`, `Papers.arxiv_1704_08136.exists_isRowBlockAssignment`, `Papers.arxiv_1704_08136.isSudokuCompletable_of_sub_le` (Theorem A), `Papers.arxiv_1704_08136.isSudokuCompletable_of_eq_mul` (Theorem 1), `Papers.arxiv_1704_08136.isSudokuCompletable_of_mul_add_le` (Theorem 2) |
| Sec. 3 — Column Extension & Blocks | Section 3 (Lemma 1, Lemma 2) | `Papers.arxiv_1704_08136.ColumnBlockStep`, `Papers.arxiv_1704_08136.ColumnExtension` | `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_fullCols` (Lemma 1), `Papers.arxiv_1704_08136.latinBlockRect`, `Papers.arxiv_1704_08136.exists_isPartialSudokuRectangle_of_card_eq` (Lemma 2) |
| Sec. 3 — Necessity (Case a) | Section 3, Theorem 3 (Case a) | `Papers.arxiv_1704_08136.NecessityCaseA` | `Papers.arxiv_1704_08136.isPartialSudokuRectangle_truncate`, `Papers.arxiv_1704_08136.isPartialSudokuRectangle_swap`, `Papers.arxiv_1704_08136.isPartialSudokuRectangle_overwrite`, `Papers.arxiv_1704_08136.not_isSudokuCompletable_of_obstruction`, `Papers.arxiv_1704_08136.exists_partial_case_a` |
| Sec. 3 — Necessity (Cases b, c) | Section 3, Theorem 3 (Cases b, c) | `Papers.arxiv_1704_08136.Necessity` | `Papers.arxiv_1704_08136.exists_isSudokuRectangle_not_isSudokuCompletable` |
| Sec. 3 — Full Characterization | Section 3 (Theorem 3), `9 × 9` specialization | `Papers.arxiv_1704_08136.Characterization` | `Papers.arxiv_1704_08136.exists_isSudokuRectangle`, `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff` (Theorem 3), `Papers.arxiv_1704_08136.forall_isSudokuCompletable_iff_div_mod`, `Papers.arxiv_1704_08136.forall_isSudokuCompletable_nine_iff` |
| Sec. 4 — Unit Bipartite Matching TM | Section 4 (subroutine) | `Papers.arxiv_1704_08136.BipartiteMatchingDefs`, `Papers.arxiv_1704_08136.BipartiteMatchingComplexity`, `Papers.arxiv_1704_08136.BipartiteMatchingBFS`, `Papers.arxiv_1704_08136.BipartiteMatchingTM` | `Papers.arxiv_1704_08136.bipMaxMatch`, `Papers.arxiv_1704_08136.bipHasPerfectMatch`, `Papers.arxiv_1704_08136.bipHasPerfectMatch_eq_true_iff`, `Papers.arxiv_1704_08136.computableInPolyTime_bipMaxMatch` |
| Sec. 4 — Encodings & Poly-Time Bounds | Section 4 (encodings & TM) | `Papers.arxiv_1704_08136.AlgorithmEncoding`, `Papers.arxiv_1704_08136.AlgorithmComplexity` | `Papers.arxiv_1704_08136.encodeSudokuRect`, `Papers.arxiv_1704_08136.encodeSudokuCompletion`, `Papers.arxiv_1704_08136.decideSudokuRect`, `Papers.arxiv_1704_08136.completeSudokuRect`, `Papers.arxiv_1704_08136.computableInPolyTime_decideSudokuRect`, `Papers.arxiv_1704_08136.computableInPolyTime_completeSudokuRect` |
| Sec. 4 — Algorithm Correctness | Section 4 (Theorem 4) | `Papers.arxiv_1704_08136.Algorithm` | `Papers.arxiv_1704_08136.isSudokuCompletable_iff_exists_isRowBlockAssignment`, `Papers.arxiv_1704_08136.decideSudokuRect_eq_true_iff`, `Papers.arxiv_1704_08136.completeSudokuRect_eq_none_iff`, `Papers.arxiv_1704_08136.completeSudokuRect_some_spec` |
| Sec. 5 — Bipartite Counting Bounds | Section 5, Equations (1) and (2) | `Papers.arxiv_1704_08136.CountingStageOne`, `Papers.arxiv_1704_08136.CountingBounds` | `Papers.arxiv_1704_08136.partialSudokuRectangleCount`, `Papers.arxiv_1704_08136.stageOneBlockGraph`, `Papers.arxiv_1704_08136.stageTwoGraph`, `Papers.arxiv_1704_08136.prod_minBipartitePerfectMatchings_le_sudokuSquareCount`, `Papers.arxiv_1704_08136.sudokuSquareCount_le_prod_maxBipartitePerfectMatchings` |
| Sec. 5 — Sudoku Asymptotics | Section 5, Theorem 5, Corollary 1, Theorems B and C | `Papers.arxiv_1704_08136.Counting` | `Papers.arxiv_1704_08136.exp_neg_three_mul_sq_pow_le_sudokuSquareCount`, `Papers.arxiv_1704_08136.sudokuSquareCount_le_rpow_harmonic_mul`, `Papers.arxiv_1704_08136.sudokuSquareCount_rpow_isEquivalent` (Theorem 5), `Papers.arxiv_1704_08136.tendsto_sudokuSquareCount_div_latinSquareCount_rpow`, `Papers.arxiv_1704_08136.sudokuSquareCount_div_latinSquareCount_eq_exp_neg_one_add` (Corollary 1) |

## Supporting Reusable Library Modules

- `PaperLib.Combinatorics.MatchingEnumeration.RegularMatching`: extremal perfect-matching
  counts `SimpleGraph.minBipartitePerfectMatchings` and `SimpleGraph.maxBipartitePerfectMatchings`,
  and formal proofs of the Egorychev–Falikman / van der Waerden lower bound (Theorem B) and
  the Brégman–Minc upper bound (Theorem C).
- `PaperLib.Combinatorics.LatinSquare.Asymptotics`: Latin rectangle and square enumeration
  (`LatinSquare.rectangleCount`, `LatinSquare.count`) and the van Lint–Wilson asymptotic formula
  `LatinSquare.count_rpow_isEquivalent` (`L(n)^{1/n²} ~ e⁻² n`).
