module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Studies on the Pea
   Pattern Sequence", arXiv:1708.06452 (v9), https://arxiv.org/abs/1708.06452. Original paper
   copyright (c) 2017–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_06452.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Papers.arxiv_1708_06452.Convergence
import Papers.arxiv_1708_06452.CycleBounds

/-!
# Pea Pattern Sequence: Complete Fixed-Point Classification for Bases 7 through 10

This module lists and completely classifies all nonempty fixed points of `𝒫_k` over `Fin k` for
bases `k = 7, 8, 9, 10`, verifying Tables 2–4 of `arXiv:1708.06452v9` and documenting every
table omission or invalid entry:
- Base `7` (`tableFixedPoints7` vs `fixedPoints7`): all `21` published entries are valid, while `8`
  additional fixed points (`missingFixedPts7`) are omitted, giving `29` nonempty fixed points.
- Base `8` (`fixedPoints8`): exact completeness of the `44` published entries.
- Base `9` (`validTableFixedPoints9` / `fixedPoints9`, `invalidTableEntry9`): `68` valid entries,
  with `181716251433325110` (`invalidTableEntry9`) failing fixedness (`|w|_2 = 1 ≠ 3`).
- Base `10` (`tableFixedPoints10` vs `fixedPoints10`, `missingFixedPt10`): all `108` published
  entries are valid, while `23322110` (`missingFixedPt10`) is omitted, giving `109` fixed points.

All results are proved under standard Lean axioms via `fixedPt_of_exists_ge_base` and
`fixedPt_singleDigit_bounds_general`.

## Main declarations

- `Papers.arxiv_1708_06452.tableFixedPoints7`, `missingFixedPts7`, `fixedPoints7`,
  `fixedPoints8`, `validTableFixedPoints9`, `invalidTableEntry9`, `fixedPoints9`,
  `tableFixedPoints10`, `missingFixedPt10`, `fixedPoints10`.
- `Papers.arxiv_1708_06452.isFixedPt_base7_iff`, `isFixedPt_base8_iff`,
  `isFixedPt_base9_iff`, `isFixedPt_base10_iff`.
- `Papers.arxiv_1708_06452.table2_base7_missing_fixedPts`, `table3_base9_invalid_entry`,
  `table4_base10_missing_fixedPt`.

## Source correspondence

- `main.tex` (`arXiv:1708.06452v9`), line 32 and Tables 2–4,
  lines 253–398 (`k = 7, 8, 9, 10`).
-/

public section

namespace Papers.arxiv_1708_06452

/-! ### Explicit fixed-point lists for bases `7` through `10` -/

/-- The `21` valid base-`7` nonempty fixed points printed in Table 2 (`main.tex` lines 253–398). -/
@[expose] def tableFixedPoints7 : List (List (Fin 7)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 3, 1],
    [1, 5, 2, 3, 3, 2, 2, 1],
    [1, 5, 3, 3, 1, 2, 3, 1],
    [1, 5, 3, 3, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 3, 1],
    [1, 6, 1, 5, 3, 3, 3, 1],
    [1, 6, 2, 3, 3, 2, 2, 1],
    [1, 6, 3, 3, 1, 2, 3, 1],
    [1, 6, 3, 3, 3, 1, 1, 0],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 6, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 6, 3, 3, 2, 2, 3, 1, 1, 0] ]

/-- The `8` valid base-`7` nonempty fixed points omitted from Table 2. -/
@[expose] def missingFixedPts7 : List (List (Fin 7)) :=
  [ [1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 6, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 6, 1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 6, 1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0],
    [1, 6, 1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 6, 1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- Complete list of all `29` nonempty fixed points of `𝒫₇` (base `7`). -/
@[expose] def fixedPoints7 : List (List (Fin 7)) :=
  tableFixedPoints7 ++ missingFixedPts7

/-- Complete list of all `44` nonempty fixed points of `𝒫₈` (base `8`), matching Tables 2–4. -/
@[expose] def fixedPoints8 : List (List (Fin 8)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 3, 1],
    [1, 5, 2, 3, 3, 2, 2, 1],
    [1, 5, 3, 3, 1, 2, 3, 1],
    [1, 5, 3, 3, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 3, 1],
    [1, 6, 1, 5, 3, 3, 3, 1],
    [1, 6, 2, 3, 3, 2, 2, 1],
    [1, 6, 3, 3, 1, 2, 3, 1],
    [1, 6, 3, 3, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 3, 1],
    [1, 7, 1, 5, 3, 3, 3, 1],
    [1, 7, 1, 6, 3, 3, 3, 1],
    [1, 7, 2, 3, 3, 2, 2, 1],
    [1, 7, 3, 3, 1, 2, 3, 1],
    [1, 7, 3, 3, 3, 1, 1, 0],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 6, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 6, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 7, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 7, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 7, 1, 6, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- The `68` valid base-`9` nonempty fixed points printed in Tables 2–4 (`main.tex` lines 253–398),
constituting the complete set of nonempty fixed points of `𝒫₉`. -/
@[expose] def validTableFixedPoints9 : List (List (Fin 9)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 3, 1],
    [1, 5, 2, 3, 3, 2, 2, 1],
    [1, 5, 3, 3, 1, 2, 3, 1],
    [1, 5, 3, 3, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 3, 1],
    [1, 6, 1, 5, 3, 3, 3, 1],
    [1, 6, 2, 3, 3, 2, 2, 1],
    [1, 6, 3, 3, 1, 2, 3, 1],
    [1, 6, 3, 3, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 3, 1],
    [1, 7, 1, 5, 3, 3, 3, 1],
    [1, 7, 1, 6, 3, 3, 3, 1],
    [1, 7, 2, 3, 3, 2, 2, 1],
    [1, 7, 3, 3, 1, 2, 3, 1],
    [1, 7, 3, 3, 3, 1, 1, 0],
    [1, 8, 1, 4, 3, 3, 3, 1],
    [1, 8, 1, 5, 3, 3, 3, 1],
    [1, 8, 1, 6, 3, 3, 3, 1],
    [1, 8, 1, 7, 3, 3, 3, 1],
    [1, 8, 2, 3, 3, 2, 2, 1],
    [1, 8, 3, 3, 1, 2, 3, 1],
    [1, 8, 3, 3, 3, 1, 1, 0],
    [2, 3, 3, 2, 2, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 6, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 6, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 7, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 8, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 7, 3, 3, 2, 2, 3, 1],
    [1, 8, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 7, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1],
    [1, 8, 1, 7, 1, 6, 2, 5, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 7, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 8, 1, 7, 2, 6, 1, 5, 1, 4, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- Complete list of all `68` nonempty fixed points of `𝒫₉` (base `9`). -/
@[expose] def fixedPoints9 : List (List (Fin 9)) :=
  validTableFixedPoints9

/-- The non-fixed word `181716251433325110` printed in the `k = 9` column of Table 3
(`main.tex` line 340). -/
@[expose] def invalidTableEntry9 : List (Fin 9) :=
  [1, 8, 1, 7, 1, 6, 2, 5, 1, 4, 3, 3, 3, 2, 5, 1, 1, 0]

/-- The `108` valid base-`10` nonempty fixed points printed in Tables 2–4 (`main.tex`
lines 253–398). -/
@[expose] def tableFixedPoints10 : List (List (Fin 10)) :=
  [ [2, 2],
    [1, 4, 2, 3, 3, 2, 2, 1],
    [1, 4, 3, 3, 1, 2, 3, 1],
    [1, 4, 3, 3, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 3, 1],
    [1, 5, 2, 3, 3, 2, 2, 1],
    [1, 5, 3, 3, 1, 2, 3, 1],
    [1, 5, 3, 3, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 3, 1],
    [1, 6, 1, 5, 3, 3, 3, 1],
    [1, 6, 2, 3, 3, 2, 2, 1],
    [1, 6, 3, 3, 1, 2, 3, 1],
    [1, 6, 3, 3, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 3, 1],
    [1, 7, 1, 5, 3, 3, 3, 1],
    [1, 7, 1, 6, 3, 3, 3, 1],
    [1, 7, 2, 3, 3, 2, 2, 1],
    [1, 7, 3, 3, 1, 2, 3, 1],
    [1, 7, 3, 3, 3, 1, 1, 0],
    [1, 8, 1, 4, 3, 3, 3, 1],
    [1, 8, 1, 5, 3, 3, 3, 1],
    [1, 8, 1, 6, 3, 3, 3, 1],
    [1, 8, 1, 7, 3, 3, 3, 1],
    [1, 8, 2, 3, 3, 2, 2, 1],
    [1, 8, 3, 3, 1, 2, 3, 1],
    [1, 8, 3, 3, 3, 1, 1, 0],
    [1, 9, 1, 4, 3, 3, 3, 1],
    [1, 9, 1, 5, 3, 3, 3, 1],
    [1, 9, 1, 6, 3, 3, 3, 1],
    [1, 9, 1, 7, 3, 3, 3, 1],
    [1, 9, 1, 8, 3, 3, 3, 1],
    [1, 9, 2, 3, 3, 2, 2, 1],
    [1, 9, 3, 3, 1, 2, 3, 1],
    [1, 9, 3, 3, 3, 1, 1, 0],
    [3, 3, 1, 2, 3, 1, 1, 0],
    [1, 4, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 5, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 5, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 6, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 6, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 7, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 7, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 7, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 8, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 8, 1, 7, 3, 3, 2, 2, 3, 1],
    [1, 8, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 9, 1, 4, 3, 3, 2, 2, 3, 1],
    [1, 9, 1, 5, 3, 3, 2, 2, 3, 1],
    [1, 9, 1, 6, 3, 3, 2, 2, 3, 1],
    [1, 9, 1, 7, 3, 3, 2, 2, 3, 1],
    [1, 9, 1, 8, 3, 3, 2, 2, 3, 1],
    [1, 9, 3, 3, 2, 2, 3, 1, 1, 0],
    [1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 8, 1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 8, 1, 7, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 9, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 9, 1, 6, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 9, 1, 7, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 7, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 7, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 9, 1, 8, 1, 5, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 8, 1, 6, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 8, 1, 7, 2, 4, 2, 3, 3, 2, 4, 1],
    [1, 9, 1, 8, 2, 4, 2, 3, 3, 2, 4, 1, 1, 0],
    [1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1],
    [1, 8, 1, 7, 1, 6, 2, 5, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 7, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 7, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1],
    [1, 9, 1, 7, 1, 6, 2, 5, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 7, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 8, 1, 6, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1],
    [1, 9, 1, 8, 1, 6, 2, 5, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 2, 5, 2, 3, 3, 2, 5, 1],
    [1, 9, 1, 8, 1, 7, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1],
    [1, 9, 1, 8, 1, 7, 2, 5, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 9, 1, 8, 2, 5, 1, 4, 2, 3, 3, 2, 5, 1, 1, 0],
    [1, 8, 1, 7, 2, 6, 1, 5, 1, 4, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 9, 1, 7, 2, 6, 1, 5, 1, 4, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 2, 6, 1, 4, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 2, 6, 1, 5, 1, 4, 2, 3, 3, 2, 6, 1],
    [1, 9, 1, 8, 1, 7, 2, 6, 1, 5, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 9, 1, 8, 2, 6, 1, 5, 1, 4, 2, 3, 3, 2, 6, 1, 1, 0],
    [1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 4, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 5, 1, 3, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 2, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 1, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 1, 2, 1, 1, 1],
    [1, 9, 1, 8, 2, 7, 1, 6, 1, 5, 1, 4, 2, 3, 3, 2, 7, 1, 1, 0],
    [1, 9, 1, 8, 1, 7, 1, 6, 1, 5, 1, 4, 1, 3, 2, 2, 1, 1, 1, 1, 0] ]

/-- The valid base-`10` nonempty fixed point `23322110` omitted from Table 2 (`k = 10` column). -/
@[expose] def missingFixedPt10 : List (Fin 10) :=
  [2, 3, 3, 2, 2, 1, 1, 0]

/-- Complete list of all `109` nonempty fixed points of `𝒫₁₀` (base `10`). -/
@[expose] def fixedPoints10 : List (List (Fin 10)) :=
  missingFixedPt10 :: tableFixedPoints10

/-! ### Exact lengths and duplicate-freeness -/

/-- The `k = 7` published table lists `21` fixed points. -/
theorem card_tableFixedPoints7 : tableFixedPoints7.length = 21 := by decide

/-- `tableFixedPoints7` has no duplicate entries. -/
theorem nodup_tableFixedPoints7 : tableFixedPoints7.Nodup := by decide

/-- Base `7` has `8` omitted fixed points in Table 2. -/
theorem card_missingFixedPts7 : missingFixedPts7.length = 8 := by decide

/-- Base `7` has exactly `29` nonempty fixed points in total. -/
theorem card_fixedPoints7 : fixedPoints7.length = 29 := by decide

/-- `fixedPoints7` has no duplicate entries. -/
theorem nodup_fixedPoints7 : fixedPoints7.Nodup := by decide

/-- Base `8` has exactly `44` nonempty fixed points in total. -/
theorem card_fixedPoints8 : fixedPoints8.length = 44 := by decide

/-- `fixedPoints8` has no duplicate entries. -/
theorem nodup_fixedPoints8 : fixedPoints8.Nodup := by decide

/-- Base `9` has exactly `68` nonempty fixed points in total. -/
theorem card_fixedPoints9 : fixedPoints9.length = 68 := by decide

/-- `fixedPoints9` has no duplicate entries. -/
theorem nodup_fixedPoints9 : fixedPoints9.Nodup := by decide

/-- The `k = 10` published table lists `108` valid fixed points. -/
theorem card_tableFixedPoints10 : tableFixedPoints10.length = 108 := by decide

/-- `tableFixedPoints10` has no duplicate entries. -/
theorem nodup_tableFixedPoints10 : tableFixedPoints10.Nodup := by decide

/-- Base `10` has exactly `109` nonempty fixed points in total. -/
theorem card_fixedPoints10 : fixedPoints10.length = 109 := by decide

/-- `fixedPoints10` has no duplicate entries. -/
theorem nodup_fixedPoints10 : fixedPoints10.Nodup := by decide

/-! ### Published table verification and discrepancy witnesses -/

/-- All `21` published entries in `tableFixedPoints7` are valid nonempty fixed points of `𝒫₇`. -/
theorem tableFixedPoints7_all_valid :
    ∀ x ∈ tableFixedPoints7, Function.IsFixedPt (peaPattern 7) x ∧ x ≠ [] := by
  decide

/-- All `8` entries in `missingFixedPts7` are valid nonempty fixed points of `𝒫₇` absent from
`tableFixedPoints7`. -/
theorem table2_base7_missing_fixedPts :
    ∀ x ∈ missingFixedPts7,
      Function.IsFixedPt (peaPattern 7) x ∧ x ≠ [] ∧ x ∉ tableFixedPoints7 := by
  decide

/-- All `68` valid entries in `validTableFixedPoints9` are nonempty fixed points of `𝒫₉`. -/
theorem validTableFixedPoints9_all_valid :
    ∀ x ∈ validTableFixedPoints9, Function.IsFixedPt (peaPattern 9) x ∧ x ≠ [] := by
  decide

/-- Witness showing `invalidTableEntry9` (`181716251433325110`, `main.tex` line 340) is not a
fixed point of `𝒫₉` and is absent from `fixedPoints9`. -/
theorem table3_base9_invalid_entry :
    ¬ Function.IsFixedPt (peaPattern 9) invalidTableEntry9 ∧
      invalidTableEntry9 ∉ fixedPoints9 := by
  decide

private lemma all_of_take_drop {α : Type*} {p : α → Prop} (l : List α)
    (n : ℕ) (h₁ : ∀ x ∈ l.take n, p x) (h₂ : ∀ x ∈ l.drop n, p x) : ∀ x ∈ l, p x := by
  intro x hx
  rw [← List.take_append_drop n l, List.mem_append] at hx
  rcases hx with h | h
  · exact h₁ x h
  · exact h₂ x h

/-- All `108` published entries in `tableFixedPoints10` are valid nonempty fixed points of
`𝒫₁₀`. -/
theorem tableFixedPoints10_all_valid :
    ∀ x ∈ tableFixedPoints10, Function.IsFixedPt (peaPattern 10) x ∧ x ≠ [] := by
  refine all_of_take_drop tableFixedPoints10 54 ?_ ?_
  · decide
  · decide

/-- Witness showing `missingFixedPt10` (`23322110`) is a valid nonempty fixed point of `𝒫₁₀`
absent from `tableFixedPoints10`. -/
theorem table4_base10_missing_fixedPt :
    Function.IsFixedPt (peaPattern 10) missingFixedPt10 ∧
      missingFixedPt10 ≠ [] ∧
      missingFixedPt10 ∉ tableFixedPoints10 := by
  decide

/-! ### Private single-digit count-vector parametrization for `4 ≤ k ≤ 10` -/

private def smallPeaFromCounts (k : ℕ) (c : Fin k → ℕ) : List (Fin k) :=
  (List.finRange k).reverse.flatMap fun b ↦
    if h : 0 < c b ∧ c b < k then [⟨c b, h.2⟩, b] else []

private lemma smallPeaFromCounts_eq {k : ℕ} (hk : 2 ≤ k) {c : Fin k → ℕ}
    (hlt : ∀ b : Fin k, c b < k) :
    smallPeaFromCounts k c = peaFromCounts k c := by
  rw [smallPeaFromCounts, peaFromCounts_def]
  congr 1
  funext b
  have hcb_lt : c b < k := hlt b
  by_cases h0 : c b = 0
  · simp [h0, peaBlock_zero]
  · have hpos : 0 < c b := Nat.pos_of_ne_zero h0
    simp only [hpos, hcb_lt, and_self, ↓reduceDIte, peaBlock_of_ne_zero b h0,
      baseDigits_of_lt hk h0 hcb_lt]
    rfl

private def countsGen (k : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℕ) (b : Fin k) : ℕ :=
  match b.val with
  | 0 => c₀
  | 1 => c₁
  | 2 => c₂
  | 3 => c₃
  | 4 => if c₁ = 4 then 2 else c₄
  | 5 => if c₁ = 5 then 2 else c₅
  | 6 => if c₁ = 6 then 2 else c₆
  | 7 => if c₁ = 7 then 2 else c₇
  | 8 => if c₁ = 8 then 2 else c₈
  | _ => if c₁ = 9 then 2 else c₉

private def sumCountEq (k c₀ c₁ c₂ c₃ v4 v5 v6 v7 v8 v9 q : ℕ) : ℕ :=
  (if 0 < k then if c₀ = q then 1 else 0 else 0) +
  (if 1 < k then if c₁ = q then 1 else 0 else 0) +
  (if 2 < k then if c₂ = q then 1 else 0 else 0) +
  (if 3 < k then if c₃ = q then 1 else 0 else 0) +
  (if 4 < k then if v4 = q then 1 else 0 else 0) +
  (if 5 < k then if v5 = q then 1 else 0 else 0) +
  (if 6 < k then if v6 = q then 1 else 0 else 0) +
  (if 7 < k then if v7 = q then 1 else 0 else 0) +
  (if 8 < k then if v8 = q then 1 else 0 else 0) +
  (if 9 < k then if v9 = q then 1 else 0 else 0)

private def singleCountsFast (k c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℕ) : Bool :=
  let v4 := if c₁ = 4 then 2 else c₄
  let v5 := if c₁ = 5 then 2 else c₅
  let v6 := if c₁ = 6 then 2 else c₆
  let v7 := if c₁ = 7 then 2 else c₇
  let v8 := if c₁ = 8 then 2 else c₈
  let v9 := if c₁ = 9 then 2 else c₉
  decide ((if c₁ = 0 then 0 else 1) + sumCountEq k c₀ c₁ c₂ c₃ v4 v5 v6 v7 v8 v9 1 = c₁ ∧
    (if c₂ = 0 then 0 else 1) + sumCountEq k c₀ c₁ c₂ c₃ v4 v5 v6 v7 v8 v9 2 = c₂ ∧
    (if c₃ = 0 then 0 else 1) + sumCountEq k c₀ c₁ c₂ c₃ v4 v5 v6 v7 v8 v9 3 = c₃)

private def getBit {k : ℕ} (c₁ : ℕ) (x : List (Fin k)) (j : ℕ) (hj4 : 4 ≤ j)
    (hge4 : ∀ b : Fin k, 4 ≤ b.val → b.val ≠ c₁ → x.count b ≤ 1) : Fin 2 :=
  if h : j < k ∧ j ≠ c₁ then
    ⟨x.count ⟨j, h.1⟩, by have := hge4 ⟨j, h.1⟩ hj4 h.2; omega⟩
  else 0

private lemma getBit_branch {k : ℕ} {x : List (Fin k)} (hk4 : 4 ≤ k)
    (hlt : ∀ b : Fin k, x.count b < k)
    (hge4 : ∀ b : Fin k, 4 ≤ b.val → b.val ≠ x.count ⟨1, by omega⟩ → x.count b ≤ 1)
    (hc1eq : 4 ≤ x.count ⟨1, by omega⟩ → x.count ⟨x.count ⟨1, by omega⟩, hlt _⟩ = 2)
    {j : ℕ} (hj4 : 4 ≤ j) (hjk : j < k) (b : Fin k) (hb : b.val = j) :
    x.count b =
      if x.count ⟨1, by omega⟩ = j then 2
      else (getBit (x.count ⟨1, by omega⟩) x j hj4 hge4).val := by
  by_cases hc1 : x.count ⟨1, by omega⟩ = j
  · simp only [hc1, ↓reduceIte]
    have hbeq : b = ⟨x.count ⟨1, by omega⟩, hlt ⟨1, by omega⟩⟩ :=
      Fin.ext (hb.trans hc1.symm)
    rw [hbeq]
    exact hc1eq (by omega)
  · simp only [hc1, ↓reduceIte, getBit, hjk, ne_eq, Ne.symm hc1, not_false_eq_true, and_self,
      ↓reduceDIte]
    have hbeq : b = ⟨j, hjk⟩ := Fin.ext hb
    rw [hbeq]

private lemma singleCountsFast_of_isFixedPt {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10)
    {x : List (Fin k)} (hx : Function.IsFixedPt (peaPattern k) x)
    (c₀ : Fin 2) (c₁ : Fin k) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ c₇ c₈ c₉ : Fin 2)
    (hc : ∀ b : Fin k, x.count b =
      countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val b)
    (hlt : ∀ b : Fin k,
      countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val b < k) :
    singleCountsFast k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val =
      true := by
  let c := countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val
  have hq : ∀ q : Fin k, 0 < q.val →
      (if c q = 0 then 0 else 1) +
        ∑ i ∈ Finset.range 10,
          (if h : i < k then if c ⟨i, h⟩ = q.val then 1 else 0 else 0) = c q := by
    intro q hqpos
    have hcp := count_peaPattern x q
    rw [hx.eq] at hcp
    have hterm : ∀ b ∈ activeDigitSet x,
        (baseDigits k (x.count b)).count q = if c b = q.val then 1 else 0 := by
      intro b hb
      have hne : x.count b ≠ 0 := mem_activeDigitSet.mp hb
      have hlt_b : x.count b < k := by rw [hc b]; exact hlt b
      rw [baseDigits_of_lt (by omega) hne hlt_b]
      simp only [hc b, List.count_singleton, beq_iff_eq, Fin.ext_iff]
      rfl
    have hsum1 : ∑ b ∈ activeDigitSet x, (baseDigits k (x.count b)).count q =
        ∑ b : Fin k, if c b = q.val then 1 else 0 := by
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_activeDigitSet, hc b]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨?_, h⟩
        change c b ≠ 0
        rw [h]
        exact hqpos.ne'
    have hsum2 : (∑ b : Fin k, if c b = q.val then 1 else 0) =
        ∑ i ∈ Finset.range 10,
          if h : i < k then if c ⟨i, h⟩ = q.val then 1 else 0 else 0 := by
      have hr : Finset.range k = (Finset.range 10).filter (· < k) := by
        ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
      calc (∑ b : Fin k, if c b = q.val then 1 else 0)
          = ∑ b : Fin k, if h : b.val < k then
              if c ⟨b.val, h⟩ = q.val then 1 else 0 else 0 := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp [b.isLt]
        _ = ∑ i ∈ Finset.range k,
              if h : i < k then if c ⟨i, h⟩ = q.val then 1 else 0 else 0 :=
              Fin.sum_univ_eq_sum_range
                (fun i ↦ if h : i < k then if c ⟨i, h⟩ = q.val then 1 else 0 else 0) k
        _ = ∑ i ∈ Finset.range 10,
              if h : i < k then if c ⟨i, h⟩ = q.val then 1 else 0 else 0 := by
              rw [hr, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> rfl
    rw [hc q] at hcp
    rw [hsum1, hsum2] at hcp
    exact hcp.symm
  have h1 := hq ⟨1, by omega⟩ (by simp)
  have h2 := hq ⟨2, by omega⟩ (by simp)
  have h3 := hq ⟨3, by omega⟩ (by simp)
  simp only [c, countsGen, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, dite_eq_ite] at h1 h2 h3
  dsimp only [singleCountsFast]
  rw [decide_eq_true_eq]
  dsimp only [sumCountEq]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_assoc] using h1
  · simpa only [add_assoc] using h2
  · simpa only [add_assoc] using h3

private lemma eq_fastPea_of_isFixedPt_single {k : ℕ} (hk4 : 4 ≤ k) (hk10 : k ≤ 10)
    {x : List (Fin k)} (hx : Function.IsFixedPt (peaPattern k) x)
    (hlt : ∀ b : Fin k, x.count b < k) :
    ∃ (c₀ : Fin 2) (c₁ : Fin k) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ c₇ c₈ c₉ : Fin 2),
      singleCountsFast k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val =
        true ∧
      x = smallPeaFromCounts k
        (countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val) ∧
      (∀ b : Fin k,
        (smallPeaFromCounts k
          (countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val)).count
          b =
          countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val b) := by
  obtain ⟨hle3, h0, hge4, hc1eq⟩ := fixedPt_singleDigit_bounds_general (by omega) hx hlt
  let c₀ : Fin 2 := ⟨x.count ⟨0, by omega⟩, by omega⟩
  let c₁ : Fin k := ⟨x.count ⟨1, by omega⟩, hlt ⟨1, by omega⟩⟩
  let c₂ : Fin 4 := ⟨x.count ⟨2, by omega⟩, by have := hle3 ⟨2, by omega⟩ (by simp); omega⟩
  let c₃ : Fin 4 := ⟨x.count ⟨3, by omega⟩, by have := hle3 ⟨3, by omega⟩ (by simp); omega⟩
  let c₄ := getBit c₁.val x 4 (by omega) hge4
  let c₅ := getBit c₁.val x 5 (by omega) hge4
  let c₆ := getBit c₁.val x 6 (by omega) hge4
  let c₇ := getBit c₁.val x 7 (by omega) hge4
  let c₈ := getBit c₁.val x 8 (by omega) hge4
  let c₉ := getBit c₁.val x 9 (by omega) hge4
  let c := countsGen k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val
  have hc : ∀ b : Fin k, x.count b = c b := by
    intro b
    have hbv : b.val < 10 := by omega
    rcases b with ⟨bv, hbk⟩
    match bv with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨4, hbk⟩ rfl
    | 5 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨5, hbk⟩ rfl
    | 6 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨6, hbk⟩ rfl
    | 7 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨7, hbk⟩ rfl
    | 8 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨8, hbk⟩ rfl
    | 9 => exact getBit_branch hk4 hlt hge4 hc1eq (by omega) hbk ⟨9, hbk⟩ rfl
    | n + 10 => omega
  have hclt : ∀ b : Fin k, c b < k := fun b ↦ by rw [← hc b]; exact hlt b
  have hw : x = smallPeaFromCounts k c := by
    calc x = peaPattern k x := hx.eq.symm
      _ = peaFromCounts k (fun b ↦ x.count b) := peaPattern_def k x
      _ = peaFromCounts k c := by
          congr 1; funext b; exact hc b
      _ = smallPeaFromCounts k c := (smallPeaFromCounts_eq (by omega) hclt).symm
  have hok : singleCountsFast k c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val
      c₉.val = true :=
    singleCountsFast_of_isFixedPt hk4 hk10 hx c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ hc hclt
  refine ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hok, hw, ?_⟩
  intro b
  rw [← hw]
  exact hc b

/-! ### Complete fixed-point classifications for bases `7` through `10` -/

private lemma base7_single_check (c₁ : Fin 7) :
    ∀ (c₀ : Fin 2) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ : Fin 2),
      singleCountsFast 7 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val 0 0 0 = true →
      let c := countsGen 7 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val 0 0 0
      let w := smallPeaFromCounts 7 c
      w ≠ [] → (∀ b : Fin 7, w.count b = c b) → w ∈ fixedPoints7 := by
  fin_cases c₁ <;> dsimp only <;> decide

/-- Complete classification of nonempty fixed points of `𝒫₇`: a base-`7` word is a nonempty fixed
point if and only if it belongs to `fixedPoints7`. -/
theorem isFixedPt_base7_iff {x : List (Fin 7)} :
    Function.IsFixedPt (peaPattern 7) x ∧ x ≠ [] ↔ x ∈ fixedPoints7 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 7, 7 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d <;> (try exact absurd rfl hd) <;> decide
      · decide
    · push Not at hge
      obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hok, hw, hcnt⟩ :=
        eq_fastPea_of_isFixedPt_single (by omega) (by omega) hx hge
      have hc_eq : countsGen 7 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val
          c₉.val = countsGen 7 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val 0 0 0 := by
        funext b; rcases b with ⟨bv, hbk⟩
        match bv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
        | n + 7 => omega
      rw [hc_eq] at hw hcnt
      rw [hw]
      exact base7_single_check c₁ c₀ c₂ c₃ c₄ c₅ c₆ hok (by rw [← hw]; exact hne) hcnt
  · intro hx
    have hall : ∀ w ∈ fixedPoints7, Function.IsFixedPt (peaPattern 7) w ∧ w ≠ [] := by decide
    exact hall x hx

private lemma base8_single_check (c₁ : Fin 8) :
    ∀ (c₀ : Fin 2) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ c₇ : Fin 2),
      singleCountsFast 8 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val 0 0 = true →
      let c := countsGen 8 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val 0 0
      let w := smallPeaFromCounts 8 c
      w ≠ [] → (∀ b : Fin 8, w.count b = c b) → w ∈ fixedPoints8 := by
  fin_cases c₁ <;> dsimp only <;> decide

/-- Complete classification of nonempty fixed points of `𝒫₈`: a base-`8` word is a nonempty fixed
point if and only if it belongs to `fixedPoints8`. -/
theorem isFixedPt_base8_iff {x : List (Fin 8)} :
    Function.IsFixedPt (peaPattern 8) x ∧ x ≠ [] ↔ x ∈ fixedPoints8 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 8, 8 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d <;> (try exact absurd rfl hd) <;> decide
      · decide
    · push Not at hge
      obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hok, hw, hcnt⟩ :=
        eq_fastPea_of_isFixedPt_single (by omega) (by omega) hx hge
      have hc_eq : countsGen 8 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val
          c₉.val = countsGen 8 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val 0 0 := by
        funext b; rcases b with ⟨bv, hbk⟩
        match bv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
        | n + 8 => omega
      rw [hc_eq] at hw hcnt
      rw [hw]
      exact base8_single_check c₁ c₀ c₂ c₃ c₄ c₅ c₆ c₇ hok (by rw [← hw]; exact hne) hcnt
  · intro hx
    have hall : ∀ w ∈ fixedPoints8, Function.IsFixedPt (peaPattern 8) w ∧ w ≠ [] := by decide
    exact hall x hx

private def singleProp9 (c₁ : Fin 9) : Prop :=
  ∀ (c₀ : Fin 2) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ c₇ c₈ : Fin 2),
    singleCountsFast 9 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val 0 = true →
    let c := countsGen 9 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val 0
    let w := smallPeaFromCounts 9 c
    w ≠ [] → (∀ b : Fin 9, w.count b = c b) → w ∈ fixedPoints9

private lemma base9_c0 : singleProp9 0 := by unfold singleProp9; decide
private lemma base9_c1 : singleProp9 1 := by unfold singleProp9; decide
private lemma base9_c2 : singleProp9 2 := by unfold singleProp9; decide
private lemma base9_c3 : singleProp9 3 := by unfold singleProp9; decide
private lemma base9_c4 : singleProp9 4 := by unfold singleProp9; decide
private lemma base9_c5 : singleProp9 5 := by unfold singleProp9; decide
private lemma base9_c6 : singleProp9 6 := by unfold singleProp9; decide
private lemma base9_c7 : singleProp9 7 := by unfold singleProp9; decide
private lemma base9_c8 : singleProp9 8 := by unfold singleProp9; decide

private lemma base9_single_check (c₁ : Fin 9) : singleProp9 c₁ := by
  fin_cases c₁
  · exact base9_c0
  · exact base9_c1
  · exact base9_c2
  · exact base9_c3
  · exact base9_c4
  · exact base9_c5
  · exact base9_c6
  · exact base9_c7
  · exact base9_c8

/-- Complete classification of nonempty fixed points of `𝒫₉`: a base-`9` word is a nonempty fixed
point if and only if it belongs to `fixedPoints9`. -/
theorem isFixedPt_base9_iff {x : List (Fin 9)} :
    Function.IsFixedPt (peaPattern 9) x ∧ x ≠ [] ↔ x ∈ fixedPoints9 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 9, 9 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d <;> (try exact absurd rfl hd) <;> decide
      · decide
    · push Not at hge
      obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hok, hw, hcnt⟩ :=
        eq_fastPea_of_isFixedPt_single (by omega) (by omega) hx hge
      have hc_eq : countsGen 9 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val
          c₉.val = countsGen 9 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val
          0 := by
        funext b; rcases b with ⟨bv, hbk⟩
        match bv with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
        | n + 9 => omega
      rw [hc_eq] at hw hcnt
      rw [hw]
      exact base9_single_check c₁ c₀ c₂ c₃ c₄ c₅ c₆ c₇ c₈ hok (by rw [← hw]; exact hne) hcnt
  · intro hx
    have hall : ∀ w ∈ fixedPoints9, Function.IsFixedPt (peaPattern 9) w ∧ w ≠ [] := by decide
    exact hall x hx

private def singleProp10 (c₁ : Fin 10) : Prop :=
  ∀ (c₀ : Fin 2) (c₂ c₃ : Fin 4) (c₄ c₅ c₆ c₇ c₈ c₉ : Fin 2),
    singleCountsFast 10 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val =
      true →
    let c := countsGen 10 c₀.val c₁.val c₂.val c₃.val c₄.val c₅.val c₆.val c₇.val c₈.val c₉.val
    let w := smallPeaFromCounts 10 c
    w ≠ [] → (∀ b : Fin 10, w.count b = c b) → w ∈ fixedPoints10

private lemma base10_c0 : singleProp10 0 := by unfold singleProp10; decide
private lemma base10_c1 : singleProp10 1 := by unfold singleProp10; decide
private lemma base10_c2 : singleProp10 2 := by unfold singleProp10; decide
private lemma base10_c3 : singleProp10 3 := by unfold singleProp10; decide
private lemma base10_c4 : singleProp10 4 := by unfold singleProp10; decide
private lemma base10_c5 : singleProp10 5 := by unfold singleProp10; decide
private lemma base10_c6 : singleProp10 6 := by unfold singleProp10; decide
private lemma base10_c7 : singleProp10 7 := by unfold singleProp10; decide
private lemma base10_c8 : singleProp10 8 := by unfold singleProp10; decide
private lemma base10_c9 : singleProp10 9 := by unfold singleProp10; decide

private lemma base10_single_check (c₁ : Fin 10) : singleProp10 c₁ := by
  fin_cases c₁
  · exact base10_c0
  · exact base10_c1
  · exact base10_c2
  · exact base10_c3
  · exact base10_c4
  · exact base10_c5
  · exact base10_c6
  · exact base10_c7
  · exact base10_c8
  · exact base10_c9

/-- Complete classification of nonempty fixed points of `𝒫₁₀`: a base-`10` word is a nonempty fixed
point if and only if it belongs to `fixedPoints10`. -/
theorem isFixedPt_base10_iff {x : List (Fin 10)} :
    Function.IsFixedPt (peaPattern 10) x ∧ x ≠ [] ↔ x ∈ fixedPoints10 := by
  constructor
  · rintro ⟨hx, hne⟩
    by_cases hge : ∃ b : Fin 10, 10 ≤ x.count b
    · rcases fixedPt_of_exists_ge_base (by omega) hx hge with ⟨d, hd, rfl⟩ | rfl
      · fin_cases d <;> (try exact absurd rfl hd) <;> decide
      · decide
    · push Not at hge
      obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hok, hw, hcnt⟩ :=
        eq_fastPea_of_isFixedPt_single (by omega) (by omega) hx hge
      rw [hw]
      exact base10_single_check c₁ c₀ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ hok (by rw [← hw]; exact hne) hcnt
  · intro hx
    refine all_of_take_drop (p := fun w ↦ Function.IsFixedPt (peaPattern 10) w ∧ w ≠ [])
      fixedPoints10 54 ?_ ?_ x hx
    · decide
    · decide

end Papers.arxiv_1708_06452
