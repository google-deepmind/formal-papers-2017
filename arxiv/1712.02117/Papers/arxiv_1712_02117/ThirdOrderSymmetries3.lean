module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J J H Bashingwa, A H Kara, "A basis of
   hierarchy of generalized symmetries and their conservation laws for the (3+1)-dimensional
   diffusion equation", arXiv:1712.02117v1, https://arxiv.org/abs/1712.02117. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_02117.ThirdOrderSymmetries1

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Third-Order Generalized Symmetries (Part 3: 121–175)

This module formalizes the final fifty-five third-order generalized symmetry operators and
spatial jet characteristics (`thirdSymm3Op`, `thirdSymm3Char`) for the `(3+1)`-dimensional
linear diffusion equation, proves explicit polynomial unfoldings on `JetPoly`, and establishes
vanishing heat commutators, jet invariance, preservation of smooth heat solutions, and `ℝ`-linear
independence across all fifty-five entries, under standard Lean axioms.

## Main declarations

- `thirdSymm3Denom`, `thirdSymm3Denom_ne_zero`, `wformThirdSymm3`, `thirdSymm3Op`,
  `thirdSymm3Char`, `thirdSymm3Char_eq_evalJetFormDiv`, `thirdSymm3Char_eq_evalJetForm`:
  canonical normal-form representations, differential operators in `spatialOp`, and spatial jet
  characteristics in `JetPoly` for the third batch of fifty-five third-order symmetries.
- `thirdSymm3Char_zero`, `thirdSymm3Char_one`, `thirdSymm3Char_four`, `thirdSymm3Char_five`,
  `thirdSymm3Char_six`, `thirdSymm3Char_eight`, `thirdSymm3Char_nine`, `thirdSymm3Char_fourteen`,
  `thirdSymm3Char_fifteen`, `thirdSymm3Char_sixteen`, `thirdSymm3Char_eighteen`,
  `thirdSymm3Char_thirty`, `thirdSymm3Char_thirtyThree`, `thirdSymm3Char_forty`,
  `thirdSymm3Char_fortyFive`, `thirdSymm3Char_last`: explicit `JetPoly` polynomial expansions of
  boundary, pure-derivative, spatial-rotation, and cubic-coefficient characteristics.
- `wformHeatComm_wformThirdSymm3`, `heatCommutator_thirdSymm3Op`,
  `isInvariantJetPoly_thirdSymm3Char`, `preserves_heatSolution_thirdSymm3Op`,
  `linearIndependent_thirdSymm3Op`, `linearIndependent_thirdSymm3Char`: vanishing heat
  commutators, jet invariance, preservation of smooth heat solutions, and `ℝ`-linear
  independence of all fifty-five operators and characteristics.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 1 (Proposition 1.1),
  Section 3 (invariance condition), and Section 3.3 (`Q^3_{121}` through `Q^3_{175}`, lines
  1570–1815, indexed by `k : Fin 55` corresponding to `Q^3_{k + 121}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Third Batch of Third-Order Generalized Symmetries (`k : Fin 55`) -/

/-- Positive integer denominators (uniformly equal to `1`, as every entry in this batch has
integer coefficients) for the third batch of fifty-five third-order generalized symmetries. -/
@[expose]
def thirdSymm3Denom : Fin 55 → ℕ := fun _ ↦ 1

@[simp] theorem thirdSymm3Denom_apply (k : Fin 55) : thirdSymm3Denom k = 1 := by rfl

/-- Every denominator `thirdSymm3Denom k` is nonzero. -/
theorem thirdSymm3Denom_ne_zero : ∀ k : Fin 55, thirdSymm3Denom k ≠ 0 := by decide

/-- Integer-coefficient canonical `WForm` normal forms for the fifty-five third-order
generalized symmetry operators in the third batch. -/
@[expose]
def wformThirdSymm3 (k : Fin 55) : WForm :=
  match k.val with
  | 0 => [(⟨0,0,0,0,0,1,1⟩, 1)]
  | 1 => [(⟨0,0,0,1,0,0,2⟩, 1), (⟨1,0,0,0,0,0,3⟩, 2)]
  | 2 => [(⟨0,1,0,0,0,0,2⟩, 1), (⟨1,0,0,0,1,0,2⟩, 2)]
  | 3 => [(⟨0,0,1,0,0,0,2⟩, 1), (⟨1,0,0,0,0,1,2⟩, 2)]
  | 4 => [(⟨0,0,0,0,0,0,2⟩, 1)]
  | 5 => [(⟨0,0,0,3,1,2,0⟩, -1), (⟨0,0,1,2,1,1,1⟩, 2), (⟨0,0,2,1,1,0,2⟩, -1),
      (⟨0,0,2,1,3,0,0⟩, 3), (⟨0,1,0,2,0,2,1⟩, 1), (⟨0,1,1,1,0,1,2⟩, -2), (⟨0,1,1,1,2,1,0⟩, -6),
      (⟨0,1,2,0,0,0,3⟩, 1), (⟨0,1,2,0,2,0,1⟩, -3), (⟨0,2,0,1,1,2,0⟩, 3), (⟨0,2,1,0,1,1,1⟩, 6),
      (⟨0,3,0,0,0,2,1⟩, -3), (⟨1,0,0,1,1,0,2⟩, -2), (⟨1,0,0,1,3,0,0⟩, 6), (⟨1,0,1,0,1,1,1⟩, 16),
      (⟨1,1,0,0,0,0,3⟩, 2), (⟨1,1,0,0,0,2,1⟩, -16), (⟨1,1,0,0,2,0,1⟩, -6)]
  | 6 => [(⟨0,0,1,2,1,2,0⟩, -3), (⟨0,0,2,1,1,1,1⟩, 6), (⟨0,0,3,0,1,0,2⟩, -3),
      (⟨0,0,3,0,3,0,0⟩, 1), (⟨0,1,0,2,0,3,0⟩, 3), (⟨0,1,1,1,0,2,1⟩, -6), (⟨0,1,2,0,0,1,2⟩, 3),
      (⟨0,1,2,0,2,1,0⟩, -3), (⟨0,2,1,0,1,2,0⟩, 3), (⟨0,3,0,0,0,3,0⟩, -1), (⟨1,0,0,1,1,1,1⟩, 12),
      (⟨1,0,1,0,1,0,2⟩, -18), (⟨1,0,1,0,3,0,0⟩, 6), (⟨1,1,0,0,0,1,2⟩, 6), (⟨1,1,0,0,2,1,0⟩, -6)]
  | 7 => [(⟨0,0,0,2,1,2,0⟩, -1), (⟨0,0,2,0,1,0,2⟩, 1), (⟨0,0,2,0,3,0,0⟩, 1),
      (⟨0,1,0,1,0,2,1⟩, 2), (⟨0,1,1,0,0,1,2⟩, -2), (⟨0,1,1,0,2,1,0⟩, -2), (⟨0,2,0,0,1,2,0⟩, 1),
      (⟨1,0,0,0,1,0,2⟩, 2), (⟨1,0,0,0,3,0,0⟩, 2)]
  | 8 => [(⟨0,0,0,3,1,2,0⟩, 1), (⟨0,0,0,3,3,0,0⟩, 1), (⟨0,0,1,2,1,1,1⟩, -2),
      (⟨0,0,2,1,1,0,2⟩, 1), (⟨0,0,2,1,3,0,0⟩, -3), (⟨0,1,0,2,0,2,1⟩, -1), (⟨0,1,0,2,2,0,1⟩, -3),
      (⟨0,1,1,1,0,1,2⟩, 2), (⟨0,1,1,1,2,1,0⟩, 6), (⟨0,1,2,0,0,0,3⟩, -1), (⟨0,1,2,0,2,0,1⟩, 3),
      (⟨0,2,0,1,1,0,2⟩, 3), (⟨0,2,0,1,1,2,0⟩, -3), (⟨0,2,1,0,1,1,1⟩, -6), (⟨0,3,0,0,0,0,3⟩, -1),
      (⟨0,3,0,0,0,2,1⟩, 3), (⟨1,0,0,1,1,0,2⟩, 8), (⟨1,0,1,0,1,1,1⟩, -16), (⟨1,1,0,0,0,0,3⟩, -8),
      (⟨1,1,0,0,0,2,1⟩, 16)]
  | 9 => [(⟨0,0,1,2,1,2,0⟩, 3), (⟨0,0,1,2,3,0,0⟩, 3), (⟨0,0,2,1,1,1,1⟩, -6),
      (⟨0,0,3,0,1,0,2⟩, 3), (⟨0,0,3,0,3,0,0⟩, -1), (⟨0,1,0,2,0,3,0⟩, -3), (⟨0,1,0,2,2,1,0⟩, -3),
      (⟨0,1,1,1,0,2,1⟩, 6), (⟨0,1,1,1,2,0,1⟩, -6), (⟨0,1,2,0,0,1,2⟩, -3), (⟨0,1,2,0,2,1,0⟩, 3),
      (⟨0,2,0,1,1,1,1⟩, 6), (⟨0,2,1,0,1,0,2⟩, 3), (⟨0,2,1,0,1,2,0⟩, -3), (⟨0,3,0,0,0,1,2⟩, -3),
      (⟨0,3,0,0,0,3,0⟩, 1), (⟨1,0,1,0,1,0,2⟩, 24), (⟨1,1,0,0,0,1,2⟩, -24)]
  | 10 => [(⟨0,0,0,2,1,2,0⟩, 1), (⟨0,0,0,2,3,0,0⟩, 1), (⟨0,0,2,0,1,0,2⟩, -1),
      (⟨0,0,2,0,3,0,0⟩, -1), (⟨0,1,0,1,0,2,1⟩, -2), (⟨0,1,0,1,2,0,1⟩, -2), (⟨0,1,1,0,0,1,2⟩, 2),
      (⟨0,1,1,0,2,1,0⟩, 2), (⟨0,2,0,0,1,0,2⟩, 1), (⟨0,2,0,0,1,2,0⟩, -1)]
  | 11 => [(⟨0,0,0,2,1,1,1⟩, -1), (⟨0,0,1,1,1,0,2⟩, 1), (⟨0,0,1,1,3,0,0⟩, 1),
      (⟨0,1,0,1,0,1,2⟩, 1), (⟨0,1,0,1,2,1,0⟩, -1), (⟨0,1,1,0,0,0,3⟩, -1), (⟨0,1,1,0,2,0,1⟩, -1),
      (⟨0,2,0,0,1,1,1⟩, 1)]
  | 12 => [(⟨0,0,0,1,3,0,0⟩, 1), (⟨0,1,0,0,2,0,1⟩, -1)]
  | 13 => [(⟨0,0,1,0,3,0,0⟩, 1), (⟨0,1,0,0,2,1,0⟩, -1)]
  | 14 => [(⟨0,0,0,0,3,0,0⟩, 1)]
  | 15 => [(⟨0,0,1,2,2,1,0⟩, 1), (⟨0,0,2,1,2,0,1⟩, -1), (⟨0,1,0,2,1,2,0⟩, -1),
      (⟨0,1,2,0,1,0,2⟩, 1), (⟨0,2,0,1,0,2,1⟩, 1), (⟨0,2,1,0,0,1,2⟩, -1), (⟨1,0,0,1,0,2,1⟩, 2),
      (⟨1,0,0,1,2,0,1⟩, -2), (⟨1,0,1,0,0,1,2⟩, -2), (⟨1,0,1,0,2,1,0⟩, 2), (⟨1,1,0,0,1,0,2⟩, 2),
      (⟨1,1,0,0,1,2,0⟩, -2)]
  | 16 => [(⟨0,0,0,3,0,3,0⟩, -1), (⟨0,0,1,2,0,2,1⟩, 3), (⟨0,0,2,1,0,1,2⟩, -3),
      (⟨0,0,2,1,2,1,0⟩, 3), (⟨0,0,3,0,0,0,3⟩, 1), (⟨0,0,3,0,2,0,1⟩, -3), (⟨0,1,1,1,1,2,0⟩, -6),
      (⟨0,1,2,0,1,1,1⟩, 6), (⟨0,2,0,1,0,3,0⟩, 3), (⟨0,2,1,0,0,2,1⟩, -3), (⟨1,0,0,1,0,1,2⟩, -6),
      (⟨1,0,0,1,2,1,0⟩, 6), (⟨1,0,1,0,0,0,3⟩, 6), (⟨1,0,1,0,2,0,1⟩, -18), (⟨1,1,0,0,1,1,1⟩, 12)]
  | 17 => [(⟨0,0,0,2,0,3,0⟩, -1), (⟨0,0,1,1,0,2,1⟩, 2), (⟨0,0,2,0,0,1,2⟩, -1),
      (⟨0,0,2,0,2,1,0⟩, 1), (⟨0,1,1,0,1,2,0⟩, -2), (⟨0,2,0,0,0,3,0⟩, 1), (⟨1,0,0,0,0,1,2⟩, -2),
      (⟨1,0,0,0,2,1,0⟩, 2)]
  | 18 => [(⟨0,0,0,3,0,3,0⟩, 1), (⟨0,0,0,3,2,1,0⟩, 1), (⟨0,0,1,2,0,2,1⟩, -3),
      (⟨0,0,1,2,2,0,1⟩, -1), (⟨0,0,2,1,0,1,2⟩, 3), (⟨0,0,2,1,2,1,0⟩, -3), (⟨0,0,3,0,0,0,3⟩, -1),
      (⟨0,0,3,0,2,0,1⟩, 3), (⟨0,1,0,2,1,1,1⟩, -2), (⟨0,1,1,1,1,0,2⟩, 2), (⟨0,1,1,1,1,2,0⟩, 6),
      (⟨0,1,2,0,1,1,1⟩, -6), (⟨0,2,0,1,0,1,2⟩, 1), (⟨0,2,0,1,0,3,0⟩, -3), (⟨0,2,1,0,0,0,3⟩, -1),
      (⟨0,2,1,0,0,2,1⟩, 3), (⟨1,0,0,1,0,1,2⟩, 8), (⟨1,0,1,0,0,0,3⟩, -8), (⟨1,0,1,0,2,0,1⟩, 16),
      (⟨1,1,0,0,1,1,1⟩, -16)]
  | 19 => [(⟨0,0,0,2,0,3,0⟩, 1), (⟨0,0,0,2,2,1,0⟩, 1), (⟨0,0,1,1,0,2,1⟩, -2),
      (⟨0,0,2,0,0,1,2⟩, 1), (⟨0,0,2,0,2,1,0⟩, -1), (⟨0,1,0,1,1,1,1⟩, -2), (⟨0,1,1,0,1,2,0⟩, 2),
      (⟨0,2,0,0,0,1,2⟩, 1), (⟨0,2,0,0,0,3,0⟩, -1), (⟨1,0,0,0,0,1,2⟩, 4)]
  | 20 => [(⟨0,0,0,2,0,2,1⟩, -1), (⟨0,0,1,1,0,1,2⟩, 2), (⟨0,0,1,1,2,1,0⟩, 1),
      (⟨0,0,2,0,0,0,3⟩, -1), (⟨0,1,0,1,1,2,0⟩, -1), (⟨0,1,1,0,1,1,1⟩, -1), (⟨0,2,0,0,0,2,1⟩, 1),
      (⟨1,0,0,0,0,0,3⟩, -2)]
  | 21 => [(⟨0,0,0,1,2,1,0⟩, 1), (⟨0,1,0,0,1,1,1⟩, -1)]
  | 22 => [(⟨0,0,1,0,2,1,0⟩, 1), (⟨0,1,0,0,1,2,0⟩, -1)]
  | 23 => [(⟨0,0,0,0,2,1,0⟩, 1)]
  | 24 => [(⟨0,0,0,2,0,2,1⟩, -1), (⟨0,0,1,1,0,1,2⟩, 2), (⟨0,0,2,0,0,0,3⟩, -1),
      (⟨0,0,2,0,2,0,1⟩, 1), (⟨0,1,1,0,1,1,1⟩, -2), (⟨0,2,0,0,0,2,1⟩, 1), (⟨1,0,0,0,0,0,3⟩, -2),
      (⟨1,0,0,0,2,0,1⟩, 2)]
  | 25 => [(⟨0,0,0,2,0,2,1⟩, 1), (⟨0,0,0,2,2,0,1⟩, 1), (⟨0,0,1,1,0,1,2⟩, -2),
      (⟨0,0,2,0,0,0,3⟩, 1), (⟨0,0,2,0,2,0,1⟩, -1), (⟨0,1,0,1,1,0,2⟩, -2), (⟨0,1,1,0,1,1,1⟩, 2),
      (⟨0,2,0,0,0,0,3⟩, 1), (⟨0,2,0,0,0,2,1⟩, -1), (⟨1,0,0,0,0,0,3⟩, 4)]
  | 26 => [(⟨0,0,1,1,2,0,1⟩, 1), (⟨0,1,0,1,1,1,1⟩, -1), (⟨0,1,1,0,1,0,2⟩, -1),
      (⟨0,2,0,0,0,1,2⟩, 1), (⟨1,0,0,0,0,1,2⟩, 2)]
  | 27 => [(⟨0,0,0,1,2,0,1⟩, 1), (⟨0,1,0,0,1,0,2⟩, -1)]
  | 28 => [(⟨0,0,1,0,2,0,1⟩, 1), (⟨0,1,0,0,1,1,1⟩, -1)]
  | 29 => [(⟨0,0,0,0,2,0,1⟩, 1)]
  | 30 => [(⟨0,0,1,2,1,2,0⟩, 1), (⟨0,0,2,1,1,1,1⟩, -2), (⟨0,0,3,0,1,0,2⟩, 1),
      (⟨0,1,0,2,0,3,0⟩, -1), (⟨0,1,1,1,0,2,1⟩, 2), (⟨0,1,2,0,0,1,2⟩, -1), (⟨1,0,0,1,1,1,1⟩, -4),
      (⟨1,0,1,0,1,0,2⟩, 6), (⟨1,0,1,0,1,2,0⟩, 2), (⟨1,1,0,0,0,1,2⟩, -2), (⟨1,1,0,0,0,3,0⟩, -2)]
  | 31 => [(⟨0,0,0,2,1,1,1⟩, 1), (⟨0,0,1,1,1,0,2⟩, -1), (⟨0,0,1,1,1,2,0⟩, 1),
      (⟨0,0,2,0,1,1,1⟩, -1), (⟨0,1,0,1,0,1,2⟩, -1), (⟨0,1,0,1,0,3,0⟩, -1), (⟨0,1,1,0,0,0,3⟩, 1),
      (⟨0,1,1,0,0,2,1⟩, 1)]
  | 32 => [(⟨0,0,1,0,1,2,0⟩, 1), (⟨0,1,0,0,0,3,0⟩, -1)]
  | 33 => [(⟨0,0,0,3,1,2,0⟩, 1), (⟨0,0,1,2,1,1,1⟩, -2), (⟨0,0,2,1,1,0,2⟩, 1),
      (⟨0,1,0,2,0,2,1⟩, -1), (⟨0,1,1,1,0,1,2⟩, 2), (⟨0,1,2,0,0,0,3⟩, -1), (⟨1,0,0,1,1,0,2⟩, 2),
      (⟨1,0,0,1,1,2,0⟩, 6), (⟨1,0,1,0,1,1,1⟩, -4), (⟨1,1,0,0,0,0,3⟩, -2), (⟨1,1,0,0,0,2,1⟩, -2)]
  | 34 => [(⟨0,0,0,2,1,2,0⟩, 1), (⟨0,0,2,0,1,0,2⟩, -1), (⟨0,1,0,1,0,2,1⟩, -2),
      (⟨0,1,1,0,0,1,2⟩, 2), (⟨1,0,0,0,1,0,2⟩, -2), (⟨1,0,0,0,1,2,0⟩, 2)]
  | 35 => [(⟨0,0,0,1,1,2,0⟩, 1), (⟨0,1,0,0,0,2,1⟩, -1)]
  | 36 => [(⟨0,0,0,0,1,2,0⟩, 1)]
  | 37 => [(⟨0,0,0,2,1,1,1⟩, 1), (⟨0,0,1,1,1,0,2⟩, -1), (⟨0,1,0,1,0,1,2⟩, -1),
      (⟨0,1,1,0,0,0,3⟩, 1), (⟨1,0,0,0,1,1,1⟩, 2)]
  | 38 => [(⟨0,0,1,1,1,1,1⟩, 1), (⟨0,0,2,0,1,0,2⟩, -1), (⟨0,1,0,1,0,2,1⟩, -1),
      (⟨0,1,1,0,0,1,2⟩, 1), (⟨1,0,0,0,1,0,2⟩, -2)]
  | 39 => [(⟨0,0,1,0,1,1,1⟩, 1), (⟨0,1,0,0,0,2,1⟩, -1)]
  | 40 => [(⟨0,0,0,1,1,1,1⟩, 1), (⟨0,1,0,0,0,1,2⟩, -1)]
  | 41 => [(⟨0,0,0,0,1,1,1⟩, 1)]
  | 42 => [(⟨0,0,0,1,1,0,2⟩, 1), (⟨0,1,0,0,0,0,3⟩, -1)]
  | 43 => [(⟨0,0,1,0,1,0,2⟩, 1), (⟨0,1,0,0,0,1,2⟩, -1)]
  | 44 => [(⟨0,0,0,0,1,0,2⟩, 1)]
  | 45 => [(⟨0,0,0,3,0,3,0⟩, 1), (⟨0,0,1,2,0,2,1⟩, -3), (⟨0,0,2,1,0,1,2⟩, 3),
      (⟨0,0,3,0,0,0,3⟩, -1), (⟨1,0,0,1,0,1,2⟩, 6), (⟨1,0,0,1,0,3,0⟩, 6), (⟨1,0,1,0,0,0,3⟩, -6),
      (⟨1,0,1,0,0,2,1⟩, -6)]
  | 46 => [(⟨0,0,0,2,0,3,0⟩, 1), (⟨0,0,1,1,0,2,1⟩, -2), (⟨0,0,2,0,0,1,2⟩, 1),
      (⟨1,0,0,0,0,1,2⟩, 2), (⟨1,0,0,0,0,3,0⟩, 2)]
  | 47 => [(⟨0,0,0,1,0,3,0⟩, 1), (⟨0,0,1,0,0,2,1⟩, -1)]
  | 48 => [(⟨0,0,0,0,0,3,0⟩, 1)]
  | 49 => [(⟨0,0,0,2,0,2,1⟩, 1), (⟨0,0,1,1,0,1,2⟩, -2), (⟨0,0,2,0,0,0,3⟩, 1),
      (⟨1,0,0,0,0,0,3⟩, 2), (⟨1,0,0,0,0,2,1⟩, 2)]
  | 50 => [(⟨0,0,0,1,0,2,1⟩, 1), (⟨0,0,1,0,0,1,2⟩, -1)]
  | 51 => [(⟨0,0,0,0,0,2,1⟩, 1)]
  | 52 => [(⟨0,0,0,1,0,1,2⟩, 1), (⟨0,0,1,0,0,0,3⟩, -1)]
  | 53 => [(⟨0,0,0,0,0,1,2⟩, 1)]
  | 54 => [(⟨0,0,0,0,0,0,3⟩, 1)]
  | _ => []

/-- Spatial differential operators in `spatialOp` for the third batch of fifty-five third-order
generalized symmetries. -/
@[expose]
noncomputable def thirdSymm3Op (k : Fin 55) : spatialOp :=
  evalWFormDiv (thirdSymm3Denom k) (wformThirdSymm3 k)
theorem thirdSymm3Op_def (k : Fin 55) :
    thirdSymm3Op k = evalWFormDiv (thirdSymm3Denom k) (wformThirdSymm3 k) := by rfl

/-- Spatial jet characteristics in `JetPoly` for the third batch of fifty-five third-order
generalized symmetries. -/
@[expose]
noncomputable def thirdSymm3Char (k : Fin 55) : JetPoly := opToJetChar (thirdSymm3Op k)
@[simp] theorem thirdSymm3Char_eq_evalJetFormDiv (k : Fin 55) :
    thirdSymm3Char k = evalJetFormDiv (thirdSymm3Denom k) (wformThirdSymm3 k) :=
  opToJetChar_evalWFormDiv (thirdSymm3Denom k) (wformThirdSymm3 k)

/-- Because every denominator in the third batch equals `1`, `thirdSymm3Char k` coincides directly
with the unscaled polynomial evaluation `evalJetForm (wformThirdSymm3 k)`. -/
theorem thirdSymm3Char_eq_evalJetForm (k : Fin 55) :
    thirdSymm3Char k = evalJetForm (wformThirdSymm3 k) := by
  rw [thirdSymm3Char_eq_evalJetFormDiv, thirdSymm3Denom_apply, evalJetFormDiv_def]
  simp

private theorem thirdSymm3Char_eq_of_evalJetForm (k : Fin 55) {Q : JetPoly}
    (h : evalJetForm (wformThirdSymm3 k) = Q) :
    thirdSymm3Char k = Q :=
  (thirdSymm3Char_eq_evalJetForm k).trans h

/-! ### 2. Explicit `JetPoly` Unfoldings and Symmetry Theorems -/

/-- Explicit `JetPoly` expansion of the initial third-batch characteristic `thirdSymm3Char 0`. -/
theorem thirdSymm3Char_zero : thirdSymm3Char 0 = jetDeriv 0 1 1 := by
  refine thirdSymm3Char_eq_of_evalJetForm 0 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Explicit `JetPoly` expansion of the time-dependent characteristic `thirdSymm3Char 1`. -/
theorem thirdSymm3Char_one : thirdSymm3Char 1 =
    2 * jetT * jetDeriv 0 0 3 + jetZ * jetDeriv 0 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 1 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the pure second-order characteristic `thirdSymm3Char 4`. -/
theorem thirdSymm3Char_four : thirdSymm3Char 4 = jetDeriv 0 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 4 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Explicit `JetPoly` expansion of the 18-monomial cubic characteristic `thirdSymm3Char 5`. -/
theorem thirdSymm3Char_five : thirdSymm3Char 5 =
    -3 * jetX ^ 3 * jetDeriv 0 2 1 + 6 * jetX ^ 2 * jetY * jetDeriv 1 1 1 +
      3 * jetX ^ 2 * jetZ * jetDeriv 1 2 0 - 3 * jetX * jetY ^ 2 * jetDeriv 2 0 1 +
      jetX * jetY ^ 2 * jetDeriv 0 0 3 - 6 * jetX * jetY * jetZ * jetDeriv 2 1 0 -
      2 * jetX * jetY * jetZ * jetDeriv 0 1 2 + jetX * jetZ ^ 2 * jetDeriv 0 2 1 +
      3 * jetY ^ 2 * jetZ * jetDeriv 3 0 0 - jetY ^ 2 * jetZ * jetDeriv 1 0 2 +
      2 * jetY * jetZ ^ 2 * jetDeriv 1 1 1 - jetZ ^ 3 * jetDeriv 1 2 0 -
      6 * jetT * jetX * jetDeriv 2 0 1 - 16 * jetT * jetX * jetDeriv 0 2 1 +
      2 * jetT * jetX * jetDeriv 0 0 3 + 16 * jetT * jetY * jetDeriv 1 1 1 +
      6 * jetT * jetZ * jetDeriv 3 0 0 - 2 * jetT * jetZ * jetDeriv 1 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 5 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 15-monomial cubic characteristic `thirdSymm3Char 6`. -/
theorem thirdSymm3Char_six : thirdSymm3Char 6 =
    -jetX ^ 3 * jetDeriv 0 3 0 + 3 * jetX ^ 2 * jetY * jetDeriv 1 2 0 -
      3 * jetX * jetY ^ 2 * jetDeriv 2 1 0 + 3 * jetX * jetY ^ 2 * jetDeriv 0 1 2 -
      6 * jetX * jetY * jetZ * jetDeriv 0 2 1 + 3 * jetX * jetZ ^ 2 * jetDeriv 0 3 0 +
      jetY ^ 3 * jetDeriv 3 0 0 - 3 * jetY ^ 3 * jetDeriv 1 0 2 +
      6 * jetY ^ 2 * jetZ * jetDeriv 1 1 1 - 3 * jetY * jetZ ^ 2 * jetDeriv 1 2 0 -
      6 * jetT * jetX * jetDeriv 2 1 0 + 6 * jetT * jetX * jetDeriv 0 1 2 +
      6 * jetT * jetY * jetDeriv 3 0 0 - 18 * jetT * jetY * jetDeriv 1 0 2 +
      12 * jetT * jetZ * jetDeriv 1 1 1 := by
  refine thirdSymm3Char_eq_of_evalJetForm 6 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 20-monomial cubic characteristic `thirdSymm3Char 8`. -/
theorem thirdSymm3Char_eight : thirdSymm3Char 8 =
    3 * jetX ^ 3 * jetDeriv 0 2 1 - jetX ^ 3 * jetDeriv 0 0 3 -
      6 * jetX ^ 2 * jetY * jetDeriv 1 1 1 - 3 * jetX ^ 2 * jetZ * jetDeriv 1 2 0 +
      3 * jetX ^ 2 * jetZ * jetDeriv 1 0 2 + 3 * jetX * jetY ^ 2 * jetDeriv 2 0 1 -
      jetX * jetY ^ 2 * jetDeriv 0 0 3 + 6 * jetX * jetY * jetZ * jetDeriv 2 1 0 +
      2 * jetX * jetY * jetZ * jetDeriv 0 1 2 - 3 * jetX * jetZ ^ 2 * jetDeriv 2 0 1 -
      jetX * jetZ ^ 2 * jetDeriv 0 2 1 - 3 * jetY ^ 2 * jetZ * jetDeriv 3 0 0 +
      jetY ^ 2 * jetZ * jetDeriv 1 0 2 - 2 * jetY * jetZ ^ 2 * jetDeriv 1 1 1 +
      jetZ ^ 3 * jetDeriv 3 0 0 + jetZ ^ 3 * jetDeriv 1 2 0 + 16 * jetT * jetX * jetDeriv 0 2 1 -
      8 * jetT * jetX * jetDeriv 0 0 3 - 16 * jetT * jetY * jetDeriv 1 1 1 +
      8 * jetT * jetZ * jetDeriv 1 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 8 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 18-monomial cubic characteristic `thirdSymm3Char 9`. -/
theorem thirdSymm3Char_nine : thirdSymm3Char 9 =
    jetX ^ 3 * jetDeriv 0 3 0 - 3 * jetX ^ 3 * jetDeriv 0 1 2 -
      3 * jetX ^ 2 * jetY * jetDeriv 1 2 0 + 3 * jetX ^ 2 * jetY * jetDeriv 1 0 2 +
      6 * jetX ^ 2 * jetZ * jetDeriv 1 1 1 + 3 * jetX * jetY ^ 2 * jetDeriv 2 1 0 -
      3 * jetX * jetY ^ 2 * jetDeriv 0 1 2 - 6 * jetX * jetY * jetZ * jetDeriv 2 0 1 +
      6 * jetX * jetY * jetZ * jetDeriv 0 2 1 - 3 * jetX * jetZ ^ 2 * jetDeriv 2 1 0 -
      3 * jetX * jetZ ^ 2 * jetDeriv 0 3 0 - jetY ^ 3 * jetDeriv 3 0 0 +
      3 * jetY ^ 3 * jetDeriv 1 0 2 - 6 * jetY ^ 2 * jetZ * jetDeriv 1 1 1 +
      3 * jetY * jetZ ^ 2 * jetDeriv 3 0 0 + 3 * jetY * jetZ ^ 2 * jetDeriv 1 2 0 -
      24 * jetT * jetX * jetDeriv 0 1 2 + 24 * jetT * jetY * jetDeriv 1 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 9 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the pure third-order characteristic `thirdSymm3Char 14`. -/
theorem thirdSymm3Char_fourteen : thirdSymm3Char 14 = jetDeriv 3 0 0 := by
  refine thirdSymm3Char_eq_of_evalJetForm 14 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Explicit `JetPoly` expansion of the 12-monomial quadratic characteristic
`thirdSymm3Char 15`. -/
theorem thirdSymm3Char_fifteen : thirdSymm3Char 15 =
    -jetX ^ 2 * jetY * jetDeriv 0 1 2 + jetX ^ 2 * jetZ * jetDeriv 0 2 1 +
      jetX * jetY ^ 2 * jetDeriv 1 0 2 - jetX * jetZ ^ 2 * jetDeriv 1 2 0 -
      jetY ^ 2 * jetZ * jetDeriv 2 0 1 + jetY * jetZ ^ 2 * jetDeriv 2 1 0 -
      2 * jetT * jetX * jetDeriv 1 2 0 + 2 * jetT * jetX * jetDeriv 1 0 2 +
      2 * jetT * jetY * jetDeriv 2 1 0 - 2 * jetT * jetY * jetDeriv 0 1 2 -
      2 * jetT * jetZ * jetDeriv 2 0 1 + 2 * jetT * jetZ * jetDeriv 0 2 1 := by
  refine thirdSymm3Char_eq_of_evalJetForm 15 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 15-monomial cubic characteristic `thirdSymm3Char 16`. -/
theorem thirdSymm3Char_sixteen : thirdSymm3Char 16 =
    -3 * jetX ^ 2 * jetY * jetDeriv 0 2 1 + 3 * jetX ^ 2 * jetZ * jetDeriv 0 3 0 +
      6 * jetX * jetY ^ 2 * jetDeriv 1 1 1 - 6 * jetX * jetY * jetZ * jetDeriv 1 2 0 -
      3 * jetY ^ 3 * jetDeriv 2 0 1 + jetY ^ 3 * jetDeriv 0 0 3 +
      3 * jetY ^ 2 * jetZ * jetDeriv 2 1 0 - 3 * jetY ^ 2 * jetZ * jetDeriv 0 1 2 +
      3 * jetY * jetZ ^ 2 * jetDeriv 0 2 1 - jetZ ^ 3 * jetDeriv 0 3 0 +
      12 * jetT * jetX * jetDeriv 1 1 1 - 18 * jetT * jetY * jetDeriv 2 0 1 +
      6 * jetT * jetY * jetDeriv 0 0 3 + 6 * jetT * jetZ * jetDeriv 2 1 0 -
      6 * jetT * jetZ * jetDeriv 0 1 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 16 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 20-monomial cubic characteristic `thirdSymm3Char 18`. -/
theorem thirdSymm3Char_eighteen : thirdSymm3Char 18 =
    3 * jetX ^ 2 * jetY * jetDeriv 0 2 1 - jetX ^ 2 * jetY * jetDeriv 0 0 3 -
      3 * jetX ^ 2 * jetZ * jetDeriv 0 3 0 + jetX ^ 2 * jetZ * jetDeriv 0 1 2 -
      6 * jetX * jetY ^ 2 * jetDeriv 1 1 1 + 6 * jetX * jetY * jetZ * jetDeriv 1 2 0 +
      2 * jetX * jetY * jetZ * jetDeriv 1 0 2 - 2 * jetX * jetZ ^ 2 * jetDeriv 1 1 1 +
      3 * jetY ^ 3 * jetDeriv 2 0 1 - jetY ^ 3 * jetDeriv 0 0 3 -
      3 * jetY ^ 2 * jetZ * jetDeriv 2 1 0 + 3 * jetY ^ 2 * jetZ * jetDeriv 0 1 2 -
      jetY * jetZ ^ 2 * jetDeriv 2 0 1 - 3 * jetY * jetZ ^ 2 * jetDeriv 0 2 1 +
      jetZ ^ 3 * jetDeriv 2 1 0 + jetZ ^ 3 * jetDeriv 0 3 0 - 16 * jetT * jetX * jetDeriv 1 1 1 +
      16 * jetT * jetY * jetDeriv 2 0 1 - 8 * jetT * jetY * jetDeriv 0 0 3 +
      8 * jetT * jetZ * jetDeriv 0 1 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 18 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 11-monomial cubic characteristic `thirdSymm3Char 30`. -/
theorem thirdSymm3Char_thirty : thirdSymm3Char 30 =
    -jetX * jetY ^ 2 * jetDeriv 0 1 2 + 2 * jetX * jetY * jetZ * jetDeriv 0 2 1 -
      jetX * jetZ ^ 2 * jetDeriv 0 3 0 + jetY ^ 3 * jetDeriv 1 0 2 -
      2 * jetY ^ 2 * jetZ * jetDeriv 1 1 1 + jetY * jetZ ^ 2 * jetDeriv 1 2 0 -
      2 * jetT * jetX * jetDeriv 0 3 0 - 2 * jetT * jetX * jetDeriv 0 1 2 +
      2 * jetT * jetY * jetDeriv 1 2 0 + 6 * jetT * jetY * jetDeriv 1 0 2 -
      4 * jetT * jetZ * jetDeriv 1 1 1 := by
  refine thirdSymm3Char_eq_of_evalJetForm 30 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 11-monomial cubic characteristic `thirdSymm3Char 33`. -/
theorem thirdSymm3Char_thirtyThree : thirdSymm3Char 33 =
    -jetX * jetY ^ 2 * jetDeriv 0 0 3 + 2 * jetX * jetY * jetZ * jetDeriv 0 1 2 -
      jetX * jetZ ^ 2 * jetDeriv 0 2 1 + jetY ^ 2 * jetZ * jetDeriv 1 0 2 -
      2 * jetY * jetZ ^ 2 * jetDeriv 1 1 1 + jetZ ^ 3 * jetDeriv 1 2 0 -
      2 * jetT * jetX * jetDeriv 0 2 1 - 2 * jetT * jetX * jetDeriv 0 0 3 -
      4 * jetT * jetY * jetDeriv 1 1 1 + 6 * jetT * jetZ * jetDeriv 1 2 0 +
      2 * jetT * jetZ * jetDeriv 1 0 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 33 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the mixed spatial-rotation characteristic
`thirdSymm3Char 40`. -/
theorem thirdSymm3Char_forty : thirdSymm3Char 40 =
    -jetX * jetDeriv 0 1 2 + jetZ * jetDeriv 1 1 1 := by
  refine thirdSymm3Char_eq_of_evalJetForm 40 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the 8-monomial cubic characteristic `thirdSymm3Char 45`. -/
theorem thirdSymm3Char_fortyFive : thirdSymm3Char 45 =
    -jetY ^ 3 * jetDeriv 0 0 3 + 3 * jetY ^ 2 * jetZ * jetDeriv 0 1 2 -
      3 * jetY * jetZ ^ 2 * jetDeriv 0 2 1 + jetZ ^ 3 * jetDeriv 0 3 0 -
      6 * jetT * jetY * jetDeriv 0 2 1 - 6 * jetT * jetY * jetDeriv 0 0 3 +
      6 * jetT * jetZ * jetDeriv 0 3 0 + 6 * jetT * jetZ * jetDeriv 0 1 2 := by
  refine thirdSymm3Char_eq_of_evalJetForm 45 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the terminal third-order characteristic
`thirdSymm3Char 54`. -/
theorem thirdSymm3Char_last : thirdSymm3Char 54 = jetDeriv 0 0 3 := by
  refine thirdSymm3Char_eq_of_evalJetForm 54 ?_
  norm_num [wformThirdSymm3, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Computable verification that all fifty-five `wformThirdSymm3 k` normal forms commute with the
heat operator. -/
theorem wformHeatComm_wformThirdSymm3 :
    ∀ k : Fin 55, wformHeatComm (wformThirdSymm3 k) = [] := by decide

/-- Every operator `thirdSymm3Op k` (`k : Fin 55`) has vanishing heat commutator in `spatialOp`. -/
theorem heatCommutator_thirdSymm3Op (k : Fin 55) : heatCommutator (thirdSymm3Op k) = 0 :=
  heatCommutator_evalWFormDiv_eq_zero (wformHeatComm_wformThirdSymm3 k)

/-- Every characteristic `thirdSymm3Char k` (`k : Fin 55`) satisfies the heat-invariance condition
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_thirdSymm3Char (k : Fin 55) :
    IsInvariantJetPoly (thirdSymm3Char k) := by
  rw [thirdSymm3Char_eq_evalJetFormDiv]
  exact isInvariantJetPoly_evalJetFormDiv_of_heatComm (wformHeatComm_wformThirdSymm3 k)

/-- Every operator `thirdSymm3Op k` (`k : Fin 55`) maps smooth heat solutions to smooth heat
solutions. -/
theorem preserves_heatSolution_thirdSymm3Op (k : Fin 55) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (thirdSymm3Op k)) u) :=
  preserves_heatSolution_evalWFormDiv (wformHeatComm_wformThirdSymm3 k) hu

private def thirdSymm3Pivots : List (Fin 55 × WTerm) := [
  (4, ⟨0,0,0,0,0,0,2⟩), (54, ⟨0,0,0,0,0,0,3⟩), (0, ⟨0,0,0,0,0,1,1⟩), (53, ⟨0,0,0,0,0,1,2⟩),
  (51, ⟨0,0,0,0,0,2,1⟩), (48, ⟨0,0,0,0,0,3,0⟩), (44, ⟨0,0,0,0,1,0,2⟩), (41, ⟨0,0,0,0,1,1,1⟩),
  (36, ⟨0,0,0,0,1,2,0⟩), (29, ⟨0,0,0,0,2,0,1⟩), (23, ⟨0,0,0,0,2,1,0⟩), (14, ⟨0,0,0,0,3,0,0⟩),
  (1, ⟨0,0,0,1,0,0,2⟩), (52, ⟨0,0,0,1,0,1,2⟩), (50, ⟨0,0,0,1,0,2,1⟩), (47, ⟨0,0,0,1,0,3,0⟩),
  (42, ⟨0,0,0,1,1,0,2⟩), (40, ⟨0,0,0,1,1,1,1⟩), (35, ⟨0,0,0,1,1,2,0⟩), (27, ⟨0,0,0,1,2,0,1⟩),
  (21, ⟨0,0,0,1,2,1,0⟩), (12, ⟨0,0,0,1,3,0,0⟩), (25, ⟨0,0,0,2,2,0,1⟩), (19, ⟨0,0,0,2,2,1,0⟩),
  (10, ⟨0,0,0,2,3,0,0⟩), (18, ⟨0,0,0,3,2,1,0⟩), (8, ⟨0,0,0,3,3,0,0⟩), (3, ⟨0,0,1,0,0,0,2⟩),
  (43, ⟨0,0,1,0,1,0,2⟩), (39, ⟨0,0,1,0,1,1,1⟩), (32, ⟨0,0,1,0,1,2,0⟩), (28, ⟨0,0,1,0,2,0,1⟩),
  (22, ⟨0,0,1,0,2,1,0⟩), (13, ⟨0,0,1,0,3,0,0⟩), (38, ⟨0,0,1,1,1,1,1⟩), (31, ⟨0,0,1,1,1,2,0⟩),
  (26, ⟨0,0,1,1,2,0,1⟩), (20, ⟨0,0,1,1,2,1,0⟩), (11, ⟨0,0,1,1,3,0,0⟩), (37, ⟨0,0,0,2,1,1,1⟩),
  (15, ⟨0,0,1,2,2,1,0⟩), (9, ⟨0,0,1,2,3,0,0⟩), (24, ⟨0,0,2,0,2,0,1⟩), (49, ⟨0,0,0,2,0,2,1⟩),
  (17, ⟨0,0,2,0,2,1,0⟩), (46, ⟨0,0,0,2,0,3,0⟩), (7, ⟨0,0,2,0,3,0,0⟩), (34, ⟨0,0,0,2,1,2,0⟩),
  (16, ⟨0,0,2,1,2,1,0⟩), (45, ⟨0,0,0,3,0,3,0⟩), (5, ⟨0,0,2,1,3,0,0⟩), (33, ⟨0,0,0,3,1,2,0⟩),
  (6, ⟨0,0,3,0,3,0,0⟩), (30, ⟨0,0,1,2,1,2,0⟩), (2, ⟨0,1,0,0,0,0,2⟩)]

private theorem isValidTriangularPivots_thirdSymm3 :
    isValidTriangularPivots 55 wformThirdSymm3 thirdSymm3Pivots = true := by decide

/-- The fifty-five third-order symmetry operators `thirdSymm3Op` are `ℝ`-linearly independent in
`spatialOp`. -/
theorem linearIndependent_thirdSymm3Op : LinearIndependent ℝ thirdSymm3Op :=
  linearIndependent_evalWFormDiv_of_pivots thirdSymm3Denom wformThirdSymm3 thirdSymm3Pivots
    thirdSymm3Denom_ne_zero isValidTriangularPivots_thirdSymm3

/-- The fifty-five third-order symmetry characteristics `thirdSymm3Char` are `ℝ`-linearly
independent in `JetPoly`. -/
theorem linearIndependent_thirdSymm3Char : LinearIndependent ℝ thirdSymm3Char := by
  have heq : thirdSymm3Char =
      fun k ↦ evalJetFormDiv (thirdSymm3Denom k) (wformThirdSymm3 k) :=
    funext thirdSymm3Char_eq_evalJetFormDiv
  rw [heq]
  exact linearIndependent_evalJetFormDiv_of_pivots thirdSymm3Denom wformThirdSymm3 thirdSymm3Pivots
    thirdSymm3Denom_ne_zero isValidTriangularPivots_thirdSymm3

end Papers.arxiv_1712_02117
