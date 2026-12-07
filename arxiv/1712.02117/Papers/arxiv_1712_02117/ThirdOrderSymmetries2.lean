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

public import Papers.arxiv_1712_02117.HierarchyRelations

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Third-Order Generalized Symmetries (Second Batch: Indices 61–120)

This module formalizes the second 60-element batch (`k : Fin 60`, corresponding to `Q_{61}^3`
through `Q_{120}^3`) of up-to-third-order generalized symmetry operators and jet characteristics
for the `(3+1)`-dimensional heat equation, proves heat-operator commutation, jet-polynomial
invariance, smooth heat-solution preservation, and `ℝ`-linear independence (`finrank = 60`), and
records the single-monomial repair, recursion-operator decomposition, and unrepaired counterexample
for `Q_{92}^3` (`k = 31`), under standard Lean axioms.

## Main declarations

- `thirdSymm2Denom`, `thirdSymm2Denom_eq_one`, `thirdSymm2Denom_ne_zero`, `wformThirdSymm2`,
  `thirdSymm2Op`, `thirdSymm2Op_def`, `thirdSymm2Op_eq_evalWForm`, `thirdSymm2Char`,
  `thirdSymm2Char_def`: normal-form table, spatial operators, and jet characteristics for the
  second 60-element third-order symmetry batch.
- `wformHeatComm_wformThirdSymm2`, `heatCommutator_thirdSymm2Op`, `isRecursionOp_thirdSymm2Op`,
  `isInvariantJetPoly_thirdSymm2Char`, `preserves_heatSolution_thirdSymm2Op`,
  `preserves_heatSolution_thirdSymm2Char`: exact commutation with `heatOp`, invariance of every
  characteristic in `JetPoly`, and preservation of `IsHeatSolution`.
- `wformThirdSymm2Raw31`, `thirdSymm2Raw31Op`, `thirdSymm2Raw31Char`,
  `thirdSymm2Op_31_eq_raw_repair`, `thirdSymm2Op_31_eq_recOp`,
  `heatCommutator_thirdSymm2Raw31Op_ne_zero`, `not_isInvariantJetPoly_thirdSymm2Raw31Char`,
  `not_preserves_heatSolution_thirdSymm2Raw31Op`: unrepaired index-`31` counterexample, single-term
  repair identity, and explicit recursion-operator formula.
- `linearIndependent_thirdSymm2Op`, `linearIndependent_thirdSymm2Char`,
  `finrank_span_thirdSymm2Op`, `finrank_span_thirdSymm2Char`: `ℝ`-linear independence and
  60-dimensional span in `spatialOp` and `JetPoly`.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 3.3 (lines 1196–1569:
  third-order symmetry characteristics `Q_{61}^3` through `Q_{120}^3`) and Section 1
  (`Proposition 1.1`, jet invariance condition).

## Formalization notes

- Lines 1442–1445 (`Q_{92}^3`, batch index `k = 31` in `arXiv:1712.02117v1`): `main.tex` prints
  `+y^2 U_{zzz}` near the end of `Q_{92}^3`, omitting the factor `x` from the cubic spatial
  coefficient `+x y^2 U_{zzz}`. As verified in
  `heatCommutator_thirdSymm2Raw31Op_ne_zero`, `not_isInvariantJetPoly_thirdSymm2Raw31Char`, and
  `not_preserves_heatSolution_thirdSymm2Raw31Op`, the printed polynomial `thirdSymm2Raw31Char` has
  nonzero invariance defect and does not preserve `IsHeatSolution`. Restoring `+x y^2 U_{zzz}`
  (`thirdSymm2Op_31_eq_raw_repair`) yields the invariant operator
  `thirdSymm2Op 31 = -(recOp 0 * recOp 8) + 2 • (recOp 3 * recOp 6) + 2 • (recOp 1 * recOp 3 *`
  `recOp 8) - recOp 2 * recOp 4 * recOp 8 - recOp 4 * recOp 6 * recOp 6`
  (`thirdSymm2Op_31_eq_recOp`), while all other 59 entries (`Q_{61}^3`–`Q_{91}^3` and
  `Q_{93}^3`–`Q_{120}^3`) satisfy the invariance condition verbatim.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Normal-Form `WForm` Table, Operators, and Jet Characteristics -/

/-- Positive integer denominator scaling factor for each operator in the second 60-element batch of
third-order symmetry operators (`1` for all 60 integer-coefficient operators). -/
@[expose]
def thirdSymm2Denom : Fin 60 → ℕ := Function.const (Fin 60) 1

@[simp] theorem thirdSymm2Denom_eq_one (k : Fin 60) : thirdSymm2Denom k = 1 := by rfl

/-- Every denominator in `thirdSymm2Denom` is nonzero. -/
theorem thirdSymm2Denom_ne_zero : ∀ k : Fin 60, thirdSymm2Denom k ≠ 0 := by decide

/-- Canonical `WForm` normal-form representations for the second 60-element batch of third-order
spatial symmetry operators (incorporating the cubic-coefficient homogeneity repair at index
`31`). -/
@[expose]
def wformThirdSymm2 (k : Fin 60) : WForm :=
  match k.val with
  | 0 => [(⟨0,0,2,0,0,0,1⟩, 1), (⟨0,2,0,0,0,0,1⟩, -1), (⟨1,0,1,0,0,1,1⟩, 4),
     (⟨1,1,0,0,1,0,1⟩, -4), (⟨2,0,0,0,0,2,1⟩, 4), (⟨2,0,0,0,2,0,1⟩, -4)]
  | 1 => [(⟨0,1,1,0,0,0,1⟩, 1), (⟨1,0,1,0,1,0,1⟩, 2), (⟨1,1,0,0,0,1,1⟩, 2), (⟨2,0,0,0,1,1,1⟩, 4)]
  | 2 => [(⟨0,0,0,2,0,1,1⟩, -1), (⟨0,0,1,0,0,0,1⟩, 1), (⟨0,0,1,1,0,0,2⟩, 1),
     (⟨1,0,0,1,0,1,2⟩, -2), (⟨1,0,1,0,0,0,3⟩, 2)]
  | 3 => [(⟨0,0,2,0,1,0,1⟩, -1), (⟨0,1,0,0,0,0,1⟩, 1), (⟨0,1,1,0,0,1,1⟩, 1),
     (⟨1,0,1,0,1,1,1⟩, -2), (⟨1,1,0,0,0,2,1⟩, 2)]
  | 4 => [(⟨0,0,0,0,0,0,1⟩, 1)]
  | 5 => [(⟨0,0,1,2,1,1,0⟩, 2), (⟨0,0,2,1,1,0,1⟩, -2), (⟨0,1,0,2,0,2,0⟩, -3),
     (⟨0,1,1,1,0,1,1⟩, 4), (⟨0,1,2,0,0,0,2⟩, -1), (⟨0,1,2,0,2,0,0⟩, 1), (⟨0,2,1,0,1,1,0⟩, -2),
     (⟨0,3,0,0,0,2,0⟩, 1), (⟨1,0,0,1,1,0,1⟩, -4), (⟨1,0,0,2,1,2,0⟩, -2), (⟨1,0,1,1,1,1,1⟩, 8),
     (⟨1,0,2,0,1,0,2⟩, -6), (⟨1,0,2,0,3,0,0⟩, 2), (⟨1,1,0,0,0,0,2⟩, -2), (⟨1,1,0,0,2,0,0⟩, 2),
     (⟨1,1,0,1,0,2,1⟩, -4), (⟨1,1,1,0,0,1,2⟩, 4), (⟨1,1,1,0,2,1,0⟩, -4), (⟨1,2,0,0,1,2,0⟩, 2),
     (⟨2,0,0,0,1,0,2⟩, -12), (⟨2,0,0,0,3,0,0⟩, 4)]
  | 6 => [(⟨0,0,1,2,1,1,0⟩, -2), (⟨0,0,2,1,1,0,1⟩, 2), (⟨0,1,0,2,0,2,0⟩, 3),
     (⟨0,1,0,2,2,0,0⟩, 1), (⟨0,1,1,1,0,1,1⟩, -4), (⟨0,1,2,0,0,0,2⟩, 1), (⟨0,1,2,0,2,0,0⟩, -1),
     (⟨0,2,0,1,1,0,1⟩, -2), (⟨0,2,1,0,1,1,0⟩, 2), (⟨0,3,0,0,0,0,2⟩, 1), (⟨0,3,0,0,0,2,0⟩, -1),
     (⟨1,0,0,2,1,2,0⟩, 2), (⟨1,0,0,2,3,0,0⟩, 2), (⟨1,0,1,1,1,1,1⟩, -8), (⟨1,0,2,0,1,0,2⟩, 6),
     (⟨1,0,2,0,3,0,0⟩, -2), (⟨1,1,0,0,0,0,2⟩, 8), (⟨1,1,0,1,0,2,1⟩, 4), (⟨1,1,0,1,2,0,1⟩, -4),
     (⟨1,1,1,0,0,1,2⟩, -4), (⟨1,1,1,0,2,1,0⟩, 4), (⟨1,2,0,0,1,0,2⟩, 2), (⟨1,2,0,0,1,2,0⟩, -2),
     (⟨2,0,0,0,1,0,2⟩, 16)]
  | 7 => [(⟨0,0,2,1,1,1,0⟩, 1), (⟨0,0,3,0,1,0,1⟩, -1), (⟨0,1,1,1,0,2,0⟩, -1),
     (⟨0,1,1,1,2,0,0⟩, 1), (⟨0,1,2,0,0,1,1⟩, 1), (⟨0,2,0,1,1,1,0⟩, -1), (⟨0,2,1,0,1,0,1⟩, -1),
     (⟨0,3,0,0,0,1,1⟩, 1), (⟨1,0,1,0,1,0,1⟩, -8), (⟨1,0,1,1,1,2,0⟩, 2), (⟨1,0,1,1,3,0,0⟩, 2),
     (⟨1,0,2,0,1,1,1⟩, -2), (⟨1,1,0,0,0,1,1⟩, 8), (⟨1,1,0,1,0,3,0⟩, -2), (⟨1,1,0,1,2,1,0⟩, -2),
     (⟨1,1,1,0,0,2,1⟩, 2), (⟨1,1,1,0,2,0,1⟩, -2), (⟨1,2,0,0,1,1,1⟩, 2)]
  | 8 => [(⟨0,0,0,3,1,2,0⟩, 1), (⟨0,0,1,2,1,1,1⟩, -2), (⟨0,0,2,0,1,0,1⟩, 3),
     (⟨0,0,2,1,1,0,2⟩, 1), (⟨0,0,2,1,3,0,0⟩, -3), (⟨0,1,0,1,2,0,0⟩, 3), (⟨0,1,0,2,0,2,1⟩, -1),
     (⟨0,1,1,0,0,1,1⟩, -3), (⟨0,1,1,1,0,1,2⟩, 2), (⟨0,1,1,1,2,1,0⟩, 6), (⟨0,1,2,0,0,0,3⟩, -1),
     (⟨0,1,2,0,2,0,1⟩, 3), (⟨0,2,0,0,1,0,1⟩, -3), (⟨0,2,0,1,1,2,0⟩, -3), (⟨0,2,1,0,1,1,1⟩, -6),
     (⟨0,3,0,0,0,2,1⟩, 3), (⟨1,0,0,1,1,0,2⟩, 2), (⟨1,0,1,0,1,1,1⟩, -10), (⟨1,1,0,0,0,0,3⟩, -2),
     (⟨1,1,0,0,0,2,1⟩, 10)]
  | 9 => [(⟨0,0,2,0,1,1,0⟩, 3), (⟨0,0,3,0,3,0,0⟩, -1), (⟨0,1,1,0,0,2,0⟩, -3),
     (⟨0,1,1,0,2,0,0⟩, 3), (⟨0,1,2,0,2,1,0⟩, 3), (⟨0,2,0,0,1,1,0⟩, -3), (⟨0,2,1,0,1,2,0⟩, -3),
     (⟨0,3,0,0,0,3,0⟩, 1)]
  | 10 => [(⟨0,0,0,2,1,2,0⟩, 1), (⟨0,0,2,0,1,0,2⟩, -1), (⟨0,0,2,0,3,0,0⟩, -1),
     (⟨0,1,0,0,2,0,0⟩, 1), (⟨0,1,0,1,0,2,1⟩, -2), (⟨0,1,1,0,0,1,2⟩, 2), (⟨0,1,1,0,2,1,0⟩, 2),
     (⟨0,2,0,0,1,2,0⟩, -1), (⟨1,0,0,0,1,0,2⟩, -2)]
  | 11 => [(⟨0,0,1,2,0,2,0⟩, -1), (⟨0,0,2,1,0,1,1⟩, 2), (⟨0,0,3,0,0,0,2⟩, -1),
     (⟨0,0,3,0,2,0,0⟩, 1), (⟨0,1,0,2,1,1,0⟩, 2), (⟨0,1,1,1,1,0,1⟩, -2), (⟨0,1,2,0,1,1,0⟩, -2),
     (⟨0,2,0,1,0,1,1⟩, -2), (⟨0,2,1,0,0,0,2⟩, 2), (⟨0,2,1,0,0,2,0⟩, 1), (⟨1,0,0,2,0,3,0⟩, -2),
     (⟨1,0,0,2,2,1,0⟩, 4), (⟨1,0,1,0,0,0,2⟩, -2), (⟨1,0,1,0,2,0,0⟩, 6), (⟨1,0,1,1,0,2,1⟩, 4),
     (⟨1,0,1,1,2,0,1⟩, -4), (⟨1,0,2,0,0,1,2⟩, -2), (⟨1,0,2,0,2,1,0⟩, 2), (⟨1,1,0,1,1,1,1⟩, -4),
     (⟨1,1,1,0,1,0,2⟩, 4), (⟨1,1,1,0,1,2,0⟩, -4), (⟨1,2,0,0,0,3,0⟩, 2), (⟨2,0,0,0,0,1,2⟩, -4),
     (⟨2,0,0,0,2,1,0⟩, 12)]
  | 12 => [(⟨0,0,0,3,0,2,0⟩, 1), (⟨0,0,1,2,0,1,1⟩, -2), (⟨0,0,2,1,0,0,2⟩, 1),
     (⟨0,0,2,1,2,0,0⟩, 3), (⟨0,1,2,0,1,0,1⟩, -6), (⟨0,2,0,1,0,2,0⟩, -3), (⟨0,2,1,0,0,1,1⟩, 6),
     (⟨1,0,0,1,0,0,2⟩, 2), (⟨1,0,0,1,2,0,0⟩, 6), (⟨1,0,0,2,0,2,1⟩, 2), (⟨1,0,1,0,0,1,1⟩, 8),
     (⟨1,0,1,1,0,1,2⟩, -4), (⟨1,0,1,1,2,1,0⟩, 12), (⟨1,0,2,0,0,0,3⟩, 2), (⟨1,0,2,0,2,0,1⟩, -6),
     (⟨1,1,0,0,1,0,1⟩, -12), (⟨1,1,0,1,1,2,0⟩, -12), (⟨1,2,0,0,0,2,1⟩, 6), (⟨2,0,0,0,0,0,3⟩, 4),
     (⟨2,0,0,0,0,2,1⟩, 16), (⟨2,0,0,0,2,0,1⟩, -12)]
  | 13 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,1,2,2,1,0⟩, -2), (⟨0,0,2,0,0,0,2⟩, -1),
     (⟨0,0,2,0,2,0,0⟩, 1), (⟨0,0,2,1,2,0,1⟩, 2), (⟨0,1,0,2,1,2,0⟩, 2), (⟨0,1,2,0,1,0,2⟩, -2),
     (⟨0,2,0,0,0,2,0⟩, -1), (⟨0,2,0,1,0,2,1⟩, -2), (⟨0,2,1,0,0,1,2⟩, 2), (⟨1,0,0,0,0,0,2⟩, -2),
     (⟨1,0,0,0,2,0,0⟩, 2), (⟨1,0,0,1,2,0,1⟩, 4), (⟨1,1,0,0,1,0,2⟩, -4)]
  | 14 => [(⟨0,0,0,3,0,2,0⟩, -1), (⟨0,0,0,3,2,0,0⟩, 1), (⟨0,0,1,2,0,1,1⟩, 2),
     (⟨0,0,2,1,0,0,2⟩, -1), (⟨0,0,2,1,2,0,0⟩, -3), (⟨0,1,0,2,1,0,1⟩, -2), (⟨0,1,2,0,1,0,1⟩, 6),
     (⟨0,2,0,1,0,0,2⟩, 1), (⟨0,2,0,1,0,2,0⟩, 3), (⟨0,2,1,0,0,1,1⟩, -6), (⟨1,0,0,2,0,2,1⟩, -2),
     (⟨1,0,0,2,2,0,1⟩, 2), (⟨1,0,1,0,0,1,1⟩, -8), (⟨1,0,1,1,0,1,2⟩, 4), (⟨1,0,1,1,2,1,0⟩, -12),
     (⟨1,0,2,0,0,0,3⟩, -2), (⟨1,0,2,0,2,0,1⟩, 6), (⟨1,1,0,0,1,0,1⟩, 8), (⟨1,1,0,1,1,0,2⟩, -4),
     (⟨1,1,0,1,1,2,0⟩, 12), (⟨1,2,0,0,0,0,3⟩, 2), (⟨1,2,0,0,0,2,1⟩, -6), (⟨2,0,0,0,0,2,1⟩, -16),
     (⟨2,0,0,0,2,0,1⟩, 16)]
  | 15 => [(⟨0,0,1,2,0,2,0⟩, 1), (⟨0,0,1,2,2,0,0⟩, 3), (⟨0,0,2,1,0,1,1⟩, -2),
     (⟨0,0,3,0,0,0,2⟩, 1), (⟨0,0,3,0,2,0,0⟩, -1), (⟨0,1,0,2,1,1,0⟩, -2), (⟨0,1,1,1,1,0,1⟩, -4),
     (⟨0,1,2,0,1,1,0⟩, 2), (⟨0,2,0,1,0,1,1⟩, 2), (⟨0,2,1,0,0,0,2⟩, 1), (⟨0,2,1,0,0,2,0⟩, -1),
     (⟨1,0,0,2,0,3,0⟩, 2), (⟨1,0,0,2,2,1,0⟩, 2), (⟨1,0,1,0,0,0,2⟩, 8), (⟨1,0,1,1,0,2,1⟩, -4),
     (⟨1,0,1,1,2,0,1⟩, 4), (⟨1,0,2,0,0,1,2⟩, 2), (⟨1,0,2,0,2,1,0⟩, -2), (⟨1,1,0,1,1,1,1⟩, -8),
     (⟨1,1,1,0,1,0,2⟩, -4), (⟨1,1,1,0,1,2,0⟩, 4), (⟨1,2,0,0,0,1,2⟩, 6), (⟨1,2,0,0,0,3,0⟩, -2),
     (⟨2,0,0,0,0,1,2⟩, 16)]
  | 16 => [(⟨0,0,0,2,0,2,0⟩, -1), (⟨0,0,0,2,2,0,0⟩, 1), (⟨0,0,1,2,2,1,0⟩, 2),
     (⟨0,0,2,0,0,0,2⟩, 1), (⟨0,0,2,0,2,0,0⟩, -1), (⟨0,0,2,1,2,0,1⟩, -2), (⟨0,1,0,2,1,2,0⟩, -2),
     (⟨0,1,2,0,1,0,2⟩, 2), (⟨0,2,0,0,0,0,2⟩, -1), (⟨0,2,0,0,0,2,0⟩, 1), (⟨0,2,0,1,0,2,1⟩, 2),
     (⟨0,2,1,0,0,1,2⟩, -2)]
  | 17 => [(⟨0,0,0,2,0,1,1⟩, 3), (⟨0,0,0,3,0,3,0⟩, 1), (⟨0,0,1,1,0,0,2⟩, -3),
     (⟨0,0,1,1,2,0,0⟩, 3), (⟨0,0,1,2,0,2,1⟩, -3), (⟨0,0,2,1,0,1,2⟩, 3), (⟨0,0,2,1,2,1,0⟩, -3),
     (⟨0,0,3,0,0,0,3⟩, -1), (⟨0,0,3,0,2,0,1⟩, 3), (⟨0,1,1,1,1,2,0⟩, 6), (⟨0,1,2,0,1,1,1⟩, -6),
     (⟨0,2,0,0,0,1,1⟩, -3), (⟨0,2,0,1,0,3,0⟩, -3), (⟨0,2,1,0,0,2,1⟩, 3), (⟨1,0,0,1,0,1,2⟩, 12),
     (⟨1,0,1,0,0,0,3⟩, -12), (⟨1,0,1,0,2,0,1⟩, 24), (⟨1,1,0,0,1,1,1⟩, -24)]
  | 18 => [(⟨0,0,0,1,2,0,0⟩, 1), (⟨0,0,0,2,0,2,1⟩, 1), (⟨0,0,1,1,0,1,2⟩, -2),
     (⟨0,0,2,0,0,0,3⟩, 1), (⟨0,0,2,0,2,0,1⟩, -1), (⟨0,1,1,0,1,1,1⟩, 2), (⟨0,2,0,0,0,2,1⟩, -1),
     (⟨1,0,0,0,0,0,3⟩, 2)]
  | 19 => [(⟨0,0,0,2,0,3,0⟩, 1), (⟨0,0,1,0,2,0,0⟩, 1), (⟨0,0,1,1,0,2,1⟩, -2),
     (⟨0,0,2,0,0,1,2⟩, 1), (⟨0,0,2,0,2,1,0⟩, -1), (⟨0,1,1,0,1,2,0⟩, 2), (⟨0,2,0,0,0,3,0⟩, -1),
     (⟨1,0,0,0,0,1,2⟩, 2)]
  | 20 => [(⟨0,0,0,0,2,0,0⟩, 1)]
  | 21 => [(⟨0,0,1,2,1,1,0⟩, 1), (⟨0,0,2,1,1,0,1⟩, -1), (⟨0,1,1,1,0,1,1⟩, -1),
     (⟨0,1,2,0,0,0,2⟩, 1), (⟨1,0,0,1,1,0,1⟩, -2), (⟨1,0,0,2,1,2,0⟩, 2), (⟨1,0,1,0,1,1,0⟩, 2),
     (⟨1,0,1,1,1,1,1⟩, -2), (⟨1,1,0,0,0,0,2⟩, 2), (⟨1,1,0,1,0,2,1⟩, -2), (⟨1,1,1,0,0,1,2⟩, 2),
     (⟨2,0,0,0,1,2,0⟩, 4)]
  | 22 => [(⟨0,1,0,2,1,1,0⟩, 1), (⟨0,1,1,1,1,0,1⟩, -1), (⟨0,2,0,1,0,1,1⟩, -1),
     (⟨0,2,1,0,0,0,2⟩, 1), (⟨1,0,0,1,0,1,1⟩, -2), (⟨1,0,0,2,2,1,0⟩, 2), (⟨1,0,1,0,0,0,2⟩, 2),
     (⟨1,0,1,1,2,0,1⟩, -2), (⟨1,1,0,0,1,1,0⟩, 2), (⟨1,1,0,1,1,1,1⟩, -2), (⟨1,1,1,0,1,0,2⟩, 2),
     (⟨2,0,0,0,2,1,0⟩, 4)]
  | 23 => [(⟨0,0,2,1,1,1,0⟩, 1), (⟨0,0,3,0,1,0,1⟩, -1), (⟨0,1,1,1,0,2,0⟩, -1),
     (⟨0,1,2,0,0,1,1⟩, 1), (⟨1,0,0,1,1,1,0⟩, 2), (⟨1,0,1,0,1,0,1⟩, -6), (⟨1,0,1,1,1,2,0⟩, 2),
     (⟨1,0,2,0,1,1,1⟩, -2), (⟨1,1,0,0,0,1,1⟩, 2), (⟨1,1,0,1,0,3,0⟩, -2), (⟨1,1,1,0,0,2,1⟩, 2),
     (⟨2,0,0,0,1,1,1⟩, -4)]
  | 24 => [(⟨0,0,1,2,1,2,0⟩, -1), (⟨0,0,2,0,1,1,0⟩, 1), (⟨0,0,2,1,1,1,1⟩, 2),
     (⟨0,0,3,0,1,0,2⟩, -1), (⟨0,1,0,2,0,3,0⟩, 1), (⟨0,1,1,0,0,2,0⟩, -1), (⟨0,1,1,1,0,2,1⟩, -2),
     (⟨0,1,2,0,0,1,2⟩, 1), (⟨1,0,0,0,1,1,0⟩, 2), (⟨1,0,0,1,1,1,1⟩, 4), (⟨1,0,1,0,1,0,2⟩, -6),
     (⟨1,1,0,0,0,1,2⟩, 2)]
  | 25 => [(⟨0,0,0,3,0,2,0⟩, 1), (⟨0,0,1,2,0,1,1⟩, -2), (⟨0,0,2,1,0,0,2⟩, 1),
     (⟨0,1,1,1,1,1,0⟩, 3), (⟨0,1,2,0,1,0,1⟩, -3), (⟨0,2,0,1,0,2,0⟩, -3), (⟨0,2,1,0,0,1,1⟩, 3),
     (⟨1,0,0,1,0,0,2⟩, 2), (⟨1,0,0,2,0,2,1⟩, 2), (⟨1,0,1,0,0,1,1⟩, 2), (⟨1,0,1,1,0,1,2⟩, -4),
     (⟨1,0,1,1,2,1,0⟩, 6), (⟨1,0,2,0,0,0,3⟩, 2), (⟨1,0,2,0,2,0,1⟩, -6), (⟨1,1,0,0,1,0,1⟩, -6),
     (⟨1,1,0,1,1,2,0⟩, -6), (⟨1,1,1,0,1,1,1⟩, 6), (⟨2,0,0,0,0,0,3⟩, 4), (⟨2,0,0,0,0,2,1⟩, 4),
     (⟨2,0,0,0,2,0,1⟩, -12)]
  | 26 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,1,2,2,1,0⟩, -1), (⟨0,0,2,0,0,0,2⟩, -1),
     (⟨0,0,2,1,2,0,1⟩, 1), (⟨0,1,0,2,1,2,0⟩, 1), (⟨0,1,1,0,1,1,0⟩, 1), (⟨0,1,2,0,1,0,2⟩, -1),
     (⟨0,2,0,0,0,2,0⟩, -1), (⟨0,2,0,1,0,2,1⟩, -1), (⟨0,2,1,0,0,1,2⟩, 1), (⟨1,0,0,0,0,0,2⟩, -2),
     (⟨1,0,0,1,0,2,1⟩, 2), (⟨1,0,0,1,2,0,1⟩, 2), (⟨1,0,1,0,0,1,2⟩, -2), (⟨1,1,0,0,1,0,2⟩, -2)]
  | 27 => [(⟨0,0,0,2,0,1,1⟩, 3), (⟨0,0,0,3,0,3,0⟩, 1), (⟨0,0,1,1,0,0,2⟩, -3),
     (⟨0,0,1,2,0,2,1⟩, -3), (⟨0,0,2,1,0,1,2⟩, 3), (⟨0,0,2,1,2,1,0⟩, -3), (⟨0,0,3,0,0,0,3⟩, -1),
     (⟨0,0,3,0,2,0,1⟩, 3), (⟨0,1,0,1,1,1,0⟩, 3), (⟨0,1,1,1,1,2,0⟩, 6), (⟨0,1,2,0,1,1,1⟩, -6),
     (⟨0,2,0,0,0,1,1⟩, -3), (⟨0,2,0,1,0,3,0⟩, -3), (⟨0,2,1,0,0,2,1⟩, 3), (⟨1,0,0,1,0,1,2⟩, 12),
     (⟨1,0,1,0,0,0,3⟩, -12), (⟨1,0,1,0,2,0,1⟩, 18), (⟨1,1,0,0,1,1,1⟩, -18)]
  | 28 => [(⟨0,0,0,2,0,3,0⟩, 1), (⟨0,0,1,1,0,2,1⟩, -2), (⟨0,0,2,0,0,1,2⟩, 1),
     (⟨0,0,2,0,2,1,0⟩, -1), (⟨0,1,0,0,1,1,0⟩, 1), (⟨0,1,1,0,1,2,0⟩, 2), (⟨0,2,0,0,0,3,0⟩, -1),
     (⟨1,0,0,0,0,1,2⟩, 2)]
  | 29 => [(⟨0,0,0,3,1,1,0⟩, 1), (⟨0,0,1,2,1,0,1⟩, -1), (⟨0,0,2,1,1,1,0⟩, -3),
     (⟨0,0,3,0,1,0,1⟩, 3), (⟨0,1,0,2,0,1,1⟩, -1), (⟨0,1,1,1,0,0,2⟩, 1), (⟨0,1,1,1,0,2,0⟩, 3),
     (⟨0,1,2,0,0,1,1⟩, -3), (⟨1,0,0,2,1,1,1⟩, 2), (⟨1,0,1,0,1,0,1⟩, 16), (⟨1,0,1,1,1,0,2⟩, -2),
     (⟨1,0,1,1,1,2,0⟩, -6), (⟨1,0,2,0,1,1,1⟩, 6), (⟨1,1,0,0,0,1,1⟩, -8), (⟨1,1,0,1,0,1,2⟩, -2),
     (⟨1,1,0,1,0,3,0⟩, 6), (⟨1,1,1,0,0,0,3⟩, 2), (⟨1,1,1,0,0,2,1⟩, -6), (⟨2,0,0,0,1,1,1⟩, 16)]
  | 30 => [(⟨0,0,0,2,1,1,0⟩, 1), (⟨0,0,1,2,1,2,0⟩, 1), (⟨0,0,2,0,1,1,0⟩, -1),
     (⟨0,0,2,1,1,1,1⟩, -2), (⟨0,0,3,0,1,0,2⟩, 1), (⟨0,1,0,2,0,3,0⟩, -1), (⟨0,1,1,0,0,0,2⟩, -1),
     (⟨0,1,1,0,0,2,0⟩, 1), (⟨0,1,1,1,0,2,1⟩, 2), (⟨0,1,2,0,0,1,2⟩, -1), (⟨1,0,1,0,1,0,2⟩, 4),
     (⟨1,1,0,0,0,1,2⟩, -4)]
  | 31 => [(⟨0,0,0,3,1,2,0⟩, -1), (⟨0,0,1,1,1,1,0⟩, 3), (⟨0,0,1,2,1,1,1⟩, 2),
     (⟨0,0,2,1,1,0,2⟩, -1), (⟨0,1,0,2,0,2,1⟩, 1), (⟨0,1,1,0,0,1,1⟩, -3), (⟨0,1,1,1,0,1,2⟩, -2),
     (⟨0,1,2,0,0,0,3⟩, 1), (⟨1,0,0,1,1,0,2⟩, -2), (⟨1,0,1,0,1,1,1⟩, 4), (⟨1,1,0,0,0,0,3⟩, 2),
     (⟨1,1,0,0,0,2,1⟩, -4)]
  | 32 => [(⟨0,0,0,1,1,1,0⟩, 1), (⟨0,0,0,2,1,1,1⟩, -1), (⟨0,0,1,1,1,0,2⟩, 1),
     (⟨0,1,0,1,0,1,2⟩, 1), (⟨0,1,1,0,0,0,3⟩, -1)]
  | 33 => [(⟨0,0,0,2,1,2,0⟩, -1), (⟨0,0,1,0,1,1,0⟩, 1), (⟨0,0,2,0,1,0,2⟩, 1),
     (⟨0,1,0,1,0,2,1⟩, 2), (⟨0,1,1,0,0,1,2⟩, -2), (⟨1,0,0,0,1,0,2⟩, 2)]
  | 34 => [(⟨0,0,0,0,1,1,0⟩, 1)]
  | 35 => [(⟨0,1,0,1,1,0,1⟩, 1), (⟨0,2,0,0,0,0,2⟩, -1), (⟨1,0,0,0,0,0,2⟩, -2),
     (⟨1,0,0,1,2,0,1⟩, 2), (⟨1,1,0,0,1,0,2⟩, -2)]
  | 36 => [(⟨0,0,0,2,0,1,1⟩, 1), (⟨0,0,1,1,0,0,2⟩, -1), (⟨0,1,1,0,1,0,1⟩, 1),
     (⟨0,2,0,0,0,1,1⟩, -1), (⟨1,0,0,1,0,1,2⟩, 2), (⟨1,0,1,0,0,0,3⟩, -2), (⟨1,0,1,0,2,0,1⟩, 2),
     (⟨1,1,0,0,1,1,1⟩, -2)]
  | 37 => [(⟨0,0,0,2,0,2,1⟩, 1), (⟨0,0,1,1,0,1,2⟩, -2), (⟨0,0,2,0,0,0,3⟩, 1),
     (⟨0,0,2,0,2,0,1⟩, -1), (⟨0,1,0,0,1,0,1⟩, 1), (⟨0,1,1,0,1,1,1⟩, 2), (⟨0,2,0,0,0,2,1⟩, -1),
     (⟨1,0,0,0,0,0,3⟩, 2)]
  | 38 => [(⟨0,0,2,0,1,0,1⟩, 1), (⟨0,1,1,0,0,1,1⟩, -1), (⟨1,0,0,0,1,0,1⟩, 2),
     (⟨1,0,1,0,1,1,1⟩, 2), (⟨1,1,0,0,0,2,1⟩, -2)]
  | 39 => [(⟨0,0,0,2,1,0,1⟩, 1), (⟨0,0,2,0,1,0,1⟩, -1), (⟨0,1,0,1,0,0,2⟩, -1),
     (⟨0,1,1,0,0,1,1⟩, 1), (⟨1,0,0,1,1,0,2⟩, 2), (⟨1,0,1,0,1,1,1⟩, -2), (⟨1,1,0,0,0,0,3⟩, -2),
     (⟨1,1,0,0,0,2,1⟩, 2)]
  | 40 => [(⟨0,0,1,1,1,0,1⟩, 1), (⟨0,1,1,0,0,0,2⟩, -1), (⟨1,0,0,1,1,1,1⟩, 2),
     (⟨1,1,0,0,0,1,2⟩, -2)]
  | 41 => [(⟨0,0,0,1,1,0,1⟩, 1), (⟨1,0,0,0,1,0,2⟩, 2)]
  | 42 => [(⟨0,0,0,2,1,1,1⟩, -1), (⟨0,0,1,0,1,0,1⟩, 1), (⟨0,0,1,1,1,0,2⟩, 1),
     (⟨0,1,0,1,0,1,2⟩, 1), (⟨0,1,1,0,0,0,3⟩, -1)]
  | 43 => [(⟨0,0,0,0,1,0,1⟩, 1)]
  | 44 => [(⟨0,0,1,2,0,2,0⟩, 1), (⟨0,0,2,1,0,1,1⟩, -2), (⟨0,0,3,0,0,0,2⟩, 1),
     (⟨1,0,0,1,0,1,1⟩, -4), (⟨1,0,0,2,0,3,0⟩, 2), (⟨1,0,1,0,0,0,2⟩, 6), (⟨1,0,1,0,0,2,0⟩, 2),
     (⟨1,0,1,1,0,2,1⟩, -4), (⟨1,0,2,0,0,1,2⟩, 2), (⟨2,0,0,0,0,1,2⟩, 4), (⟨2,0,0,0,0,3,0⟩, 4)]
  | 45 => [(⟨0,0,0,2,0,1,1⟩, 3), (⟨0,0,0,3,0,3,0⟩, -1), (⟨0,0,1,1,0,0,2⟩, -3),
     (⟨0,0,1,1,0,2,0⟩, 3), (⟨0,0,1,2,0,2,1⟩, 3), (⟨0,0,2,0,0,1,1⟩, -3), (⟨0,0,2,1,0,1,2⟩, -3),
     (⟨0,0,3,0,0,0,3⟩, 1)]
  | 46 => [(⟨0,0,0,2,0,3,0⟩, -1), (⟨0,0,1,0,0,2,0⟩, 1), (⟨0,0,1,1,0,2,1⟩, 2),
     (⟨0,0,2,0,0,1,2⟩, -1), (⟨1,0,0,0,0,1,2⟩, -2)]
  | 47 => [(⟨0,1,0,2,0,2,0⟩, 1), (⟨0,1,1,1,0,1,1⟩, -2), (⟨0,1,2,0,0,0,2⟩, 1),
     (⟨1,0,0,2,1,2,0⟩, 2), (⟨1,0,1,1,1,1,1⟩, -4), (⟨1,0,2,0,1,0,2⟩, 2), (⟨1,1,0,0,0,0,2⟩, 2),
     (⟨1,1,0,0,0,2,0⟩, 2), (⟨2,0,0,0,1,0,2⟩, 4), (⟨2,0,0,0,1,2,0⟩, 4)]
  | 48 => [(⟨0,0,0,3,0,2,0⟩, 1), (⟨0,0,1,2,0,1,1⟩, -2), (⟨0,0,2,1,0,0,2⟩, 1),
     (⟨1,0,0,1,0,0,2⟩, 2), (⟨1,0,0,1,0,2,0⟩, 6), (⟨1,0,0,2,0,2,1⟩, 2), (⟨1,0,1,0,0,1,1⟩, -4),
     (⟨1,0,1,1,0,1,2⟩, -4), (⟨1,0,2,0,0,0,3⟩, 2), (⟨2,0,0,0,0,0,3⟩, 4), (⟨2,0,0,0,0,2,1⟩, 4)]
  | 49 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,2,0,0,0,2⟩, -1), (⟨1,0,0,0,0,0,2⟩, -2),
     (⟨1,0,0,0,0,2,0⟩, 2), (⟨1,0,0,1,0,2,1⟩, 4), (⟨1,0,1,0,0,1,2⟩, -4)]
  | 50 => [(⟨0,0,0,3,1,2,0⟩, -1), (⟨0,0,1,2,1,1,1⟩, 2), (⟨0,0,2,1,1,0,2⟩, -1),
     (⟨0,1,0,1,0,2,0⟩, 3), (⟨0,1,0,2,0,2,1⟩, 1), (⟨0,1,1,0,0,1,1⟩, -3), (⟨0,1,1,1,0,1,2⟩, -2),
     (⟨0,1,2,0,0,0,3⟩, 1), (⟨1,0,0,1,1,0,2⟩, -2), (⟨1,0,1,0,1,1,1⟩, -2), (⟨1,1,0,0,0,0,3⟩, 2),
     (⟨1,1,0,0,0,2,1⟩, 2)]
  | 51 => [(⟨0,0,0,2,1,2,0⟩, -1), (⟨0,0,2,0,1,0,2⟩, 1), (⟨0,1,0,0,0,2,0⟩, 1),
     (⟨0,1,0,1,0,2,1⟩, 2), (⟨0,1,1,0,0,1,2⟩, -2), (⟨1,0,0,0,1,0,2⟩, 2)]
  | 52 => [(⟨0,0,0,1,0,2,0⟩, 1), (⟨0,0,0,2,0,2,1⟩, -1), (⟨0,0,1,1,0,1,2⟩, 2),
     (⟨0,0,2,0,0,0,3⟩, -1), (⟨1,0,0,0,0,0,3⟩, -2)]
  | 53 => [(⟨0,0,0,0,0,2,0⟩, 1)]
  | 54 => [(⟨0,0,0,2,0,1,1⟩, 1), (⟨0,0,1,1,0,0,2⟩, -1), (⟨1,0,0,0,0,1,1⟩, 2),
     (⟨1,0,0,1,0,1,2⟩, 2), (⟨1,0,1,0,0,0,3⟩, -2)]
  | 55 => [(⟨0,0,1,1,0,1,1⟩, 1), (⟨0,0,2,0,0,0,2⟩, -1), (⟨1,0,0,0,0,0,2⟩, -2),
     (⟨1,0,0,1,0,2,1⟩, 2), (⟨1,0,1,0,0,1,2⟩, -2)]
  | 56 => [(⟨0,0,0,2,0,2,1⟩, -1), (⟨0,0,1,0,0,1,1⟩, 1), (⟨0,0,1,1,0,1,2⟩, 2),
     (⟨0,0,2,0,0,0,3⟩, -1), (⟨1,0,0,0,0,0,3⟩, -2)]
  | 57 => [(⟨0,1,0,1,0,1,1⟩, 1), (⟨0,1,1,0,0,0,2⟩, -1), (⟨1,0,0,1,1,1,1⟩, 2),
     (⟨1,0,1,0,1,0,2⟩, -2)]
  | 58 => [(⟨0,0,0,1,0,1,1⟩, 1), (⟨1,0,0,0,0,1,2⟩, 2)]
  | _ => [(⟨0,0,0,2,1,1,1⟩, -1), (⟨0,0,1,1,1,0,2⟩, 1), (⟨0,1,0,0,0,1,1⟩, 1),
     (⟨0,1,0,1,0,1,2⟩, 1), (⟨0,1,1,0,0,0,3⟩, -1)]

/-- The second 60-element batch of third-order generalized symmetry operators in `spatialOp`. -/
@[expose]
noncomputable def thirdSymm2Op (k : Fin 60) : spatialOp :=
  evalWFormDiv (thirdSymm2Denom k) (wformThirdSymm2 k)

/-- Definitional unfolding of `thirdSymm2Op` via `evalWFormDiv` and `wformThirdSymm2`. -/
theorem thirdSymm2Op_def (k : Fin 60) :
    thirdSymm2Op k = evalWFormDiv (thirdSymm2Denom k) (wformThirdSymm2 k) := by rfl

/-- Evaluation of `thirdSymm2Op k` simplifies directly to `evalWForm (wformThirdSymm2 k)`. -/
theorem thirdSymm2Op_eq_evalWForm (k : Fin 60) :
    thirdSymm2Op k = evalWForm (wformThirdSymm2 k) := by
  change ((1 : ℕ) : ℝ)⁻¹ • evalWForm (wformThirdSymm2 k) = evalWForm (wformThirdSymm2 k)
  simp

/-- Spatial jet-polynomial characteristics associated to `thirdSymm2Op` via `opToJetChar`. -/
@[expose]
noncomputable def thirdSymm2Char (k : Fin 60) : JetPoly :=
  opToJetChar (thirdSymm2Op k)

/-- Definitional unfolding of `thirdSymm2Char` as `opToJetChar (thirdSymm2Op k)`. -/
theorem thirdSymm2Char_def (k : Fin 60) :
    thirdSymm2Char k = opToJetChar (thirdSymm2Op k) := by rfl

/-! ### 2. Heat Commutation, Jet Invariance, and Solution Preservation -/

private def heatCommPred2 (k : Fin 60) : Bool := (wformHeatComm (wformThirdSymm2 k)).isEmpty

private theorem heatComm_ts2_slice0 :
    ((List.finRange 60).take 15).all heatCommPred2 = true := by decide
private theorem heatComm_ts2_slice1 :
    (((List.finRange 60).drop 15).take 15).all heatCommPred2 = true := by decide
private theorem heatComm_ts2_slice2 :
    ((((List.finRange 60).drop 15).drop 15).take 15).all heatCommPred2 = true := by decide
private theorem heatComm_ts2_slice3 :
    ((((List.finRange 60).drop 15).drop 15).drop 15).all heatCommPred2 = true := by decide

/-- Computable normal-form verification that `[heatOp, wformThirdSymm2 k] = 0` for all
`k : Fin 60`. -/
theorem wformHeatComm_wformThirdSymm2 :
    ∀ k : Fin 60, wformHeatComm (wformThirdSymm2 k) = [] := by
  have hall : (List.finRange 60).all heatCommPred2 = true := by
    rw [← List.take_append_drop 15 (List.finRange 60), List.all_append, heatComm_ts2_slice0,
      ← List.take_append_drop 15 ((List.finRange 60).drop 15), List.all_append, heatComm_ts2_slice1,
      ← List.take_append_drop 15 (((List.finRange 60).drop 15).drop 15), List.all_append,
      heatComm_ts2_slice2, heatComm_ts2_slice3]
    rfl
  intro k
  exact List.isEmpty_iff.mp ((List.all_eq_true.mp hall) k (List.mem_finRange k))

/-- Every operator `thirdSymm2Op k` (`k : Fin 60`) has vanishing heat commutator in `spatialOp`. -/
theorem heatCommutator_thirdSymm2Op (k : Fin 60) :
    heatCommutator (thirdSymm2Op k) = 0 := by
  rw [thirdSymm2Op_eq_evalWForm, ← evalWForm_heatComm, wformHeatComm_wformThirdSymm2 k,
    evalWForm_nil]

/-- Every operator `thirdSymm2Op k` (`k : Fin 60`) is a linear recursion operator preserving
`IsInvariantJetPoly` under `opApplyJet`. -/
theorem isRecursionOp_thirdSymm2Op (k : Fin 60) :
    IsRecursionOp (thirdSymm2Op k) :=
  (isRecursionOp_iff_heatCommutator (thirdSymm2Op k)).mpr (heatCommutator_thirdSymm2Op k)

/-- Every characteristic polynomial `thirdSymm2Char k` (`k : Fin 60`) satisfies the heat-equation
invariance condition `IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_thirdSymm2Char (k : Fin 60) :
    IsInvariantJetPoly (thirdSymm2Char k) :=
  (isInvariantJetPoly_opApplyJet_iff (thirdSymm2Op k)).mp (isRecursionOp_thirdSymm2Op k)

/-- Every operator `thirdSymm2Op k` (`k : Fin 60`) maps smooth solutions of the `(3+1)`-dimensional
heat equation to smooth solutions. -/
theorem preserves_heatSolution_thirdSymm2Op (k : Fin 60) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (thirdSymm2Op k)) u) :=
  (proposition_1_1_preserves_iff_invariant (thirdSymm2Op k)).mpr
    (isInvariantJetPoly_thirdSymm2Char k) u hu

/-- Evaluating the jet characteristic `thirdSymm2Char k` (`k : Fin 60`) along any smooth heat
solution yields a smooth heat solution. -/
theorem preserves_heatSolution_thirdSymm2Char (k : Fin 60) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalJetPoly (thirdSymm2Char k) u) := by
  rw [thirdSymm2Char_def, evalJetPoly_opToJetChar]
  exact preserves_heatSolution_thirdSymm2Op k hu

/-! ### 3. Unrepaired Index-`31` Counterexample and Single-Monomial Repair -/

/-- Unrepaired `WForm` at batch index `31` carrying `(⟨0,0,2,0,0,0,3⟩, 1)` (`y^2 ∂_z^3`) in place of
`(⟨0,1,2,0,0,0,3⟩, 1)` (`x y^2 ∂_z^3`). -/
@[expose]
def wformThirdSymm2Raw31 : WForm :=
  [(⟨0,0,0,3,1,2,0⟩, -1), (⟨0,0,1,1,1,1,0⟩, 3), (⟨0,0,1,2,1,1,1⟩, 2), (⟨0,0,2,0,0,0,3⟩, 1),
   (⟨0,0,2,1,1,0,2⟩, -1), (⟨0,1,0,2,0,2,1⟩, 1), (⟨0,1,1,0,0,1,1⟩, -3), (⟨0,1,1,1,0,1,2⟩, -2),
   (⟨1,0,0,1,1,0,2⟩, -2), (⟨1,0,1,0,1,1,1⟩, 4), (⟨1,1,0,0,0,0,3⟩, 2), (⟨1,1,0,0,0,2,1⟩, -4)]

/-- Spatial operator evaluated from the unrepaired normal form `wformThirdSymm2Raw31`. -/
@[expose]
noncomputable def thirdSymm2Raw31Op : spatialOp := evalWForm wformThirdSymm2Raw31

/-- Spatial jet polynomial associated to the unrepaired operator `thirdSymm2Raw31Op`. -/
@[expose]
noncomputable def thirdSymm2Raw31Char : JetPoly := opToJetChar thirdSymm2Raw31Op

private theorem wformThirdSymm2_31_eq_raw_insert :
    wformThirdSymm2 31 =
      wformInsert ⟨0, 1, 2, 0, 0, 0, 3⟩ 1
        (wformInsert ⟨0, 0, 2, 0, 0, 0, 3⟩ (-1) wformThirdSymm2Raw31) := by decide

/-- The repaired operator `thirdSymm2Op 31` differs from `thirdSymm2Raw31Op` by replacing the
single monomial `y^2 ∂_z^3` with `x y^2 ∂_z^3`. -/
theorem thirdSymm2Op_31_eq_raw_repair :
    thirdSymm2Op 31 =
      thirdSymm2Raw31Op - evalWTerm ⟨0, 0, 2, 0, 0, 0, 3⟩ +
        evalWTerm ⟨0, 1, 2, 0, 0, 0, 3⟩ := by
  rw [thirdSymm2Op_eq_evalWForm, wformThirdSymm2_31_eq_raw_insert, evalWForm_insert,
    evalWForm_insert, ← thirdSymm2Raw31Op]
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul]
  abel

private def wform31ValA : WForm :=
  [(⟨0,0,1,1,1,1,0⟩, 2), (⟨0,1,0,0,0,0,1⟩, 1), (⟨0,1,0,1,0,2,0⟩, -2),
   (⟨1,0,0,0,1,0,1⟩, 2), (⟨1,0,1,0,1,1,1⟩, 4), (⟨1,1,0,0,0,2,1⟩, -4)]

private theorem wform31ValA_eq :
    wform31ValA =
      wformAdd (wformSmul (-1) (wformMul (wformRec 0) (wformRec 8)))
        (wformAdd (wformSmul 2 (wformMul (wformRec 3) (wformRec 6)))
          (wformSmul 2 (wformMul (wformRec 1) (wformMul (wformRec 3) (wformRec 8))))) := by decide

private theorem wformThirdSymm2_31_eq_decomp :
    wformThirdSymm2 31 =
      wformAdd wform31ValA
        (wformAdd (wformSmul (-1) (wformMul (wformRec 2) (wformMul (wformRec 4) (wformRec 8))))
          (wformSmul (-1) (wformMul (wformRec 4) (wformMul (wformRec 6) (wformRec 6))))) := by
  decide

/-- Explicit recursion-operator identity for the repaired operator `thirdSymm2Op 31`. -/
theorem thirdSymm2Op_31_eq_recOp :
    thirdSymm2Op 31 =
      -(recOp 0 * recOp 8) + (2 : ℝ) • (recOp 3 * recOp 6) +
        (2 : ℝ) • (recOp 1 * recOp 3 * recOp 8) - recOp 2 * recOp 4 * recOp 8 -
        recOp 4 * recOp 6 * recOp 6 := by
  rw [thirdSymm2Op_eq_evalWForm, wformThirdSymm2_31_eq_decomp, wform31ValA_eq]
  simp only [evalWForm_add, evalWForm_smul, evalWForm_mul, evalWForm_wformRec, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, neg_one_smul, mul_assoc]
  abel

private theorem wformCoeff_heatComm_raw31 :
    wformCoeff ⟨0, 0, 0, 0, 0, 0, 3⟩ (wformHeatComm wformThirdSymm2Raw31) = -2 := by decide

/-- The unrepaired operator `thirdSymm2Raw31Op` has a nonzero commutator with `heatOp`. -/
theorem heatCommutator_thirdSymm2Raw31Op_ne_zero :
    heatCommutator thirdSymm2Raw31Op ≠ 0 := by
  intro h0
  have hc : wtermCoeffLinear ⟨0, 0, 0, 0, 0, 0, 3⟩ (heatCommutator thirdSymm2Raw31Op) = 0 := by
    rw [h0, map_zero]
  rw [thirdSymm2Raw31Op, ← evalWForm_heatComm, wtermCoeffLinear_evalWForm,
    wformCoeff_heatComm_raw31] at hc
  exact Int.cast_ne_zero.mpr (by decide : (-2 : ℤ) ≠ 0) hc

/-- The unrepaired jet polynomial `thirdSymm2Raw31Char` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_thirdSymm2Raw31Char :
    ¬ IsInvariantJetPoly thirdSymm2Raw31Char := by
  intro hinv
  exact heatCommutator_thirdSymm2Raw31Op_ne_zero
    ((isRecursionOp_iff_heatCommutator thirdSymm2Raw31Op).mp
      ((isInvariantJetPoly_opApplyJet_iff thirdSymm2Raw31Op).mpr hinv))

/-- The unrepaired operator `thirdSymm2Raw31Op` fails to preserve smooth solutions of the
`(3+1)`-dimensional heat equation. -/
theorem not_preserves_heatSolution_thirdSymm2Raw31Op :
    ¬ ∀ u, IsHeatSolution u →
      IsHeatSolution (evalWeylOp (spatialToWeyl thirdSymm2Raw31Op) u) := by
  intro hpres
  exact not_isInvariantJetPoly_thirdSymm2Raw31Char
    ((proposition_1_1_preserves_iff_invariant thirdSymm2Raw31Op).mp hpres)

/-! ### 4. Linear Independence and Dimension of the Second Batch -/

private def thirdSymm2Pivots : List (Fin 60 × WTerm) :=
  [(4, ⟨0,0,0,0,0,0,1⟩), (53, ⟨0,0,0,0,0,2,0⟩), (43, ⟨0,0,0,0,1,0,1⟩), (34, ⟨0,0,0,0,1,1,0⟩),
   (20, ⟨0,0,0,0,2,0,0⟩), (58, ⟨0,0,0,1,0,1,1⟩), (52, ⟨0,0,0,1,0,2,0⟩), (41, ⟨0,0,0,1,1,0,1⟩),
   (32, ⟨0,0,0,1,1,1,0⟩), (18, ⟨0,0,0,1,2,0,0⟩), (39, ⟨0,0,0,2,1,0,1⟩), (30, ⟨0,0,0,2,1,1,0⟩),
   (16, ⟨0,0,0,2,2,0,0⟩), (29, ⟨0,0,0,3,1,1,0⟩), (14, ⟨0,0,0,3,2,0,0⟩), (2, ⟨0,0,1,0,0,0,1⟩),
   (56, ⟨0,0,1,0,0,1,1⟩), (37, ⟨0,0,0,2,0,2,1⟩), (46, ⟨0,0,1,0,0,2,0⟩), (42, ⟨0,0,1,0,1,0,1⟩),
   (59, ⟨0,0,0,2,1,1,1⟩), (33, ⟨0,0,1,0,1,1,0⟩), (19, ⟨0,0,1,0,2,0,0⟩), (28, ⟨0,0,0,2,0,3,0⟩),
   (55, ⟨0,0,1,1,0,1,1⟩), (45, ⟨0,0,1,1,0,2,0⟩), (40, ⟨0,0,1,1,1,0,1⟩), (31, ⟨0,0,1,1,1,1,0⟩),
   (17, ⟨0,0,1,1,2,0,0⟩), (27, ⟨0,0,0,3,0,3,0⟩), (24, ⟨0,0,1,2,1,2,0⟩), (15, ⟨0,0,1,2,2,0,0⟩),
   (0, ⟨0,0,2,0,0,0,1⟩), (9, ⟨0,0,2,0,1,1,0⟩), (13, ⟨0,0,2,0,2,0,0⟩), (26, ⟨0,0,1,2,2,1,0⟩),
   (49, ⟨0,0,0,2,0,2,0⟩), (10, ⟨0,0,2,0,3,0,0⟩), (51, ⟨0,0,0,2,1,2,0⟩), (12, ⟨0,0,2,1,2,0,0⟩),
   (8, ⟨0,0,2,1,3,0,0⟩), (50, ⟨0,0,0,3,1,2,0⟩), (11, ⟨0,0,3,0,2,0,0⟩), (44, ⟨0,0,1,2,0,2,0⟩),
   (3, ⟨0,1,0,0,0,0,1⟩), (38, ⟨0,0,2,0,1,0,1⟩), (57, ⟨0,1,0,1,0,1,1⟩), (35, ⟨0,1,0,1,1,0,1⟩),
   (22, ⟨0,1,0,2,1,1,0⟩), (6, ⟨0,1,0,2,2,0,0⟩), (1, ⟨0,1,1,0,0,0,1⟩), (36, ⟨0,1,1,0,1,0,1⟩),
   (54, ⟨0,0,0,2,0,1,1⟩), (25, ⟨0,1,1,1,1,1,0⟩), (48, ⟨0,0,0,3,0,2,0⟩), (7, ⟨0,1,1,1,2,0,0⟩),
   (23, ⟨0,0,2,1,1,1,0⟩), (5, ⟨0,1,2,0,2,0,0⟩), (21, ⟨0,0,1,2,1,1,0⟩), (47, ⟨0,1,0,2,0,2,0⟩)]

private theorem isValidTriangularPivots_wformThirdSymm2 :
    isValidTriangularPivots 60 wformThirdSymm2 thirdSymm2Pivots = true := by decide

/-- The 60 third-order symmetry operators `thirdSymm2Op : Fin 60 → spatialOp` are `ℝ`-linearly
independent. -/
theorem linearIndependent_thirdSymm2Op : LinearIndependent ℝ thirdSymm2Op := by
  have hli := linearIndependent_evalWForm_of_pivots wformThirdSymm2 thirdSymm2Pivots
    isValidTriangularPivots_wformThirdSymm2
  have heq : (fun k ↦ evalWForm (wformThirdSymm2 k)) = thirdSymm2Op :=
    funext fun k ↦ (thirdSymm2Op_eq_evalWForm k).symm
  rwa [heq] at hli

/-- The 60 third-order symmetry characteristics `thirdSymm2Char : Fin 60 → JetPoly` are
`ℝ`-linearly independent. -/
theorem linearIndependent_thirdSymm2Char : LinearIndependent ℝ thirdSymm2Char :=
  linearIndependent_thirdSymm2Op.map' opToJetChar
    (LinearMap.ker_eq_bot.mpr opToJetChar_injective)

/-- The `ℝ`-span of `thirdSymm2Op` in `spatialOp` has exact dimension `60`. -/
theorem finrank_span_thirdSymm2Op :
    Module.finrank ℝ (Submodule.span ℝ (Set.range thirdSymm2Op)) = 60 := by
  rw [finrank_span_eq_card linearIndependent_thirdSymm2Op, Fintype.card_fin]

/-- The `ℝ`-span of `thirdSymm2Char` in `JetPoly` has exact dimension `60`. -/
theorem finrank_span_thirdSymm2Char :
    Module.finrank ℝ (Submodule.span ℝ (Set.range thirdSymm2Char)) = 60 := by
  rw [finrank_span_eq_card linearIndependent_thirdSymm2Char, Fintype.card_fin]

end Papers.arxiv_1712_02117
