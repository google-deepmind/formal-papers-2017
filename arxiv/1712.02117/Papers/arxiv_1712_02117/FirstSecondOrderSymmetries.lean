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

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First- and Second-Order Generalized Symmetries and Recursion Decompositions

This module formalizes the ten first-order generalized symmetries (`firstSymmOp`, `firstSymmChar`)
and the fifty second-order generalized symmetries, explicit jet characteristics, and recursion
decompositions (`secondSymmOp`, `secondSymmChar`, `secondSymmRecOp`) for the `(3+1)`-dimensional
linear diffusion equation, establishing all fifty operator-characteristic identities alongside
heat commutation, jet invariance, solution preservation, `ℝ`-linear independence, and exact
submodule spanning (`recOpWordSpan 1`, `recOpWordSpan 2`, `sec22BasisOp`) of dimensions `10` and
`50`, under standard Lean axioms.

## Main declarations

- `wformFirstSymm`, `firstSymmOp`, `firstSymmChar`, `firstSymmChar_eq`,
  `firstSymmChar_eq_opApplyJet`, `heatCommutator_firstSymmOp`, `isInvariantJetPoly_firstSymmChar`,
  `preserves_heatSolution_firstSymmOp`, `linearIndependent_firstSymmOp`,
  `linearIndependent_firstSymmChar`, `span_firstSymmOp_eq_recOpWordSpan_one`,
  `finrank_span_firstSymmOp`, `finrank_recOpWordSpan_one`, `finrank_span_firstSymmChar`.
- `wformSecondSymm`, `secondSymmOp`, `secondSymmChar`, `secondSymmRecOp`,
  `opToJetChar_secondSymmOp`, `secondSymmOp_eq_secondSymmRecOp`, `secondSymmChar_eq_opApplyJet`,
  `secondSymmChar_zero`, `secondSymmChar_one`, `secondSymmChar_seven`, `secondSymmChar_eight`,
  `secondSymmChar_thirty`, `secondSymmChar_thirtyOne`, `secondSymmChar_fortyNine`.
- `heatCommutator_secondSymmOp`, `isInvariantJetPoly_secondSymmChar`,
  `preserves_heatSolution_secondSymmOp`, `linearIndependent_secondSymmOp`,
  `linearIndependent_secondSymmChar`, `secondSymmOp_mem_recOpWordSpan_two`,
  `span_secondSymmOp_eq_span_sec22BasisOp`, `span_secondSymmOp_eq_recOpWordSpan_two`,
  `finrank_span_secondSymmOp`, `finrank_recOpWordSpan_two`, `finrank_span_secondSymmChar`.
- `not_isInvariantJetPoly_neg_jetX_uz_add_jetZ_uy`, `not_isInvariantJetPoly_two_jetT_sq_uxz_form`,
  `secondSymmOp_thirtyOne_sub_unscaled_eq`,
  `opToJetChar_unscaled_recOp_thirtyOne_ne_secondSymmChar`.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 3.1
  (invariance condition and first-order characteristics, lines 717–751: `Q^1_1` through `Q^1_{10}`)
  and Section 3.2 (lines 774–842: `Q^2_1` through `Q^2_{50}` and their `R_1 .. R_{10}`
  decompositions).

## Formalization notes

- Line 749 (`Q^1_5`, index `4` in `arXiv:1712.02117v1`): `main.tex` prints `-x U_z + z U_y`, which
  fails heat-invariance (`not_isInvariantJetPoly_neg_jetX_uz_add_jetZ_uy`); `firstSymmOp 4` and
  `firstSymmChar 4` formalize `recOp 4` with invariant characteristic `-x U_z + z U_x`.
- Line 791 (`Q^2_9`, index `8` in `arXiv:1712.02117v1`): `main.tex` prints
  `2 t^2 U_{xz} + 2 t z U_x + x (2 t U_z + z U) = R_1 R_3`, which fails heat-invariance
  (`not_isInvariantJetPoly_two_jetT_sq_uxz_form`); `wformSecondSymm 8` and `secondSymmChar_eight`
  formalize `4 t^2 U_{xz} + 2 t z U_x + x (2 t U_z + z U) = (recOp 0 * recOp 2)[U]`.
- Line 820 (`Q^2_{32}`, index `31` in `arXiv:1712.02117v1`): `main.tex` omits the coefficient `2`
  on `R_3 R_9` in `R_3 R_9 - R_4^2 + R_7^2 + R_5^2` (differing from the left-hand side by
  `recOp 2 * recOp 8`, proved in `secondSymmOp_thirtyOne_sub_unscaled_eq` and
  `opToJetChar_unscaled_recOp_thirtyOne_ne_secondSymmChar`); `secondSymmRecOp 31` formalizes
  `(2 : ℝ) • (recOp 2 * recOp 8) - recOp 3 * recOp 3 + recOp 6 * recOp 6 + recOp 4 * recOp 4`.
-/

public section

namespace Papers.arxiv_1712_02117

private theorem jetDeriv_zero : jetDeriv 0 0 0 = MvPolynomial.X (Sum.inr 0) := by
  simp [jetDeriv_def]
private theorem preserves_heatSolution_of_heatCommutator_eq_zero {R : spatialOp}
    (h : heatCommutator R = 0) {u : (Fin 4 → ℝ) → ℝ} (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl R) u) := by
  have hcomm : heatOp * spatialToWeyl R = spatialToWeyl R * heatOp := by
    rw [← sub_eq_zero, ← spatialToWeyl_heatCommutator, h, spatialToWeyl_zero]
  exact evalWeylOp_mem_heatSolutions_of_commute hcomm hu

/-! ### 1. Ten First-Order Generalized Symmetries -/

/-- Canonical integer-coefficient `WForm` normal forms for the ten first-order generalized symmetry
operators (`0..8` are the nine recursion operators and `9` is the identity `1`). -/
@[expose]
def wformFirstSymm : Fin 10 → WForm
  | 0 => [(⟨0, 1, 0, 0, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 1, 0, 0⟩, 2)]
  | 1 => [(⟨0, 0, 1, 0, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 0, 1, 0⟩, 2)]
  | 2 => [(⟨0, 0, 0, 1, 0, 0, 0⟩, 1), (⟨1, 0, 0, 0, 0, 0, 1⟩, 2)]
  | 3 => [(⟨0, 0, 1, 0, 1, 0, 0⟩, 1), (⟨0, 1, 0, 0, 0, 1, 0⟩, -1)]
  | 4 => [(⟨0, 0, 0, 1, 1, 0, 0⟩, 1), (⟨0, 1, 0, 0, 0, 0, 1⟩, -1)]
  | 5 => [(⟨0, 0, 0, 0, 1, 0, 0⟩, 1)] | 7 => [(⟨0, 0, 0, 0, 0, 1, 0⟩, 1)]
  | 6 => [(⟨0, 0, 0, 1, 0, 1, 0⟩, 1), (⟨0, 0, 1, 0, 0, 0, 1⟩, -1)]
  | 8 => [(⟨0, 0, 0, 0, 0, 0, 1⟩, 1)] | 9 => [(⟨0, 0, 0, 0, 0, 0, 0⟩, 1)]

private theorem wformFirstSymm_castSucc :
    ∀ i : Fin 9, wformFirstSymm i.castSucc = wformRec i := by decide
private theorem wformFirstSymm_nine : wformFirstSymm 9 = wformOne := by rfl

/-- The ten first-order generalized symmetry operators in `spatialOp`: `recOp 0` through `recOp 8`
followed by the identity operator `1`. -/
@[expose]
noncomputable def firstSymmOp : Fin 10 → spatialOp
  | 0 => recOp 0 | 1 => recOp 1 | 2 => recOp 2 | 3 => recOp 3 | 4 => recOp 4
  | 5 => recOp 5 | 6 => recOp 6 | 7 => recOp 7 | 8 => recOp 8 | 9 => 1

@[simp] theorem firstSymmOp_castSucc (i : Fin 9) : firstSymmOp i.castSucc = recOp i := by
  fin_cases i <;> rfl
@[simp] theorem firstSymmOp_nine : firstSymmOp 9 = 1 := by rfl
@[simp] theorem evalWForm_wformFirstSymm (k : Fin 10) :
    evalWForm (wformFirstSymm k) = firstSymmOp k := by
  by_cases hk : k.val < 9
  · have hcast : (⟨k.val, hk⟩ : Fin 9).castSucc = k := Fin.ext rfl
    rw [← hcast, wformFirstSymm_castSucc, evalWForm_wformRec, firstSymmOp_castSucc]
  · have hk9 : k = 9 := Fin.ext (by omega)
    rw [hk9, wformFirstSymm_nine, evalWForm_one, firstSymmOp_nine]

/-- Spatial jet characteristics in `JetPoly` for the ten first-order generalized symmetries. -/
@[expose]
noncomputable def firstSymmChar (k : Fin 10) : JetPoly := opToJetChar (firstSymmOp k)

@[simp] theorem firstSymmChar_eq_evalJetForm (k : Fin 10) :
    firstSymmChar k = evalJetForm (wformFirstSymm k) := by
  rw [firstSymmChar, ← evalWForm_wformFirstSymm, opToJetChar_evalWForm]

/-- Applying `opApplyJet (firstSymmOp k)` to the dependent variable `jetDeriv 0 0 0` recovers
`firstSymmChar k`. -/
theorem firstSymmChar_eq_opApplyJet (k : Fin 10) :
    firstSymmChar k = opApplyJet (firstSymmOp k) (jetDeriv 0 0 0) := by
  rw [jetDeriv_zero, opApplyJet_one_char, firstSymmChar]

/-- Explicit closed-form polynomial formula in `JetPoly` for each of the ten first-order
generalized symmetry characteristics. -/
theorem firstSymmChar_eq (k : Fin 10) : firstSymmChar k =
    match k with
    | 0 => 2 * jetT * jetDeriv 1 0 0 + jetX * jetDeriv 0 0 0
    | 1 => 2 * jetT * jetDeriv 0 1 0 + jetY * jetDeriv 0 0 0
    | 2 => 2 * jetT * jetDeriv 0 0 1 + jetZ * jetDeriv 0 0 0
    | 3 => -jetX * jetDeriv 0 1 0 + jetY * jetDeriv 1 0 0
    | 4 => -jetX * jetDeriv 0 0 1 + jetZ * jetDeriv 1 0 0
    | 5 => jetDeriv 1 0 0
    | 6 => -jetY * jetDeriv 0 0 1 + jetZ * jetDeriv 0 1 0
    | 7 => jetDeriv 0 1 0
    | 8 => jetDeriv 0 0 1
    | 9 => jetDeriv 0 0 0 := by
  rw [firstSymmChar_eq_evalJetForm]
  fin_cases k <;>
    · simp only [wformFirstSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
        Int.cast_one, Int.cast_neg, Int.cast_ofNat, map_one, map_neg, map_ofNat]
      ring

/-- The asymmetric first-order jet polynomial `-x U_z + z U_y` fails the heat-equation invariance
condition `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_neg_jetX_uz_add_jetZ_uy :
    ¬ IsInvariantJetPoly (-jetX * jetDeriv 0 0 1 + jetZ * jetDeriv 0 1 0) := by
  let f : WForm := [(⟨0,0,0,1,0,1,0⟩, 1), (⟨0,1,0,0,0,0,1⟩, -1)]
  have hf : evalJetFormDiv 1 f = -jetX * jetDeriv 0 0 1 + jetZ * jetDeriv 0 1 0 := by
    refine evalJetFormDiv_eq_of_smul (by decide) ?_
    norm_num [f, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]
    ring
  rw [← hf]
  exact not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero (by decide)
    (t := ⟨0,0,0,0,1,0,1⟩) (by decide)

/-- Computable verification that all ten `wformFirstSymm k` normal forms commute with the heat
operator. -/
theorem wformHeatComm_wformFirstSymm :
    ∀ k : Fin 10, wformHeatComm (wformFirstSymm k) = [] := by decide

/-- Every first-order symmetry operator `firstSymmOp k` (`k : Fin 10`) has vanishing heat
commutator in `spatialOp`. -/
theorem heatCommutator_firstSymmOp (k : Fin 10) : heatCommutator (firstSymmOp k) = 0 := by
  rw [← evalWForm_wformFirstSymm, ← evalWForm_heatComm, wformHeatComm_wformFirstSymm k,
    evalWForm_nil]

/-- Every first-order characteristic `firstSymmChar k` (`k : Fin 10`) satisfies
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_firstSymmChar (k : Fin 10) : IsInvariantJetPoly (firstSymmChar k) := by
  rw [firstSymmChar_eq_evalJetForm]
  exact isInvariantJetPoly_evalJetForm_of_heatComm (wformHeatComm_wformFirstSymm k)

/-- Every first-order symmetry operator `firstSymmOp k` (`k : Fin 10`) maps smooth heat solutions
to smooth heat solutions. -/
theorem preserves_heatSolution_firstSymmOp (k : Fin 10) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (firstSymmOp k)) u) :=
  preserves_heatSolution_of_heatCommutator_eq_zero (heatCommutator_firstSymmOp k) hu

private def firstSymmPivots : List (Fin 10 × WTerm) :=
  [(9, ⟨0,0,0,0,0,0,0⟩), (8, ⟨0,0,0,0,0,0,1⟩), (7, ⟨0,0,0,0,0,1,0⟩), (5, ⟨0,0,0,0,1,0,0⟩),
   (2, ⟨0,0,0,1,0,0,0⟩), (6, ⟨0,0,0,1,0,1,0⟩), (4, ⟨0,0,0,1,1,0,0⟩), (1, ⟨0,0,1,0,0,0,0⟩),
   (3, ⟨0,0,1,0,1,0,0⟩), (0, ⟨0,1,0,0,0,0,0⟩)]

private theorem isValidTriangularPivots_firstSymm :
    isValidTriangularPivots 10 wformFirstSymm firstSymmPivots = true := by decide

/-- The ten first-order symmetry operators `firstSymmOp` are `ℝ`-linearly independent in
`spatialOp`. -/
theorem linearIndependent_firstSymmOp : LinearIndependent ℝ firstSymmOp := by
  have hli := linearIndependent_evalWForm_of_pivots wformFirstSymm firstSymmPivots
    isValidTriangularPivots_firstSymm
  simpa only [evalWForm_wformFirstSymm] using hli

/-- The ten first-order symmetry characteristics `firstSymmChar` are `ℝ`-linearly independent in
`JetPoly`. -/
theorem linearIndependent_firstSymmChar : LinearIndependent ℝ firstSymmChar := by
  have heq : firstSymmChar = fun k ↦ evalJetForm (wformFirstSymm k) :=
    funext firstSymmChar_eq_evalJetForm
  rw [heq]
  exact linearIndependent_evalJetForm_of_pivots wformFirstSymm firstSymmPivots
    isValidTriangularPivots_firstSymm

/-- The `ℝ`-span of `firstSymmOp` equals the up-to-first-order recursion-word submodule
`recOpWordSpan 1`. -/
theorem span_firstSymmOp_eq_recOpWordSpan_one :
    Submodule.span ℝ (Set.range firstSymmOp) = recOpWordSpan 1 := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    by_cases hk : k.val < 9
    · have hcast : (⟨k.val, hk⟩ : Fin 9).castSucc = k := Fin.ext rfl
      rw [← hcast, firstSymmOp_castSucc]
      exact Submodule.subset_span ⟨[⟨k.val, hk⟩], le_rfl, by simp⟩
    · have hk9 : k = 9 := Fin.ext (by omega)
      rw [hk9, firstSymmOp_nine]
      exact Submodule.subset_span ⟨[], Nat.zero_le 1, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩
    rcases l with _ | ⟨i, _ | _⟩
    · exact Submodule.subset_span ⟨9, by simp⟩
    · exact Submodule.subset_span ⟨i.castSucc, by simp⟩
    · simp only [List.length_cons] at hl; omega

/-- The `ℝ`-span of the ten first-order symmetry operators has exact dimension `10`. -/
theorem finrank_span_firstSymmOp :
    Module.finrank ℝ (Submodule.span ℝ (Set.range firstSymmOp)) = 10 := by
  rw [finrank_span_eq_card linearIndependent_firstSymmOp, Fintype.card_fin]

/-- The up-to-first-order recursion-word submodule `recOpWordSpan 1` has exact dimension `10`. -/
theorem finrank_recOpWordSpan_one : Module.finrank ℝ (recOpWordSpan 1) = 10 := by
  rw [← span_firstSymmOp_eq_recOpWordSpan_one, finrank_span_firstSymmOp]

/-- The `ℝ`-span of the ten first-order symmetry characteristics in `JetPoly` has exact dimension
`10`. -/
theorem finrank_span_firstSymmChar :
    Module.finrank ℝ (Submodule.span ℝ (Set.range firstSymmChar)) = 10 := by
  rw [finrank_span_eq_card linearIndependent_firstSymmChar, Fintype.card_fin]

/-! ### 2. Fifty Second-Order Generalized Symmetries and Recursion Decompositions -/

/-- Canonical integer-coefficient `WForm` normal forms for the fifty second-order generalized
symmetry operators. -/
@[expose]
def wformSecondSymm (k : Fin 50) : WForm :=
  match k.val with
  | 0 => [(⟨0,2,0,0,0,0,0⟩, 1), (⟨1,0,0,0,0,0,0⟩, 2), (⟨1,1,0,0,1,0,0⟩, 4), (⟨2,0,0,0,2,0,0⟩, 4)]
  | 1 => [(⟨0,0,2,0,0,0,0⟩, 1), (⟨0,2,0,0,0,0,0⟩, -1), (⟨1,0,1,0,0,1,0⟩, 4),
      (⟨1,1,0,0,1,0,0⟩, -4), (⟨2,0,0,0,0,2,0⟩, 4), (⟨2,0,0,0,2,0,0⟩, -4)]
  | 2 => [(⟨0,1,1,0,0,0,0⟩, 1), (⟨1,0,1,0,1,0,0⟩, 2), (⟨1,1,0,0,0,1,0⟩, 2), (⟨2,0,0,0,1,1,0⟩, 4)]
  | 3 => [(⟨0,0,1,1,0,0,0⟩, 1), (⟨1,0,0,1,0,1,0⟩, 2), (⟨1,0,1,0,0,0,1⟩, 2), (⟨2,0,0,0,0,1,1⟩, 4)]
  | 4 => [(⟨0,0,0,2,0,1,0⟩, -1), (⟨0,0,1,0,0,0,0⟩, 1), (⟨0,0,1,1,0,0,1⟩, 1),
      (⟨1,0,0,1,0,1,1⟩, -2), (⟨1,0,1,0,0,0,2⟩, 2)]
  | 5 => [(⟨0,0,0,2,0,0,0⟩, 1), (⟨0,2,0,0,0,0,0⟩, -1), (⟨1,0,0,1,0,0,1⟩, 4),
      (⟨1,1,0,0,1,0,0⟩, -4), (⟨2,0,0,0,0,0,2⟩, 4), (⟨2,0,0,0,2,0,0⟩, -4)]
  | 6 => [(⟨0,0,2,0,1,0,0⟩, -1), (⟨0,1,0,0,0,0,0⟩, 1), (⟨0,1,1,0,0,1,0⟩, 1),
      (⟨1,0,1,0,1,1,0⟩, -2), (⟨1,1,0,0,0,2,0⟩, 2)]
  | 7 => [(⟨0,0,0,0,0,0,0⟩, 1)]
  | 8 => [(⟨0,1,0,1,0,0,0⟩, 1), (⟨1,0,0,1,1,0,0⟩, 2), (⟨1,1,0,0,0,0,1⟩, 2), (⟨2,0,0,0,1,0,1⟩, 4)]
  | 9 => [(⟨0,0,0,1,0,0,0⟩, 1), (⟨1,0,0,0,0,0,1⟩, 2)]
  | 10 => [(⟨0,0,2,0,1,0,0⟩, 1), (⟨0,1,1,0,0,1,0⟩, -1), (⟨1,0,0,0,1,0,0⟩, 2),
      (⟨1,0,1,0,1,1,0⟩, 2), (⟨1,1,0,0,0,2,0⟩, -2)]
  | 11 => [(⟨0,0,0,2,0,1,0⟩, 1), (⟨0,0,1,1,0,0,1⟩, -1), (⟨0,1,1,0,1,0,0⟩, 1),
      (⟨0,2,0,0,0,1,0⟩, -1), (⟨1,0,0,1,0,1,1⟩, 2), (⟨1,0,1,0,0,0,2⟩, -2), (⟨1,0,1,0,2,0,0⟩, 2),
      (⟨1,1,0,0,1,1,0⟩, -2)]
  | 12 => [(⟨0,1,0,1,1,0,0⟩, 1), (⟨0,2,0,0,0,0,1⟩, -1), (⟨1,0,0,0,0,0,1⟩, -2),
      (⟨1,0,0,1,2,0,0⟩, 2), (⟨1,1,0,0,1,0,1⟩, -2)]
  | 13 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,1,1,0,1,1⟩, -2), (⟨0,0,2,0,0,0,2⟩, 1),
      (⟨0,0,2,0,2,0,0⟩, -1), (⟨0,1,0,0,1,0,0⟩, 1), (⟨0,1,1,0,1,1,0⟩, 2), (⟨0,2,0,0,0,2,0⟩, -1),
      (⟨1,0,0,0,0,0,2⟩, 2)]
  | 14 => [(⟨0,0,0,2,1,0,0⟩, 1), (⟨0,0,2,0,1,0,0⟩, -1), (⟨0,1,0,1,0,0,1⟩, -1),
      (⟨0,1,1,0,0,1,0⟩, 1), (⟨1,0,0,1,1,0,1⟩, 2), (⟨1,0,1,0,1,1,0⟩, -2), (⟨1,1,0,0,0,0,2⟩, -2),
      (⟨1,1,0,0,0,2,0⟩, 2)]
  | 15 => [(⟨0,0,1,1,1,0,0⟩, 1), (⟨0,1,1,0,0,0,1⟩, -1), (⟨1,0,0,1,1,1,0⟩, 2),
      (⟨1,1,0,0,0,1,1⟩, -2)]
  | 16 => [(⟨0,0,0,1,1,0,0⟩, 1), (⟨1,0,0,0,1,0,1⟩, 2)]
  | 17 => [(⟨0,0,0,2,1,1,0⟩, -1), (⟨0,0,1,0,1,0,0⟩, 1), (⟨0,0,1,1,1,0,1⟩, 1),
      (⟨0,1,0,1,0,1,1⟩, 1), (⟨0,1,1,0,0,0,2⟩, -1)]
  | 18 => [(⟨0,0,0,0,1,0,0⟩, 1)]
  | 19 => [(⟨0,0,0,2,0,1,0⟩, 1), (⟨0,0,1,1,0,0,1⟩, -1), (⟨1,0,0,0,0,1,0⟩, 2),
      (⟨1,0,0,1,0,1,1⟩, 2), (⟨1,0,1,0,0,0,2⟩, -2)]
  | 20 => [(⟨0,0,1,1,0,1,0⟩, 1), (⟨0,0,2,0,0,0,1⟩, -1), (⟨1,0,0,0,0,0,1⟩, -2),
      (⟨1,0,0,1,0,2,0⟩, 2), (⟨1,0,1,0,0,1,1⟩, -2)]
  | 21 => [(⟨0,0,0,2,0,2,0⟩, -1), (⟨0,0,1,0,0,1,0⟩, 1), (⟨0,0,1,1,0,1,1⟩, 2),
      (⟨0,0,2,0,0,0,2⟩, -1), (⟨1,0,0,0,0,0,2⟩, -2)]
  | 22 => [(⟨0,1,0,1,0,1,0⟩, 1), (⟨0,1,1,0,0,0,1⟩, -1), (⟨1,0,0,1,1,1,0⟩, 2),
      (⟨1,0,1,0,1,0,1⟩, -2)]
  | 23 => [(⟨0,0,0,2,1,1,0⟩, 1), (⟨0,0,1,1,1,0,1⟩, -1), (⟨0,1,0,0,0,1,0⟩, -1),
      (⟨0,1,0,1,0,1,1⟩, -1), (⟨0,1,1,0,0,0,2⟩, 1)]
  | 24 => [(⟨0,0,0,1,0,1,0⟩, 1), (⟨1,0,0,0,0,1,1⟩, 2)] | 25 => [(⟨0,0,0,0,0,1,0⟩, 1)]
  | 26 => [(⟨0,0,0,1,0,0,1⟩, 1), (⟨1,0,0,0,0,0,2⟩, 2)]
  | 27 => [(⟨0,1,0,0,0,0,1⟩, 1), (⟨1,0,0,0,1,0,1⟩, 2)]
  | 28 => [(⟨0,0,1,0,0,0,1⟩, 1), (⟨1,0,0,0,0,1,1⟩, 2)] | 29 => [(⟨0,0,0,0,0,0,1⟩, 1)]
  | 30 => [(⟨0,0,0,2,0,2,0⟩, -1), (⟨0,0,1,1,0,1,1⟩, 2), (⟨0,0,2,0,0,0,2⟩, -1),
      (⟨0,0,2,0,2,0,0⟩, 1), (⟨0,1,1,0,1,1,0⟩, -2), (⟨0,2,0,0,0,2,0⟩, 1), (⟨1,0,0,0,0,0,2⟩, -2),
      (⟨1,0,0,0,2,0,0⟩, 2)]
  | 31 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,0,2,2,0,0⟩, 1), (⟨0,0,1,1,0,1,1⟩, -2),
      (⟨0,0,2,0,0,0,2⟩, 1), (⟨0,0,2,0,2,0,0⟩, -1), (⟨0,1,0,1,1,0,1⟩, -2), (⟨0,1,1,0,1,1,0⟩, 2),
      (⟨0,2,0,0,0,0,2⟩, 1), (⟨0,2,0,0,0,2,0⟩, -1), (⟨1,0,0,0,0,0,2⟩, 4)]
  | 32 => [(⟨0,0,1,1,2,0,0⟩, 1), (⟨0,1,0,1,1,1,0⟩, -1), (⟨0,1,1,0,1,0,1⟩, -1),
      (⟨0,2,0,0,0,1,1⟩, 1), (⟨1,0,0,0,0,1,1⟩, 2)]
  | 33 => [(⟨0,0,0,1,2,0,0⟩, 1), (⟨0,1,0,0,1,0,1⟩, -1)]
  | 34 => [(⟨0,0,1,0,2,0,0⟩, 1), (⟨0,1,0,0,1,1,0⟩, -1)] | 35 => [(⟨0,0,0,0,2,0,0⟩, 1)]
  | 36 => [(⟨0,0,1,1,1,1,0⟩, 1), (⟨0,0,2,0,1,0,1⟩, -1), (⟨0,1,0,1,0,2,0⟩, -1),
      (⟨0,1,1,0,0,1,1⟩, 1), (⟨1,0,0,0,1,0,1⟩, -2)]
  | 37 => [(⟨0,0,1,0,1,1,0⟩, 1), (⟨0,1,0,0,0,2,0⟩, -1)]
  | 38 => [(⟨0,0,0,2,1,1,0⟩, 1), (⟨0,0,1,1,1,0,1⟩, -1), (⟨0,1,0,1,0,1,1⟩, -1),
      (⟨0,1,1,0,0,0,2⟩, 1), (⟨1,0,0,0,1,1,0⟩, 2)]
  | 39 => [(⟨0,0,0,1,1,1,0⟩, 1), (⟨0,1,0,0,0,1,1⟩, -1)] | 40 => [(⟨0,0,0,0,1,1,0⟩, 1)]
  | 41 => [(⟨0,0,0,1,1,0,1⟩, 1), (⟨0,1,0,0,0,0,2⟩, -1)]
  | 42 => [(⟨0,0,1,0,1,0,1⟩, 1), (⟨0,1,0,0,0,1,1⟩, -1)] | 43 => [(⟨0,0,0,0,1,0,1⟩, 1)]
  | 44 => [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,1,1,0,1,1⟩, -2), (⟨0,0,2,0,0,0,2⟩, 1),
      (⟨1,0,0,0,0,0,2⟩, 2), (⟨1,0,0,0,0,2,0⟩, 2)]
  | 45 => [(⟨0,0,0,1,0,2,0⟩, 1), (⟨0,0,1,0,0,1,1⟩, -1)] | 46 => [(⟨0,0,0,0,0,2,0⟩, 1)]
  | 47 => [(⟨0,0,0,1,0,1,1⟩, 1), (⟨0,0,1,0,0,0,2⟩, -1)]
  | 48 => [(⟨0,0,0,0,0,1,1⟩, 1)] | 49 => [(⟨0,0,0,0,0,0,2⟩, 1)] | _ => []

/-- Spatial differential operators in `spatialOp` for the fifty second-order generalized
symmetries. -/
@[expose]
noncomputable def secondSymmOp (k : Fin 50) : spatialOp := evalWForm (wformSecondSymm k)
theorem secondSymmOp_def (k : Fin 50) : secondSymmOp k = evalWForm (wformSecondSymm k) := by rfl

/-- Explicit spatial jet characteristics in `JetPoly` for the fifty second-order generalized
symmetries. -/
@[expose]
noncomputable def secondSymmChar (k : Fin 50) : JetPoly := evalJetForm (wformSecondSymm k)
theorem secondSymmChar_def (k : Fin 50) : secondSymmChar k = evalJetForm (wformSecondSymm k) := by
  rfl

/-- The operator-to-jet map `opToJetChar` sends `secondSymmOp k` to `secondSymmChar k`. -/
@[simp] theorem opToJetChar_secondSymmOp (k : Fin 50) :
    opToJetChar (secondSymmOp k) = secondSymmChar k :=
  opToJetChar_evalWForm (wformSecondSymm k)

/-- Explicit recursion-operator polynomial in `spatialOp` (built from `recOp 0 .. recOp 8` and `1`)
for each of the fifty second-order generalized symmetries. -/
@[expose]
noncomputable def secondSymmRecOp (k : Fin 50) : spatialOp :=
  match k.val with
  | 0 => recOp 0 * recOp 0 | 1 => -recOp 0 * recOp 0 + recOp 1 * recOp 1
  | 2 => recOp 0 * recOp 1 | 3 => recOp 1 * recOp 2
  | 4 => recOp 1 - recOp 2 * recOp 6 | 5 => -recOp 0 * recOp 0 + recOp 2 * recOp 2
  | 6 => recOp 0 - recOp 1 * recOp 3 | 7 => 1
  | 8 => recOp 0 * recOp 2 | 9 => recOp 2
  | 10 => recOp 1 * recOp 3 | 11 => recOp 0 * recOp 3 + recOp 2 * recOp 6
  | 12 => recOp 0 * recOp 4 | 13 => recOp 6 * recOp 6 - recOp 3 * recOp 3 + recOp 2 * recOp 8
  | 14 => recOp 2 * recOp 4 - recOp 1 * recOp 3 | 15 => recOp 1 * recOp 4
  | 16 => recOp 2 * recOp 5 | 17 => -recOp 4 * recOp 6 - recOp 0 * recOp 7 + recOp 1 * recOp 5
  | 18 => recOp 5 | 19 => recOp 2 * recOp 6
  | 20 => recOp 1 * recOp 6 | 21 => -recOp 6 * recOp 6 - recOp 2 * recOp 8
  | 22 => recOp 0 * recOp 6 | 23 => recOp 4 * recOp 6
  | 24 => recOp 2 * recOp 7 | 25 => recOp 7
  | 26 => recOp 2 * recOp 8 | 27 => recOp 0 * recOp 8
  | 28 => recOp 1 * recOp 8 | 29 => recOp 8
  | 30 => recOp 3 * recOp 3 - recOp 6 * recOp 6 + recOp 0 * recOp 5 - recOp 2 * recOp 8
  | 31 => (2 : ℝ) • (recOp 2 * recOp 8) - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
      recOp 4 * recOp 4
  | 32 => recOp 3 * recOp 4 + recOp 1 * recOp 8 | 33 => recOp 4 * recOp 5
  | 34 => recOp 3 * recOp 5 | 35 => recOp 5 * recOp 5
  | 36 => recOp 3 * recOp 6 - recOp 0 * recOp 8 | 37 => recOp 3 * recOp 7
  | 38 => recOp 4 * recOp 6 + recOp 0 * recOp 7 | 39 => recOp 4 * recOp 7
  | 40 => recOp 5 * recOp 7 | 41 => recOp 4 * recOp 8
  | 42 => recOp 3 * recOp 8 | 43 => recOp 5 * recOp 8
  | 44 => recOp 6 * recOp 6 + recOp 2 * recOp 8 + recOp 1 * recOp 7 | 45 => recOp 6 * recOp 7
  | 46 => recOp 7 * recOp 7 | 47 => recOp 6 * recOp 8
  | 48 => recOp 7 * recOp 8 | 49 => recOp 8 * recOp 8
  | _ => 0

private def secondSymmRecTerms (k : Fin 50) : List (List (Fin 9) × ℤ) :=
  match k.val with
  | 0 => [([0, 0], 1)] | 1 => [([0, 0], -1), ([1, 1], 1)] | 2 => [([0, 1], 1)]
  | 3 => [([1, 2], 1)] | 4 => [([1], 1), ([2, 6], -1)] | 5 => [([0, 0], -1), ([2, 2], 1)]
  | 6 => [([0], 1), ([1, 3], -1)] | 7 => [([], 1)] | 8 => [([0, 2], 1)] | 9 => [([2], 1)]
  | 10 => [([1, 3], 1)] | 11 => [([0, 3], 1), ([2, 6], 1)] | 12 => [([0, 4], 1)]
  | 13 => [([6, 6], 1), ([3, 3], -1), ([2, 8], 1)] | 14 => [([2, 4], 1), ([1, 3], -1)]
  | 15 => [([1, 4], 1)] | 16 => [([2, 5], 1)]
  | 17 => [([4, 6], -1), ([0, 7], -1), ([1, 5], 1)] | 18 => [([5], 1)] | 19 => [([2, 6], 1)]
  | 20 => [([1, 6], 1)] | 21 => [([6, 6], -1), ([2, 8], -1)] | 22 => [([0, 6], 1)]
  | 23 => [([4, 6], 1)] | 24 => [([2, 7], 1)] | 25 => [([7], 1)] | 26 => [([2, 8], 1)]
  | 27 => [([0, 8], 1)] | 28 => [([1, 8], 1)] | 29 => [([8], 1)]
  | 30 => [([3, 3], 1), ([6, 6], -1), ([0, 5], 1), ([2, 8], -1)]
  | 31 => [([2, 8], 2), ([3, 3], -1), ([6, 6], 1), ([4, 4], 1)]
  | 32 => [([3, 4], 1), ([1, 8], 1)] | 33 => [([4, 5], 1)] | 34 => [([3, 5], 1)]
  | 35 => [([5, 5], 1)] | 36 => [([3, 6], 1), ([0, 8], -1)] | 37 => [([3, 7], 1)]
  | 38 => [([4, 6], 1), ([0, 7], 1)] | 39 => [([4, 7], 1)] | 40 => [([5, 7], 1)]
  | 41 => [([4, 8], 1)] | 42 => [([3, 8], 1)] | 43 => [([5, 8], 1)]
  | 44 => [([6, 6], 1), ([2, 8], 1), ([1, 7], 1)] | 45 => [([6, 7], 1)]
  | 46 => [([7, 7], 1)] | 47 => [([6, 8], 1)] | 48 => [([7, 8], 1)] | 49 => [([8, 8], 1)]
  | _ => []

private def wformRecTerms (ts : List (List (Fin 9) × ℤ)) : WForm :=
  ts.foldr (fun wc acc ↦ wformAdd (wformSmul wc.2 (wformWord wc.1)) acc) []

private noncomputable def evalRecTerms (ts : List (List (Fin 9) × ℤ)) : spatialOp :=
  ts.foldr (fun wc acc ↦ (wc.2 : ℝ) • (wc.1.map recOp).prod + acc) 0

private theorem evalWForm_wformRecTerms :
    ∀ ts : List (List (Fin 9) × ℤ), evalWForm (wformRecTerms ts) = evalRecTerms ts
  | [] => rfl
  | (w, c) :: tl => by
    rw [wformRecTerms, List.foldr_cons, evalWForm_add, evalWForm_smul, evalWForm_wformWord,
      ← wformRecTerms, evalWForm_wformRecTerms tl]; rfl

private def checkRecTermsPred (p : Fin 50 → Bool) : Bool :=
  ((List.finRange 50).filter p).all fun k ↦
    wformSecondSymm k == wformRecTerms (secondSymmRecTerms k)
private theorem checkRecTerms_0 : checkRecTermsPred (fun k ↦ k.val < 13) = true := by decide
private theorem checkRecTerms_13 :
    checkRecTermsPred (fun k ↦ 13 ≤ k.val && k.val < 25) = true := by decide
private theorem checkRecTerms_25 :
    checkRecTermsPred (fun k ↦ 25 ≤ k.val && k.val < 38) = true := by decide
private theorem checkRecTerms_38 : checkRecTermsPred (fun k ↦ 38 ≤ k.val) = true := by decide
private theorem wformSecondSymm_of_pred {p : Fin 50 → Bool} (hp : checkRecTermsPred p = true)
    {k : Fin 50} (hk : p k = true) :
    wformSecondSymm k = wformRecTerms (secondSymmRecTerms k) :=
  beq_iff_eq.mp ((List.all_eq_true.mp hp) k (List.mem_filter.mpr ⟨List.mem_finRange k, hk⟩))

private theorem wformSecondSymm_eq_wformRecTerms (k : Fin 50) :
    wformSecondSymm k = wformRecTerms (secondSymmRecTerms k) := by
  rcases (by omega : k.val < 13 ∨ (13 ≤ k.val ∧ k.val < 25) ∨
      (25 ≤ k.val ∧ k.val < 38) ∨ 38 ≤ k.val) with h | h | h | h
  · exact wformSecondSymm_of_pred checkRecTerms_0 (by simpa using h)
  · exact wformSecondSymm_of_pred checkRecTerms_13 (by simpa using h)
  · exact wformSecondSymm_of_pred checkRecTerms_25 (by simpa using h)
  · exact wformSecondSymm_of_pred checkRecTerms_38 (by simpa using h)

private theorem evalRecTerms_first25 (j : Fin 25) :
    evalRecTerms (secondSymmRecTerms ⟨j.val, by omega⟩) = secondSymmRecOp ⟨j.val, by omega⟩ := by
  fin_cases j <;>
    · simp only [secondSymmRecTerms, secondSymmRecOp, evalRecTerms, List.foldr_cons,
        List.foldr_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Int.cast_one, Int.cast_neg, one_smul, neg_smul, neg_mul]
      abel

private theorem evalRecTerms_last25 (j : Fin 25) :
    evalRecTerms (secondSymmRecTerms ⟨j.val + 25, by omega⟩) =
      secondSymmRecOp ⟨j.val + 25, by omega⟩ := by
  fin_cases j <;>
    · simp only [secondSymmRecTerms, secondSymmRecOp, evalRecTerms, List.foldr_cons,
        List.foldr_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_smul, neg_smul]
      abel

private theorem evalRecTerms_secondSymmRecTerms (k : Fin 50) :
    evalRecTerms (secondSymmRecTerms k) = secondSymmRecOp k := by
  by_cases hk : k.val < 25
  · exact evalRecTerms_first25 ⟨k.val, hk⟩
  · have hsub : (⟨k.val - 25, by omega⟩ : Fin 25).val + 25 = k.val := by simp; omega
    have heq : (⟨(⟨k.val - 25, by omega⟩ : Fin 25).val + 25, by omega⟩ : Fin 50) = k :=
      Fin.ext hsub
    simpa only [heq] using evalRecTerms_last25 ⟨k.val - 25, by omega⟩

/-- Every second-order symmetry operator `secondSymmOp k` (`k : Fin 50`) coincides with its
explicit recursion-operator polynomial `secondSymmRecOp k`. -/
theorem secondSymmOp_eq_secondSymmRecOp (k : Fin 50) :
    secondSymmOp k = secondSymmRecOp k := by
  rw [secondSymmOp_def, wformSecondSymm_eq_wformRecTerms k, evalWForm_wformRecTerms,
    evalRecTerms_secondSymmRecTerms k]

/-- Every second-order symmetry characteristic `secondSymmChar k` (`k : Fin 50`) equals the
jet-space action of `secondSymmRecOp k` on `jetDeriv 0 0 0`. -/
theorem secondSymmChar_eq_opApplyJet (k : Fin 50) :
    secondSymmChar k = opApplyJet (secondSymmRecOp k) (jetDeriv 0 0 0) := by
  rw [jetDeriv_zero, opApplyJet_one_char, ← secondSymmOp_eq_secondSymmRecOp,
    opToJetChar_secondSymmOp]

/-! ### 3. Explicit `JetPoly` Unfoldings and Discrepancy Witnesses -/

/-- Explicit `JetPoly` expansion of `secondSymmChar 0`. -/
theorem secondSymmChar_zero : secondSymmChar 0 =
    4 * jetT ^ 2 * jetDeriv 2 0 0 + 4 * jetT * jetX * jetDeriv 1 0 0 +
      2 * jetT * jetDeriv 0 0 0 + jetX ^ 2 * jetDeriv 0 0 0 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of `secondSymmChar 1`. -/
theorem secondSymmChar_one : secondSymmChar 1 =
    4 * jetT ^ 2 * (jetDeriv 0 2 0 - jetDeriv 2 0 0) +
      4 * jetT * (jetY * jetDeriv 0 1 0 - jetX * jetDeriv 1 0 0) +
      (jetY ^ 2 - jetX ^ 2) * jetDeriv 0 0 0 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of `secondSymmChar 7`. -/
theorem secondSymmChar_seven : secondSymmChar 7 = jetDeriv 0 0 0 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Explicit `JetPoly` expansion of the invariant characteristic `secondSymmChar 8`. -/
theorem secondSymmChar_eight : secondSymmChar 8 =
    4 * jetT ^ 2 * jetDeriv 1 0 1 + 2 * jetT * jetZ * jetDeriv 1 0 0 +
      jetX * (2 * jetT * jetDeriv 0 0 1 + jetZ * jetDeriv 0 0 0) := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of `secondSymmChar 30`. -/
theorem secondSymmChar_thirty : secondSymmChar 30 =
    jetX * (jetX * jetDeriv 0 2 0 - 2 * jetY * jetDeriv 1 1 0) +
      (jetY ^ 2 + 2 * jetT) * jetDeriv 2 0 0 - jetDeriv 0 0 2 * (jetY ^ 2 + 2 * jetT) +
      2 * jetY * jetZ * jetDeriv 0 1 1 - jetZ ^ 2 * jetDeriv 0 2 0 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of `secondSymmChar 31`. -/
theorem secondSymmChar_thirtyOne : secondSymmChar 31 =
    jetDeriv 0 2 0 * (jetZ ^ 2 - jetX ^ 2) +
      jetDeriv 0 0 2 * (jetX ^ 2 + jetY ^ 2 + 4 * jetT) +
      2 * jetX * jetY * jetDeriv 1 1 0 - 2 * jetX * jetZ * jetDeriv 1 0 1 +
      jetDeriv 2 0 0 * (jetZ ^ 2 - jetY ^ 2) - 2 * jetY * jetZ * jetDeriv 0 1 1 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def,
    map_ofNat]
  ring

/-- Explicit `JetPoly` expansion of the terminal second-order characteristic `secondSymmChar 49`. -/
theorem secondSymmChar_fortyNine : secondSymmChar 49 = jetDeriv 0 0 2 := by
  rw [secondSymmChar_def]
  norm_num [wformSecondSymm, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def]

/-- Replacing `4 t^2 U_{xz}` by `2 t^2 U_{xz}` in `secondSymmChar 8` breaks heat-equation
invariance `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_two_jetT_sq_uxz_form :
    ¬ IsInvariantJetPoly (2 * jetT ^ 2 * jetDeriv 1 0 1 + 2 * jetT * jetZ * jetDeriv 1 0 0 +
      jetX * (2 * jetT * jetDeriv 0 0 1 + jetZ * jetDeriv 0 0 0)) := by
  let f : WForm :=
    [(⟨0,1,0,1,0,0,0⟩, 1), (⟨1,0,0,1,1,0,0⟩, 2), (⟨1,1,0,0,0,0,1⟩, 2), (⟨2,0,0,0,1,0,1⟩, 2)]
  have hf : evalJetFormDiv 1 f = 2 * jetT ^ 2 * jetDeriv 1 0 1 +
      2 * jetT * jetZ * jetDeriv 1 0 0 +
      jetX * (2 * jetT * jetDeriv 0 0 1 + jetZ * jetDeriv 0 0 0) := by
    refine evalJetFormDiv_eq_of_smul (by decide) ?_
    norm_num [f, evalJetForm_cons, evalJetForm_nil, jetTerm_def, Algebra.smul_def, map_ofNat]
    ring
  rw [← hf]
  exact not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero (by decide)
    (t := ⟨1,0,0,0,1,0,1⟩) (by decide)

/-- Omitting the scalar `2` from `recOp 2 * recOp 8` in `secondSymmRecOp 31` leaves an exact
residual of `recOp 2 * recOp 8`. -/
theorem secondSymmOp_thirtyOne_sub_unscaled_eq :
    secondSymmOp 31 - (recOp 2 * recOp 8 - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
      recOp 4 * recOp 4) = recOp 2 * recOp 8 := by
  rw [secondSymmOp_eq_secondSymmRecOp]
  change ((2 : ℝ) • (recOp 2 * recOp 8) - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
    recOp 4 * recOp 4) - (recOp 2 * recOp 8 - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
      recOp 4 * recOp 4) = recOp 2 * recOp 8
  rw [two_smul]; abel

/-- The unscaled operator combination `recOp 2 * recOp 8 - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
recOp 4 * recOp 4` does not have jet characteristic `secondSymmChar 31`. -/
theorem opToJetChar_unscaled_recOp_thirtyOne_ne_secondSymmChar :
    opToJetChar (recOp 2 * recOp 8 - recOp 3 * recOp 3 + recOp 6 * recOp 6 +
      recOp 4 * recOp 4) ≠ secondSymmChar 31 := by
  intro heq; rw [← opToJetChar_secondSymmOp] at heq
  have hzero : recOp 2 * recOp 8 = 0 := by
    rw [← secondSymmOp_thirtyOne_sub_unscaled_eq, opToJetChar_injective heq, sub_self]
  have hw : evalWForm (wformSecondSymm 26) = 0 := by
    rw [← secondSymmOp_def, secondSymmOp_eq_secondSymmRecOp]; exact hzero
  have hc := congrArg (wtermCoeffLinear ⟨0,0,0,1,0,0,1⟩) hw
  rw [wtermCoeffLinear_evalWForm, map_zero] at hc
  exact (by decide : wformCoeff ⟨0,0,0,1,0,0,1⟩ (wformSecondSymm 26) ≠ 0) (Int.cast_eq_zero.mp hc)

/-! ### 4. Invariance, Linear Independence, and Spanning for Second-Order Symmetries -/

/-- Computable verification that all fifty `wformSecondSymm k` normal forms commute with the heat
operator. -/
theorem wformHeatComm_wformSecondSymm :
    ∀ k : Fin 50, wformHeatComm (wformSecondSymm k) = [] := by decide

/-- Every second-order symmetry operator `secondSymmOp k` (`k : Fin 50`) has vanishing heat
commutator in `spatialOp`. -/
theorem heatCommutator_secondSymmOp (k : Fin 50) : heatCommutator (secondSymmOp k) = 0 := by
  rw [secondSymmOp_def, ← evalWForm_heatComm, wformHeatComm_wformSecondSymm k, evalWForm_nil]

/-- Every second-order characteristic `secondSymmChar k` (`k : Fin 50`) satisfies
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_secondSymmChar (k : Fin 50) :
    IsInvariantJetPoly (secondSymmChar k) := by
  rw [secondSymmChar_def]
  exact isInvariantJetPoly_evalJetForm_of_heatComm (wformHeatComm_wformSecondSymm k)

/-- Every second-order symmetry operator `secondSymmOp k` (`k : Fin 50`) maps smooth heat solutions
to smooth heat solutions. -/
theorem preserves_heatSolution_secondSymmOp (k : Fin 50) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (secondSymmOp k)) u) :=
  preserves_heatSolution_of_heatCommutator_eq_zero (heatCommutator_secondSymmOp k) hu

private def secondSymmPivots : List (Fin 50 × WTerm) :=
  [(7, ⟨0,0,0,0,0,0,0⟩), (29, ⟨0,0,0,0,0,0,1⟩), (49, ⟨0,0,0,0,0,0,2⟩), (25, ⟨0,0,0,0,0,1,0⟩),
   (48, ⟨0,0,0,0,0,1,1⟩), (46, ⟨0,0,0,0,0,2,0⟩), (18, ⟨0,0,0,0,1,0,0⟩), (43, ⟨0,0,0,0,1,0,1⟩),
   (40, ⟨0,0,0,0,1,1,0⟩), (35, ⟨0,0,0,0,2,0,0⟩), (9, ⟨0,0,0,1,0,0,0⟩), (26, ⟨0,0,0,1,0,0,1⟩),
   (24, ⟨0,0,0,1,0,1,0⟩), (47, ⟨0,0,0,1,0,1,1⟩), (45, ⟨0,0,0,1,0,2,0⟩), (16, ⟨0,0,0,1,1,0,0⟩),
   (41, ⟨0,0,0,1,1,0,1⟩), (39, ⟨0,0,0,1,1,1,0⟩), (33, ⟨0,0,0,1,2,0,0⟩), (5, ⟨0,0,0,2,0,0,0⟩),
   (14, ⟨0,0,0,2,1,0,0⟩), (31, ⟨0,0,0,2,2,0,0⟩), (4, ⟨0,0,1,0,0,0,0⟩), (28, ⟨0,0,1,0,0,0,1⟩),
   (21, ⟨0,0,1,0,0,1,0⟩), (17, ⟨0,0,1,0,1,0,0⟩), (42, ⟨0,0,1,0,1,0,1⟩), (37, ⟨0,0,1,0,1,1,0⟩),
   (34, ⟨0,0,1,0,2,0,0⟩), (3, ⟨0,0,1,1,0,0,0⟩), (20, ⟨0,0,1,1,0,1,0⟩), (15, ⟨0,0,1,1,1,0,0⟩),
   (36, ⟨0,0,1,1,1,1,0⟩), (32, ⟨0,0,1,1,2,0,0⟩), (1, ⟨0,0,2,0,0,0,0⟩), (6, ⟨0,1,0,0,0,0,0⟩),
   (10, ⟨0,0,2,0,1,0,0⟩), (27, ⟨0,1,0,0,0,0,1⟩), (23, ⟨0,1,0,0,0,1,0⟩), (38, ⟨0,0,0,2,1,1,0⟩),
   (13, ⟨0,1,0,0,1,0,0⟩), (30, ⟨0,0,2,0,2,0,0⟩), (44, ⟨0,0,0,2,0,2,0⟩), (8, ⟨0,1,0,1,0,0,0⟩),
   (22, ⟨0,1,0,1,0,1,0⟩), (12, ⟨0,1,0,1,1,0,0⟩), (2, ⟨0,1,1,0,0,0,0⟩), (11, ⟨0,1,1,0,1,0,0⟩),
   (19, ⟨0,0,0,2,0,1,0⟩), (0, ⟨0,2,0,0,0,0,0⟩)]

private theorem isValidTriangularPivots_secondSymm :
    isValidTriangularPivots 50 wformSecondSymm secondSymmPivots = true := by decide

/-- The fifty second-order symmetry operators `secondSymmOp` are `ℝ`-linearly independent in
`spatialOp`. -/
theorem linearIndependent_secondSymmOp : LinearIndependent ℝ secondSymmOp :=
  linearIndependent_evalWForm_of_pivots wformSecondSymm secondSymmPivots
    isValidTriangularPivots_secondSymm

/-- The fifty second-order symmetry characteristics `secondSymmChar` are `ℝ`-linearly independent
in `JetPoly`. -/
theorem linearIndependent_secondSymmChar : LinearIndependent ℝ secondSymmChar :=
  linearIndependent_evalJetForm_of_pivots wformSecondSymm secondSymmPivots
    isValidTriangularPivots_secondSymm

private theorem secondSymmRecTerms_len_le_two :
    ∀ k : Fin 50, ((secondSymmRecTerms k).all fun wc ↦ decide (wc.1.length ≤ 2)) = true := by
  decide

private theorem evalRecTerms_mem_recOpWordSpan_two :
    ∀ (ts : List (List (Fin 9) × ℤ)),
      (∀ wc ∈ ts, wc.1.length ≤ 2) → evalRecTerms ts ∈ recOpWordSpan 2
  | [], _ => Submodule.zero_mem _
  | (w, c) :: tl, hlen =>
    Submodule.add_mem _
      (Submodule.smul_mem _ (c : ℝ)
        (Submodule.subset_span ⟨w, hlen (w, c) List.mem_cons_self, rfl⟩))
      (evalRecTerms_mem_recOpWordSpan_two tl fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx))

/-- Every second-order symmetry operator `secondSymmOp k` (`k : Fin 50`) belongs to the
up-to-second-order recursion-word submodule `recOpWordSpan 2`. -/
theorem secondSymmOp_mem_recOpWordSpan_two (k : Fin 50) :
    secondSymmOp k ∈ recOpWordSpan 2 := by
  rw [secondSymmOp_def, wformSecondSymm_eq_wformRecTerms k, evalWForm_wformRecTerms]
  refine evalRecTerms_mem_recOpWordSpan_two _ fun wc hwc ↦ ?_
  exact of_decide_eq_true ((List.all_eq_true.mp (secondSymmRecTerms_len_le_two k)) wc hwc)

/-- The `ℝ`-span of the fifty second-order symmetry operators has exact dimension `50`. -/
theorem finrank_span_secondSymmOp :
    Module.finrank ℝ (Submodule.span ℝ (Set.range secondSymmOp)) = 50 := by
  rw [finrank_span_eq_card linearIndependent_secondSymmOp, Fintype.card_fin]

/-- The `ℝ`-span of `secondSymmOp` equals the `ℝ`-span of the fifty-element ordered recursion basis
`sec22BasisOp`. -/
theorem span_secondSymmOp_eq_span_sec22BasisOp :
    Submodule.span ℝ (Set.range secondSymmOp) = Submodule.span ℝ (Set.range sec22BasisOp) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range sec22BasisOp)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range sec22BasisOp)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    rw [span_sec22BasisOp_eq_recOpWordSpan_two]
    exact secondSymmOp_mem_recOpWordSpan_two k
  · rw [finrank_span_secondSymmOp, finrank_span_sec22BasisOp]

/-- The `ℝ`-span of `secondSymmOp` equals the full up-to-second-order recursion-word submodule
`recOpWordSpan 2`. -/
theorem span_secondSymmOp_eq_recOpWordSpan_two :
    Submodule.span ℝ (Set.range secondSymmOp) = recOpWordSpan 2 := by
  rw [span_secondSymmOp_eq_span_sec22BasisOp, span_sec22BasisOp_eq_recOpWordSpan_two]

/-- The up-to-second-order recursion-word submodule `recOpWordSpan 2` has exact dimension `50`. -/
theorem finrank_recOpWordSpan_two : Module.finrank ℝ (recOpWordSpan 2) = 50 := by
  rw [← span_secondSymmOp_eq_recOpWordSpan_two, finrank_span_secondSymmOp]

/-- The `ℝ`-span of the fifty second-order symmetry characteristics in `JetPoly` has exact
dimension `50`. -/
theorem finrank_span_secondSymmChar :
    Module.finrank ℝ (Submodule.span ℝ (Set.range secondSymmChar)) = 50 := by
  rw [finrank_span_eq_card linearIndependent_secondSymmChar, Fintype.card_fin]

end Papers.arxiv_1712_02117
