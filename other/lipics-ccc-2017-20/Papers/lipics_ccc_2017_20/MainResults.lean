module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_20.Defs
public import Papers.lipics_ccc_2017_20.FormulaSimAndInterp
public import Papers.lipics_ccc_2017_20.ApproxWidthTwo
public import Papers.lipics_ccc_2017_20.WidthTwoIndg
public import Papers.lipics_ccc_2017_20.WidthTwoSeparations
public import Papers.lipics_ccc_2017_20.AllenderWang
public import Papers.lipics_ccc_2017_20.WidthOneClasses
public import Papers.lipics_ccc_2017_20.F2Separation
public import Papers.lipics_ccc_2017_20.ValiantVNP
public import Papers.lipics_ccc_2017_20.ValiantCompleteness
public import Papers.lipics_ccc_2017_20.FibonacciCompleteness
public import Papers.lipics_ccc_2017_20.FibonacciSupportingAndPlanar
public import Papers.lipics_ccc_2017_20.BenOrCleveVNP1

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Headline Results and Non-Vacuity Witnesses

This module assembles the headline cross-section theorems of Bringmann, Ikenmeyer, and Zuiddam
(LIPIcs CCC 2017, doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms:

- **Theorem 4.2** (`theorem_4_2`): `VNP_1 = VNP` when `char(F) ≠ 2`.
- **Theorem 6.2** (`theorem_6_2`): `VNP_1^w ⊂ VNP_1^{w+} = VNP` when `char(F) ≠ 2`.
- **Section 1.1 Corollaries**: `VP_2 ⊂ VP_3`, `VP_2 ⊂ \overline{VP_2}`, `VP_2 ⊂ VNP_2`, and
  `VNP_2 = VNP` when `char(F) ≠ 2`.
- **Remark after Definition 5.1** (`remark_def_5_1_poly_wst`):
  `\overline{VP_2^{wst}}^{poly} = \overline{VP_e}^{poly}` over infinite fields of `char(F) ≠ 2`.
- Concrete unconditional non-degenerate non-vacuity witnesses over `ℚ`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial
open scoped Matrix

universe u

/-! ### 1. Headline Theorems (Theorems 4.2 and 6.2) -/

/-- **Theorem 4.2**: when `ringChar F ≠ 2`, `VNP_1 = VNP`. -/
theorem theorem_4_2 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 1 .g F = Cslib.Circuits.Arithmetic.VNP F :=
  (VNPk_one_g_eq_VNPe F hchar).trans (theorem_4_1 F)

/-- **Theorem 6.2**: when `ringChar F ≠ 2`, `VNP_1^w ⊂ VNP_1^{w+} = VNP`. -/
theorem theorem_6_2 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 1 .w F ⊂ VNPk 1 .wPlus F ∧
      VNPk 1 .wPlus F = Cslib.Circuits.Arithmetic.VNP F :=
  ⟨(theorem_6_2_VNPe F hchar).1, (theorem_6_2_VNPe F hchar).2.trans (theorem_4_1 F)⟩

/-! ### 2. Section 1.1 Corollaries and Remark after Definition 5.1 -/

/-- **Section 1.1 Corollary**: `VP_2 ⊂ VP_3` over every field `F`. -/
theorem corollary_VP2_ssubset_VP3 (F : Type u) [Field F] :
    VPk 2 .g F ⊂ VPk 3 .g F := by
  rw [theorem_6_1 3 le_rfl .g F]
  exact Set.ssubset_iff_subset_ne.mpr (VPk2_ssubset_VPe F)

/-- **Section 1.1 Corollary**: when `ringChar F ≠ 2`, `VP_2 ⊂ \overline{VP_2}`. -/
theorem corollary_VP2_ssubset_approxClosure_VP2 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPk 2 .g F ⊂ approxClosure (VPk 2 .g) F := by
  have hsub : VPk 2 .g F ⊆ approxClosure (VPk 2 .g) F := by
    rw [corollary_3_8_approxClosure F hchar]
    exact (proposition_7_1_g (by decide) F).trans
      ((VPe_subset_polyApproxClosure F).trans (polyApproxClosure_subset_approxClosure VPe F))
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  have hVPe_sub : VPe F ⊆ VPk 2 .g F := by
    rw [heq, corollary_3_8_approxClosure F hchar]
    exact (VPe_subset_polyApproxClosure F).trans (polyApproxClosure_subset_approxClosure VPe F)
  exact (VPk2_ssubset_VPe F).2 (Set.Subset.antisymm (VPk2_ssubset_VPe F).1 hVPe_sub)

/-- **Section 1.1 Corollary**: when `ringChar F ≠ 2`, `VNP_2 = VNP`. -/
theorem corollary_VNP2_eq_VNP (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VNPk 2 .g F = Cslib.Circuits.Arithmetic.VNP F := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← theorem_4_1 F]
    exact nondetClosure_mono (proposition_7_1_g (by decide) F)
  · rw [← theorem_4_2 F hchar]
    exact nondetClosure_mono (VPk_mono_width (by decide : 1 ≤ 2) .g F)

/-- **Section 1.1 Corollary**: when `ringChar F ≠ 2`, `VP_2 ⊂ VNP_2`. -/
theorem corollary_VP2_ssubset_VNP2 (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    VPk 2 .g F ⊂ VNPk 2 .g F := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨subset_nondetClosure (VPk 2 .g F), fun heq ↦ ?_⟩
  have hVPe_sub : VPe F ⊆ VPk 2 .g F := by
    rw [heq]
    exact (VPe_subset_VNPk_one_g F hchar).trans
      (nondetClosure_mono (VPk_mono_width (by decide : 1 ≤ 2) .g F))
  exact (VPk2_ssubset_VPe F).2 (Set.Subset.antisymm (VPk2_ssubset_VPe F).1 hVPe_sub)

/-- **Remark after Definition 5.1 (`polyApproxClosure`, wst)**: when `ringChar F ≠ 2` and `F` is
infinite, `polyApproxClosure (VPk 2 .wst) F = polyApproxClosure VPe F`. -/
theorem remark_def_5_1_poly_wst (F : Type u) [Field F] [Infinite F] (hchar : ringChar F ≠ 2) :
    polyApproxClosure (VPk 2 .wst) F = polyApproxClosure VPe F := by
  refine Set.Subset.antisymm
    (polyApproxClosure_mono (fun K _ ↦ proposition_7_1 (by decide) .wst K) F) ?_
  rw [proposition_8_1 F]
  exact theorem_3_1_wst F hchar

/-! ### 3. Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the standing field assumptions (`ringChar ℚ ≠ 2`, `Infinite ℚ`) and
nontrivial membership/separation across the main complexity classes. -/
theorem nonvacuity_classes_rat :
    ringChar ℚ ≠ 2 ∧ Infinite ℚ ∧
      fibFamily ℚ ∈ VPk 2 .wst ℚ ∧
      allenderWangFamily ℚ ∈ VPe ℚ ∧
      allenderWangFamily ℚ ∈ VPs ℚ ∧
      allenderWangFamily ℚ ∉ VPk 2 .g ℚ ∧
      allenderWangFamily ℚ ∈ approxClosure (VPk 2 .g) ℚ ∧
      allenderWangFamily ℚ ∈ VNPk 2 .g ℚ ∧
      Cslib.Circuits.Arithmetic.permFamily ℚ ∈ VNPk 1 .g ℚ := by
  have hchar : ringChar ℚ ≠ 2 := by
    rw [ringChar.eq_zero]
    norm_num
  have hAW_VPe : allenderWangFamily ℚ ∈ VPe ℚ := allenderWangFamily_mem_VPe ℚ
  refine ⟨hchar, inferInstance, fibFamily_mem_VPk_two_wst ℚ, hAW_VPe,
    VPe_subset_VPs ℚ hAW_VPe, allenderWangFamily_not_mem_VP2 ℚ, ?_, ?_,
    permFamily_mem_VNPk_one hchar⟩
  · rw [corollary_3_8_approxClosure ℚ hchar]
    exact polyApproxClosure_subset_approxClosure VPe ℚ (VPe_subset_polyApproxClosure ℚ hAW_VPe)
  · exact nondetClosure_mono (VPk_mono_width (by decide : 1 ≤ 2) .g ℚ)
      (VPe_subset_VNPk_one_g ℚ hchar hAW_VPe)

/-- Non-vacuity witness for `LayeredABP`, `HasLabelType .wst`, `HasConstBoundary`, and `IsIndg`
on non-degenerate objects over `ℚ` on `Fin 4`. -/
theorem nonvacuity_widthTwo_and_indg_rat :
    (∃ B : LayeredABP ℚ (Fin 4) 2,
      B.HasLabelType .wst ∧ B.HasConstBoundary ∧
      B.evalPoly = MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 ∧
      B.evalPoly ≠ 0) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) (AffineForm ℚ (Fin 4)),
      IsIndg M ∧ IsPrimitiveQMat M) := by
  constructor
  · let B : LayeredABP ℚ (Fin 4) 2 :=
      { length := 2
        src := ![affineConst 1, affineConst 1]
        layers := ![!![affineVar 0, affineConst 0; affineConst 0, affineVar 2],
                    !![affineVar 1, affineConst 0; affineConst 0, affineVar 3]]
        snk := ![affineConst 1, affineConst 1] }
    have hEval : B.evalPoly =
        MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 + MvPolynomial.X 2 * MvPolynomial.X 3 := by
      rw [LayeredABP.evalPoly_eq, LayeredABP.matProd_succ, LayeredABP.matProd_succ,
        LayeredABP.matProd_zero, mul_one]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.mul_apply,
        LayeredABP.layerMatrix_apply, B, Fin.succ_zero_eq_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, toMvPolynomial_affineConst,
        toMvPolynomial_affineVar, map_one, map_zero, one_mul, mul_one, zero_mul, mul_zero,
        add_zero, zero_add]
    refine ⟨B, ?_, ?_, hEval, ?_⟩
    · refine (LayeredABP.hasLabelType_iff).mpr ⟨fun i ↦ ?_, fun l i j ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> exact satisfiesLabel_affineConst .wst 1
      · fin_cases l <;> fin_cases i <;> fin_cases j <;>
          first | exact satisfiesLabel_affineConst .wst 0 | exact satisfiesLabel_affineVar .wst _
      · fin_cases j <;> exact satisfiesLabel_affineConst .wst 1
    · refine (LayeredABP.hasConstBoundary_iff).mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> exact affineConst_linear 1
      · fin_cases j <;> exact affineConst_linear 1
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) (hEval.symm.trans h0)
      simp only [map_add, map_mul, eval_X, map_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h1
      norm_num at h1
  · refine ⟨!![affineVar (0 : Fin 4), affineConst 1; affineConst 1, affineConst 0], ?_,
      ⟨affineVar 0, satisfiesLabel_affineVar .wst 0, rfl⟩⟩
    refine isIndg_iff.mpr ⟨-1, by norm_num, ?_⟩
    rw [layerMatrix_QMat_affine, Matrix.det_fin_two]
    simp only [QMat_zero_zero, QMat_zero_one, QMat_one_zero, QMat_one_one, mul_zero, one_mul,
      zero_sub, map_neg, map_one]

/-- Non-vacuity witness for `ApproxPoly`, `IsValidPairStarts`, `IsSupportingSet`,
`IsValidCyclicPairStarts`, `IsCyclicSupportingSet`, and `IsPlanarLayer` on non-degenerate
inputs (`n = 3, 4` and `Example 3.7` over `ℚ`). -/
theorem nonvacuity_approx_and_supporting :
    (∃ g : MvPolynomial (Fin 16) (RatFunc ℚ),
      ApproxPoly (∑ i : Fin 8,
        MvPolynomial.X (⟨2 * i.val, by omega⟩ : Fin 16) *
          MvPolynomial.X (⟨2 * i.val + 1, by omega⟩ : Fin 16)) 64 g) ∧
    (∃ A S : Finset (Fin 4), A.Nonempty ∧ S.Nonempty ∧
      IsValidPairStarts 4 A ∧ IsSupportingSet 4 S) ∧
    (∃ A S : Finset (Fin 3), A.Nonempty ∧ S.Nonempty ∧
      IsValidCyclicPairStarts 3 A ∧ IsCyclicSupportingSet 3 S) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) (AffineForm ℚ (Fin 2)),
      IsPlanarLayer M ∧ M 0 1 = affineVar 0) := by
  have hchar : ringChar ℚ ≠ 2 := by
    rw [ringChar.eq_zero]
    norm_num
  refine ⟨⟨(qMatListToABP (ex37Chain (F := ℚ))).evalPoly, example_3_7_sum8 hchar⟩, ?_, ?_, ?_⟩
  · refine ⟨{0}, {2, 3}, Finset.singleton_nonempty 0, by simp, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨by decide, by decide⟩
    · refine ⟨{0}, fun a ha ↦ by
        rw [Finset.mem_singleton] at ha; subst ha; exact ⟨by decide, by decide⟩, ?_⟩
      decide
  · refine ⟨{2}, {1}, Finset.singleton_nonempty 2, Finset.singleton_nonempty 1, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨by decide, by decide⟩
    · refine ⟨{2}, fun a ha ↦ by
        rw [Finset.mem_singleton] at ha; subst ha; exact ⟨by decide, by decide⟩, ?_⟩
      decide
  · refine ⟨!![affineConst 1, affineVar 0; 0, affineConst 1], ?_, by simp⟩
    exact Or.inr rfl

end Papers.lipics_ccc_2017_20
