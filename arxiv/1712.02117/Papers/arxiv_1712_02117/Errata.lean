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

public import Papers.arxiv_1712_02117.DimensionCombinatorics
public import Papers.arxiv_1712_02117.HeatConservationLaws
public import Papers.arxiv_1712_02117.HierarchyRelations
public import Papers.arxiv_1712_02117.ProlongationInvariance
public import Papers.arxiv_1712_02117.ThirdOrderSymmetries1
public import Papers.arxiv_1712_02117.ThirdOrderSymmetries2

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample Witnesses and Sharp Repairs for Source Statement Discrepancies

Self-contained counterexample witnesses on smooth functions, point vector fields, spatial Weyl
operators, and formal jet polynomials together with sharp repaired statements for the statement and
formula discrepancies in `arXiv:1712.02117v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Conservation-law witnesses (`printed_triviality_counterexample_ptGen`,
  `not_theorem_1_1_printed_triviality`, `complSub7Idx_commuting_nonTrivial_counterexample`,
  `transformFlux_uxx_ne_uxxConservedFlux`).
* First-order generator and PDE witnesses (`ptGenFiveRaw`, `firstSymmFiveRawChar`,
  `lie_ptGen_three_six_ne_neg_ptGenFiveRaw`, `not_isInvariantJetPoly_firstSymmFiveRawChar`,
  `not_isSymmetryLB_ptGenFiveRaw`, `not_isAssociatedOp_ptGenFiveRaw_heatMassFlux`,
  `isSymmetryLB_and_isAssociatedOp_ptGen_four`, `printedSubgridPDE`, `counterexampleF1`,
  `printedSubgridPDE_counterexampleF1`, `not_isHeatSolution_counterexampleF1`,
  `pr2HeatResidual_ptGenInf_counterexampleF1_ne_zero`, `isHeatSolution_add_of_isHeatSolution`).
* Third-order recursion relations and fifth/sixth-order counts (`recOp_four_mul_seven_ne_printed`,
  `recOp_two_mul_three_mul_three_ne_printed`, `recOp_five_mul_six_mul_six_ne_printed`,
  `fifthOrder_mixedOrderDeps_ne_printed`, `sixthOrder_sameOrderDeps_ne_printed`,
  `sixthOrder_mixedOrderDeps_ne_printed`).
* Explicit characteristic witnesses and repairs (`secondSymmNineRawChar`,
  `not_isInvariantJetPoly_secondSymmNineRawChar`, `secondSymm32CharWForm`,
  `evalWForm_secondSymm32_eq_repaired_rhs`, `evalWForm_secondSymm32_ne_printed_rhs`,
  `thirdSymmRaw9Char`, `thirdSymmRaw11Char`, `thirdSymmRaw25Char`, `thirdSymmRaw29Char`,
  `thirdOrder_raw_nonInvariance_and_repaired_invariance`).

## Source correspondence

* `main.tex` (`arXiv:1712.02117v1`): Theorem 1.1 (line 195),
  Section 2.1 (lines 250, 263, 333), Section 2.3 (lines 425, 445, 459), Section 2.5 (lines
  525–527, 533, 537), Section 3.1 (line 749), Section 3.2 (lines 791, 820), Section 3.3 (lines 877,
  882, 953, 985, 1442–1445), and Section 4 (lines 1830, 1846–1848, 1854–1856).

## Formalization notes

* **Item 1 (`arXiv:1712.02117v1`, Theorem 1.1, line 195; Section 4, lines 1846–1848,
  1854–1856)**: Theorem 1.1 states that `[X, Y] = b Y` with `Y` associated to `T` makes
  `transformFlux X T` trivial, and Section 4 deduces that none of `{X_1, X_2, X_3, X_{10}, X_{12},
  X_{13}}` generates a non-trivial conserved vector from `heatMassFlux`. All six commute (`b = 0`)
  with an associated symmetry while generating non-trivial conserved vectors; the Kara–Mahomed
  repair proves instead that `Y` remains associated with `transformFlux X T`
  (`theorem_1_1_repaired`). In addition, lines 1854–1856 state that applying `(1.3)` for
  `U_{xx} ∂_U` to `heatMassFlux` yields `(-u_{xx}, u_{xxx}, u_{xxy}, u_{xxz})`, whereas
  `transformFlux` yields `-uxxConservedFlux = (u_{xx}, -u_{xxx}, -u_{xxy}, -u_{xxz})` (differing
  by an overall sign `-1`).
* **Item 2 (`arXiv:1712.02117v1`, `X_5` / `Q^1_5` at lines 250, 333, 749, 1830; `X_{14}` at
  line 263)**: `X_5 = -x ∂_z + z ∂_y` (`Q^1_5 = -x U_z + z U_y`) fails `[X_4, X_7] = -X_5`,
  diffusion invariance, and `heatMassFlux` association, whereas `-x ∂_z + z ∂_x` (`ptGen 4`,
  `recOp 4`) satisfies all three. At line 263, `f_{1,t} - f_{1,xx} - f_{1,yy} f_{1,zz} = 0` omits
  `-` before `f_{1,zz}`; `counterexampleF1` solves this equation smoothly while failing
  `IsHeatSolution` and `ptGenInf` invariance.
* **Item 3 (`arXiv:1712.02117v1`, mixed third-order relations line 425; same-order relations lines
  445, 459; Section 2.5 lines 525–527, 533, 537)**: `R_5 R_8` (printed `+R_3 R_6 R_6`, repaired
  `+R_3 R_6 R_8`), `R_3 R_4^2` (printed `+R_1 R_3 R_6`, repaired `-R_1 R_3 R_6`), `R_6 R_7^2`
  (repaired in `recOp_five_mul_six_mul_six_eq`), fifth-order parenthesization placing `2` outside
  the outer parentheses (`171 ≠ 280`), and sixth-order displays `22` / `32` in place of `2` / `3`.
* **Item 4 (`arXiv:1712.02117v1`, `Q^2_9` at line 791; `Q^2_{32}` at line 820)**: `Q^2_9` prints
  `2 t^2 U_{xz}` in place of `4 t^2 U_{xz}` (`R_1 R_3[U]`); `Q^2_{32}` is heat-invariant on the
  left-hand side, while the right-hand side omits the factor `2` on `R_3 R_9`.
* **Item 5 (`arXiv:1712.02117v1`, `Q^3_9, Q^3_{11}, Q^3_{25}, Q^3_{29}, Q^3_{92}` at lines 877,
  882, 953, 985, 1442–1445)**: single-term typographical discrepancies refuted via
  `IsInvariantJetPoly` and connected to `thirdSymm1Char` (`8, 10, 24, 28`) and `thirdSymm2Char 31`.
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff

/-! ### Shared Normal-Form and Scalar-Clearing Helpers -/

private theorem fullLiftBase_def (p : MvPolynomial (Fin 4) ℝ) :
    fullLiftBase p = MvPolynomial.rename FullJetVar.base p := by rfl
private theorem isSymmetryLB_def (X : LieBacklundOp) :
    IsSymmetryLB X = (prolongDerivLB X heatJetPoly ∈ heatDiffIdeal) := by rfl
private theorem isAssociatedModTrivial_def (X : LieBacklundOp) (T : JetFlux) :
    IsAssociatedModTrivial X T = IsTrivialJetFlux (assocAction X T) := by rfl
private theorem transformFlux_eq_neg_assoc (X : LieBacklundOp) (T : JetFlux) :
    transformFlux X T = -assocAction X T := funext fun _ ↦ (neg_neg _).symm
private theorem isAssociatedModTrivial_of_isAssociatedOp {X : LieBacklundOp} {T : JetFlux}
    (h : IsAssociatedOp X T) : IsAssociatedModTrivial X T := by
  rw [isAssociatedModTrivial_def, show assocAction X T = 0 from h]; exact isTrivialJetFlux_zero
private theorem eq_of_smul_jetPoly {d : ℝ} (hd : d ≠ 0) {P Q : JetPoly} (h : d • P = d • Q) :
    P = Q := by rw [← inv_smul_smul₀ hd P, h, inv_smul_smul₀ hd Q]
private theorem partialDir_eval_poly (p : MvPolynomial (Fin 4) ℝ) (i : Fin 4) (v : Fin 4 → ℝ) :
    partialDir i (fun w ↦ MvPolynomial.eval w p) v =
      MvPolynomial.eval v (MvPolynomial.pderiv i p) :=
  congrFun (partialDir_eval_mvPolynomial i p) v
private theorem partialDir2_eval_poly (p : MvPolynomial (Fin 4) ℝ) (i j : Fin 4) (v : Fin 4 → ℝ) :
    partialDir i (partialDir j (fun w ↦ MvPolynomial.eval w p)) v =
      MvPolynomial.eval v (MvPolynomial.pderiv i (MvPolynomial.pderiv j p)) := by
  rw [partialDir_eval_mvPolynomial j p, partialDir_eval_poly]
private theorem ne_of_evalWForm_wformCoeff {R₁ R₂ : spatialOp} {f₁ f₂ : WForm} {t : WTerm}
    (h₁ : evalWForm f₁ = R₁) (h₂ : evalWForm f₂ = R₂)
    (hne : wformCoeff t f₁ ≠ wformCoeff t f₂) : R₁ ≠ R₂ := fun heq ↦ by
  have hc := congrArg (wtermCoeffLinear t) (h₁.trans (heq.trans h₂.symm))
  rw [wtermCoeffLinear_evalWForm, wtermCoeffLinear_evalWForm] at hc
  exact hne (Int.cast_injective hc)

/-- Any spatial jet characteristic `evalJetFormDiv d f` failing `IsInvariantJetPoly` admits a
smooth diffusion solution whose image under `evalJetPoly` is not a diffusion solution. -/
theorem exists_heatSolution_not_preserved_of_not_invariant {d : ℕ} {f : WForm}
    (h : ¬ IsInvariantJetPoly (evalJetFormDiv d f)) :
    ∃ u, IsHeatSolution u ∧ ¬ IsHeatSolution (evalJetPoly (evalJetFormDiv d f) u) := by
  by_contra hall; push Not at hall; apply h; rw [← opToJetChar_evalWFormDiv]
  refine (proposition_1_1_preserves_iff_invariant (evalWFormDiv d f)).mp fun u hu ↦ ?_
  rw [← evalJetPoly_opToJetChar, opToJetChar_evalWFormDiv]; exact hall u hu

/-! ### 1. Conservation-Law Triviality Counterexamples and Kara–Mahomed Repair -/

private theorem lie_ptGen_nine_three : ⁅ptGen 9, ptGen 3⁆ = 0 := by
  have hterm : ptGenTerm (3 : Fin 13).val (9 : Fin 13).val = ((0, 0), (0, 0)) := rfl
  have hlt : (3 : Fin 13).val < (9 : Fin 13).val := by decide
  have hnotlt : ¬ (9 : Fin 13).val < (3 : Fin 13).val := by decide
  rw [lie_ptGen_eq, ptGenBracket_def]
  simp only [hnotlt, hlt, ↓reduceIte, hterm, Int.cast_zero, zero_smul, add_zero, neg_zero]

/-- Concrete point-symmetry witness on `heatMassFlux` with `Y = (ptGen 3).toLieBacklund` and
`X = (ptGen 9).toLieBacklund`: `⁅X, Y⁆ = (0 : ℝ) • Y` with `Y` associated to `T`, while
`transformFlux X T` is a non-trivial conserved vector with which `Y` stays associated. -/
theorem printed_triviality_counterexample_ptGen :
    let T : JetFlux := heatMassFlux
    let Y : LieBacklundOp := (ptGen 3).toLieBacklund
    let X : LieBacklundOp := (ptGen 9).toLieBacklund
    IsHeatConservedVec T ∧ ¬ IsTrivialJetFlux T ∧ IsSymmetryLB X ∧ IsSymmetryLB Y ∧
      IsAssociatedOp Y T ∧ IsAssociatedModTrivial Y T ∧ ⁅X, Y⁆ = (0 : ℝ) • Y ∧
      IsHeatConservedVec (transformFlux X T) ∧ ¬ IsTrivialJetFlux (transformFlux X T) ∧
      IsAssociatedOp Y (transformFlux X T) := by
  have hY : IsAssociatedOp (ptGen 3).toLieBacklund heatMassFlux := isAssociatedOp_ptGen_sub7Idx 0
  have hLie : ⁅(ptGen 9).toLieBacklund, (ptGen 3).toLieBacklund⁆ =
      (0 : ℝ) • (ptGen 3).toLieBacklund := by
    rw [← toLieBacklund_bracket, lie_ptGen_nine_three, map_zero, zero_smul]
  have hcons : IsHeatConservedVec (transformFlux (ptGen 9).toLieBacklund heatMassFlux) :=
    isHeatConservedVec_transformFlux (isSymmetryLB_ptGen 9) <| by
      rw [hasHeatMultiplier_heatMassFlux]
      exact Ideal.mul_mem_left _ _ heatJetPoly_mem_heatDiffIdeal
  exact ⟨isHeatConservedVec_heatMassFlux, not_isTrivialJetFlux_heatMassFlux,
    isSymmetryLB_ptGen 9, isSymmetryLB_ptGen 3, hY, isAssociatedModTrivial_of_isAssociatedOp hY,
    hLie, hcons, not_isTrivialJetFlux_transformFlux_ptGen_compl 3, theorem_1_1_repaired hY hLie⟩

/-- Refutation of the universal triviality claim: `⁅X, Y⁆ = b • Y` with `Y` associated to a
non-trivial conserved vector `T` does not imply `IsTrivialJetFlux (transformFlux X T)`. -/
theorem not_theorem_1_1_printed_triviality :
    ¬ ∀ (X Y : LieBacklundOp) (T : JetFlux) (b : ℝ),
      IsHeatConservedVec T → ¬ IsTrivialJetFlux T → IsSymmetryLB X → IsSymmetryLB Y →
      IsAssociatedOp Y T → IsAssociatedModTrivial Y T →
      ⁅X, Y⁆ = b • Y → IsTrivialJetFlux (transformFlux X T) := fun hall ↦ by
  obtain ⟨hT, hnT, hX, hY, haY, hamY, hLie, _, hntriv, _⟩ :=
    printed_triviality_counterexample_ptGen
  exact hntriv (hall _ _ _ 0 hT hnT hX hY haY hamY hLie)

/-- Every non-associated basis generator `complSub7Idx m` (`m : Fin 6`) commutes with an associated
symmetry `sub7Idx j` of `heatMassFlux` while generating a non-trivial conserved vector. -/
theorem complSub7Idx_commuting_nonTrivial_counterexample (m : Fin 6) :
    ∃ j : Fin 7,
      let X : LieBacklundOp := (ptGen (complSub7Idx m)).toLieBacklund
      let Y : LieBacklundOp := (ptGen (sub7Idx j)).toLieBacklund
      IsSymmetryLB X ∧ IsSymmetryLB Y ∧ IsAssociatedOp Y heatMassFlux ∧
        IsAssociatedModTrivial Y heatMassFlux ∧ ⁅X, Y⁆ = (0 : ℝ) • Y ∧
        IsHeatConservedVec (transformFlux X heatMassFlux) ∧
        ¬ IsTrivialJetFlux (transformFlux X heatMassFlux) ∧
        IsAssociatedOp Y (transformFlux X heatMassFlux) := by
  obtain ⟨j, hcomm, hY, hcons, hntriv⟩ := commuting_associated_nonTrivial_ptGen m
  have hLie : ⁅(ptGen (complSub7Idx m)).toLieBacklund, (ptGen (sub7Idx j)).toLieBacklund⁆ =
      (0 : ℝ) • (ptGen (sub7Idx j)).toLieBacklund := by
    rw [← toLieBacklund_bracket, hcomm, map_zero, zero_smul]
  exact ⟨j, isSymmetryLB_ptGen _, isSymmetryLB_ptGen _, hY,
    isAssociatedModTrivial_of_isAssociatedOp hY, hLie, hcons, hntriv, theorem_1_1_repaired hY hLie⟩

private theorem evolSymmetryLB_def (P : MvPolynomial FullJetVar ℝ) :
    evolSymmetryLB P = ⟨0, P⟩ := by rfl
private theorem fullJetU2_def (i₁ i₂ : Fin 4) :
    fullJetU2 i₁ i₂ = MvPolynomial.X (FullJetVar.uDeriv (Pi.single i₁ 1 + Pi.single i₂ 1)) := by rfl
private theorem uxxConservedFlux_zero_def : uxxConservedFlux 0 = -fullJetU2 1 1 := by rfl

/-- Applying `transformFlux` for `U_{xx} ∂_U` to `heatMassFlux` yields
`-uxxConservedFlux = (u_{xx}, -u_{xxx}, -u_{xxy}, -u_{xxz})`, which differs in sign from
`uxxConservedFlux = (-u_{xx}, u_{xxx}, u_{xxy}, u_{xxz})`, while both satisfy
`IsHeatConservedVec`. -/
theorem transformFlux_uxx_ne_uxxConservedFlux :
    transformFlux (evolSymmetryLB (fullJetU2 1 1)) heatMassFlux ≠ uxxConservedFlux ∧
      IsHeatConservedVec (transformFlux (evolSymmetryLB (fullJetU2 1 1)) heatMassFlux) ∧
      IsHeatConservedVec uxxConservedFlux := by
  have hsym : IsSymmetryLB (evolSymmetryLB (fullJetU2 1 1)) := by
    rw [evolSymmetryLB_def, fullJetU2_def]; exact isSymmetryLB_uxx
  have hcons : IsHeatConservedVec (transformFlux (evolSymmetryLB (fullJetU2 1 1)) heatMassFlux) :=
    isHeatConservedVec_transformFlux hsym
      (by
        rw [hasHeatMultiplier_heatMassFlux]
        exact Ideal.mul_mem_left _ _ heatJetPoly_mem_heatDiffIdeal)
  refine ⟨fun heq ↦ ?_, hcons, isHeatConservedVec_uxxConservedFlux⟩
  rw [transformFlux_uxx_heatMassFlux] at heq
  have h0 := congrArg (MvPolynomial.eval fun _ : FullJetVar ↦ (1 : ℝ)) (congrFun heq 0)
  rw [Pi.neg_apply, uxxConservedFlux_zero_def, neg_neg, fullJetU2_def, map_neg,
    MvPolynomial.eval_X] at h0
  linarith

/-! ### 2. First-Order Generator `-x ∂_z + z ∂_y` and Superposition PDE Witnesses -/

/-- Polynomial affine point vector field `-x ∂_z + z ∂_y` (`ξ = ![0, 0, z, -x]`, `f = 0`). -/
def ptGenFiveRaw : AffinePointVF := ⟨![0, 0, MvPolynomial.X 3, -MvPolynomial.X 1], 0⟩
/-- Spatial jet polynomial `-x U_z + z U_y` in `JetPoly`. -/
def firstSymmFiveRawChar : JetPoly := -jetX * jetDeriv 0 0 1 + jetZ * jetDeriv 0 1 0

private def wformFirstSymmFiveRaw : WForm := [(⟨0,0,0,1,0,1,0⟩, 1), (⟨0,1,0,0,0,0,1⟩, -1)]
private theorem evalJetFormDiv_firstSymmFiveRaw :
    evalJetFormDiv 1 wformFirstSymmFiveRaw = firstSymmFiveRawChar := by
  refine evalJetFormDiv_eq_of_smul one_ne_zero ?_
  simp only [wformFirstSymmFiveRaw, evalJetForm_cons, evalJetForm_nil, jetTerm_def]
  norm_num [firstSymmFiveRawChar, Algebra.smul_def, map_neg, map_one, map_ofNat]; ring

/-- `⁅ptGen 3, ptGen 6⁆` does not equal `-ptGenFiveRaw` (`⁅ptGen 3, ptGen 6⁆ = -ptGen 4`). -/
theorem lie_ptGen_three_six_ne_neg_ptGenFiveRaw : ⁅ptGen 3, ptGen 6⁆ ≠ -ptGenFiveRaw := by
  rw [lie_ptGen_4_7]; intro h
  have hξ := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) (congrFun (congrArg AffinePointVF.ξ h) 1)
  simp only [AffinePointVF.neg_ξ, ptGen_def, ptGenFiveRaw] at hξ; norm_num at hξ
/-- `firstSymmFiveRawChar = -x U_z + z U_y` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_firstSymmFiveRawChar :
    ¬ IsInvariantJetPoly firstSymmFiveRawChar := by
  rw [← evalJetFormDiv_firstSymmFiveRaw]
  exact not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero one_ne_zero
    (t := ⟨0,0,0,0,1,0,1⟩) (by decide)

private theorem wformRec_four_eq : wformRec 4 = [(⟨0,0,0,1,1,0,0⟩, 1), (⟨0,1,0,0,0,0,1⟩, -1)] := by
  rfl
/-- Explicit `JetPoly` formula `-x U_z + z U_x` for `opToJetChar (recOp 4)`. -/
theorem opToJetChar_recOp_four_eq :
    opToJetChar (recOp 4) = -jetX * jetDeriv 0 0 1 + jetZ * jetDeriv 1 0 0 := by
  rw [← evalWForm_wformRec 4, opToJetChar_evalWForm, wformRec_four_eq]
  simp only [evalJetForm_cons, evalJetForm_nil, jetTerm_def]
  norm_num [Algebra.smul_def, map_neg, map_one]; ring
/-- The repaired `(x, z)`-rotation characteristic `opToJetChar (recOp 4)` is heat-invariant. -/
theorem isInvariantJetPoly_opToJetChar_recOp_four : IsInvariantJetPoly (opToJetChar (recOp 4)) :=
  isInvariantJetPoly_opToJetChar_of_mem_recOpSubalgebra (Algebra.subset_adjoin ⟨4, rfl⟩)

private def yzHeatPoly : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2 * MvPolynomial.X 3
private def yzHeatSol (v : Fin 4 → ℝ) : ℝ := MvPolynomial.eval v yzHeatPoly
private theorem yzHeatSol_eq : yzHeatSol = fun w ↦ MvPolynomial.eval w yzHeatPoly := by rfl
private theorem contDiff_yzHeatSol : ContDiff ℝ ∞ yzHeatSol := contDiff_mvPolynomial_eval yzHeatPoly
private theorem isHeatSol_yzHeatSol : IsHeatSol yzHeatSol := fun v ↦ by
  change partialDir 0 yzHeatSol v - (partialDir 1 (partialDir 1 yzHeatSol) v +
    partialDir 2 (partialDir 2 yzHeatSol) v + partialDir 3 (partialDir 3 yzHeatSol) v) = 0
  rw [yzHeatSol_eq, partialDir_eval_poly, partialDir2_eval_poly, partialDir2_eval_poly,
    partialDir2_eval_poly]; simp [yzHeatPoly]
private theorem prolongDerivLB_ptGenFiveRaw_heatJetPoly :
    prolongDerivLB ptGenFiveRaw.toLieBacklund heatJetPoly =
      2 * fullJetU2 2 3 - 2 * fullJetU2 3 1 := by
  change prolongDeriv ptGenFiveRaw heatJetPoly = _
  rw [prolongDeriv_heatJetPoly, pr2PolyApply_heatJetPoly]; refine MvPolynomial.funext fun f ↦ ?_
  have hlb (p : MvPolynomial (Fin 4) ℝ) :
      MvPolynomial.eval f (fullLiftBase p) = MvPolynomial.eval (f ∘ FullJetVar.base) p := by
    rw [fullLiftBase_def, MvPolynomial.eval_rename]
  simp only [pr1PolyCoeff_eq, pr2PolyCoeff_eq, ptGenFiveRaw, Fin.sum_univ_four, map_sub, map_add,
    map_mul, hlb]; simp; ring
private theorem fullEvalJet_yzHeatSol_prolong_ptGenFiveRaw :
    fullEvalJet yzHeatSol 0 (prolongDerivLB ptGenFiveRaw.toLieBacklund heatJetPoly) = 2 := by
  have hu2 : ContDiff ℝ 2 yzHeatSol := contDiff_yzHeatSol.of_le (by simp)
  have h2 : fullEvalJet yzHeatSol 0 (2 : MvPolynomial FullJetVar ℝ) = 2 := map_ofNat _ 2
  rw [prolongDerivLB_ptGenFiveRaw_heatJetPoly, fullEvalJet_sub, fullEvalJet_mul, fullEvalJet_mul,
    h2, fullEvalJet_jetU2 hu2 0 2 3, fullEvalJet_jetU2 hu2 0 3 1, yzHeatSol_eq,
    partialDir2_eval_poly, partialDir2_eval_poly]; simp [yzHeatPoly]

/-- `ptGenFiveRaw = -x ∂_z + z ∂_y` is not a Lie–Bäcklund symmetry of the diffusion equation. -/
theorem not_isSymmetryLB_ptGenFiveRaw : ¬ IsSymmetryLB ptGenFiveRaw.toLieBacklund := by
  rw [isSymmetryLB_def]; intro hmem
  have h0 := fullEvalJet_eq_zero_of_mem_heatDiffIdeal hmem contDiff_yzHeatSol isHeatSol_yzHeatSol 0
  rw [fullEvalJet_yzHeatSol_prolong_ptGenFiveRaw] at h0; norm_num at h0
/-- Transforming `heatMassFlux` by `ptGenFiveRaw` does not yield a conserved vector. -/
theorem not_isHeatConservedVec_transformFlux_ptGenFiveRaw :
    ¬ IsHeatConservedVec (transformFlux ptGenFiveRaw.toLieBacklund heatMassFlux) := fun hcons ↦ by
  have h0 := hcons yzHeatSol contDiff_yzHeatSol isHeatSol_yzHeatSol 0
  have hdiv : (∑ j : Fin 4, fullTotalDeriv j (ptGenFiveRaw.toLieBacklund.ξ j)) = 0 := by
    rw [Fin.sum_univ_four]; simp [ptGenFiveRaw, fullLiftBase_def]
  have hm : totalDiv heatMassFlux = -heatJetPoly := by
    have h := hasHeatMultiplier_heatMassFlux
    change totalDiv heatMassFlux = (-1) * heatJetPoly at h; simpa using h
  rw [totalDiv_transformFlux, hdiv, zero_mul, add_zero, hm, map_neg, neg_neg,
    fullEvalJet_yzHeatSol_prolong_ptGenFiveRaw] at h0; norm_num at h0
/-- `ptGenFiveRaw` is not associated with `heatMassFlux` modulo trivial conserved vectors. -/
theorem not_isAssociatedModTrivial_ptGenFiveRaw_heatMassFlux :
    ¬ IsAssociatedModTrivial ptGenFiveRaw.toLieBacklund heatMassFlux := by
  rw [isAssociatedModTrivial_def]; intro htriv
  exact not_isHeatConservedVec_transformFlux_ptGenFiveRaw <| transformFlux_eq_neg_assoc _ _ ▸
    isHeatConservedVec_of_isTrivialJetFlux (isTrivialJetFlux_neg htriv)
/-- `ptGenFiveRaw` fails `IsAssociatedOp` with `heatMassFlux`. -/
theorem not_isAssociatedOp_ptGenFiveRaw_heatMassFlux :
    ¬ IsAssociatedOp ptGenFiveRaw.toLieBacklund heatMassFlux := fun h ↦
  not_isAssociatedModTrivial_ptGenFiveRaw_heatMassFlux (isAssociatedModTrivial_of_isAssociatedOp h)
/-- Repaired `(x, z)`-rotation `ptGen 4` is a symmetry and associated with `heatMassFlux`. -/
theorem isSymmetryLB_and_isAssociatedOp_ptGen_four :
    IsSymmetryLB (ptGen 4).toLieBacklund ∧ IsAssociatedOp (ptGen 4).toLieBacklund heatMassFlux :=
  ⟨isSymmetryLB_ptGen 4, isAssociatedOp_ptGen_sub7Idx 1⟩

/-- Smooth nonlinear PDE `f_t - f_{xx} - f_{yy} * f_{zz} = 0` omitting `-` before `f_{zz}`. -/
def printedSubgridPDE (f : (Fin 4 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ v, partialDir 0 f v - partialDir 1 (partialDir 1 f) v -
    partialDir 2 (partialDir 2 f) v * partialDir 3 (partialDir 3 f) v = 0
/-- Smooth polynomial witness `9 t + (3 / 2) y^2 + (3 / 2) z^2` on `Fin 4 → ℝ`. -/
def counterexampleF1 (v : Fin 4 → ℝ) : ℝ :=
  9 * v 0 + (3 / 2 : ℝ) * (v 2) ^ 2 + (3 / 2 : ℝ) * (v 3) ^ 2

private def counterexampleF1Poly : MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.C 9 * MvPolynomial.X 0 +
    MvPolynomial.C (3 / 2 : ℝ) * (MvPolynomial.X 2 * MvPolynomial.X 2) +
    MvPolynomial.C (3 / 2 : ℝ) * (MvPolynomial.X 3 * MvPolynomial.X 3)
private theorem counterexampleF1_eq_eval :
    counterexampleF1 = fun v ↦ MvPolynomial.eval v counterexampleF1Poly := by
  ext v; simp [counterexampleF1, counterexampleF1Poly, sq]
/-- Smoothness (`ContDiff ℝ ∞`) of `counterexampleF1`. -/
theorem contDiff_counterexampleF1 : ContDiff ℝ ∞ counterexampleF1 := by
  rw [counterexampleF1_eq_eval]; exact contDiff_mvPolynomial_eval counterexampleF1Poly
private theorem counterexampleF1_partials (v : Fin 4 → ℝ) :
    partialDir 0 counterexampleF1 v = 9 ∧ partialDir 1 (partialDir 1 counterexampleF1) v = 0 ∧
      partialDir 2 (partialDir 2 counterexampleF1) v = 3 ∧
      partialDir 3 (partialDir 3 counterexampleF1) v = 3 := by
  rw [counterexampleF1_eq_eval, partialDir_eval_poly, partialDir2_eval_poly, partialDir2_eval_poly,
    partialDir2_eval_poly]; simp [counterexampleF1Poly]; norm_num

/-- `counterexampleF1` satisfies `printedSubgridPDE` globally. -/
theorem printedSubgridPDE_counterexampleF1 : printedSubgridPDE counterexampleF1 := by
  refine ⟨contDiff_counterexampleF1, fun v ↦ ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := counterexampleF1_partials v; rw [h0, h1, h2, h3]; norm_num
/-- Despite satisfying `printedSubgridPDE`, `counterexampleF1` fails `IsHeatSolution`. -/
theorem not_isHeatSolution_counterexampleF1 : ¬ IsHeatSolution counterexampleF1 := by
  rw [isHeatSolution_iff]; rintro ⟨_, hsol⟩
  obtain ⟨h0, h1, h2, h3⟩ := counterexampleF1_partials 0
  have h := hsol 0; rw [h0, h1, h2, h3] at h; norm_num at h
/-- Superposition witness: `0` solves the diffusion equation, while `0 + counterexampleF1` fails. -/
theorem not_isHeatSolution_zero_add_counterexampleF1 :
    IsHeatSolution 0 ∧ ¬ IsHeatSolution (0 + counterexampleF1) :=
  ⟨⟨contDiff_const, evalWeylOp_zero_right heatOp⟩,
    by rw [zero_add]; exact not_isHeatSolution_counterexampleF1⟩
/-- The second prolongation of `ptGenInf counterexampleF1` fails to annihilate the diffusion
residual along `u = 0` (contrasting with `ptGenInf_invariance` when `IsHeatSolAt f` holds). -/
theorem pr2HeatResidual_ptGenInf_counterexampleF1_ne_zero :
    pr2HeatResidual (ptGenInf counterexampleF1 contDiff_counterexampleF1) 0 0 ≠
      0 := by
  rw [pr2HeatResidual_ptGenInf]; obtain ⟨h0, h1, h2, h3⟩ := counterexampleF1_partials 0
  change partialDir 0 counterexampleF1 0 - (partialDir 1 (partialDir 1 counterexampleF1) 0 +
    partialDir 2 (partialDir 2 counterexampleF1) 0 +
    partialDir 3 (partialDir 3 counterexampleF1) 0) ≠ 0
  rw [h0, h1, h2, h3]; norm_num
/-- Repaired superposition principle: the sum of two `IsHeatSolution` functions is a solution. -/
theorem isHeatSolution_add_of_isHeatSolution {u f : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) (hf : IsHeatSolution f) : IsHeatSolution (u + f) := by
  rw [isHeatSolution_def] at hu hf ⊢
  exact ⟨hu.1.add hf.1, by rw [evalWeylOp_add_right heatOp hu.1 hf.1, hu.2, hf.2, add_zero]⟩

/-! ### 3. Third-Order Recursion Relations and Fifth/Sixth-Order Dependency Counts -/

private def wProd3 (i j k : Fin 9) : WForm :=
  wformMul (wformMul (wformRec i) (wformRec j)) (wformRec k)
private theorem evalWForm_wProd3 (i j k : Fin 9) :
    evalWForm (wProd3 i j k) = recOp i * recOp j * recOp k := by
  simp only [wProd3, evalWForm_mul, evalWForm_wformRec]

/-- `recOp 4 * recOp 7` differs from `-(recOp 0 * recOp 7 * recOp 8) + recOp 2 * recOp 5 * recOp 5`
(`recOp_four_mul_seven_eq`). -/
theorem recOp_four_mul_seven_ne_printed :
    recOp 4 * recOp 7 ≠ -(recOp 0 * recOp 7 * recOp 8) + recOp 2 * recOp 5 * recOp 5 :=
  ne_of_evalWForm_wformCoeff (f₁ := wformMul (wformRec 4) (wformRec 7))
    (f₂ := wformAdd (wformSmul (-1) (wProd3 0 7 8)) (wProd3 2 5 5)) (t := ⟨0,0,0,1,1,1,0⟩)
    (by simp only [evalWForm_mul, evalWForm_wformRec])
    (by simp only [evalWForm_add, evalWForm_smul, evalWForm_wProd3, Int.cast_neg, Int.cast_one,
          neg_one_smul]) (by decide)
/-- `recOp 2 * recOp 3 * recOp 3` does not end with `+ recOp 0 * recOp 2 * recOp 5`
(`recOp_two_mul_three_mul_three_eq`). -/
theorem recOp_two_mul_three_mul_three_ne_printed :
    recOp 2 * recOp 3 * recOp 3 ≠ recOp 1 * recOp 3 * recOp 4 + recOp 1 * recOp 1 * recOp 8 -
      recOp 1 * recOp 2 * recOp 7 - recOp 0 * recOp 3 * recOp 6 + recOp 0 * recOp 0 * recOp 8 +
      recOp 0 * recOp 2 * recOp 5 := by
  rw [recOp_two_mul_three_mul_three_eq]; intro h
  have hneg : -(recOp 0 * recOp 2 * recOp 5) = recOp 0 * recOp 2 * recOp 5 :=
    add_left_cancel (by simpa only [sub_eq_add_neg] using h)
  have h2 : (2 : ℝ) • (recOp 0 * recOp 2 * recOp 5) = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_neg_eq.mpr hneg
  exact ne_of_evalWForm_wformCoeff (f₁ := wformSmul 2 (wProd3 0 2 5)) (f₂ := [])
    (t := ⟨0,1,0,1,1,0,0⟩)
    (by simp only [evalWForm_smul, evalWForm_wProd3, Int.cast_ofNat]) evalWForm_nil (by decide) h2
/-- `recOp 5 * recOp 6 * recOp 6` differs from the expression with `-` signs on
`recOp 0 * recOp 8 * recOp 8` and `recOp 0 * recOp 7 * recOp 7` and final factor `recOp 8`. -/
theorem recOp_five_mul_six_mul_six_ne_printed :
    recOp 5 * recOp 6 * recOp 6 ≠ recOp 4 * recOp 6 * recOp 7 - recOp 0 * recOp 8 * recOp 8 -
      recOp 2 * recOp 5 * recOp 8 - recOp 3 * recOp 6 * recOp 8 - recOp 0 * recOp 7 * recOp 7 -
      recOp 1 * recOp 5 * recOp 8 :=
  ne_of_evalWForm_wformCoeff (f₁ := wProd3 5 6 6)
    (f₂ := wformSub (wformSub (wformSub (wformSub (wformSub (wProd3 4 6 7) (wProd3 0 8 8))
      (wProd3 2 5 8)) (wProd3 3 6 8)) (wProd3 0 7 7)) (wProd3 1 5 8))
    (t := ⟨0,1,0,0,0,0,2⟩) (evalWForm_wProd3 5 6 6)
    (by simp only [evalWForm_sub, evalWForm_wProd3]) (by decide)

/-- Fifth-order mixed-order count discrepancy: placing `2` outside the outer parentheses yields
`171 ≠ 280`. -/
theorem fifthOrder_mixedOrderDeps_ne_printed :
    (3 : ℤ) * (Nat.choose (9 + 3 - 1) 3 : ℤ) -
      2 * (45 + (9 - 1) + 9 + 9 + 2 * (45 - (9 + 8)) + (45 - (9 + 1))) ≠ 280 := by decide
/-- Repaired fifth-order mixed-order count with `2` multiplying only `(45 + (9 - 1))`, matching
`mixedOrderDeps_eq`. -/
theorem fifthOrder_mixedOrderDeps_repaired_eq :
    (3 : ℤ) * (Nat.choose (9 + 3 - 1) 3 : ℤ) -
        (2 * (45 + (9 - 1)) + 9 + 9 + 2 * (45 - (9 + 8)) + (45 - (9 + 1))) = 280 ∧
      3 * ((4 + 7).choose (4 - 1) : ℤ) - 5 * (4 + 6).choose (4 - 2) +
        (4 + 5).choose (4 - 3) + (4 + 4).choose (4 - 4) = 280 := by
  refine ⟨by decide, ?_⟩
  rw [(mixedOrderDeps_eq 4 (by decide)).1]; exact mixedOrderDeps_small_values.2.2.2.2.2.2.1

/-- Sixth-order same-order count discrepancy: `(22 : ℤ) * Nat.choose (9 + 4 - 1) 4 - 45 ≠ 945`. -/
theorem sixthOrder_sameOrderDeps_ne_printed :
    (22 : ℤ) * (Nat.choose (9 + 4 - 1) 4 : ℤ) - 45 ≠ 945 := by decide
/-- Repaired sixth-order same-order count with leading factor `2`, matching `sameOrderDeps_eq`. -/
theorem sixthOrder_sameOrderDeps_repaired_eq :
    (2 : ℤ) * (Nat.choose (9 + 4 - 1) 4 : ℤ) - 45 = 945 ∧
      2 * ((6 + 6).choose (6 - 2) : ℤ) - (6 + 4).choose (6 - 4) = 945 :=
  ⟨by decide, sameOrderDeps_values.2.2.2.2.2.2.2.2.2⟩
/-- Sixth-order mixed-order count discrepancy: leading factor `32` does not yield `714`. -/
theorem sixthOrder_mixedOrderDeps_ne_printed :
    (32 : ℤ) * (Nat.choose (9 + 4 - 1) 4 : ℤ) - (2 * (165 + (45 - 9)) + 45 + (45 - 1) +
      2 * (165 - (45 + (45 - 9))) + 165 - (45 + (9 - 1))) ≠ 714 := by decide
/-- Repaired sixth-order mixed-order count with leading factor `3`, matching `mixedOrderDeps_eq`. -/
theorem sixthOrder_mixedOrderDeps_repaired_eq :
    (3 : ℤ) * (Nat.choose (9 + 4 - 1) 4 : ℤ) - (2 * (165 + (45 - 9)) + 45 + (45 - 1) +
        2 * (165 - (45 + (45 - 9))) + 165 - (45 + (9 - 1))) = 714 ∧
      3 * ((5 + 7).choose (5 - 1) : ℤ) - 5 * (5 + 6).choose (5 - 2) +
        (5 + 5).choose (5 - 3) + (5 + 4).choose (5 - 4) = 714 := by
  refine ⟨by decide, ?_⟩
  rw [(mixedOrderDeps_eq 5 (by decide)).1]; exact mixedOrderDeps_small_values.2.2.2.2.2.2.2.2.1

/-! ### 4. Second-Order Explicit Characteristic Witnesses and Repairs -/

/-- Normal-form `WForm` for `2 t^2 ∂_x ∂_z + 2 t z ∂_x + 2 t x ∂_z + x z`. -/
def secondSymmNineRawWForm : WForm :=
  [(⟨0,1,0,1,0,0,0⟩, 1), (⟨1,0,0,1,1,0,0⟩, 2), (⟨1,1,0,0,0,0,1⟩, 2), (⟨2,0,0,0,1,0,1⟩, 2)]
/-- Spatial jet polynomial `2 t^2 U_{xz} + 2 t z U_x + x (2 t U_z + z U)`. -/
def secondSymmNineRawChar : JetPoly := evalJetForm secondSymmNineRawWForm
/-- Explicit `JetPoly` polynomial expansion of `secondSymmNineRawChar`. -/
theorem secondSymmNineRawChar_eq : secondSymmNineRawChar =
    2 * jetT ^ 2 * jetDeriv 1 0 1 + 2 * jetT * jetZ * jetDeriv 1 0 0 +
      jetX * (2 * jetT * jetDeriv 0 0 1 + jetZ * jetDeriv 0 0 0) := by
  simp only [secondSymmNineRawChar, secondSymmNineRawWForm, evalJetForm_cons, evalJetForm_nil,
    jetTerm_def]; norm_num [Algebra.smul_def, map_one, map_ofNat]; ring
/-- `secondSymmNineRawChar` with leading coefficient `2 t^2 U_{xz}` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_secondSymmNineRawChar :
    ¬ IsInvariantJetPoly secondSymmNineRawChar := by
  have hdiv : evalJetFormDiv 1 secondSymmNineRawWForm = secondSymmNineRawChar := by
    rw [evalJetFormDiv_def, Nat.cast_one, inv_one, one_smul]; rfl
  rw [← hdiv]
  exact not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero one_ne_zero
    (t := ⟨1,0,0,0,1,0,1⟩) (by decide)

private theorem wformMul_rec_zero_two : wformMul (wformRec 0) (wformRec 2) =
    [(⟨0,1,0,1,0,0,0⟩, 1), (⟨1,0,0,1,1,0,0⟩, 2), (⟨1,1,0,0,0,0,1⟩, 2),
     (⟨2,0,0,0,1,0,1⟩, 4)] := by decide
/-- Explicit `JetPoly` expansion `4 t^2 U_{xz} + 2 t z U_x + 2 t x U_z + x z U` of
`opToJetChar (recOp 0 * recOp 2)`. -/
theorem opToJetChar_recOp_zero_mul_two_eq : opToJetChar (recOp 0 * recOp 2) =
    4 * jetT ^ 2 * jetDeriv 1 0 1 + 2 * jetT * jetZ * jetDeriv 1 0 0 +
      2 * jetT * jetX * jetDeriv 0 0 1 + jetX * jetZ * jetDeriv 0 0 0 := by
  rw [← evalWForm_wformRec 0, ← evalWForm_wformRec 2, ← evalWForm_mul, opToJetChar_evalWForm,
    wformMul_rec_zero_two]
  simp only [evalJetForm_cons, evalJetForm_nil, jetTerm_def]
  norm_num [Algebra.smul_def, map_one, map_ofNat]; ring
/-- The repaired product characteristic `opToJetChar (recOp 0 * recOp 2)` is heat-invariant. -/
theorem isInvariantJetPoly_opToJetChar_recOp_zero_mul_two :
    IsInvariantJetPoly (opToJetChar (recOp 0 * recOp 2)) :=
  isInvariantJetPoly_opToJetChar_of_mem_recOpSubalgebra
    (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨0, rfl⟩) (Algebra.subset_adjoin ⟨2, rfl⟩))
/-- `secondSymmNineRawChar` is distinct from `opToJetChar (recOp 0 * recOp 2)`. -/
theorem secondSymmNineRawChar_ne_recOp : secondSymmNineRawChar ≠ opToJetChar (recOp 0 * recOp 2) :=
  fun heq ↦ not_isInvariantJetPoly_secondSymmNineRawChar
    (heq ▸ isInvariantJetPoly_opToJetChar_recOp_zero_mul_two)

/-- Canonical `WForm` for `(z^2 - x^2) ∂_y^2 + (x^2 + y^2 + 4 t) ∂_z^2 + 2 x y ∂_x ∂_y -
2 x z ∂_x ∂_z + (z^2 - y^2) ∂_x^2 - 2 y z ∂_y ∂_z`. -/
def secondSymm32CharWForm : WForm :=
  [(⟨0,0,0,2,0,2,0⟩, 1), (⟨0,0,0,2,2,0,0⟩, 1), (⟨0,0,1,1,0,1,1⟩, -2), (⟨0,0,2,0,0,0,2⟩, 1),
   (⟨0,0,2,0,2,0,0⟩, -1), (⟨0,1,0,1,1,0,1⟩, -2), (⟨0,1,1,0,1,1,0⟩, 2), (⟨0,2,0,0,0,0,2⟩, 1),
   (⟨0,2,0,0,0,2,0⟩, -1), (⟨1,0,0,0,0,0,2⟩, 4)]
/-- Explicit `JetPoly` formula matching `evalJetForm secondSymm32CharWForm`. -/
theorem evalJetForm_secondSymm32CharWForm : evalJetForm secondSymm32CharWForm =
    jetDeriv 0 2 0 * (jetZ ^ 2 - jetX ^ 2) + jetDeriv 0 0 2 * (jetX ^ 2 + jetY ^ 2 + 4 * jetT) +
      2 * jetX * jetY * jetDeriv 1 1 0 - 2 * jetX * jetZ * jetDeriv 1 0 1 +
      jetDeriv 2 0 0 * (jetZ ^ 2 - jetY ^ 2) - 2 * jetY * jetZ * jetDeriv 0 1 1 := by
  simp only [secondSymm32CharWForm, evalJetForm_cons, evalJetForm_nil, jetTerm_def]
  norm_num [Algebra.smul_def, map_neg, map_one, map_ofNat]; ring
/-- `evalJetForm secondSymm32CharWForm` satisfies `IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_secondSymm32Char :
    IsInvariantJetPoly (evalJetForm secondSymm32CharWForm) :=
  isInvariantJetPoly_evalJetForm_of_heatComm (by decide)

private theorem secondSymm32CharWForm_eq_repaired_wform : secondSymm32CharWForm =
    wformAdd (wformAdd (wformSub (wformSmul 2 (wformMul (wformRec 2) (wformRec 8)))
      (wformMul (wformRec 3) (wformRec 3))) (wformMul (wformRec 6) (wformRec 6)))
      (wformMul (wformRec 4) (wformRec 4)) := by decide
/-- Repaired recursion-operator decomposition of `evalWForm secondSymm32CharWForm`. -/
theorem evalWForm_secondSymm32_eq_repaired_rhs : evalWForm secondSymm32CharWForm =
    2 • (recOp 2 * recOp 8) - recOp 3 * recOp 3 + recOp 6 * recOp 6 + recOp 4 * recOp 4 := by
  have h := congrArg evalWForm secondSymm32CharWForm_eq_repaired_wform
  simp only [evalWForm_add, evalWForm_sub, evalWForm_smul, evalWForm_mul, evalWForm_wformRec,
    Int.cast_ofNat] at h; rw [h, two_smul, two_smul]
/-- Without factor `2` on `recOp 2 * recOp 8`, the sum differs from `secondSymm32CharWForm`. -/
theorem evalWForm_secondSymm32_ne_printed_rhs : evalWForm secondSymm32CharWForm ≠
    recOp 2 * recOp 8 - recOp 3 * recOp 3 + recOp 6 * recOp 6 + recOp 4 * recOp 4 :=
  ne_of_evalWForm_wformCoeff (f₁ := secondSymm32CharWForm)
    (f₂ := wformAdd (wformAdd (wformSub (wformMul (wformRec 2) (wformRec 8))
      (wformMul (wformRec 3) (wformRec 3))) (wformMul (wformRec 6) (wformRec 6)))
      (wformMul (wformRec 4) (wformRec 4)))
    (t := ⟨0,0,0,1,0,0,1⟩) rfl
    (by simp only [evalWForm_add, evalWForm_sub, evalWForm_mul, evalWForm_wformRec]) (by decide)

/-! ### 5. Third-Order Explicit Characteristic Witnesses and Single-Term Repairs -/

/-- Unrepaired `WForm` numerator (denom `2`) with `(⟨2,0,1,0,2,0,0⟩, -8)` (`-4 t^2 y U_{xx}`). -/
def wformThirdSymmRaw9 : WForm :=
  [(⟨0,0,1,2,0,0,0⟩, 1), (⟨0,2,1,0,0,0,0⟩, -1), (⟨1,0,0,2,0,1,0⟩, 2), (⟨1,0,1,1,0,0,1⟩, 4),
   (⟨1,1,1,0,1,0,0⟩, -4), (⟨1,2,0,0,0,1,0⟩, -2), (⟨2,0,0,1,0,1,1⟩, 8), (⟨2,0,1,0,0,0,2⟩, 4),
   (⟨2,0,1,0,2,0,0⟩, -8), (⟨2,1,0,0,1,1,0⟩, -8), (⟨3,0,0,0,0,1,2⟩, 8), (⟨3,0,0,0,2,1,0⟩, -8)]
/-- Unrepaired `WForm` numerator (denom `1`) with `(⟨2,0,1,0,2,1,0⟩, 4)` (`4 t^2 y U_{xxy}`). -/
def wformThirdSymmRaw11 : WForm :=
  [(⟨0,0,1,1,0,0,0⟩, 1), (⟨0,2,0,1,0,1,0⟩, -1), (⟨0,2,1,0,0,0,1⟩, 1), (⟨1,0,1,0,0,0,1⟩, 4),
   (⟨1,1,0,1,1,1,0⟩, -4), (⟨1,1,1,0,1,0,1⟩, 4), (⟨2,0,0,0,0,1,1⟩, 4), (⟨2,0,0,1,2,1,0⟩, -4),
   (⟨2,0,1,0,2,1,0⟩, 4)]
/-- Unrepaired `WForm` numerator (denom `12`) with `(±9)` on `(3 / 4) (x y z U_z - x z^2 U_y)`. -/
def wformThirdSymmRaw25 : WForm :=
  [(⟨0,0,3,0,1,0,0⟩, 2), (⟨0,1,0,2,0,1,0⟩, -9), (⟨0,1,1,1,0,0,1⟩, 9), (⟨0,1,2,0,0,1,0⟩, -2),
   (⟨0,2,1,0,1,0,0⟩, -6), (⟨0,3,0,0,0,1,0⟩, 6), (⟨1,0,0,2,1,1,0⟩, -32), (⟨1,0,1,1,1,0,1⟩, 32),
   (⟨1,0,2,0,1,1,0⟩, 8), (⟨1,1,0,1,0,1,1⟩, -32), (⟨1,1,1,0,0,0,2⟩, 32), (⟨1,1,1,0,0,2,0⟩, -8),
   (⟨1,1,1,0,2,0,0⟩, -24), (⟨1,2,0,0,1,1,0⟩, 24), (⟨2,0,0,1,1,1,1⟩, -64), (⟨2,0,1,0,1,0,2⟩, 64),
   (⟨2,0,1,0,1,2,0⟩, 8), (⟨2,0,1,0,3,0,0⟩, -24), (⟨2,1,0,0,0,3,0⟩, -8), (⟨2,1,0,0,2,1,0⟩, 24)]
/-- Unrepaired `WForm` numerator (denom `2`) with `(⟨0,0,1,2,1,0,0⟩, 3)` (`(3 / 2) y z^2 U_x`). -/
def wformThirdSymmRaw29 : WForm :=
  [(⟨0,0,1,2,1,0,0⟩, 3), (⟨0,1,0,2,0,1,0⟩, -3), (⟨0,1,1,1,0,0,1⟩, 2), (⟨0,2,1,0,1,0,0⟩, -1),
   (⟨0,3,0,0,0,1,0⟩, 1), (⟨1,0,0,2,1,1,0⟩, -4), (⟨1,0,1,1,1,0,1⟩, 8), (⟨1,1,0,1,0,1,1⟩, -8),
   (⟨1,1,1,0,0,0,2⟩, 4), (⟨1,1,1,0,2,0,0⟩, -4), (⟨1,2,0,0,1,1,0⟩, 4), (⟨2,0,0,1,1,1,1⟩, -8),
   (⟨2,0,1,0,1,0,2⟩, 12), (⟨2,0,1,0,3,0,0⟩, -4), (⟨2,1,0,0,0,1,2⟩, -4), (⟨2,1,0,0,2,1,0⟩, 4)]

/-- Unrepaired third-order jet polynomial `evalJetFormDiv 2 wformThirdSymmRaw9`. -/
def thirdSymmRaw9Char : JetPoly := evalJetFormDiv 2 wformThirdSymmRaw9
/-- Unrepaired third-order jet polynomial `evalJetFormDiv 1 wformThirdSymmRaw11`. -/
def thirdSymmRaw11Char : JetPoly := evalJetFormDiv 1 wformThirdSymmRaw11
/-- Unrepaired third-order jet polynomial `evalJetFormDiv 12 wformThirdSymmRaw25`. -/
def thirdSymmRaw25Char : JetPoly := evalJetFormDiv 12 wformThirdSymmRaw25
/-- Unrepaired third-order jet polynomial `evalJetFormDiv 2 wformThirdSymmRaw29`. -/
def thirdSymmRaw29Char : JetPoly := evalJetFormDiv 2 wformThirdSymmRaw29

/-- Explicit `JetPoly` expansion of `thirdSymmRaw9Char`. -/
theorem thirdSymmRaw9Char_eq : thirdSymmRaw9Char =
    4 * jetT ^ 3 * (jetDeriv 0 1 2 - jetDeriv 2 1 0) -
      4 * jetT ^ 2 * (jetX * jetDeriv 1 1 0 + jetY * jetDeriv 2 0 0) +
      2 * jetT ^ 2 * jetY * jetDeriv 0 0 2 + 4 * jetT ^ 2 * jetZ * jetDeriv 0 1 1 -
      jetT * jetX ^ 2 * jetDeriv 0 1 0 - 2 * jetT * jetX * jetY * jetDeriv 1 0 0 +
      2 * jetT * jetY * jetZ * jetDeriv 0 0 1 + jetT * jetZ ^ 2 * jetDeriv 0 1 0 +
      (1 / 2 : ℝ) • ((jetY * jetZ ^ 2 - jetX ^ 2 * jetY) * jetDeriv 0 0 0) := by
  refine evalJetFormDiv_eq_of_smul (by decide : (2 : ℕ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul, wformThirdSymmRaw9, evalJetForm_cons, evalJetForm_nil,
    jetTerm_def]; norm_num [Algebra.smul_def, map_neg, map_one, map_ofNat]; ring
/-- Explicit `JetPoly` expansion of `thirdSymmRaw11Char`. -/
theorem thirdSymmRaw11Char_eq : thirdSymmRaw11Char =
    4 * jetT ^ 2 * jetY * jetDeriv 2 1 0 - 4 * jetT ^ 2 * jetZ * jetDeriv 2 1 0 +
      4 * jetT * jetX * jetY * jetDeriv 1 0 1 - 4 * jetT * jetX * jetZ * jetDeriv 1 1 0 +
      jetX ^ 2 * jetY * jetDeriv 0 0 1 - jetX ^ 2 * jetZ * jetDeriv 0 1 0 +
      jetY * jetZ * jetDeriv 0 0 0 + 4 * jetT ^ 2 * jetDeriv 0 1 1 +
      4 * jetT * jetY * jetDeriv 0 0 1 := by
  refine evalJetFormDiv_eq_of_smul one_ne_zero ?_
  simp only [wformThirdSymmRaw11, evalJetForm_cons, evalJetForm_nil, jetTerm_def]
  norm_num [Algebra.smul_def, map_neg, map_one, map_ofNat]; ring
/-- Explicit `JetPoly` expansion of `thirdSymmRaw25Char`. -/
theorem thirdSymmRaw25Char_eq : thirdSymmRaw25Char =
    2 * jetT ^ 2 * jetX * jetDeriv 2 1 0 - (2 / 3 : ℝ) • (jetT ^ 2 * jetX * jetDeriv 0 3 0) -
      2 * jetT ^ 2 * jetY * jetDeriv 3 0 0 + (2 / 3 : ℝ) • (jetT ^ 2 * jetY * jetDeriv 1 2 0) +
      (16 / 3 : ℝ) • (jetT ^ 2 * jetY * jetDeriv 1 0 2) -
      (16 / 3 : ℝ) • (jetT ^ 2 * jetZ * jetDeriv 1 1 1) +
      2 * jetT * jetX ^ 2 * jetDeriv 1 1 0 - 2 * jetT * jetX * jetY * jetDeriv 2 0 0 -
      (2 / 3 : ℝ) • (jetT * jetX * jetY * jetDeriv 0 2 0) +
      (8 / 3 : ℝ) • (jetT * jetX * jetY * jetDeriv 0 0 2) -
      (8 / 3 : ℝ) • (jetT * jetX * jetZ * jetDeriv 0 1 1) +
      (2 / 3 : ℝ) • (jetT * jetY ^ 2 * jetDeriv 1 1 0) +
      (8 / 3 : ℝ) • (jetT * jetY * jetZ * jetDeriv 1 0 1) -
      (8 / 3 : ℝ) • (jetT * jetZ ^ 2 * jetDeriv 1 1 0) +
      (1 / 2 : ℝ) • (jetX ^ 3 * jetDeriv 0 1 0) - (1 / 2 : ℝ) • (jetX ^ 2 * jetY * jetDeriv 1 0 0) -
      (1 / 6 : ℝ) • (jetX * jetY ^ 2 * jetDeriv 0 1 0) +
      (3 / 4 : ℝ) • (jetX * jetY * jetZ * jetDeriv 0 0 1) -
      (3 / 4 : ℝ) • (jetX * jetZ ^ 2 * jetDeriv 0 1 0) +
      (1 / 6 : ℝ) • (jetY ^ 3 * jetDeriv 1 0 0) := by
  refine evalJetFormDiv_eq_of_smul (by decide : (12 : ℕ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul, wformThirdSymmRaw25, evalJetForm_cons, evalJetForm_nil,
    jetTerm_def]; norm_num [Algebra.smul_def, map_neg, map_one, map_ofNat]; ring
/-- Explicit `JetPoly` expansion of `thirdSymmRaw29Char`. -/
theorem thirdSymmRaw29Char_eq : thirdSymmRaw29Char =
    2 * jetT ^ 2 * jetX * jetDeriv 2 1 0 - 2 * jetT ^ 2 * jetX * jetDeriv 0 1 2 -
      2 * jetT ^ 2 * jetY * jetDeriv 3 0 0 + 6 * jetT ^ 2 * jetY * jetDeriv 1 0 2 -
      4 * jetT ^ 2 * jetZ * jetDeriv 1 1 1 + 2 * jetT * jetX ^ 2 * jetDeriv 1 1 0 -
      2 * jetT * jetX * jetY * jetDeriv 2 0 0 + 2 * jetT * jetX * jetY * jetDeriv 0 0 2 -
      4 * jetT * jetX * jetZ * jetDeriv 0 1 1 + 4 * jetT * jetY * jetZ * jetDeriv 1 0 1 -
      2 * jetT * jetZ ^ 2 * jetDeriv 1 1 0 + (1 / 2 : ℝ) • (jetX ^ 3 * jetDeriv 0 1 0) -
      (1 / 2 : ℝ) • (jetX ^ 2 * jetY * jetDeriv 1 0 0) + jetX * jetY * jetZ * jetDeriv 0 0 1 -
      (3 / 2 : ℝ) • (jetX * jetZ ^ 2 * jetDeriv 0 1 0) +
      (3 / 2 : ℝ) • (jetY * jetZ ^ 2 * jetDeriv 1 0 0) := by
  refine evalJetFormDiv_eq_of_smul (by decide : (2 : ℕ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul, wformThirdSymmRaw29, evalJetForm_cons, evalJetForm_nil,
    jetTerm_def]; norm_num [Algebra.smul_def, map_neg, map_one, map_ofNat]; ring

/-- `thirdSymmRaw9Char` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_thirdSymmRaw9Char : ¬ IsInvariantJetPoly thirdSymmRaw9Char :=
  not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero (by decide)
    (t := ⟨1,0,1,0,2,0,0⟩) (by decide)
/-- `thirdSymmRaw11Char` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_thirdSymmRaw11Char : ¬ IsInvariantJetPoly thirdSymmRaw11Char :=
  not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero one_ne_zero
    (t := ⟨1,0,1,0,2,1,0⟩) (by decide)
/-- `thirdSymmRaw25Char` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_thirdSymmRaw25Char : ¬ IsInvariantJetPoly thirdSymmRaw25Char :=
  not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero (by decide)
    (t := ⟨0,0,1,1,1,0,1⟩) (by decide)
/-- `thirdSymmRaw29Char` fails `IsInvariantJetPoly`. -/
theorem not_isInvariantJetPoly_thirdSymmRaw29Char : ¬ IsInvariantJetPoly thirdSymmRaw29Char :=
  not_isInvariantJetPoly_evalJetFormDiv_of_wformCoeff_ne_zero (by decide)
    (t := ⟨0,0,1,0,1,0,0⟩) (by decide)

/-- Single-term repair identity connecting `thirdSymmRaw9Char` to `thirdSymm1Char 8`. -/
theorem thirdSymm1Char_eight_eq_raw9_repair :
    thirdSymm1Char 8 = thirdSymmRaw9Char + 2 * jetT ^ 2 * jetY * jetDeriv 2 0 0 := by
  rw [thirdSymm1Char_eight, thirdSymmRaw9Char_eq]
  refine eq_of_smul_jetPoly (by norm_num : (2 : ℝ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul]; norm_num [Algebra.smul_def, map_ofNat]; ring
/-- Single-term repair identity connecting `thirdSymmRaw11Char` to `thirdSymm1Char 10`. -/
theorem thirdSymm1Char_ten_eq_raw11_repair : thirdSymm1Char 10 =
    thirdSymmRaw11Char - 4 * jetT ^ 2 * jetY * jetDeriv 2 1 0 +
      4 * jetT ^ 2 * jetY * jetDeriv 2 0 1 := by
  rw [thirdSymm1Char_ten, thirdSymmRaw11Char_eq]; ring
/-- Single-pair repair identity connecting `thirdSymmRaw25Char` to `thirdSymm1Char 24`. -/
theorem thirdSymm1Char_twentyFour_eq_raw25_repair : thirdSymm1Char 24 =
    thirdSymmRaw25Char -
      (3 / 4 : ℝ) • (jetX * jetY * jetZ * jetDeriv 0 0 1 - jetX * jetZ ^ 2 * jetDeriv 0 1 0) +
      (4 / 3 : ℝ) • (jetX * jetY * jetZ * jetDeriv 0 0 1 - jetX * jetZ ^ 2 * jetDeriv 0 1 0) := by
  rw [thirdSymm1Char_twentyFour, thirdSymmRaw25Char_eq]
  refine eq_of_smul_jetPoly (by norm_num : (12 : ℝ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul]; norm_num [Algebra.smul_def, map_ofNat]; ring
/-- Single-term repair identity connecting `thirdSymmRaw29Char` to `thirdSymm1Char 28`. -/
theorem thirdSymm1Char_twentyEight_eq_raw29_repair : thirdSymm1Char 28 =
    thirdSymmRaw29Char - (3 / 2 : ℝ) • (jetY * jetZ ^ 2 * jetDeriv 1 0 0) +
      (1 / 2 : ℝ) • (jetY * jetZ ^ 2 * jetDeriv 1 0 0) := by
  rw [thirdSymm1Char_twentyEight, thirdSymmRaw29Char_eq]
  refine eq_of_smul_jetPoly (by norm_num : (2 : ℝ) ≠ 0) ?_
  simp only [smul_add, smul_sub, smul_smul]; norm_num [Algebra.smul_def, map_ofNat]

private theorem thirdSymm2Raw31Char_def :
    thirdSymm2Raw31Char = opToJetChar thirdSymm2Raw31Op := by rfl
/-- Single-monomial repair identity connecting `thirdSymm2Raw31Char` to `thirdSymm2Char 31`. -/
theorem thirdSymm2Char_31_eq_raw_repair : thirdSymm2Char 31 =
    thirdSymm2Raw31Char - jetY ^ 2 * jetDeriv 0 0 3 + jetX * jetY ^ 2 * jetDeriv 0 0 3 := by
  rw [thirdSymm2Char_def, thirdSymm2Raw31Char_def, thirdSymm2Op_31_eq_raw_repair,
    map_add, map_sub, opToJetChar_evalWTerm, opToJetChar_evalWTerm, jetTerm_def, jetTerm_def]; ring

/-- Summary across all five unrepaired third-order characteristics and their repaired counterparts:
none of the five unrepaired polynomials satisfies `IsInvariantJetPoly`, while every repaired
polynomial does. -/
theorem thirdOrder_raw_nonInvariance_and_repaired_invariance :
    (¬ IsInvariantJetPoly thirdSymmRaw9Char ∧ IsInvariantJetPoly (thirdSymm1Char 8)) ∧
    (¬ IsInvariantJetPoly thirdSymmRaw11Char ∧ IsInvariantJetPoly (thirdSymm1Char 10)) ∧
    (¬ IsInvariantJetPoly thirdSymmRaw25Char ∧ IsInvariantJetPoly (thirdSymm1Char 24)) ∧
    (¬ IsInvariantJetPoly thirdSymmRaw29Char ∧ IsInvariantJetPoly (thirdSymm1Char 28)) ∧
    (¬ IsInvariantJetPoly thirdSymm2Raw31Char ∧ IsInvariantJetPoly (thirdSymm2Char 31)) :=
  ⟨⟨not_isInvariantJetPoly_thirdSymmRaw9Char, isInvariantJetPoly_thirdSymm1Char 8⟩,
   ⟨not_isInvariantJetPoly_thirdSymmRaw11Char, isInvariantJetPoly_thirdSymm1Char 10⟩,
   ⟨not_isInvariantJetPoly_thirdSymmRaw25Char, isInvariantJetPoly_thirdSymm1Char 24⟩,
   ⟨not_isInvariantJetPoly_thirdSymmRaw29Char, isInvariantJetPoly_thirdSymm1Char 28⟩,
   ⟨not_isInvariantJetPoly_thirdSymm2Raw31Char, isInvariantJetPoly_thirdSymm2Char 31⟩⟩

end

end Papers.arxiv_1712_02117
