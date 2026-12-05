module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alastair L Gregory, Anurag Agarwal, Joan
   Lasenby, "Using geometric algebra to represent curvature in shell theory with applications to
   Starling resistors", arXiv:1710.11542 (v1), https://arxiv.org/abs/1710.11542v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_11542.Defs
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_1710_11542.CliffordAlgebra3D
import Papers.arxiv_1710_11542.ParabolicPlate
import Papers.arxiv_1710_11542.ShellKinematics

/-!
# Counterexample to Bivector Derivative Formulas in Shell Bending

Formal Case-2 refutations of Eq. (10) (`Bending.tex:357`), the commutator representation
Eq. (11) (`Bending.tex:364`), and `\eqref{HRepresentation}` / Eq. (12) (`Bending.tex:374`) in
Gregory–Agarwal–Lasenby (*Using geometric algebra to represent curvature in shell theory with
applications to Starling resistors*, arXiv:1710.11542v1), proved under standard Lean axioms using
the Clifford algebra identities in `CliffordAlgebra3D` and the parabolic plate geometry in
`ParabolicPlate`:

1. **Derivatives at `u = 0`**: Exact computation of `∂₁ R`, `∂₁ A`, true `changeOfCurvature`,
   and the claimed right-hand sides at `u = 0` in direction `basisVec2 0`.
2. **Public Refutations & Non-Vacuity**: `section2_hypotheses_nonvacuous`,
   `refute_eq10_rotor_deriv`, `refute_eq11_commutator_repr`, and `refute_eq12_HRepresentation`.
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace

namespace Papers.arxiv_1710_11542

/-! ### 1. Explicit Derivatives and Curvature Evaluation at `u = 0` -/

section DerivativesAtZero

private def halfArctan1 (t : ℝ) : ℝ := Real.arctan t / 2
private def c0_1 (t : ℝ) : ℝ := Real.cos (halfArctan1 t) / Real.sqrt 2
private def c1_1 (t : ℝ) : ℝ := Real.sin (halfArctan1 t) / Real.sqrt 2
private def theta1 (t : ℝ) : ℝ := 2 * Real.arccos (c0_1 t)

private lemma hasDerivAt_halfArctan1 : HasDerivAt halfArctan1 (1 / 2) 0 := by
  have ha : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan 0
  exact ha.div_const 2

private lemma hasDerivAt_c0_1 : HasDerivAt c0_1 0 0 := by
  have hcos : HasDerivAt Real.cos 0 (halfArctan1 0) := by
    convert Real.hasDerivAt_cos 0 using 1
    · simp
    · simp [halfArctan1]
  convert (hcos.comp 0 hasDerivAt_halfArctan1).div_const (Real.sqrt 2) using 1
  · ext x; simp [c0_1, div_eq_mul_inv]
  · ring

private lemma hasDerivAt_c1_1 : HasDerivAt c1_1 (1 / (2 * Real.sqrt 2)) 0 := by
  have hsin : HasDerivAt Real.sin 1 (halfArctan1 0) := by
    convert Real.hasDerivAt_sin 0 using 1
    · simp
    · simp [halfArctan1]
  convert (hsin.comp 0 hasDerivAt_halfArctan1).div_const (Real.sqrt 2) using 1
  · ext x; simp [c1_1, div_eq_mul_inv]
  · ring

private lemma hasFDerivAt_proj0_comp {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) :
    HasFDerivAt (fun u : E2 ↦ g (u 0))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  convert hg.comp_hasFDerivAt (0 : E2) p0.hasFDerivAt using 1
  ext u; rfl

private lemma hasFDerivAt_c0 : HasFDerivAt c0 (0 : E2 →L[ℝ] ℝ) 0 := by
  convert hasFDerivAt_proj0_comp hasDerivAt_c0_1 using 1
  · ext u; rw [c0_apply]; rfl
  · simp

private lemma hasFDerivAt_c1 :
    HasFDerivAt c1 ((1 / (2 * Real.sqrt 2)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
  convert hasFDerivAt_proj0_comp hasDerivAt_c1_1 using 1
  ext u; rw [c1_apply]; rfl

private lemma hasFDerivAt_c2 :
    HasFDerivAt c2
      ((-(1 / (2 * Real.sqrt 2))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
  have hfun : c2 = fun u ↦ -c1 u := by ext u; simp [c2_apply, c1_apply, neg_div]
  rw [hfun]; convert hasFDerivAt_c1.neg using 1; simp

private lemma hasFDerivAt_c3 : HasFDerivAt c3 (0 : E2 →L[ℝ] ℝ) 0 := by
  have hfun : c3 = fun u ↦ -c0 u := by ext u; simp [c3_apply, c0_apply, neg_div]
  rw [hfun]; convert hasFDerivAt_c0.neg using 1; simp

private lemma proj0_basisVec2 :
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (basisVec2 0) = 1 := by
  change (basisVec2 0) 0 = 1; simp

private lemma fderiv_parabolicRotor_zero :
    fderiv ℝ (fun u ↦ (parabolicRotor u : Cl3)) 0 (basisVec2 0) =
      (1 / (2 * Real.sqrt 2)) • (b20 - b12) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hfun : (fun u ↦ (parabolicRotor u : Cl3)) =
      (((fun u ↦ c0 u • (1 : Cl3)) + fun u ↦ c1 u • b20) +
        fun u ↦ c2 u • b12) + fun u ↦ c3 u • b01 := by
    ext u; exact parabolicRotor_coe_eq u
  have h0 : HasFDerivAt (fun u ↦ c0 u • (1 : Cl3)) (0 : E2 →L[ℝ] Cl3) 0 := by
    convert hasFDerivAt_c0.smul_const (1 : Cl3) using 1; simp
  have h3 : HasFDerivAt (fun u ↦ c3 u • b01) (0 : E2 →L[ℝ] Cl3) 0 := by
    convert hasFDerivAt_c3.smul_const b01 using 1; simp
  have hsum := ((h0.add (hasFDerivAt_c1.smul_const b20)).add
    (hasFDerivAt_c2.smul_const b12)).add h3
  rw [hfun, hsum.fderiv]
  simp only [add_apply, zero_add, add_zero, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  rw [proj0_basisVec2, mul_one, smul_sub]
  module

private lemma fderiv_parabolicBivector_zero :
    fderiv ℝ parabolicBivector 0 (basisVec2 0) = (Real.pi / 4) • (b12 - b20) := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have ⟨hc0_low, hc0_high⟩ := c0_bounds 0
  have hc0_eq : c0_1 0 = c0 0 := by rw [c0_apply]; rfl
  have hth1 : HasDerivAt theta1 0 0 := by
    have ha := Real.hasDerivAt_arccos (x := c0_1 0) (by rw [hc0_eq]; linarith)
      (by rw [hc0_eq]; linarith)
    convert (ha.comp 0 hasDerivAt_c0_1).const_mul 2 using 1
    · ext y; simp [theta1]
    · ring
  have hs1 : HasDerivAt (fun t ↦ Real.sin (theta1 t / 2)) 0 0 := by
    convert (Real.hasDerivAt_sin (theta1 0 / 2)).comp 0 (hth1.div_const 2) using 1
    · ext t; rfl
    · ring
  let coeff1 : ℝ → ℝ := fun t ↦ -(theta1 t / Real.sin (theta1 t / 2))
  have hs0_eq : Real.sin (theta1 0 / 2) = Real.sin (parabolicAngle 0 / 2) := by
    rw [parabolicAngle_apply, theta1, ← hc0_eq]
  have hs_ne : Real.sin (theta1 0 / 2) ≠ 0 := by
    rw [hs0_eq]; exact (sin_half_parabolicAngle_pos 0).ne'
  have hcoeff1 : HasDerivAt coeff1 0 0 := by convert (hth1.div hs1 hs_ne).neg using 1; ring
  have hcoeff : HasFDerivAt (fun u : E2 ↦ coeff1 (u 0)) (0 : E2 →L[ℝ] ℝ) 0 := by
    convert hasFDerivAt_proj0_comp hcoeff1 using 1; simp
  have hs0 : Real.sin (theta1 0 / 2) = 1 / Real.sqrt 2 := by
    rw [hs0_eq, parabolicAngle_zero, show Real.pi / 2 / 2 = Real.pi / 4 by ring,
      Real.sin_pi_div_four]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; norm_num
  have hcoeff0 : coeff1 0 = -(Real.pi * Real.sqrt 2 / 2) := by
    have hth0 : theta1 0 = parabolicAngle 0 := by
      rw [parabolicAngle_apply, theta1, ← hc0_eq]
    have hsin0 : Real.sin (Real.pi / 2 / 2) = 1 / Real.sqrt 2 := by
      rw [← parabolicAngle_zero, ← hs0_eq]; exact hs0
    simp only [coeff1, hth0, parabolicAngle_zero]
    rw [hsin0]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  let w : E2 → Cl3 := fun u ↦ c1 u • b20 + c2 u • b12 + c3 u • b01
  have hw : HasFDerivAt w (((1 / (2 * Real.sqrt 2)) • p0).smulRight b20 +
      ((-(1 / (2 * Real.sqrt 2))) • p0).smulRight b12 + 0) 0 :=
    ((hasFDerivAt_c1.smul_const b20).add (hasFDerivAt_c2.smul_const b12)).add
      (by convert hasFDerivAt_c3.smul_const b01 using 1; simp)
  have hfun : parabolicBivector = (fun u : E2 ↦ coeff1 (u 0)) • w := by
    ext u
    simp only [parabolicBivector_apply, parabolicUnitBivector_apply, coeff1, theta1, c0_1,
      halfArctan1, parabolicAngle_apply, c0_apply, w]
    rw [smul_smul]; congr 1; ring
  rw [hfun, (hcoeff.smul hw).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, zero_apply,
    zero_smul, add_zero, smul_eq_mul]
  rw [proj0_basisVec2]
  simp only [mul_one]
  rw [show (0 : E2) 0 = 0 by rfl, hcoeff0]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [smul_add, smul_smul, smul_smul, smul_sub,
    show -(Real.pi * Real.sqrt 2 / 2) * (1 / (2 * Real.sqrt 2)) = -(Real.pi / 4) by
      field_simp [hsq2]; ring,
    show -(Real.pi * Real.sqrt 2 / 2) * -(1 / (2 * Real.sqrt 2)) = Real.pi / 4 by
      field_simp [hsq2]; ring]
  module

private lemma surfShapeOp_plane_zero (Y : (fderiv ℝ planeImmersion 0).range) :
    surfShapeOp planeImmersion 0 (planeNormal 0) Y = 0 := by
  obtain ⟨v, hv⟩ := Y.2
  have hY : Y = ⟨fderiv ℝ planeImmersion 0 v, LinearMap.mem_range_self _ v⟩ := Subtype.ext hv.symm
  rw [hY]; apply Subtype.ext
  rw [surfShapeOp_apply_fderiv planeImmersion 0 (injective_fderiv_planeImmersion 0)]
  have hX_sff : fderiv ℝ (fderiv ℝ planeImmersion) 0 = 0 := by
    have heq : fderiv ℝ planeImmersion = fun _ ↦ planeImmersionCLM := by
      ext y w i; rw [planeImmersion_eq_clm, planeImmersionCLM.fderiv]
    rw [heq]; exact (hasFDerivAt_const planeImmersionCLM (0 : E2)).fderiv
  have hshape : TauCeti.shapeOperator planeImmersion 0 (planeNormal 0) = 0 := by
    symm; rw [TauCeti.eq_shapeOperator_iff (injective_fderiv_planeImmersion 0)]
    intro a b; rw [TauCeti.secondFundamentalForm_apply, hX_sff]; simp
  rw [hshape, LinearMap.zero_apply, map_zero]; rfl

private lemma defGrad_zero_adjoint_apply (w : E2) :
    (defGrad planeImmersion parabolicPlate 0).adjoint
      (defGrad planeImmersion parabolicPlate 0
        ⟨fderiv ℝ planeImmersion 0 w, LinearMap.mem_range_self _ w⟩) =
      ⟨fderiv ℝ planeImmersion 0 w, LinearMap.mem_range_self _ w⟩ := by
  have hX := injective_fderiv_planeImmersion 0
  apply ext_inner_right ℝ; rintro ⟨_, ⟨z, rfl⟩⟩; rw [LinearMap.adjoint_inner_left]
  change ⟪(defGrad planeImmersion parabolicPlate 0
      ⟨fderiv ℝ planeImmersion 0 w, LinearMap.mem_range_self _ w⟩ : E3),
    (defGrad planeImmersion parabolicPlate 0
      ⟨fderiv ℝ planeImmersion 0 z, LinearMap.mem_range_self _ z⟩ : E3)⟫ =
    ⟪fderiv ℝ planeImmersion 0 w, fderiv ℝ planeImmersion 0 z⟫
  rw [defGrad_apply_fderiv planeImmersion parabolicPlate 0 hX w,
    defGrad_apply_fderiv planeImmersion parabolicPlate 0 hX z,
    fderiv_parabolicPlate, fderiv_parabolicPlate,
    fderiv_planeImmersion, fderiv_planeImmersion,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]; dsimp; ring

private lemma changeOfCurvature_at_zero :
    (changeOfCurvature planeImmersion parabolicPlate 0 (planeNormal 0) (parabolicNormal 0)
      ⟨fderiv ℝ planeImmersion 0 (basisVec2 0), LinearMap.mem_range_self _ _⟩ : E3) =
        WithLp.toLp 2 ![1, 0, 0] := by
  let v0 := basisVec2 0
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hX := injective_fderiv_planeImmersion 0
  have hx := injective_fderiv_parabolicPlate 0
  have hdf_par : fderiv ℝ (fderiv ℝ parabolicPlate) 0 = p0.smulRight parabolicDF1 := by
    have heq : fderiv ℝ parabolicPlate = parabolicDF := by
      ext y w i; rw [(hasFDerivAt_parabolicPlate y).fderiv]
    have hadd := (hasFDerivAt_const parabolicDF0 (0 : E2)).add
      (p0.hasFDerivAt.smul_const parabolicDF1)
    have hfun : parabolicDF =
        (fun _ : E2 ↦ parabolicDF0) + fun y : E2 ↦ p0 y • parabolicDF1 := parabolicDF_eq
    rw [heq, hfun, hadd.fderiv, zero_add]
  have hshape_par : TauCeti.shapeOperator parabolicPlate 0 (parabolicNormal 0) v0 = v0 := by
    let s := TauCeti.shapeOperator parabolicPlate 0 (parabolicNormal 0) v0
    have hinner : ∀ w : E2,
        ⟪fderiv ℝ parabolicPlate 0 (s - v0), fderiv ℝ parabolicPlate 0 w⟫ = 0 := by
      intro w
      rw [map_sub, inner_sub_left,
        TauCeti.inner_fderiv_shapeOperator_apply hx (parabolicNormal 0) v0 w,
        TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal (parabolicNormal_mem_orth 0),
        hdf_par]
      have hp0v0 : p0 v0 = 1 := proj0_basisVec2
      rw [ContinuousLinearMap.smulRight_apply, hp0v0, one_smul, parabolicDF1_apply,
        fderiv_parabolicPlate, fderiv_parabolicPlate, parabolicNormal_apply,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]
      dsimp [v0]; simp
    have hzero_norm := hinner (s - v0)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hzero_norm
    exact sub_eq_zero.mp (hx (by rwa [map_zero]))
  rw [changeOfCurvature_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    surfShapeOp_plane_zero _, sub_zero]
  have hdef : defGrad planeImmersion parabolicPlate 0
      ⟨fderiv ℝ planeImmersion 0 v0, LinearMap.mem_range_self _ v0⟩ =
      ⟨fderiv ℝ parabolicPlate 0 v0, LinearMap.mem_range_self _ v0⟩ :=
    Subtype.ext (defGrad_apply_fderiv planeImmersion parabolicPlate 0 hX v0)
  have hsurf : surfShapeOp parabolicPlate 0 (parabolicNormal 0)
      (defGrad planeImmersion parabolicPlate 0
        ⟨fderiv ℝ planeImmersion 0 v0, LinearMap.mem_range_self _ v0⟩) =
      defGrad planeImmersion parabolicPlate 0
        ⟨fderiv ℝ planeImmersion 0 v0, LinearMap.mem_range_self _ v0⟩ := by
    apply Subtype.ext
    rw [hdef, surfShapeOp_apply_fderiv parabolicPlate 0 hx (parabolicNormal 0) v0, hshape_par]
  rw [hsurf, defGrad_zero_adjoint_apply v0]
  change fderiv ℝ planeImmersion 0 v0 = WithLp.toLp 2 ![1, 0, 0]
  rw [fderiv_planeImmersion]; ext i; fin_cases i <;> simp [v0]

private lemma claimed_rhs_at_zero :
    ((stretchTensor planeImmersion parabolicPlate 0 -
        (LinearMap.id : Module.End ℝ (fderiv ℝ planeImmersion 0).range))
        (surfShapeOp planeImmersion 0 (planeNormal 0)
          ⟨fderiv ℝ planeImmersion 0 (basisVec2 0), LinearMap.mem_range_self _ _⟩) -
      adjointAmb planeImmersion parabolicPlate 0
        (vecDotBivector (parabolicNormal 0) (fderiv ℝ parabolicBivector 0 (basisVec2 0))) : E3) =
      WithLp.toLp 2 ![Real.pi / 4, -(Real.pi / 4), 0] := by
  let v0 := basisVec2 0
  have hp0 : parabolicNormal 0 = basisVec3 2 := by
    rw [parabolicNormal_apply]; ext i; fin_cases i <;> simp
  have hdot : vecDotBivector (parabolicNormal 0) (fderiv ℝ parabolicBivector 0 v0) =
      WithLp.toLp 2 ![-(Real.pi / 4), -(Real.pi / 4), 0] := by
    rw [hp0, fderiv_parabolicBivector_zero, vecDotBivector_smul]
    rw [sub_eq_add_neg, vecDotBivector_add, ← neg_one_smul ℝ b20, vecDotBivector_smul]
    simp only [b12_def, b20_def, vecDotBivector_bivectorE3, basisVec3_inner]
    ext i; fin_cases i <;> simp
  let w_in : E2 := WithLp.toLp 2 ![-(Real.pi / 4), Real.pi / 4]
  have hwin : fderiv ℝ parabolicPlate 0 w_in =
      WithLp.toLp 2 ![-(Real.pi / 4), -(Real.pi / 4), 0] := by
    rw [fderiv_parabolicPlate]; ext i; fin_cases i <;> simp [w_in]
  have hmem : WithLp.toLp 2 ![-(Real.pi / 4), -(Real.pi / 4), 0] ∈
      (fderiv ℝ parabolicPlate 0).range := ⟨w_in, hwin⟩
  have hadj : adjointAmb planeImmersion parabolicPlate 0
      (vecDotBivector (parabolicNormal 0) (fderiv ℝ parabolicBivector 0 v0)) =
      ⟨fderiv ℝ planeImmersion 0 w_in, LinearMap.mem_range_self _ w_in⟩ := by
    rw [hdot, adjointAmb_apply_mem planeImmersion parabolicPlate 0 hmem]
    have heq : (⟨WithLp.toLp 2 ![-(Real.pi / 4), -(Real.pi / 4), 0], hmem⟩ :
        (fderiv ℝ parabolicPlate 0).range) =
        defGrad planeImmersion parabolicPlate 0
          ⟨fderiv ℝ planeImmersion 0 w_in, LinearMap.mem_range_self _ w_in⟩ :=
      Subtype.ext (by
        rw [defGrad_apply_fderiv planeImmersion parabolicPlate 0
          (injective_fderiv_planeImmersion 0) w_in, hwin])
    rw [heq, defGrad_zero_adjoint_apply w_in]
  rw [surfShapeOp_plane_zero _, map_zero, Submodule.coe_zero, zero_sub]
  change -(adjointAmb planeImmersion parabolicPlate 0
    (vecDotBivector (parabolicNormal 0) (fderiv ℝ parabolicBivector 0 v0)) : E3) = _
  rw [hadj]
  change -(fderiv ℝ planeImmersion 0 w_in) = _
  rw [fderiv_planeImmersion]; ext i; fin_cases i <;> simp [w_in]

end DerivativesAtZero

/-! ### 2. Non-Vacuity Witness and Formal Refutations -/

section PublicRefutations

/-- Joint non-vacuity witness showing that all standing and local Section 2 regularity, immersion,
unit normal, polar rotation compatibility, bivector angle (`θ ≥ 0`), and `R = exp(-½ A)`
hypotheses hold simultaneously on a smooth non-degenerate surface pair (`planeImmersion` and
`parabolicPlate`) with nontrivial change of curvature. -/
theorem section2_hypotheses_nonvacuous :
    ∃ (X x E3_f e3_f : E2 → E3)
      (R : E2 → spinGroup (TauCeti.realCliffordForm 3 0))
      (A A_hat : E2 → Cl3) (theta : E2 → ℝ) (u v : E2),
      v ≠ 0 ∧
      changeOfCurvature X x u (E3_f u) (e3_f u)
        ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ ≠ 0 ∧
      ContDiff ℝ 2 X ∧ ContDiff ℝ 2 x ∧
      (∀ y, Function.Injective (fderiv ℝ X y)) ∧
      (∀ y, Function.Injective (fderiv ℝ x y)) ∧
      ContDiff ℝ 1 E3_f ∧ ContDiff ℝ 1 e3_f ∧
      (∀ y, ‖E3_f y‖ = 1) ∧ (∀ y, ‖e3_f y‖ = 1) ∧
      (∀ y, E3_f y ∈ (fderiv ℝ X y).rangeᗮ) ∧
      (∀ y, e3_f y ∈ (fderiv ℝ x y).rangeᗮ) ∧
      ContDiff ℝ 1 (fun y ↦ (R y : Cl3)) ∧
      (∀ y (Y : (fderiv ℝ X y).range),
        (polarRotOp X x y Y : E3) = spinAct (R y) (Y : E3)) ∧
      (∀ y, e3_f y = spinAct (R y) (E3_f y)) ∧
      ContDiff ℝ 1 theta ∧ ContDiff ℝ 1 A_hat ∧ ContDiff ℝ 1 A ∧
      (∀ y, 0 ≤ theta y) ∧
      (∀ y, IsPureBivector (A_hat y)) ∧
      (∀ y, IsPureBivector (A y)) ∧
      (∀ y, A_hat y * A_hat y = -1) ∧
      (∀ y, A y = theta y • A_hat y) ∧
      (∀ y, (R y : Cl3) = NormedSpace.exp (-(1 / 2 : ℝ) • A y)) := by
  refine ⟨planeImmersion, parabolicPlate, planeNormal, parabolicNormal, parabolicRotor,
    parabolicBivector, parabolicUnitBivector, parabolicAngle, 0, basisVec2 0, ?_, ?_,
    contDiff_planeImmersion, contDiff_parabolicPlate, injective_fderiv_planeImmersion,
    injective_fderiv_parabolicPlate, contDiff_planeNormal, contDiff_parabolicNormal,
    norm_planeNormal, norm_parabolicNormal, planeNormal_mem_orth, parabolicNormal_mem_orth,
    contDiff_parabolicRotor, spinAct_parabolicRotor_polar, parabolicNormal_eq_spinAct,
    contDiff_parabolicAngle, contDiff_parabolicUnitBivector, contDiff_parabolicBivector,
    fun y ↦ (parabolicAngle_bounds y).1.le, parabolicUnitBivector_isPure,
    parabolicBivector_isPure, parabolicUnitBivector_sq, parabolicBivector_apply,
    parabolicRotor_eq_exp⟩
  · intro h0; have hcoord := congrArg (fun z : E2 ↦ z 0) h0; simp at hcoord
  · intro h0
    have hcoord := congrArg (fun z : (fderiv ℝ planeImmersion 0).range ↦ (z : E3) 0) h0
    rw [changeOfCurvature_at_zero] at hcoord; simp at hcoord

/-- Refutation of Eq. (10) (`Bending.tex:357`), `Y · ∂R = -½ (Y · ∂A) R`, under all Section 2
standing and local hypotheses. -/
theorem refute_eq10_rotor_deriv :
    ¬ (∀ (X x E3_f e3_f : E2 → E3)
        (R : E2 → spinGroup (TauCeti.realCliffordForm 3 0))
        (A A_hat : E2 → Cl3) (theta : E2 → ℝ) (u v : E2),
        ContDiff ℝ 2 X → ContDiff ℝ 2 x →
        (∀ y, Function.Injective (fderiv ℝ X y)) →
        (∀ y, Function.Injective (fderiv ℝ x y)) →
        ContDiff ℝ 1 E3_f → ContDiff ℝ 1 e3_f →
        (∀ y, ‖E3_f y‖ = 1) → (∀ y, ‖e3_f y‖ = 1) →
        (∀ y, E3_f y ∈ (fderiv ℝ X y).rangeᗮ) →
        (∀ y, e3_f y ∈ (fderiv ℝ x y).rangeᗮ) →
        ContDiff ℝ 1 (fun y ↦ (R y : Cl3)) →
        (∀ y (Y : (fderiv ℝ X y).range),
          (polarRotOp X x y Y : E3) = spinAct (R y) (Y : E3)) →
        (∀ y, e3_f y = spinAct (R y) (E3_f y)) →
        ContDiff ℝ 1 theta → ContDiff ℝ 1 A_hat → ContDiff ℝ 1 A →
        (∀ y, 0 ≤ theta y) →
        (∀ y, IsPureBivector (A_hat y)) →
        (∀ y, IsPureBivector (A y)) →
        (∀ y, A_hat y * A_hat y = -1) →
        (∀ y, A y = theta y • A_hat y) →
        (∀ y, (R y : Cl3) = NormedSpace.exp (-(1 / 2 : ℝ) • A y)) →
        fderiv ℝ (fun y ↦ (R y : Cl3)) u v =
          -(1 / 2 : ℝ) • fderiv ℝ A u v * (R u : Cl3)) := by
  intro h
  have heq := h planeImmersion parabolicPlate planeNormal parabolicNormal parabolicRotor
    parabolicBivector parabolicUnitBivector parabolicAngle 0 (basisVec2 0)
    contDiff_planeImmersion contDiff_parabolicPlate injective_fderiv_planeImmersion
    injective_fderiv_parabolicPlate contDiff_planeNormal contDiff_parabolicNormal
    norm_planeNormal norm_parabolicNormal planeNormal_mem_orth parabolicNormal_mem_orth
    contDiff_parabolicRotor spinAct_parabolicRotor_polar parabolicNormal_eq_spinAct
    contDiff_parabolicAngle contDiff_parabolicUnitBivector contDiff_parabolicBivector
    (fun y ↦ (parabolicAngle_bounds y).1.le) parabolicUnitBivector_isPure
    parabolicBivector_isPure parabolicUnitBivector_sq parabolicBivector_apply
    parabolicRotor_eq_exp
  have hR0 : (parabolicRotor 0 : Cl3) =
      (1 / Real.sqrt 2) • (1 : Cl3) - (1 / Real.sqrt 2) • b01 := by
    rw [parabolicRotor_zero, smul_sub]
  rw [fderiv_parabolicRotor_zero, fderiv_parabolicBivector_zero, hR0] at heq
  have hLHS : (1 / (2 * Real.sqrt 2)) • (b20 - b12) =
      (0 : ℝ) • (1 : Cl3) + (1 / (2 * Real.sqrt 2)) • b20 +
        (-(1 / (2 * Real.sqrt 2))) • b12 + (0 : ℝ) • b01 := by
    simp only [zero_smul, zero_add, add_zero, neg_smul, smul_sub]; module
  have hA : -(1 / 2 : ℝ) • ((Real.pi / 4) • (b12 - b20)) =
      (-(Real.pi / 8)) • b12 + (Real.pi / 8) • b20 := by
    rw [smul_smul, show -(1 / 2 : ℝ) * (Real.pi / 4) = -(Real.pi / 8) by ring, smul_sub]
    simp only [neg_smul, sub_neg_eq_add]
  have hRHS : -(1 / 2 : ℝ) • ((Real.pi / 4) • (b12 - b20)) *
        ((1 / Real.sqrt 2) • (1 : Cl3) - (1 / Real.sqrt 2) • b01) =
      (0 : ℝ) • (1 : Cl3) + (Real.pi / (4 * Real.sqrt 2)) • b20 +
        (0 : ℝ) • b12 + (0 : ℝ) • b01 := by
    rw [hA, add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
      mul_one, mul_one, b12_mul_b01, b20_mul_b01]
    simp only [smul_neg, smul_smul, zero_smul, add_zero, zero_add]
    rw [show -(Real.pi / 8) * (1 / Real.sqrt 2) = -(Real.pi / (8 * Real.sqrt 2)) by ring,
      show (Real.pi / 8) * (1 / Real.sqrt 2) = Real.pi / (8 * Real.sqrt 2) by ring]
    calc _ = (Real.pi / (8 * Real.sqrt 2) + Real.pi / (8 * Real.sqrt 2)) • b20 := by module
      _ = (Real.pi / (4 * Real.sqrt 2)) • b20 := by
          rw [show Real.pi / (8 * Real.sqrt 2) + Real.pi / (8 * Real.sqrt 2) =
            Real.pi / (4 * Real.sqrt 2) by ring]
  rw [hLHS, hRHS] at heq
  have h2 := (even_basis_eq_iff _ _ _ _ _ _ _ _ heq).2.2.1
  have hpos : (0 : ℝ) < 1 / (2 * Real.sqrt 2) := by positivity
  linarith

/-- Refutation of Eq. (11) (`Bending.tex:364`), the commutator representation of `H(Y)`, under all
Section 2 standing and local hypotheses. -/
theorem refute_eq11_commutator_repr :
    ¬ (∀ (X x E3_f e3_f : E2 → E3)
        (R : E2 → spinGroup (TauCeti.realCliffordForm 3 0))
        (A A_hat : E2 → Cl3) (theta : E2 → ℝ) (u v : E2),
        ContDiff ℝ 2 X → ContDiff ℝ 2 x →
        (∀ y, Function.Injective (fderiv ℝ X y)) →
        (∀ y, Function.Injective (fderiv ℝ x y)) →
        ContDiff ℝ 1 E3_f → ContDiff ℝ 1 e3_f →
        (∀ y, ‖E3_f y‖ = 1) → (∀ y, ‖e3_f y‖ = 1) →
        (∀ y, E3_f y ∈ (fderiv ℝ X y).rangeᗮ) →
        (∀ y, e3_f y ∈ (fderiv ℝ x y).rangeᗮ) →
        ContDiff ℝ 1 (fun y ↦ (R y : Cl3)) →
        (∀ y (Y : (fderiv ℝ X y).range),
          (polarRotOp X x y Y : E3) = spinAct (R y) (Y : E3)) →
        (∀ y, e3_f y = spinAct (R y) (E3_f y)) →
        ContDiff ℝ 1 theta → ContDiff ℝ 1 A_hat → ContDiff ℝ 1 A →
        (∀ y, 0 ≤ theta y) →
        (∀ y, IsPureBivector (A_hat y)) →
        (∀ y, IsPureBivector (A y)) →
        (∀ y, A_hat y * A_hat y = -1) →
        (∀ y, A y = theta y • A_hat y) →
        (∀ y, (R y : Cl3) = NormedSpace.exp (-(1 / 2 : ℝ) • A y)) →
        let Y : (fderiv ℝ X u).range := ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩
        changeOfCurvature X x u (E3_f u) (e3_f u) Y =
          (stretchTensor X x u - (LinearMap.id : Module.End ℝ (fderiv ℝ X u).range))
              (surfShapeOp X u (E3_f u) Y) -
            adjointAmb X x u
              (WithLp.toLp 2 (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0)
                (commProd (ιE3 (e3_f u)) (fderiv ℝ A u v))))) := by
  intro h
  have heq := h planeImmersion parabolicPlate planeNormal parabolicNormal parabolicRotor
    parabolicBivector parabolicUnitBivector parabolicAngle 0 (basisVec2 0)
    contDiff_planeImmersion contDiff_parabolicPlate injective_fderiv_planeImmersion
    injective_fderiv_parabolicPlate contDiff_planeNormal contDiff_parabolicNormal
    norm_planeNormal norm_parabolicNormal planeNormal_mem_orth parabolicNormal_mem_orth
    contDiff_parabolicRotor spinAct_parabolicRotor_polar parabolicNormal_eq_spinAct
    contDiff_parabolicAngle contDiff_parabolicUnitBivector contDiff_parabolicBivector
    (fun y ↦ (parabolicAngle_bounds y).1.le) parabolicUnitBivector_isPure
    parabolicBivector_isPure parabolicUnitBivector_sq parabolicBivector_apply
    parabolicRotor_eq_exp
  dsimp only at heq
  rw [← vecDotBivector_def] at heq
  have hval := congrArg (fun z : (fderiv ℝ planeImmersion 0).range ↦ (z : E3)) heq
  rw [Submodule.coe_sub, changeOfCurvature_at_zero, claimed_rhs_at_zero] at hval
  have h0 := congrArg (fun v : E3 ↦ v 0) hval
  simp only [Matrix.cons_val_zero] at h0
  linarith [Real.pi_lt_four]

/-- Refutation of Eq. (12) (`\label{HRepresentation}`, `Bending.tex:374`) under all Section 2
standing and local hypotheses. -/
theorem refute_eq12_HRepresentation :
    ¬ (∀ (X x E3_f e3_f : E2 → E3)
        (R : E2 → spinGroup (TauCeti.realCliffordForm 3 0))
        (A A_hat : E2 → Cl3) (theta : E2 → ℝ) (u v : E2),
        ContDiff ℝ 2 X → ContDiff ℝ 2 x →
        (∀ y, Function.Injective (fderiv ℝ X y)) →
        (∀ y, Function.Injective (fderiv ℝ x y)) →
        ContDiff ℝ 1 E3_f → ContDiff ℝ 1 e3_f →
        (∀ y, ‖E3_f y‖ = 1) → (∀ y, ‖e3_f y‖ = 1) →
        (∀ y, E3_f y ∈ (fderiv ℝ X y).rangeᗮ) →
        (∀ y, e3_f y ∈ (fderiv ℝ x y).rangeᗮ) →
        ContDiff ℝ 1 (fun y ↦ (R y : Cl3)) →
        (∀ y (Y : (fderiv ℝ X y).range),
          (polarRotOp X x y Y : E3) = spinAct (R y) (Y : E3)) →
        (∀ y, e3_f y = spinAct (R y) (E3_f y)) →
        ContDiff ℝ 1 theta → ContDiff ℝ 1 A_hat → ContDiff ℝ 1 A →
        (∀ y, 0 ≤ theta y) →
        (∀ y, IsPureBivector (A_hat y)) →
        (∀ y, IsPureBivector (A y)) →
        (∀ y, A_hat y * A_hat y = -1) →
        (∀ y, A y = theta y • A_hat y) →
        (∀ y, (R y : Cl3) = NormedSpace.exp (-(1 / 2 : ℝ) • A y)) →
        let Y : (fderiv ℝ X u).range := ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩
        changeOfCurvature X x u (E3_f u) (e3_f u) Y =
          (stretchTensor X x u - (LinearMap.id : Module.End ℝ (fderiv ℝ X u).range))
              (surfShapeOp X u (E3_f u) Y) -
            adjointAmb X x u (vecDotBivector (e3_f u) (fderiv ℝ A u v))) := by
  intro h
  apply refute_eq11_commutator_repr
  intro X x E3_f e3_f R A A_hat theta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22
  have heq := h X x E3_f e3_f R A A_hat theta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 h17 h18 h19 h20 h21 h22
  dsimp only at heq ⊢
  rwa [← vecDotBivector_def]

end PublicRefutations

end Papers.arxiv_1710_11542

end
