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
public import Papers.arxiv_1710_11542.CliffordAlgebra3D
import PaperLib.Analysis.InnerProductSpace.EigenbasisTrace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Shell Kinematics and Polar Rotor Action

Formalization of the shell-kinematic foundations for Gregory–Agarwal–Lasenby (*Using geometric
algebra to represent curvature in shell theory with applications to Starling resistors*,
arXiv:1710.11542v1), recalling canonical submanifold and trace results from
`PaperLib.Geometry.Riemannian.SurfaceWeingarten` and
`PaperLib.Analysis.InnerProductSpace.EigenbasisTrace`:

1. **Koiter Deformation Energy**: Expansion of `deformationEnergy` into stretching and bending
   trace terms, trace bounds (`trace_mul_self_nonneg`, `sq_trace_le_two_mul_trace_mul_self`), and
   nonnegativity on 2-dimensional tangent spaces for physical material parameters
   (`0 ≤ E_Y`, `0 ≤ h`, `-1 < ν < 1`) and symmetric strain and change-of-curvature tensors.
2. **Shape Operator and Kinematic Tensors**: The Weingarten formula `surfShapeOp X u (N u) = -dN`,
   symmetry of the shape operator and change-of-curvature tensor for `C²` immersions,
   `E = ½ (U² - G)`, and symmetry of the Green–Lagrange strain tensor.
3. **Polar Decomposition and `Spin(3)` Rotors**: Preservation of `EuclideanSpace.cross3` under
   `spinAct`, Eq. (5) for the normal rotor transformation, polar decomposition `R_op U = F` and
   `F̄ R_op = U`, and lifting of `polarRotOp` to a rotor in
   `spinGroup (TauCeti.realCliffordForm 3 0)`.
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1710_11542

section EnergyIdentities

/-- Koiter's shell deformation energy expands into its stretching and bending trace terms. -/
theorem deformationEnergy_eq_stretching_add_bending {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (E_ten H_ten : Module.End ℝ W) :
    deformationEnergy E_Y ν h E_ten H_ten =
      (E_Y * h / (2 * (1 - ν ^ 2))) *
        ((1 - ν) * LinearMap.trace ℝ W (E_ten * E_ten) +
          ν * (LinearMap.trace ℝ W E_ten) ^ 2) +
      (E_Y * h ^ 3 / (24 * (1 - ν ^ 2))) *
        ((1 - ν) * LinearMap.trace ℝ W (H_ten * H_ten) +
          ν * (LinearMap.trace ℝ W H_ten) ^ 2) := by
  rw [deformationEnergy_def, stretchingEnergy_def, bendingEnergy_def]

/-- For a symmetric endomorphism `A` on a finite-dimensional real inner product space,
`trace(A²)` is nonnegative. -/
theorem trace_mul_self_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {A : Module.End ℝ W} (hA : A.IsSymmetric) :
    0 ≤ LinearMap.trace ℝ W (A * A) :=
  LinearMap.trace_mul_self_nonneg hA

/-- For a symmetric endomorphism `A` on a 2-dimensional real inner product space,
`(trace A)² ≤ 2 * trace(A²)`. -/
theorem sq_trace_le_two_mul_trace_mul_self {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2)
    {A : Module.End ℝ W} (hA : A.IsSymmetric) :
    (LinearMap.trace ℝ W A) ^ 2 ≤ 2 * LinearMap.trace ℝ W (A * A) :=
  LinearMap.sq_trace_le_two_mul_trace_mul_self hdim hA

/-- Nonnegativity of the Koiter stretching energy on a 2-dimensional tangent space for physical
material parameters (`0 ≤ E_Y`, `0 ≤ h`, `-1 < ν < 1`) and symmetric strain tensor. -/
theorem stretchingEnergy_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2) {E_Y ν h : ℝ}
    (hE : 0 ≤ E_Y) (hh : 0 ≤ h) (hν1 : -1 < ν) (hν2 : ν < 1)
    {E_ten : Module.End ℝ W} (hEten : E_ten.IsSymmetric) :
    0 ≤ stretchingEnergy E_Y ν h E_ten := by
  rw [stretchingEnergy_def]
  have hden : 0 < 2 * (1 - ν ^ 2) := by nlinarith
  exact mul_nonneg (div_nonneg (mul_nonneg hE hh) hden.le)
    (LinearMap.quadratic_trace_nonneg hdim hν1 hν2 hEten)

/-- Nonnegativity of the Koiter bending energy on a 2-dimensional tangent space for physical
material parameters (`0 ≤ E_Y`, `0 ≤ h`, `-1 < ν < 1`) and symmetric change-of-curvature tensor. -/
theorem bendingEnergy_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2) {E_Y ν h : ℝ}
    (hE : 0 ≤ E_Y) (hh : 0 ≤ h) (hν1 : -1 < ν) (hν2 : ν < 1)
    {H_ten : Module.End ℝ W} (hHten : H_ten.IsSymmetric) :
    0 ≤ bendingEnergy E_Y ν h H_ten := by
  rw [bendingEnergy_def]
  have hden : 0 < 24 * (1 - ν ^ 2) := by nlinarith
  exact mul_nonneg (div_nonneg (mul_nonneg hE (pow_nonneg hh 3)) hden.le)
    (LinearMap.quadratic_trace_nonneg hdim hν1 hν2 hHten)

/-- Nonnegativity of Koiter's total deformation energy on a 2-dimensional tangent space. -/
theorem deformationEnergy_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ W = 2) {E_Y ν h : ℝ}
    (hE : 0 ≤ E_Y) (hh : 0 ≤ h) (hν1 : -1 < ν) (hν2 : ν < 1)
    {E_ten H_ten : Module.End ℝ W} (hEten : E_ten.IsSymmetric) (hHten : H_ten.IsSymmetric) :
    0 ≤ deformationEnergy E_Y ν h E_ten H_ten := by
  rw [deformationEnergy_def]
  exact add_nonneg (stretchingEnergy_nonneg hdim hE hh hν1 hν2 hEten)
    (bendingEnergy_nonneg hdim hE hh hν1 hν2 hHten)

end EnergyIdentities

section ShapeOperatorAndTensors

/-- Injectivity of the deformation gradient `F : T_B →ₗ[ℝ] T_S` when both `X` and `x` are
immersions at `u`. -/
theorem defGrad_injective {X x : E2 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    Function.Injective (defGrad X x u) :=
  InnerProductGeometry.deformationGradient_injective hX hx

/-- A vector in `E3` orthogonal to a unit normal of an injective map `E2 →L[ℝ] E3` lies in
its range. -/
theorem mem_range_of_inner_unit_normal_eq_zero {L : E2 →L[ℝ] E3}
    (hL : Function.Injective L) {n : E3} (hn_norm : ‖n‖ = 1) (hn_orth : n ∈ L.rangeᗮ)
    {w : E3} (hw : ⟪n, w⟫ = 0) :
    w ∈ L.range :=
  InnerProductGeometry.mem_range_of_inner_unit_normal_eq_zero
    (by simp) hL hn_norm hn_orth hw

/-- Weingarten equation: for an immersion `X : E2 → E3` that is `C²` at `u` and a differentiable
unit normal field `N`, the shape operator acts on tangent vectors as `-∂_Y N`. -/
theorem surfShapeOp_apply_eq_neg_fderiv_normal {X : E2 → E3} {N : E2 → E3} {u : E2}
    (hX2 : ContDiffAt ℝ 2 X u) (hX : Function.Injective (fderiv ℝ X u))
    (hN : DifferentiableAt ℝ N u)
    (hN_unit : ∀ᶠ y in 𝓝 u, ‖N y‖ = 1 ∧ N y ∈ (fderiv ℝ X y).rangeᗮ) (v : E2) :
    (surfShapeOp X u (N u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E3) =
      -fderiv ℝ N u v :=
  InnerProductGeometry.weingarten_surfaceShapeOperator
    (by simp) hX2 hX hN hN_unit v

/-- The surface shape operator is symmetric when `X` is `C²` at `u`. -/
theorem surfShapeOp_isSymmetric {X : E2 → E3} {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (N : E3) :
    (surfShapeOp X u N).IsSymmetric :=
  InnerProductGeometry.isSymmetric_surfaceShapeOperator hX2 N

/-- Pointwise evaluation of the change-of-curvature tensor `H = F̄ b F - B`. -/
theorem changeOfCurvature_apply (X x : E2 → E3) (u : E2) (E3_vec e3_vec : E3)
    (Y : (fderiv ℝ X u).range) :
    changeOfCurvature X x u E3_vec e3_vec Y =
      (defGrad X x u).adjoint (surfShapeOp x u e3_vec (defGrad X x u Y)) -
        surfShapeOp X u E3_vec Y := by
  rw [changeOfCurvature_def]
  rfl

/-- Symmetry of the change-of-curvature tensor when `X` and `x` are `C²` at `u`. -/
theorem isSymmetric_changeOfCurvature {X x : E2 → E3} {u : E2}
    (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u) (E3_vec e3_vec : E3) :
    (changeOfCurvature X x u E3_vec e3_vec).IsSymmetric :=
  InnerProductGeometry.isSymmetric_changeOfCurvature hX2 hx2 E3_vec e3_vec

/-- Green–Lagrange strain tensor expressed in terms of the right stretch tensor:
`E = ½ (U² - G)`. -/
theorem strainTensor_eq_stretchTensor_sq (X x : E2 → E3) (u : E2) :
    strainTensor X x u =
      (1 / 2 : ℝ) • (stretchTensor X x u * stretchTensor X x u - LinearMap.id) :=
  InnerProductGeometry.greenLagrangeStrain_eq_rightStretch_sq X x u

/-- Symmetry of the Green–Lagrange strain tensor. -/
theorem isSymmetric_strainTensor (X x : E2 → E3) (u : E2) :
    (strainTensor X x u).IsSymmetric :=
  InnerProductGeometry.isSymmetric_greenLagrangeStrain X x u

/-- Standing-hypothesis non-vacuity witness for `deformationEnergy_nonneg`: for the flat reference
immersion `X` and parabolic spatial plate `x` at `u = 0` with `E_Y = 1`, `ν = 1 / 2`, `h = 3 / 10`,
all hypotheses of `deformationEnergy_nonneg` hold simultaneously and `0 ≤ deformationEnergy`. -/
theorem koiter_energy_nonneg_nonvacuous :
    let X : E2 → E3 := fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0]
    let x : E2 → E3 := fun u ↦ WithLp.toLp 2 ![-u 1, u 0, (1 / 2 : ℝ) * (u 0) ^ 2]
    let E_Y : ℝ := 1
    let ν : ℝ := 1 / 2
    let h : ℝ := 3 / 10
    let n : E3 := WithLp.toLp 2 ![0, 0, 1]
    Module.finrank ℝ (fderiv ℝ X 0).range = 2 ∧
      0 ≤ E_Y ∧ 0 ≤ h ∧ -1 < ν ∧ ν < 1 ∧
      (strainTensor X x 0).IsSymmetric ∧
      (changeOfCurvature X x 0 n n).IsSymmetric ∧
      0 ≤ deformationEnergy E_Y ν h
        (strainTensor X x 0) (changeOfCurvature X x 0 n n) := by
  intro X x E_Y ν h n
  let toE3 : (Fin 3 → ℝ) →L[ℝ] E3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let Xclm : E2 →L[ℝ] E3 :=
    toE3.comp (ContinuousLinearMap.pi
      ![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (1 : Fin 2), 0])
  have hX_eq : X = ⇑Xclm := by
    ext u i
    fin_cases i <;> simp [X, Xclm, toE3]
  have hX2 : ContDiffAt ℝ 2 X 0 := by
    rw [hX_eq]
    exact Xclm.contDiff.contDiffAt
  have hX_inj : Function.Injective (fderiv ℝ X 0) := by
    rw [hX_eq, Xclm.fderiv]
    intro v w hvw
    have h0 := congrArg (fun z : E3 ↦ z 0) hvw
    have h1 := congrArg (fun z : E3 ↦ z 1) hvw
    simp [Xclm, toE3] at h0 h1
    ext i
    fin_cases i <;> assumption
  have hdim : Module.finrank ℝ (fderiv ℝ X 0).range = 2 := by
    have hinj : Function.Injective (fderiv ℝ X 0 : E2 →ₗ[ℝ] E3) := hX_inj
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have h0 : ContDiff ℝ 2 (fun u : E2 ↦ -u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  have h1 : ContDiff ℝ 2 (fun u : E2 ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h2 : ContDiff ℝ 2 (fun u : E2 ↦ (1 / 2 : ℝ) * (u 0) ^ 2) :=
    (contDiff_const (c := (1 / 2 : ℝ))).mul (h1.pow 2)
  have hpi : ContDiff ℝ 2 (fun u : E2 ↦ ![-u 1, u 0, (1 / 2 : ℝ) * (u 0) ^ 2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa [one_div] using h2
  have hx2 : ContDiffAt ℝ 2 x 0 := (toE3.contDiff.comp hpi).contDiffAt
  have hE : 0 ≤ E_Y := by norm_num [E_Y]
  have hh : 0 ≤ h := by norm_num [h]
  have hν1 : -1 < ν := by norm_num [ν]
  have hν2 : ν < 1 := by norm_num [ν]
  have hEten : (strainTensor X x 0).IsSymmetric := isSymmetric_strainTensor X x 0
  have hHten : (changeOfCurvature X x 0 n n).IsSymmetric :=
    isSymmetric_changeOfCurvature hX2 hx2 n n
  have hdef :
      0 ≤ deformationEnergy E_Y ν h
        (strainTensor X x 0) (changeOfCurvature X x 0 n n) :=
    deformationEnergy_nonneg hdim hE hh hν1 hν2 hEten hHten
  exact ⟨hdim, hE, hh, hν1, hν2, hEten, hHten, hdef⟩

end ShapeOperatorAndTensors

section PolarAndRotor

/-- The spin rotation action preserves the 3D cross product:
`R (a × b) R~ = (R a R~) × (R b R~)`. -/
theorem spinAct_cross3 (R : spinGroup (TauCeti.realCliffordForm 3 0)) (a b : E3) :
    spinAct R (EuclideanSpace.cross3 a b) =
      EuclideanSpace.cross3 (spinAct R a) (spinAct R b) :=
  CliffordAlgebra.spinThreeAct_cross3 R a b

/-- Normal transformation under a `Spin(3)` rotor for orthogonal vectors `E1 ⊥ E2`, Eq. (5)
(`Bending.tex:245-246`): `e₃ = -I₃ R E₁ E₂ R~ = R E₃ R~`. -/
theorem eq5_normal_rotor_eq (R : spinGroup (TauCeti.realCliffordForm 3 0)) {E1 E2 : E3}
    (hE12 : ⟪E1, E2⟫ = 0) :
    ιE3 (EuclideanSpace.cross3 (spinAct R E1) (spinAct R E2)) =
      -pseudoscalar3 * ((R : Cl3) * (ιE3 E1 * ιE3 E2) * CliffordAlgebra.reverse (R : Cl3)) ∧
    EuclideanSpace.cross3 (spinAct R E1) (spinAct R E2) =
      spinAct R (EuclideanSpace.cross3 E1 E2) :=
  CliffordAlgebra.normal_cross3_spinThreeAct_eq R hE12

/-- Polar decomposition of the deformation gradient: `R_op U = F`. -/
theorem polarRotOp_comp_stretchTensor (X x : E2 → E3) (u : E2) :
    polarRotOp X x u ∘ₗ stretchTensor X x u = defGrad X x u :=
  InnerProductGeometry.polarRotationFactor_comp_rightStretchTensor X x u

/-- Adjoint identity for the polar factor: `F̄ R_op = U` at nondegenerate points. -/
theorem adjoint_defGrad_comp_polarRotOp {X x : E2 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    (defGrad X x u).adjoint ∘ₗ polarRotOp X x u = stretchTensor X x u :=
  InnerProductGeometry.adjoint_deformationGradient_comp_polarRotationFactor hX hx

/-- Symmetry (self-adjointness) of the right stretch tensor: `Ū = U`. -/
theorem isSymmetric_stretchTensor (X x : E2 → E3) (u : E2) :
    (stretchTensor X x u).IsSymmetric :=
  InnerProductGeometry.isSymmetric_rightStretchTensor X x u

/-- Left orthogonality of the polar rotation factor at nondegenerate points: `R_op̄ R_op = id`. -/
theorem polarRotOp_adjoint_comp_self {X x : E2 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    (polarRotOp X x u).adjoint ∘ₗ polarRotOp X x u = LinearMap.id :=
  InnerProductGeometry.polarRotationFactor_adjoint_comp_self hX hx

/-- Right orthogonality of the polar rotation factor at nondegenerate points: `R_op R_op̄ = id`. -/
theorem polarRotOp_comp_adjoint {X x : E2 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u)) :
    polarRotOp X x u ∘ₗ (polarRotOp X x u).adjoint = LinearMap.id :=
  InnerProductGeometry.polarRotationFactor_comp_adjoint hX hx

private lemma det_basisFun_cross3 {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![a, b, EuclideanSpace.cross3 a b] = 1 := by
  let _ : Fact (Module.finrank ℝ E3 = 3) := ⟨finrank_euclideanSpace_fin⟩
  rw [← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    ← EuclideanSpace.inner_cross3_eq_volumeForm, EuclideanSpace.inner_cross3_eq_inner_cross3_left,
    real_inner_self_eq_norm_sq, norm_cross3_of_orthonormal ha hb hab, one_pow]

private lemma orthonormal_fin3 {a b c : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) :
    Orthonormal ℝ ![a, b, c] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq]
  · change ⟪a, a⟫ = 1; rw [real_inner_self_eq_norm_sq, ha, one_pow]
  · change ⟪a, b⟫ = 0; exact hab
  · change ⟪a, c⟫ = 0; exact hac
  · change ⟪b, a⟫ = 0; rw [real_inner_comm, hab]
  · change ⟪b, b⟫ = 1; rw [real_inner_self_eq_norm_sq, hb, one_pow]
  · change ⟪b, c⟫ = 0; exact hbc
  · change ⟪c, a⟫ = 0; rw [real_inner_comm, hac]
  · change ⟪c, b⟫ = 0; rw [real_inner_comm, hbc]
  · change ⟪c, c⟫ = 1; rw [real_inner_self_eq_norm_sq, hc, one_pow]

/-- Existence of a `Spin(3)` rotor lifting the polar rotation `polarRotOp X x u` on `T_B` and
sending the reference normal `E1 × E2` to the spatial normal `(R_op E1) × (R_op E2)`. -/
theorem exists_spinGroup_polarRotOp {X x : E2 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    {E1 E2_vec : (fderiv ℝ X u).range} (hE1 : ‖E1‖ = 1) (hE2 : ‖E2_vec‖ = 1)
    (hE12 : ⟪E1, E2_vec⟫ = 0) :
    ∃ R : spinGroup (TauCeti.realCliffordForm 3 0),
      (∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct R (Y : E3)) ∧
        EuclideanSpace.cross3 (polarRotOp X x u E1 : E3) (polarRotOp X x u E2_vec : E3) =
          spinAct R (EuclideanSpace.cross3 (E1 : E3) (E2_vec : E3)) := by
  have hF : Function.Injective (defGrad X x u) := defGrad_injective hX hx
  let Riso := (defGrad X x u).polarIsometry hF
  have hRiso : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = (Riso Y : E3) := by
    intro Y
    rw [polarRotOp_def, ← (defGrad X x u).polarIsometry_toLinearMap hF]
    rfl
  let E1' : E3 := (E1 : E3)
  let E2' : E3 := (E2_vec : E3)
  let E3' : E3 := EuclideanSpace.cross3 E1' E2'
  let e1' : E3 := (polarRotOp X x u E1 : E3)
  let e2' : E3 := (polarRotOp X x u E2_vec : E3)
  let e3' : E3 := EuclideanSpace.cross3 e1' e2'
  have hE1' : ‖E1'‖ = 1 := hE1
  have hE2' : ‖E2'‖ = 1 := hE2
  have hE12' : ⟪E1', E2'⟫ = 0 := hE12
  have hE3' : ‖E3'‖ = 1 := norm_cross3_of_orthonormal hE1' hE2' hE12'
  have he1' : ‖e1'‖ = 1 := by
    dsimp [e1']
    rw [hRiso E1]
    exact (Riso.norm_map E1).trans hE1
  have he2' : ‖e2'‖ = 1 := by
    dsimp [e2']
    rw [hRiso E2_vec]
    exact (Riso.norm_map E2_vec).trans hE2
  have he12' : ⟪e1', e2'⟫ = 0 := by
    dsimp [e1', e2']
    rw [hRiso E1, hRiso E2_vec]
    exact (Riso.inner_map_map E1 E2_vec).trans hE12
  have he3' : ‖e3'‖ = 1 := norm_cross3_of_orthonormal he1' he2' he12'
  let vB : Fin 3 → E3 := ![E1', E2', E3']
  let vS : Fin 3 → E3 := ![e1', e2', e3']
  have hvB_orth : Orthonormal ℝ vB := orthonormal_fin3 hE1' hE2' hE3' hE12'
    (EuclideanSpace.inner_left_cross3 E1' E2') (EuclideanSpace.inner_right_cross3 E1' E2')
  have hvS_orth : Orthonormal ℝ vS := orthonormal_fin3 he1' he2' he3' he12'
    (EuclideanSpace.inner_left_cross3 e1' e2') (EuclideanSpace.inner_right_cross3 e1' e2')
  have hfinE3 : Fintype.card (Fin 3) = Module.finrank ℝ E3 := by simp
  let bB : Module.Basis (Fin 3) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank hvB_orth.linearIndependent hfinE3
  let bS : Module.Basis (Fin 3) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank hvS_orth.linearIndependent hfinE3
  have hbB_coe : ⇑bB = vB := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbS_coe : ⇑bS = vS := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hbB_orth : Orthonormal ℝ bB := by rwa [hbB_coe]
  have hbS_orth : Orthonormal ℝ bS := by rwa [hbS_coe]
  let Φ : E3 ≃ₗᵢ[ℝ] E3 := hbB_orth.equiv hbS_orth (Equiv.refl (Fin 3))
  have hΦ_vB : ∀ i : Fin 3, Φ (vB i) = vS i := fun i ↦ by
    have hi := hbB_orth.equiv_apply hbS_orth (Equiv.refl (Fin 3)) i
    simpa [Φ, hbB_coe, hbS_coe] using hi
  have hdet_vB : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det vB = 1 :=
    det_basisFun_cross3 hE1' hE2' hE12'
  have hdet_vS : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det vS = 1 :=
    det_basisFun_cross3 he1' he2' he12'
  have hΦ_det_lm : LinearMap.det (Φ : E3 →ₗ[ℝ] E3) = 1 := by
    have hcomp : ((Φ : E3 →ₗ[ℝ] E3) ∘ vB) = vS := funext hΦ_vB
    have hdet := Module.Basis.det_comp (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (Φ : E3 →ₗ[ℝ] E3) vB
    rw [hcomp, hdet_vS, hdet_vB, mul_one] at hdet
    exact hdet.symm
  let wEquiv : E3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let e' : (TauCeti.realCliffordForm 3 0).IsometryEquiv (TauCeti.realCliffordForm 3 0) :=
    { toLinearEquiv := wEquiv.symm.trans (Φ.toLinearEquiv.trans wEquiv)
      map_app' := fun m ↦ by
        have hm : ‖Φ (wEquiv.symm m)‖ ^ 2 = ‖wEquiv.symm m‖ ^ 2 := by
          rw [Φ.norm_map]
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three] at hm
        have h1 : ∀ z : E3,
            TauCeti.realCliffordForm 3 0 (wEquiv z) =
              (WithLp.ofLp z 0) ^ 2 + (WithLp.ofLp z 1) ^ 2 + (WithLp.ofLp z 2) ^ 2 := fun z ↦ by
          rw [TauCeti.realCliffordForm_three_zero_apply]
          rfl
        change TauCeti.realCliffordForm 3 0 (wEquiv (Φ (wEquiv.symm m))) =
          TauCeti.realCliffordForm 3 0 m
        rw [h1]
        have h2 : TauCeti.realCliffordForm 3 0 m =
            (WithLp.ofLp (wEquiv.symm m) 0) ^ 2 + (WithLp.ofLp (wEquiv.symm m) 1) ^ 2 +
              (WithLp.ofLp (wEquiv.symm m) 2) ^ 2 := by
          rw [TauCeti.realCliffordForm_three_zero_apply]
          rfl
        rw [h2, hm] }
  have he'_det : LinearEquiv.det e'.toLinearEquiv = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det, Units.val_one]
    change LinearMap.det ((wEquiv.symm.trans (Φ.toLinearEquiv.trans wEquiv)) :
      (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 1
    have hconj : ((wEquiv.symm.trans (Φ.toLinearEquiv.trans wEquiv)) :
        (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
        (wEquiv : E3 →ₗ[ℝ] (Fin 3 → ℝ)) ∘ₗ (Φ : E3 →ₗ[ℝ] E3) ∘ₗ
          (wEquiv.symm : (Fin 3 → ℝ) →ₗ[ℝ] E3) := by
      ext m i
      rfl
    rw [hconj, LinearMap.det_conj _ wEquiv, hΦ_det_lm]
  obtain ⟨R, hR⟩ := (QuadraticMap.IsometryEquiv.exists_spinVectorAction_eq_iff_det_eq_one
    (TauCeti.posDef_realCliffordForm_zero 3)
    (QuadraticMap.IsometryEquiv.refl (TauCeti.realCliffordForm 3 0)) e').mpr (by
      have hrefl : ((QuadraticMap.IsometryEquiv.refl (TauCeti.realCliffordForm 3 0)).symm.trans
          e').toLinearEquiv = e'.toLinearEquiv := by
        ext m i
        rfl
      rw [hrefl]
      exact he'_det)
  have hspin_eq : ∀ z : E3, spinAct R z = Φ z := fun z ↦ by
    have hz := hR (WithLp.ofLp z)
    change CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R (WithLp.ofLp z) =
      e' (WithLp.ofLp z) at hz
    rw [spinAct_apply]
    change WithLp.toLp 2 (CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R
      (WithLp.ofLp z)) = Φ z
    rw [hz]
    rfl
  refine ⟨R, ?_, ?_⟩
  · have hT_orth : Orthonormal ℝ ![E1, E2_vec] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq]
      · rw [real_inner_self_eq_norm_sq, hE1, one_pow]
      · exact hE12
      · rw [real_inner_comm, hE12]
      · rw [real_inner_self_eq_norm_sq, hE2, one_pow]
    have hfinT : Fintype.card (Fin 2) = Module.finrank ℝ (fderiv ℝ X u).range := by
      have hinj : Function.Injective (fderiv ℝ X u : E2 →ₗ[ℝ] E3) := hX
      rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin, Fintype.card_fin]
    let bT : Module.Basis (Fin 2) ℝ (fderiv ℝ X u).range :=
      basisOfLinearIndependentOfCardEqFinrank hT_orth.linearIndependent hfinT
    let L₁ : (fderiv ℝ X u).range →ₗ[ℝ] E3 :=
      (fderiv ℝ x u).range.subtype.comp (polarRotOp X x u)
    let L₂ : (fderiv ℝ X u).range →ₗ[ℝ] E3 :=
      (Φ : E3 →ₗ[ℝ] E3).comp (fderiv ℝ X u).range.subtype
    have hL : L₁ = L₂ := bT.ext fun i ↦ by
      have hi : bT i = ![E1, E2_vec] i :=
        congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
      rw [hi]
      fin_cases i
      · change (polarRotOp X x u E1 : E3) = Φ E1'
        simpa [e1', vB, vS] using (hΦ_vB 0).symm
      · change (polarRotOp X x u E2_vec : E3) = Φ E2'
        simpa [e2', vB, vS] using (hΦ_vB 1).symm
    intro Y
    rw [hspin_eq (Y : E3)]
    exact LinearMap.congr_fun hL Y
  · rw [hspin_eq E3']
    exact (hΦ_vB 2).symm

end PolarAndRotor

end Papers.arxiv_1710_11542

end
