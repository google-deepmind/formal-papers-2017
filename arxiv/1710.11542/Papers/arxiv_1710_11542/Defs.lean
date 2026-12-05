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

public import PaperLib.Analysis.Calculus.VectorCalculus.CrossProduct
public import PaperLib.Geometry.Riemannian.SurfaceWeingarten
public import PaperLib.LinearAlgebra.CliffordAlgebra.EuclideanThreeDuality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
public import TauCeti.Analysis.InnerProductSpace.ShapeOperator
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Three
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

/-!
# Core Definitions for Shell Curvature in Geometric Algebra

Shared carriers, Euclidean 3D Clifford algebra operations, shape operators, deformation gradient
polar factors, strain tensors, and shell energy functionals for the formalization of
Gregory–Agarwal–Lasenby (*Using geometric algebra to represent curvature in shell theory with
applications to Starling resistors*, arXiv:1710.11542v1).

## Conventions
- Reference parameter domain coordinates live in `E2 := EuclideanSpace ℝ (Fin 2)` and ambient
  3-dimensional Euclidean space is `E3 := EuclideanSpace ℝ (Fin 3)`.
- Paper 1-based tangent indices `1, 2` and ambient indices `1, 2, 3` map to `Fin 2` (`0, 1`) and
  `Fin 3` (`0, 1, 2`), with index `2 : Fin 3` playing the role of the surface unit normal `e₃`.
- Geometric algebra computations use `Cl3 := CliffordAlgebra (TauCeti.realCliffordForm 3 0)`,
  where unit vectors square to `+1`, the pseudoscalar `I₃ = e₀ e₁ e₂` squares to `-1`, and
  `a × b = -I₃ (a ∧ b)` (using canonical `EuclideanSpace.cross3` for `×`,
  `CliffordAlgebra.euclideanThree*` from `EuclideanThreeDuality`, and
  `InnerProductGeometry.*` from `SurfaceWeingarten`).
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_1710_11542

/-- Two-dimensional Euclidean parameter space `ℝ²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional ambient Euclidean space `𝔼³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Clifford algebra `Cl(3, 0)` of three-dimensional Euclidean space `𝔼³`. -/
abbrev Cl3 : Type := CliffordAlgebra (TauCeti.realCliffordForm 3 0)

section CliffordDefs

/-- Continuous linear inclusion of `E3` into `Cl3`. -/
abbrev ιE3 : E3 →L[ℝ] Cl3 := CliffordAlgebra.euclideanThreeVec

theorem ιE3_apply (v : E3) :
    ιE3 v = CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0) (WithLp.ofLp v) :=
  CliffordAlgebra.euclideanThreeVec_apply v

theorem ιE3_def :
    ιE3 = ((CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap).toContinuousLinearMap :=
  CliffordAlgebra.euclideanThreeVec_def

/-- Wedge bivector `a ∧ b` embedded in `Cl3`. -/
abbrev bivectorE3 : E3 →ₗ[ℝ] E3 →ₗ[ℝ] Cl3 := CliffordAlgebra.euclideanThreeBivector

theorem bivectorE3_apply (a b : E3) :
    bivectorE3 a b =
      CliffordAlgebra.bivector (TauCeti.realCliffordForm 3 0) (WithLp.ofLp a) (WithLp.ofLp b) :=
  CliffordAlgebra.euclideanThreeBivector_apply a b

/-- Clifford commutator product `A × B = ½ (A B - B A)`. -/
abbrev commProd (A B : Cl3) : Cl3 := CliffordAlgebra.commutatorProd (R := ℝ) A B

theorem commProd_def (A B : Cl3) : commProd A B = (1 / 2 : ℝ) • (A * B - B * A) := by
  rw [commProd, CliffordAlgebra.commutatorProd_def]
  simp [invOf_eq_inv, one_div]

/-- Predicate for pure bivectors (grade-2 elements) in `Cl3`. -/
abbrev IsPureBivector (B : Cl3) : Prop :=
  CliffordAlgebra.IsPureBivector (TauCeti.realCliffordForm 3 0) B

theorem isPureBivector_iff (B : Cl3) :
    IsPureBivector B ↔
      B ∈ CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) ∧ CliffordAlgebra.reverse B = -B :=
  CliffordAlgebra.isPureBivector_realCliffordForm_three_zero_iff B

/-- Inner contraction `x · B` of a vector `x : E3` with a bivector `B : Cl3`, extracted as a
vector in `E3` via `CliffordAlgebra.ιInv`. -/
abbrev vecDotBivector (x : E3) (B : Cl3) : E3 :=
  CliffordAlgebra.euclideanThreeVecDotBivector x B

theorem vecDotBivector_def (x : E3) (B : Cl3) :
    vecDotBivector x B =
      WithLp.toLp 2 (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0) (commProd (ιE3 x) B)) :=
  CliffordAlgebra.euclideanThreeVecDotBivector_def x B

/-- The unit pseudoscalar `I₃ = e₀ e₁ e₂` in `Cl3`. -/
abbrev pseudoscalar3 : Cl3 := CliffordAlgebra.euclideanThreePseudoscalar

theorem pseudoscalar3_def :
    pseudoscalar3 =
      ([Pi.single (0 : Fin 3) (1 : ℝ), Pi.single 1 1, Pi.single 2 1].map
        (CliffordAlgebra.ι (TauCeti.realCliffordForm 3 0))).prod :=
  CliffordAlgebra.euclideanThreePseudoscalar_def

/-- Vector rotation action of `spinGroup (realCliffordForm 3 0)` on `E3`, given by `v ↦ R v R~`. -/
abbrev spinAct (R : spinGroup (TauCeti.realCliffordForm 3 0)) : E3 ≃ₗᵢ[ℝ] E3 :=
  CliffordAlgebra.spinThreeAct R

theorem spinAct_apply (R : spinGroup (TauCeti.realCliffordForm 3 0)) (v : E3) :
    spinAct R v =
      WithLp.toLp 2 (CliffordAlgebra.spinVectorAction (TauCeti.realCliffordForm 3 0) R v.ofLp) :=
  CliffordAlgebra.spinThreeAct_apply R v

end CliffordDefs

section ShellKinematicsDefs

/-- Stretching energy term from Koiter's deformation energy, Eq. (1) (`Bending.tex:137-138`):
`E h / (2 (1 - ν²)) * ((1 - ν) tr(E²) + ν (tr E)²)`. -/
def stretchingEnergy {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (E_ten : Module.End ℝ W) : ℝ :=
  (E_Y * h / (2 * (1 - ν ^ 2))) *
    ((1 - ν) * LinearMap.trace ℝ W (E_ten * E_ten) + ν * (LinearMap.trace ℝ W E_ten) ^ 2)

/-- Bending energy term from Koiter's deformation energy, Eq. (1) (`Bending.tex:138-139`):
`E h³ / (24 (1 - ν²)) * ((1 - ν) tr(H²) + ν (tr H)²)`. -/
def bendingEnergy {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (H_ten : Module.End ℝ W) : ℝ :=
  (E_Y * h ^ 3 / (24 * (1 - ν ^ 2))) *
    ((1 - ν) * LinearMap.trace ℝ W (H_ten * H_ten) + ν * (LinearMap.trace ℝ W H_ten) ^ 2)

/-- Koiter shell deformation energy `ρ₀ U`, Eq. (1) (`Bending.tex:135-140`). -/
def deformationEnergy {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (E_ten H_ten : Module.End ℝ W) : ℝ :=
  stretchingEnergy E_Y ν h E_ten + bendingEnergy E_Y ν h H_ten

theorem stretchingEnergy_def {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (E_ten : Module.End ℝ W) :
    stretchingEnergy E_Y ν h E_ten = (E_Y * h / (2 * (1 - ν ^ 2))) *
      ((1 - ν) * LinearMap.trace ℝ W (E_ten * E_ten) +
        ν * (LinearMap.trace ℝ W E_ten) ^ 2) := by
  rw [stretchingEnergy]

theorem bendingEnergy_def {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (H_ten : Module.End ℝ W) :
    bendingEnergy E_Y ν h H_ten = (E_Y * h ^ 3 / (24 * (1 - ν ^ 2))) *
      ((1 - ν) * LinearMap.trace ℝ W (H_ten * H_ten) +
        ν * (LinearMap.trace ℝ W H_ten) ^ 2) := by
  rw [bendingEnergy]

theorem deformationEnergy_def {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_Y ν h : ℝ) (E_ten H_ten : Module.End ℝ W) :
    deformationEnergy E_Y ν h E_ten H_ten =
      stretchingEnergy E_Y ν h E_ten + bendingEnergy E_Y ν h H_ten := by
  rw [deformationEnergy]

/-- Linear isomorphism `E2 ≃ₗ[ℝ] (fderiv ℝ X u).range` when `X` is an immersion at `u`. -/
abbrev tangentEquiv (X : E2 → E3) (u : E2) (hX : Function.Injective (fderiv ℝ X u)) :
    E2 ≃ₗ[ℝ] (fderiv ℝ X u).range :=
  InnerProductGeometry.immersionTangentEquiv X u hX

theorem coe_tangentEquiv_apply (X : E2 → E3) (u : E2) (hX : Function.Injective (fderiv ℝ X u))
    (v : E2) : (tangentEquiv X u hX v : E3) = fderiv ℝ X u v :=
  InnerProductGeometry.coe_immersionTangentEquiv_apply X u hX v

theorem tangentEquiv_symm_fderiv (X : E2 → E3) (u : E2) (hX : Function.Injective (fderiv ℝ X u))
    (v : E2) :
    (tangentEquiv X u hX).symm ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ = v :=
  InnerProductGeometry.immersionTangentEquiv_symm_fderiv X u hX v

/-- Deformation gradient `F : T_B →ₗ[ℝ] T_S` pushing forward reference tangents to spatial
tangents (`0` if `fderiv ℝ X u` is not injective). -/
abbrev defGrad (X x : E2 → E3) (u : E2) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range :=
  InnerProductGeometry.deformationGradient X x u

theorem defGrad_apply_fderiv (X x : E2 → E3) (u : E2) (hX : Function.Injective (fderiv ℝ X u))
    (v : E2) :
    (defGrad X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E3) = fderiv ℝ x u v :=
  InnerProductGeometry.deformationGradient_apply_fderiv X x u hX v

/-- Shape operator `B : T_B →ₗ[ℝ] T_B` on the reference surface tangent space, conjugating
`TauCeti.shapeOperator` along `tangentEquiv` (`0` if `fderiv ℝ X u` is not injective). -/
abbrev surfShapeOp (X : E2 → E3) (u : E2) (N : E3) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  InnerProductGeometry.surfaceShapeOperator X u N

theorem surfShapeOp_apply_fderiv (X : E2 → E3) (u : E2) (hX : Function.Injective (fderiv ℝ X u))
    (N : E3) (v : E2) :
    (surfShapeOp X u N ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E3) =
      fderiv ℝ X u (TauCeti.shapeOperator X u N v) :=
  InnerProductGeometry.surfaceShapeOperator_apply_fderiv X u hX N v

/-- Change of curvature tensor `H = F̄ b F - B` on `T_B`, Eq. (3) (`Bending.tex:204`). -/
abbrev changeOfCurvature (X x : E2 → E3) (u : E2) (E3_vec e3_vec : E3) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  InnerProductGeometry.changeOfCurvature X x u E3_vec e3_vec

theorem changeOfCurvature_def (X x : E2 → E3) (u : E2) (E3_vec e3_vec : E3) :
    changeOfCurvature X x u E3_vec e3_vec =
      (defGrad X x u).adjoint ∘ₗ surfShapeOp x u e3_vec ∘ₗ defGrad X x u -
        surfShapeOp X u E3_vec :=
  InnerProductGeometry.changeOfCurvature_def X x u E3_vec e3_vec

/-- Green-Lagrange strain tensor `E = ½ (F̄ F - G)` on `T_B`, Eq. (4) (`Bending.tex:215`). -/
abbrev strainTensor (X x : E2 → E3) (u : E2) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  InnerProductGeometry.greenLagrangeStrain X x u

theorem strainTensor_def (X x : E2 → E3) (u : E2) :
    strainTensor X x u =
      (1 / 2 : ℝ) • ((defGrad X x u).adjoint ∘ₗ defGrad X x u - LinearMap.id) :=
  InnerProductGeometry.greenLagrangeStrain_def X x u

/-- Right stretch tensor `U = |F| = (F̄ F)^{1/2}` on `T_B`. -/
abbrev stretchTensor (X x : E2 → E3) (u : E2) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range :=
  InnerProductGeometry.rightStretchTensor X x u

theorem stretchTensor_def (X x : E2 → E3) (u : E2) :
    stretchTensor X x u = (defGrad X x u).operatorAbs :=
  InnerProductGeometry.rightStretchTensor_def X x u

/-- Polar rotation `R_op : T_B →ₗ[ℝ] T_S` in `F = R_op U`. -/
abbrev polarRotOp (X x : E2 → E3) (u : E2) :
    (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ x u).range :=
  InnerProductGeometry.polarRotationFactor X x u

theorem polarRotOp_def (X x : E2 → E3) (u : E2) :
    polarRotOp X x u = (defGrad X x u).polarFactor :=
  InnerProductGeometry.polarRotationFactor_def X x u

/-- Ambient extension `F̄_amb : E3 →ₗ[ℝ] T_B` via orthogonal projection onto `T_S` followed by
`F̄`, agreeing with `F̄` on all vectors tangential to `S`. -/
abbrev adjointAmb (X x : E2 → E3) (u : E2) (v : E3) : (fderiv ℝ X u).range :=
  InnerProductGeometry.ambientAdjointExtension X x u v

theorem adjointAmb_def (X x : E2 → E3) (u : E2) (v : E3) :
    adjointAmb X x u v =
      (defGrad X x u).adjoint ((fderiv ℝ x u).range.orthogonalProjectionOnto v) :=
  InnerProductGeometry.ambientAdjointExtension_def X x u v

theorem adjointAmb_apply_mem (X x : E2 → E3) (u : E2) {v : E3}
    (hv : v ∈ (fderiv ℝ x u).range) :
    adjointAmb X x u v = (defGrad X x u).adjoint ⟨v, hv⟩ :=
  InnerProductGeometry.ambientAdjointExtension_apply_mem X x u hv

end ShellKinematicsDefs

end Papers.arxiv_1710_11542

end
