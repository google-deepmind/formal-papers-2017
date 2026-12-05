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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Papers.arxiv_1710_11542.ShellKinematics
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

/-!
# Parabolic Plate Immersion Pair and Smooth Spin Rotor

Coordinate/bivector basis helper and Section 2 counterexample geometry for
Gregory–Agarwal–Lasenby (*Using geometric algebra to represent curvature in shell theory with
applications to Starling resistors*, arXiv:1710.11542v1), proved under standard Lean axioms:

1. **2D Basis Vector**: Standard orthonormal coordinate vector `basisVec2` of `E2` (reusing `Cl3`
   basis vectors and bivectors from `CliffordAlgebra3D`).
2. **Smooth Immersion Pair & Normals**: Flat reference plane `planeImmersion`, parabolic plate
   `parabolicPlate`, their derivatives/injectivity, and smooth unit normals `planeNormal`,
   `parabolicNormal`.
3. **Smooth Spin Rotor & Bivector Logarithm**: `parabolicRotor`, polar rotation compatibility
   `spinAct_parabolicRotor_polar`, `parabolicAngle`, `parabolicUnitBivector`,
   `parabolicBivector`, `parabolicRotor_eq_exp`, and `ContDiff ℝ 1` regularity.
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace

namespace Papers.arxiv_1710_11542

/-! ### 1. Basis Vectors for `E2` -/

section BasisAndBivectors

/-- Standard basis vector `e_i` of `E2`. -/
def basisVec2 (i : Fin 2) : E2 := WithLp.toLp 2 (Pi.single i 1)

theorem basisVec2_def (i : Fin 2) : basisVec2 i = WithLp.toLp 2 (Pi.single i 1) := by rw [basisVec2]

@[simp]
theorem basisVec2_apply (i j : Fin 2) : basisVec2 i j = if j = i then 1 else 0 := by
  simp [basisVec2]

end BasisAndBivectors

/-! ### 2. Explicit Smooth Immersion Pair (`parabolicPlate`) -/

section ParabolicPlate

/-- Flat reference plane immersion `(u₀, u₁) ↦ (u₀, u₁, 0)`. -/
def planeImmersion (u : E2) : E3 := WithLp.toLp 2 ![u 0, u 1, 0]

@[simp]
theorem planeImmersion_apply (u : E2) : planeImmersion u = WithLp.toLp 2 ![u 0, u 1, 0] := by
  rw [planeImmersion]

/-- Parabolic spatial plate immersion `(u₀, u₁) ↦ (-u₁, u₀, ½ u₀²)`. -/
def parabolicPlate (u : E2) : E3 := WithLp.toLp 2 ![-u 1, u 0, (1 / 2 : ℝ) * (u 0) ^ 2]

theorem parabolicPlate_apply (u : E2) :
    parabolicPlate u = WithLp.toLp 2 ![-u 1, u 0, (1 / 2 : ℝ) * (u 0) ^ 2] := by
  rw [parabolicPlate]

/-- Constant unit normal `(0, 0, 1)` to `planeImmersion`. -/
def planeNormal (_ : E2) : E3 := WithLp.toLp 2 ![0, 0, 1]

@[simp]
theorem planeNormal_apply (u : E2) : planeNormal u = WithLp.toLp 2 ![0, 0, 1] := by
  rw [planeNormal]

/-- Unit normal `(0, -u₀ / √(1 + u₀²), 1 / √(1 + u₀²))` to `parabolicPlate`. -/
def parabolicNormal (u : E2) : E3 :=
  WithLp.toLp 2 ![0, -u 0 / Real.sqrt (1 + (u 0) ^ 2), 1 / Real.sqrt (1 + (u 0) ^ 2)]

theorem parabolicNormal_apply (u : E2) :
    parabolicNormal u =
      WithLp.toLp 2 ![0, -u 0 / Real.sqrt (1 + (u 0) ^ 2), 1 / Real.sqrt (1 + (u 0) ^ 2)] := by
  rw [parabolicNormal]

/-- Continuous linear map identifying `Fin 3 → ℝ` with `E3`. -/
def toE3CLM : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

@[simp]
theorem toE3CLM_apply (v : Fin 3 → ℝ) : toE3CLM v = WithLp.toLp 2 v := by rw [toE3CLM]; rfl

/-- Linear map realizing `planeImmersion`. -/
def planeImmersionCLM : E2 →L[ℝ] E3 :=
  toE3CLM.comp (ContinuousLinearMap.pi
    ![EuclideanSpace.proj (0 : Fin 2), EuclideanSpace.proj (1 : Fin 2), 0])

@[simp]
theorem planeImmersionCLM_apply (v : E2) :
    planeImmersionCLM v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  ext i; fin_cases i <;> simp [planeImmersionCLM]

theorem planeImmersion_eq_clm : planeImmersion = ⇑planeImmersionCLM := by
  ext u i; fin_cases i <;> simp

theorem contDiff_planeImmersion : ContDiff ℝ 2 planeImmersion := by
  rw [planeImmersion_eq_clm]; exact planeImmersionCLM.contDiff

theorem fderiv_planeImmersion (u v : E2) :
    fderiv ℝ planeImmersion u v = WithLp.toLp 2 ![v 0, v 1, 0] := by
  rw [planeImmersion_eq_clm, planeImmersionCLM.fderiv, planeImmersionCLM_apply]

theorem injective_fderiv_planeImmersion (u : E2) :
    Function.Injective (fderiv ℝ planeImmersion u) := by
  intro v w hvw
  have h0 := congrArg (fun x : E3 ↦ x 0) hvw
  have h1 := congrArg (fun x : E3 ↦ x 1) hvw
  rw [fderiv_planeImmersion, fderiv_planeImmersion] at h0 h1
  ext i; fin_cases i <;> simpa using ‹_›

theorem contDiff_parabolicPlate : ContDiff ℝ 2 parabolicPlate := by
  have h0 : ContDiff ℝ 2 (fun u : E2 ↦ -u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  have h1 : ContDiff ℝ 2 (fun u : E2 ↦ u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h2 : ContDiff ℝ 2 (fun u : E2 ↦ (1 / 2 : ℝ) * (u 0) ^ 2) :=
    (contDiff_const (c := (1 / 2 : ℝ))).mul (h1.pow 2)
  have hpi : ContDiff ℝ 2 (fun u : E2 ↦ ![-u 1, u 0, (1 / 2 : ℝ) * (u 0) ^ 2]) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa [one_div] using h2
  exact toE3CLM.contDiff.comp hpi

/-- Constant part of the differential of `parabolicPlate`. -/
def parabolicDF0 : E2 →L[ℝ] E3 :=
  toE3CLM.comp (ContinuousLinearMap.pi
    ![-(EuclideanSpace.proj (1 : Fin 2)), EuclideanSpace.proj (0 : Fin 2), 0])

/-- Linear-in-`u₀` part of the differential of `parabolicPlate`. -/
def parabolicDF1 : E2 →L[ℝ] E3 :=
  toE3CLM.comp (ContinuousLinearMap.pi ![0, 0, EuclideanSpace.proj (0 : Fin 2)])

/-- Differential `u ↦ parabolicDF0 + u 0 • parabolicDF1` of `parabolicPlate`. -/
def parabolicDF (u : E2) : E2 →L[ℝ] E3 := parabolicDF0 + u 0 • parabolicDF1

@[simp]
theorem parabolicDF0_apply (v : E2) : parabolicDF0 v = WithLp.toLp 2 ![-v 1, v 0, 0] := by
  ext i; fin_cases i <;> simp [parabolicDF0]

@[simp]
theorem parabolicDF1_apply (v : E2) : parabolicDF1 v = WithLp.toLp 2 ![0, 0, v 0] := by
  ext i; fin_cases i <;> simp [parabolicDF1]

theorem parabolicDF_def (u : E2) : parabolicDF u = parabolicDF0 + u 0 • parabolicDF1 := by
  rw [parabolicDF]

theorem parabolicDF_eq :
    parabolicDF = (fun _ : E2 ↦ parabolicDF0) + fun y : E2 ↦ y 0 • parabolicDF1 := by
  ext u v; simp [parabolicDF]

theorem hasFDerivAt_parabolicPlate (u : E2) :
    HasFDerivAt parabolicPlate (parabolicDF u) u := by
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 : HasFDerivAt (fun y : E2 ↦ -y 1) (-p1) u := p1.hasFDerivAt.neg
  have h1 : HasFDerivAt (fun y : E2 ↦ y 0) p0 u := p0.hasFDerivAt
  have hsq : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (u 0) (u 0) := by
    convert (hasDerivAt_pow 2 (u 0)).const_mul (1 / 2 : ℝ) using 1; ring
  have h2 : HasFDerivAt (fun y : E2 ↦ (1 / 2 : ℝ) * (y 0) ^ 2) (u 0 • p0) u := by
    convert hsq.comp_hasFDerivAt u p0.hasFDerivAt using 1; ext y; rfl
  have hpi : HasFDerivAt (fun y : E2 ↦ ![-y 1, y 0, (1 / 2 : ℝ) * (y 0) ^ 2])
      (ContinuousLinearMap.pi ![-p1, p0, u 0 • p0]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa [one_div] using h2
  have hclm := toE3CLM.hasFDerivAt.comp u hpi
  have hlin : toE3CLM.comp (ContinuousLinearMap.pi ![-p1, p0, u 0 • p0]) = parabolicDF u := by
    ext v i; fin_cases i <;> simp [parabolicDF, p0, p1]
  rwa [hlin] at hclm

theorem fderiv_parabolicPlate (u v : E2) :
    fderiv ℝ parabolicPlate u v = WithLp.toLp 2 ![-v 1, v 0, u 0 * v 0] := by
  rw [(hasFDerivAt_parabolicPlate u).fderiv]
  ext i; fin_cases i <;> simp [parabolicDF]

theorem injective_fderiv_parabolicPlate (u : E2) :
    Function.Injective (fderiv ℝ parabolicPlate u) := by
  intro v w hvw
  have h0 := congrArg (fun x : E3 ↦ x 0) hvw
  have h1 := congrArg (fun x : E3 ↦ x 1) hvw
  rw [fderiv_parabolicPlate, fderiv_parabolicPlate] at h0 h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext i; fin_cases i <;> [exact h1; exact neg_inj.mp h0]

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
theorem contDiff_planeNormal : ContDiff ℝ 1 planeNormal := contDiff_const

theorem contDiff_parabolicNormal : ContDiff ℝ 1 parabolicNormal := by
  have hinv : ContDiff ℝ 1 (fun u : E2 ↦ (Real.sqrt (1 + (u 0) ^ 2))⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro u
    have harg : ContDiffAt ℝ 1 (fun y : E2 ↦ (1 : ℝ) + (y 0) ^ 2) u :=
      ((contDiff_const (c := (1 : ℝ))).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).pow 2)).contDiffAt
    exact (harg.sqrt (one_add_sq_pos (u 0)).ne').inv
      (Real.sqrt_pos.mpr (one_add_sq_pos (u 0))).ne'
  have h0 : ContDiff ℝ 1 (fun _ : E2 ↦ (0 : ℝ)) := contDiff_const
  have h1 : ContDiff ℝ 1 (fun u : E2 ↦ -u 0 / Real.sqrt (1 + (u 0) ^ 2)) := by
    simp_rw [div_eq_mul_inv]; exact ((EuclideanSpace.proj (𝕜 :=
      ℝ) (0 : Fin 2)).contDiff.neg).mul hinv
  have h2 : ContDiff ℝ 1 (fun u : E2 ↦ 1 / Real.sqrt (1 + (u 0) ^ 2)) := by
    simp_rw [one_div]; exact hinv
  have hpi : ContDiff ℝ 1 (fun u : E2 ↦
      ![0, -u 0 / Real.sqrt (1 + (u 0) ^ 2), 1 / Real.sqrt (1 + (u 0) ^ 2)]) := by
    rw [contDiff_pi]; intro i; fin_cases i <;> simpa using ‹_›
  exact toE3CLM.contDiff.comp hpi

theorem norm_planeNormal (u : E2) : ‖planeNormal u‖ = 1 := by
  have hsq : ‖planeNormal u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [planeNormal]
  nlinarith [norm_nonneg (planeNormal u)]

theorem planeNormal_mem_orth (u : E2) :
    planeNormal u ∈ (fderiv ℝ planeImmersion u).rangeᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change ⟪fderiv ℝ planeImmersion u v, planeNormal u⟫ = 0
  rw [fderiv_planeImmersion, planeNormal, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three]
  simp

theorem norm_parabolicNormal (u : E2) : ‖parabolicNormal u‖ = 1 := by
  have hpos := one_add_sq_pos (u 0)
  have hsq : ‖parabolicNormal u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [parabolicNormal, PiLp.toLp_apply]
    change 0 ^ 2 + (-u 0 / Real.sqrt (1 + (u 0) ^ 2)) ^ 2 +
      (1 / Real.sqrt (1 + (u 0) ^ 2)) ^ 2 = 1
    rw [div_pow, div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  nlinarith [norm_nonneg (parabolicNormal u)]

theorem parabolicNormal_mem_orth (u : E2) :
    parabolicNormal u ∈ (fderiv ℝ parabolicPlate u).rangeᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨v, rfl⟩
  change ⟪fderiv ℝ parabolicPlate u v, parabolicNormal u⟫ = 0
  rw [fderiv_parabolicPlate, parabolicNormal, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three]
  dsimp; ring

private lemma ι_unit_pair_mem_spin {i j : Fin 3} (hij : i ≠ j) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ι (TauCeti.realCliffordForm 3 0) (basisVec3 i).ofLp *
      ι (TauCeti.realCliffordForm 3 0) (a • (basisVec3 i).ofLp - b • (basisVec3 j).ofLp) ∈
      spinGroup (TauCeti.realCliffordForm 3 0) := by
  refine CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one _ _ ?_
  have h1 : TauCeti.realCliffordForm 3 0 (basisVec3 i).ofLp = 1 := by
    rw [TauCeti.realCliffordForm_three_zero_apply]
    fin_cases i <;> simp
  have h2 : TauCeti.realCliffordForm 3 0
      (a • (basisVec3 i).ofLp - b • (basisVec3 j).ofLp) = 1 := by
    rw [TauCeti.realCliffordForm_three_zero_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp_all [sq, add_comm]
  rw [h1, h2, one_mul]

private def rTiltCl (u : E2) : Cl3 :=
  ι (TauCeti.realCliffordForm 3 0) (basisVec3 1).ofLp *
    ι (TauCeti.realCliffordForm 3 0)
      (Real.cos (Real.arctan (u 0) / 2) • (basisVec3 1).ofLp -
        Real.sin (Real.arctan (u 0) / 2) • (basisVec3 2).ofLp)

private lemma rTiltCl_mem_spinGroup (u : E2) :
    rTiltCl u ∈ spinGroup (TauCeti.realCliffordForm 3 0) :=
  ι_unit_pair_mem_spin (by decide) (Real.cos_sq_add_sin_sq _)

private def r90Cl : Cl3 :=
  ι (TauCeti.realCliffordForm 3 0) (basisVec3 0).ofLp *
    ι (TauCeti.realCliffordForm 3 0)
      ((1 / Real.sqrt 2) • (basisVec3 0).ofLp - (1 / Real.sqrt 2) • (basisVec3 1).ofLp)

private lemma r90Cl_mem_spinGroup : r90Cl ∈ spinGroup (TauCeti.realCliffordForm 3 0) :=
  ι_unit_pair_mem_spin (by decide) (by norm_num)

/-- Explicit smooth spin-group rotor family sending the reference frame to the parabolic plate
frame and `planeNormal` to `parabolicNormal`. -/
def parabolicRotor (u : E2) : spinGroup (TauCeti.realCliffordForm 3 0) :=
  ⟨rTiltCl u, rTiltCl_mem_spinGroup u⟩ * ⟨r90Cl, r90Cl_mem_spinGroup⟩

private lemma rTiltCl_eq (u : E2) :
    rTiltCl u = Real.cos (Real.arctan (u 0) / 2) • (1 : Cl3) -
      Real.sin (Real.arctan (u 0) / 2) • b12 := by
  rw [rTiltCl, map_sub, map_smul, map_smul, ← ιE3_apply, ← ιE3_apply, mul_sub, mul_smul_comm,
    mul_smul_comm, ι_basisVec3_sq 1, ← b12_eq]

private lemma r90Cl_eq : r90Cl = (1 / Real.sqrt 2) • ((1 : Cl3) - b01) := by
  rw [r90Cl, map_sub, map_smul, map_smul, ← ιE3_apply, ← ιE3_apply, mul_sub, mul_smul_comm,
    mul_smul_comm, ι_basisVec3_sq 0, ← b01_eq, ← smul_sub]

/-- Scalar part `c₀(u)` of `parabolicRotor u`. -/
def c0 (u : E2) : ℝ := Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2
/-- `b20`-coefficient `c₁(u)` of `parabolicRotor u`. -/
def c1 (u : E2) : ℝ := Real.sin (Real.arctan (u 0) / 2) / Real.sqrt 2
/-- `b12`-coefficient `c₂(u)` of `parabolicRotor u`. -/
def c2 (u : E2) : ℝ := -Real.sin (Real.arctan (u 0) / 2) / Real.sqrt 2
/-- `b01`-coefficient `c₃(u)` of `parabolicRotor u`. -/
def c3 (u : E2) : ℝ := -Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2

theorem c0_apply (u : E2) : c0 u = Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2 := by rw [c0]
theorem c1_apply (u : E2) : c1 u = Real.sin (Real.arctan (u 0) / 2) / Real.sqrt 2 := by rw [c1]
theorem c2_apply (u : E2) : c2 u = -Real.sin (Real.arctan (u 0) / 2) / Real.sqrt 2 := by rw [c2]
theorem c3_apply (u : E2) : c3 u = -Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2 := by rw [c3]

theorem parabolicRotor_coe_eq (u : E2) :
    (parabolicRotor u : Cl3) =
      c0 u • (1 : Cl3) + c1 u • b20 + c2 u • b12 + c3 u • b01 := by
  change rTiltCl u * r90Cl = _
  rw [rTiltCl_eq, r90Cl_eq, mul_smul_comm, sub_mul, mul_sub, mul_sub,
    smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    mul_one, one_mul, b12_mul_b01]
  simp only [c0, c1, c2, c3, div_eq_mul_inv, smul_sub, smul_smul, neg_smul, neg_mul,
    one_mul, mul_one]
  rw [mul_comm (Real.sqrt 2)⁻¹ (Real.cos _), mul_comm (Real.sqrt 2)⁻¹ (Real.sin _)]
  module

private lemma spinAct_eq_of_mul_ιE3_eq (R : spinGroup (TauCeti.realCliffordForm 3 0))
    {v w : E3} (h : (R : Cl3) * ιE3 v = ιE3 w * (R : Cl3)) : spinAct R v = w := by
  rw [spinAct_apply]
  have h' : (R : Cl3) * ι (TauCeti.realCliffordForm 3 0) v.ofLp =
      ι (TauCeti.realCliffordForm 3 0) w.ofLp * (R : Cl3) := by
    simpa only [← ιE3_apply] using h
  rw [CliffordAlgebra.spinVectorAction_eq_of_mul_ι_eq (TauCeti.realCliffordForm 3 0) R h',
    WithLp.toLp_ofLp]

private lemma spinAct_r90_0 :
    spinAct ⟨r90Cl, r90Cl_mem_spinGroup⟩ (basisVec3 0) = basisVec3 1 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change r90Cl * ιE3 (basisVec3 0) = ιE3 (basisVec3 1) * r90Cl
  rw [r90Cl_eq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, b01_eq]
  have hL : ιE3 (basisVec3 0) * ιE3 (basisVec3 1) * ιE3 (basisVec3 0) = -ιE3 (basisVec3 1) := by
    rw [ι_basisVec3_anticomm (by decide : (1 : Fin 3) ≠ 0), neg_mul, mul_assoc,
      ι_basisVec3_sq 0, mul_one]
  have hR : ιE3 (basisVec3 1) * (ιE3 (basisVec3 0) * ιE3 (basisVec3 1)) = -ιE3 (basisVec3 0) := by
    rw [← mul_assoc, ι_basisVec3_anticomm (by decide : (0 : Fin 3) ≠ 1), neg_mul, mul_assoc,
      ι_basisVec3_sq 1, mul_one]
  rw [hL, hR]; congr 1; abel

private lemma spinAct_r90_1 :
    spinAct ⟨r90Cl, r90Cl_mem_spinGroup⟩ (basisVec3 1) = -basisVec3 0 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change r90Cl * ιE3 (basisVec3 1) = ιE3 (-basisVec3 0) * r90Cl
  rw [r90Cl_eq, map_neg, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, b01_eq]
  have hL : ιE3 (basisVec3 0) * ιE3 (basisVec3 1) * ιE3 (basisVec3 1) = ιE3 (basisVec3 0) := by
    rw [mul_assoc, ι_basisVec3_sq 1, mul_one]
  have hR : -(ιE3 (basisVec3 0) * (ιE3 (basisVec3 0) * ιE3 (basisVec3 1))) =
    -ιE3 (basisVec3 1) := by
    rw [← mul_assoc, ι_basisVec3_sq 0, one_mul]
  rw [hL, neg_mul, hR]; congr 1; abel

private lemma spinAct_r90_2 :
    spinAct ⟨r90Cl, r90Cl_mem_spinGroup⟩ (basisVec3 2) = basisVec3 2 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change r90Cl * ιE3 (basisVec3 2) = ιE3 (basisVec3 2) * r90Cl
  rw [r90Cl_eq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, b01_eq]
  have hcomm : ιE3 (basisVec3 0) * ιE3 (basisVec3 1) * ιE3 (basisVec3 2) =
      ιE3 (basisVec3 2) * (ιE3 (basisVec3 0) * ιE3 (basisVec3 1)) := by
    calc _ = ιE3 (basisVec3 0) * (ιE3 (basisVec3 1) * ιE3 (basisVec3 2)) := by noncomm_ring
      _ = -(ιE3 (basisVec3 0) * ιE3 (basisVec3 2)) * ιE3 (basisVec3 1) := by
            rw [ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 1)]; noncomm_ring
      _ = ιE3 (basisVec3 2) * (ιE3 (basisVec3 0) * ιE3 (basisVec3 1)) := by
            rw [ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 0)]; noncomm_ring
  rw [hcomm]

private lemma spinAct_rTilt_0 (u : E2) :
    spinAct ⟨rTiltCl u, rTiltCl_mem_spinGroup u⟩ (basisVec3 0) = basisVec3 0 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change rTiltCl u * ιE3 (basisVec3 0) = ιE3 (basisVec3 0) * rTiltCl u
  rw [rTiltCl_eq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, b12_eq]
  have hcomm : ιE3 (basisVec3 1) * ιE3 (basisVec3 2) * ιE3 (basisVec3 0) =
      ιE3 (basisVec3 0) * (ιE3 (basisVec3 1) * ιE3 (basisVec3 2)) := by
    calc _ = ιE3 (basisVec3 1) * (ιE3 (basisVec3 2) * ιE3 (basisVec3 0)) := by noncomm_ring
      _ = -(ιE3 (basisVec3 1) * ιE3 (basisVec3 0)) * ιE3 (basisVec3 2) := by
            rw [ι_basisVec3_anticomm (by decide : (0 : Fin 3) ≠ 2)]; noncomm_ring
      _ = ιE3 (basisVec3 0) * (ιE3 (basisVec3 1) * ιE3 (basisVec3 2)) := by
            rw [ι_basisVec3_anticomm (by decide : (0 : Fin 3) ≠ 1)]; noncomm_ring
  rw [hcomm]

private lemma b12_mul_1 : b12 * ιE3 (basisVec3 1) = -ιE3 (basisVec3 2) := by
  rw [b12_eq, ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 1), neg_mul, mul_assoc,
    ι_basisVec3_sq 1, mul_one]

private lemma b12_mul_2 : b12 * ιE3 (basisVec3 2) = ιE3 (basisVec3 1) := by
  rw [b12_eq, mul_assoc, ι_basisVec3_sq 2, mul_one]

private lemma one_mul_b12 : ιE3 (basisVec3 1) * b12 = ιE3 (basisVec3 2) := by
  rw [b12_eq, ← mul_assoc, ι_basisVec3_sq 1, one_mul]

private lemma two_mul_b12 : ιE3 (basisVec3 2) * b12 = -ιE3 (basisVec3 1) := by
  rw [b12_eq, ← mul_assoc, ι_basisVec3_anticomm (by decide : (1 : Fin 3) ≠ 2), neg_mul,
    mul_assoc, ι_basisVec3_sq 2, mul_one]

private lemma cos_double_half (α : ℝ) :
    Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
  conv_lhs => rw [show α = 2 * (α / 2) by ring]
  rw [Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (α / 2)]; ring

private lemma sin_double_half (α : ℝ) :
    Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
  conv_lhs => rw [show α = 2 * (α / 2) by ring]; exact Real.sin_two_mul (α / 2)

private lemma spinAct_rTilt_1 (u : E2) :
    spinAct ⟨rTiltCl u, rTiltCl_mem_spinGroup u⟩ (basisVec3 1) =
      Real.cos (Real.arctan (u 0)) • basisVec3 1 + Real.sin (Real.arctan (u 0)) • basisVec3 2 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change rTiltCl u * ιE3 (basisVec3 1) =
    ιE3 (Real.cos (Real.arctan (u 0)) • basisVec3 1 +
      Real.sin (Real.arctan (u 0)) • basisVec3 2) * rTiltCl u
  set α := Real.arctan (u 0)
  have hL : rTiltCl u * ιE3 (basisVec3 1) =
      Real.cos (α / 2) • ιE3 (basisVec3 1) + Real.sin (α / 2) • ιE3 (basisVec3 2) := by
    rw [rTiltCl_eq, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, b12_mul_1, smul_neg,
      sub_neg_eq_add]
  have hR : ιE3 (Real.cos α • basisVec3 1 + Real.sin α • basisVec3 2) * rTiltCl u =
      Real.cos (α / 2) • ιE3 (basisVec3 1) + Real.sin (α / 2) • ιE3 (basisVec3 2) := by
    rw [map_add, map_smul, map_smul, rTiltCl_eq, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul_b12, two_mul_b12, smul_neg,
      smul_smul]
    rw [cos_double_half α, sin_double_half α]
    have hcs := Real.cos_sq_add_sin_sq (α / 2)
    have ha : (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.cos (α / 2) +
        2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.sin (α / 2) = Real.cos (α / 2) := by
      linear_combination Real.cos (α / 2) * hcs
    have hb : 2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.cos (α / 2) -
        (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.sin (α / 2) = Real.sin (α / 2) := by
      linear_combination Real.sin (α / 2) * hcs
    calc _
        = ((Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.cos (α / 2) +
              2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.sin (α / 2)) • ιE3 (basisVec3 1) +
            (2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.cos (α / 2) -
              (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.sin (α / 2)) •
              ιE3 (basisVec3 2) := by module
      _ = _ := by rw [ha, hb]
  rw [hL, hR]

private lemma spinAct_rTilt_2 (u : E2) :
    spinAct ⟨rTiltCl u, rTiltCl_mem_spinGroup u⟩ (basisVec3 2) =
      (-Real.sin (Real.arctan (u 0))) • basisVec3 1 +
        Real.cos (Real.arctan (u 0)) • basisVec3 2 := by
  apply spinAct_eq_of_mul_ιE3_eq
  change rTiltCl u * ιE3 (basisVec3 2) =
    ιE3 ((-Real.sin (Real.arctan (u 0))) • basisVec3 1 +
      Real.cos (Real.arctan (u 0)) • basisVec3 2) * rTiltCl u
  set α := Real.arctan (u 0)
  have hL : rTiltCl u * ιE3 (basisVec3 2) =
      Real.cos (α / 2) • ιE3 (basisVec3 2) - Real.sin (α / 2) • ιE3 (basisVec3 1) := by
    rw [rTiltCl_eq, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, b12_mul_2]
  have hR : ιE3 ((-Real.sin α) • basisVec3 1 + Real.cos α • basisVec3 2) * rTiltCl u =
      Real.cos (α / 2) • ιE3 (basisVec3 2) - Real.sin (α / 2) • ιE3 (basisVec3 1) := by
    rw [map_add, map_smul, map_smul, rTiltCl_eq, add_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul_b12, two_mul_b12, smul_neg,
      smul_smul, neg_smul, neg_mul]
    rw [cos_double_half α, sin_double_half α]
    have hcs := Real.cos_sq_add_sin_sq (α / 2)
    have ha : -(2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.cos (α / 2)) +
        (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.sin (α / 2) = -Real.sin (α / 2) := by
      linear_combination -Real.sin (α / 2) * hcs
    have hb : (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.cos (α / 2) +
        2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.sin (α / 2) = Real.cos (α / 2) := by
      linear_combination Real.cos (α / 2) * hcs
    calc _
        = ((Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.cos (α / 2) +
              2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.sin (α / 2)) • ιE3 (basisVec3 2) +
            (-(2 * Real.sin (α / 2) * Real.cos (α / 2) * Real.cos (α / 2)) +
              (Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2) * Real.sin (α / 2)) •
              ιE3 (basisVec3 1) := by module
      _ = _ := by rw [ha, hb, neg_smul, ← sub_eq_add_neg]
  rw [hL, hR]

private lemma spinAct_parabolicRotor_mul (u : E2) (v : E3) :
    spinAct (parabolicRotor u) v =
      spinAct ⟨rTiltCl u, rTiltCl_mem_spinGroup u⟩ (spinAct ⟨r90Cl, r90Cl_mem_spinGroup⟩ v) := by
  rw [spinAct_apply, spinAct_apply, spinAct_apply, parabolicRotor,
    CliffordAlgebra.spinVectorAction_mul, mul_apply_eq_comp]

private lemma spinAct_parabolicRotor_0 (u : E2) :
    spinAct (parabolicRotor u) (basisVec3 0) =
      WithLp.toLp 2 ![0, 1 / Real.sqrt (1 + (u 0) ^ 2), u 0 / Real.sqrt (1 + (u 0) ^ 2)] := by
  rw [spinAct_parabolicRotor_mul, spinAct_r90_0, spinAct_rTilt_1, Real.cos_arctan, Real.sin_arctan]
  ext i; fin_cases i <;> simp

private lemma spinAct_parabolicRotor_1 (u : E2) :
    spinAct (parabolicRotor u) (basisVec3 1) = -basisVec3 0 := by
  rw [spinAct_parabolicRotor_mul, spinAct_r90_1, map_neg, spinAct_rTilt_0]

private lemma spinAct_parabolicRotor_2 (u : E2) :
    spinAct (parabolicRotor u) (basisVec3 2) = parabolicNormal u := by
  rw [spinAct_parabolicRotor_mul, spinAct_r90_2, spinAct_rTilt_2, Real.cos_arctan, Real.sin_arctan]
  ext i; fin_cases i <;> simp [parabolicNormal, neg_div]

theorem parabolicNormal_eq_spinAct (u : E2) :
    parabolicNormal u = spinAct (parabolicRotor u) (planeNormal u) := by
  have hp : planeNormal u = basisVec3 2 := by ext i; fin_cases i <;> simp [planeNormal]
  rw [hp, spinAct_parabolicRotor_2]

theorem spinAct_parabolicRotor_polar (u : E2) (Y : (fderiv ℝ planeImmersion u).range) :
    (polarRotOp planeImmersion parabolicPlate u Y : E3) = spinAct (parabolicRotor u) (Y : E3) := by
  have hX := injective_fderiv_planeImmersion u
  have hx := injective_fderiv_parabolicPlate u
  have hF := defGrad_injective hX hx
  let s : ℝ := Real.sqrt (1 + (u 0) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_sq_pos (u 0))
  let S_lin : E2 →ₗ[ℝ] E2 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![s * v 0, v 1]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let C : (fderiv ℝ planeImmersion u).range →ₗ[ℝ] (fderiv ℝ planeImmersion u).range :=
    (tangentEquiv planeImmersion u hX).conj S_lin
  have hC_apply : ∀ v : E2,
      (C ⟨fderiv ℝ planeImmersion u v, LinearMap.mem_range_self _ v⟩ : E3) =
        WithLp.toLp 2 ![s * v 0, v 1, 0] := fun v ↦ by
    simp only [C, LinearEquiv.conj_apply, LinearEquiv.coe_coe, LinearMap.comp_apply]
    rw [tangentEquiv_symm_fderiv, coe_tangentEquiv_apply, fderiv_planeImmersion]
    ext i; fin_cases i <;> simp [S_lin]
  have hC_pos : C.IsPositive := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨v, rfl⟩⟩ ⟨_, ⟨w, rfl⟩⟩
      change ⟪(C ⟨fderiv ℝ planeImmersion u v, _⟩ : E3), fderiv ℝ planeImmersion u w⟫ =
        ⟪fderiv ℝ planeImmersion u v, (C ⟨fderiv ℝ planeImmersion u w, _⟩ : E3)⟫
      rw [hC_apply, hC_apply, fderiv_planeImmersion, fderiv_planeImmersion,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]; dsimp; ring
    · rintro ⟨_, ⟨v, rfl⟩⟩
      change 0 ≤ ⟪(C ⟨fderiv ℝ planeImmersion u v, _⟩ : E3), fderiv ℝ planeImmersion u v⟫
      rw [hC_apply, fderiv_planeImmersion, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]; dsimp
      nlinarith [hs_pos.le, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hmem : ∀ Z : (fderiv ℝ planeImmersion u).range,
      spinAct (parabolicRotor u) (Z : E3) ∈ (fderiv ℝ parabolicPlate u).range := by
    rintro ⟨_, ⟨v, rfl⟩⟩
    change spinAct (parabolicRotor u) (fderiv ℝ planeImmersion u v) ∈
      (fderiv ℝ parabolicPlate u).range
    have hZ : fderiv ℝ planeImmersion u v = v 0 • basisVec3 0 + v 1 • basisVec3 1 := by
      ext i; fin_cases i <;> simp [fderiv_planeImmersion]
    rw [hZ, map_add, map_smul, map_smul, spinAct_parabolicRotor_0, spinAct_parabolicRotor_1]
    refine ⟨WithLp.toLp 2 ![v 0 / s, v 1], ?_⟩
    ext i; fin_cases i
    · simp [fderiv_parabolicPlate]
    · simp [fderiv_parabolicPlate, s, div_eq_mul_inv]
    · simp [fderiv_parabolicPlate, s]; ring
  let W : (fderiv ℝ planeImmersion u).range →ₗᵢ[ℝ] (fderiv ℝ parabolicPlate u).range :=
    { toFun := fun Z ↦ ⟨spinAct (parabolicRotor u) (Z : E3), hmem Z⟩
      map_add' := fun a b ↦ Subtype.ext (by simp)
      map_smul' := fun r a ↦ Subtype.ext (by simp)
      norm_map' := fun a ↦ (spinAct (parabolicRotor u)).norm_map (a : E3) }
  have hWC : W.toLinearMap ∘ₗ C = defGrad planeImmersion parabolicPlate u := by
    ext1 Z; rcases Z with ⟨_, ⟨v, rfl⟩⟩; apply Subtype.ext
    change spinAct (parabolicRotor u)
      (C ⟨fderiv ℝ planeImmersion u v, LinearMap.mem_range_self _ v⟩ : E3) =
      (defGrad planeImmersion parabolicPlate u
        ⟨fderiv ℝ planeImmersion u v, LinearMap.mem_range_self _ v⟩ : E3)
    rw [hC_apply, defGrad_apply_fderiv planeImmersion parabolicPlate u hX v, fderiv_parabolicPlate]
    have hvec : WithLp.toLp 2 ![s * v 0, v 1, (0 : ℝ)] =
        (s * v 0) • basisVec3 0 + v 1 • basisVec3 1 := by
      ext i; fin_cases i <;> simp
    rw [hvec, map_add, map_smul, map_smul, spinAct_parabolicRotor_0, spinAct_parabolicRotor_1]
    ext i; fin_cases i
    · simp
    · simp [s]; field_simp [hs_pos.ne']
    · simp [s]; field_simp [hs_pos.ne']
  have hpol := LinearMap.eq_polarIsometry_of_comp_eq hF hC_pos W hWC
  have hlin : polarRotOp planeImmersion parabolicPlate u = W.toLinearMap := by
    rw [polarRotOp_def, hpol, LinearMap.polarIsometry_toLinearMap]
  rw [hlin]; rfl

theorem c0_bounds (u : E2) : 1 / 2 < c0 u ∧ c0 u < 1 := by
  have harctan : |Real.arctan (u 0) / 2| < Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |Real.arctan (u 0)| < Real.pi / 2 :=
      abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (u 0), Real.arctan_lt_pi_div_two (u 0)⟩
    linarith
  have hcos_gt : 1 / Real.sqrt 2 < Real.cos (Real.arctan (u 0) / 2) := by
    have hpi4 : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
    have hanti := Real.strictAntiOn_cos
      (Set.mem_Icc.mpr ⟨abs_nonneg _, le_trans harctan.le hpi4.le⟩)
      (Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], hpi4.le⟩) harctan
    rw [Real.cos_abs, Real.cos_pi_div_four] at hanti
    have hsq2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; norm_num
    rwa [hsq2] at hanti
  have hcos_le : Real.cos (Real.arctan (u 0) / 2) ≤ 1 := Real.cos_le_one _
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_gt_one : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  constructor
  · calc (1 / 2 : ℝ) = (1 / Real.sqrt 2) / Real.sqrt 2 := by field_simp [hsq2_pos.ne']; norm_num
      _ < Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2 := by gcongr
  · calc Real.cos (Real.arctan (u 0) / 2) / Real.sqrt 2
        ≤ 1 / Real.sqrt 2 := by gcongr
      _ < 1 := by rw [div_lt_one hsq2_pos]; exact hsq2_gt_one

/-- Rotation angle `θ(u) = 2 arccos(c₀(u))` of `parabolicRotor u`. -/
def parabolicAngle (u : E2) : ℝ := 2 * Real.arccos (c0 u)

theorem parabolicAngle_apply (u : E2) : parabolicAngle u = 2 * Real.arccos (c0 u) := by
  rw [parabolicAngle]

theorem parabolicAngle_bounds (u : E2) :
    0 < parabolicAngle u ∧ parabolicAngle u < Real.pi := by
  have ⟨_, h2⟩ := c0_bounds u
  have hpos : 0 < Real.arccos (c0 u) := Real.arccos_pos.mpr h2
  have hlt : Real.arccos (c0 u) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  rw [parabolicAngle]; exact ⟨by linarith, by linarith⟩

theorem sin_half_parabolicAngle_pos (u : E2) :
    0 < Real.sin (parabolicAngle u / 2) := by
  have ⟨h1, h2⟩ := parabolicAngle_bounds u
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- Unit bivector `A_hat(u)` satisfying `A_hat(u)² = -1` and `IsPureBivector (A_hat u)`. -/
def parabolicUnitBivector (u : E2) : Cl3 :=
  -(1 / Real.sin (parabolicAngle u / 2)) • (c1 u • b20 + c2 u • b12 + c3 u • b01)

theorem parabolicUnitBivector_apply (u : E2) :
    parabolicUnitBivector u =
      -(1 / Real.sin (parabolicAngle u / 2)) • (c1 u • b20 + c2 u • b12 + c3 u • b01) := by
  rw [parabolicUnitBivector]

/-- Rotation bivector `A(u) = θ(u) • A_hat(u)` satisfying `parabolicRotor u = exp(-½ A(u))`. -/
def parabolicBivector (u : E2) : Cl3 := parabolicAngle u • parabolicUnitBivector u

@[simp]
theorem parabolicBivector_apply (u : E2) :
    parabolicBivector u = parabolicAngle u • parabolicUnitBivector u := by
  rw [parabolicBivector]

theorem parabolicUnitBivector_isPure (u : E2) :
    IsPureBivector (parabolicUnitBivector u) := by
  rw [parabolicUnitBivector, b20_def, b12_def, b01_def]
  exact IsPureBivector.smul _ (((isPureBivector_bivectorE3 _ _).smul (c1 u)).add
    ((isPureBivector_bivectorE3 _ _).smul (c2 u)) |>.add
    ((isPureBivector_bivectorE3 _ _).smul (c3 u)))

theorem parabolicBivector_isPure (u : E2) :
    IsPureBivector (parabolicBivector u) := (parabolicUnitBivector_isPure u).smul _

theorem parabolicUnitBivector_sq (u : E2) :
    parabolicUnitBivector u * parabolicUnitBivector u = -1 := by
  let s := Real.sin (parabolicAngle u / 2)
  have hs_pos := sin_half_parabolicAngle_pos u
  have ⟨hc0_low, hc0_high⟩ := c0_bounds u
  have hs_eq : s = Real.sqrt (1 - (c0 u) ^ 2) := by
    simp only [s, parabolicAngle]
    rw [show 2 * Real.arccos (c0 u) / 2 = Real.arccos (c0 u) by ring, Real.sin_arccos]
  have hs_sq : s ^ 2 = 1 - (c0 u) ^ 2 := by rw [hs_eq, Real.sq_sqrt (by nlinarith)]
  have hsum_sq : (c0 u) ^ 2 + (c1 u) ^ 2 + (c2 u) ^ 2 + (c3 u) ^ 2 = 1 := by
    simp only [c0, c1, c2, c3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [Real.cos_sq_add_sin_sq (Real.arctan (u 0) / 2)]
  have hdecomp : parabolicUnitBivector u =
      (-(c2 u / s)) • b12 + (-(c1 u / s)) • b20 + (-(c3 u / s)) • b01 := by
    simp only [parabolicUnitBivector, s, smul_add, smul_smul, neg_smul, div_eq_mul_inv]; module
  have hsq_biv : ((-(c2 u / s)) • b12 + (-(c1 u / s)) • b20 + (-(c3 u / s)) • b01) *
      ((-(c2 u / s)) • b12 + (-(c1 u / s)) • b20 + (-(c3 u / s)) • b01) =
      -((-(c2 u / s)) ^ 2 + (-(c1 u / s)) ^ 2 + (-(c3 u / s)) ^ 2) • (1 : Cl3) := by
    simpa only [b12_def, b20_def, b01_def, basisVec3_def] using
      (isPureBivector_div_sq (-(c2 u / s)) (-(c1 u / s)) (-(c3 u / s))).2
  rw [hdecomp, hsq_biv]
  have hcoeff : (-(c2 u / s)) ^ 2 + (-(c1 u / s)) ^ 2 + (-(c3 u / s)) ^ 2 = 1 := by
    rw [neg_sq, neg_sq, neg_sq, div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hs_pos.ne')]
    linarith [hsum_sq, hs_sq]
  rw [hcoeff, neg_smul, one_smul]

theorem parabolicRotor_eq_exp (u : E2) :
    (parabolicRotor u : Cl3) = NormedSpace.exp (-(1 / 2 : ℝ) • parabolicBivector u) := by
  have ⟨hc0_low, hc0_high⟩ := c0_bounds u
  have hsmul : -(1 / 2 : ℝ) • parabolicBivector u =
      (-(parabolicAngle u / 2)) • parabolicUnitBivector u := by
    rw [parabolicBivector, smul_smul]; congr 1; ring
  rw [hsmul, exp_smul_of_sq_eq_neg_one (parabolicUnitBivector u) (parabolicUnitBivector_sq u)]
  have hcos : Real.cos (-(parabolicAngle u / 2)) = c0 u := by
    rw [Real.cos_neg]; simp only [parabolicAngle]
    rw [show 2 * Real.arccos (c0 u) / 2 = Real.arccos (c0 u) by ring,
      Real.cos_arccos (by linarith) (by linarith)]
  have hs_ne : Real.sin (parabolicAngle u / 2) ≠ 0 := (sin_half_parabolicAngle_pos u).ne'
  rw [hcos, Real.sin_neg, parabolicRotor_coe_eq]
  simp only [parabolicUnitBivector, smul_smul]
  rw [show -Real.sin (parabolicAngle u / 2) * -(1 / Real.sin (parabolicAngle u / 2)) = 1 by
    field_simp [hs_ne], one_smul]
  module

private lemma contDiff_half_arctan : ContDiff ℝ 1 (fun u : E2 ↦ Real.arctan (u 0) / 2) :=
  (Real.contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).div_const 2

theorem contDiff_c0 : ContDiff ℝ 1 c0 :=
  (Real.contDiff_cos.comp contDiff_half_arctan).div_const (Real.sqrt 2)

theorem contDiff_c1 : ContDiff ℝ 1 c1 :=
  (Real.contDiff_sin.comp contDiff_half_arctan).div_const (Real.sqrt 2)

theorem contDiff_c2 : ContDiff ℝ 1 c2 := by
  have hfun : c2 = fun u ↦ -c1 u := by ext u; simp [c2, c1, neg_div]
  rw [hfun]; exact contDiff_c1.neg

theorem contDiff_c3 : ContDiff ℝ 1 c3 := by
  have hfun : c3 = fun u ↦ -c0 u := by ext u; simp [c3, c0, neg_div]
  rw [hfun]; exact contDiff_c0.neg

theorem contDiff_parabolicRotor : ContDiff ℝ 1 (fun u ↦ (parabolicRotor u : Cl3)) := by
  have hfun : (fun u ↦ (parabolicRotor u : Cl3)) =
      fun u ↦ c0 u • (1 : Cl3) + c1 u • b20 + c2 u • b12 + c3 u • b01 := by
    ext u; exact parabolicRotor_coe_eq u
  rw [hfun]
  exact (((contDiff_c0.smul contDiff_const).add (contDiff_c1.smul contDiff_const)).add
    (contDiff_c2.smul contDiff_const)).add (contDiff_c3.smul contDiff_const)

theorem contDiff_parabolicAngle : ContDiff ℝ 1 parabolicAngle := by
  rw [contDiff_iff_contDiffAt]; intro u
  have ⟨h1, h2⟩ := c0_bounds u
  exact contDiffAt_const.mul
    ((Real.contDiffAt_arccos (by linarith) (by linarith)).comp u contDiff_c0.contDiffAt)

theorem contDiff_parabolicUnitBivector : ContDiff ℝ 1 parabolicUnitBivector := by
  have hinv : ContDiff ℝ 1 (fun u ↦ -(1 / Real.sin (parabolicAngle u / 2))) := by
    rw [contDiff_iff_contDiffAt]; intro u
    have hsin : ContDiffAt ℝ 1 (fun y ↦ Real.sin (parabolicAngle y / 2)) u :=
      Real.contDiff_sin.contDiffAt.comp u (contDiff_parabolicAngle.div_const 2).contDiffAt
    simpa [one_div] using (hsin.inv (sin_half_parabolicAngle_pos u).ne').neg
  exact hinv.smul (((contDiff_c1.smul contDiff_const).add (contDiff_c2.smul contDiff_const)).add
    (contDiff_c3.smul contDiff_const))

theorem contDiff_parabolicBivector : ContDiff ℝ 1 parabolicBivector :=
  contDiff_parabolicAngle.smul contDiff_parabolicUnitBivector

theorem c0_zero : c0 0 = 1 / Real.sqrt 2 := by simp [c0_apply]
theorem c1_zero : c1 0 = 0 := by simp [c1_apply]
theorem c2_zero : c2 0 = 0 := by simp [c2_apply]
theorem c3_zero : c3 0 = -1 / Real.sqrt 2 := by simp [c3_apply]

theorem parabolicAngle_zero : parabolicAngle 0 = Real.pi / 2 := by
  rw [parabolicAngle_apply, c0_zero]
  have hcos : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    norm_num
  rw [← hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

theorem parabolicRotor_zero :
    (parabolicRotor 0 : Cl3) = (1 / Real.sqrt 2) • ((1 : Cl3) - b01) := by
  rw [parabolicRotor_coe_eq, c0_zero, c1_zero, c2_zero, c3_zero]
  simp only [zero_smul, add_zero, neg_div, smul_sub]
  module

end ParabolicPlate

end Papers.arxiv_1710_11542

end
