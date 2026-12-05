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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import PaperLib.Analysis.InnerProductSpace.EigenbasisTrace
import Papers.arxiv_1710_11542.ShellKinematics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Scaling Analysis for Shell Curvature and Energy in Starling Resistors

Analytical results from the scaling analysis of Gregory–Agarwal–Lasenby (*Using geometric algebra
to represent curvature in shell theory with applications to Starling resistors*,
arXiv:1710.11542v1), proved under standard Lean axioms (recalling canonical trace and rank-one
coupling identities from `PaperLib.Analysis.InnerProductSpace.EigenbasisTrace`):

1. **Trace & Principal Strain Identities**: Eigenvalue formulas `trace_of_eigenbasis`,
   `trace_sq_and_sq_trace_of_eigenbasis` for `tr(A)`, `(tr A)²`, `tr(A²)` with respect to a
   `Module.Basis (Fin 2) ℝ W`, principal Green–Lagrange strain eigenvalues `½(λᵢ² - 1)`
   (`strain_eigenvalue_of_stretch`), uniaxial pre-strain trace values `strain_traces_of_uniaxial`,
   and the numerical evaluation at `λ = 1.3`.
2. **Strain–Curvature Coupling & Cylindrical Witness**: Exact action `stretch_sub_id_rankOne_apply`
   of `(U - id) ∘ B` on a rank-one curvature operator `B(Y) = C (Y · Ê₂) Ê₂`, vanishing under
   principal alignment (`stretch_sub_id_rankOne_eq_zero_of_aligned`), norm stability bound
   `norm_stretch_sub_id_rankOne_le`, and an explicit smooth undeformed cylinder `surfShapeOp`
   witness verifying rank-one azimuthal curvature `1 / a` and vanishing `(U - id)(B Y)` under
   axial pre-strain `λ₀ = 1.3`, `λ₁ = 1`.
3. **Energy & Aspect-Ratio Scaling Comparison**: Pre-strain length ratio, `tan θ` and `arctan x`
   10% linear approximation bounds up to `30°`, `arctan x ≤ x` overestimate bound, tube
   aspect-ratio gradient scaling bounds, and exact evaluation of Koiter stretching and bending
   energies at Starling-resistor parameters.
-/

public section

noncomputable section

open LinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1710_11542

/-! ### 1. Trace and Principal Strain Identities -/

section TraceAndStrain

/-- The trace of a linear endomorphism on a 2-dimensional real vector space with an eigenbasis
`b : Module.Basis (Fin 2) ℝ W` equals the sum of its two eigenvalues. -/
theorem trace_of_eigenbasis {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 2) ℝ W) (A : Module.End ℝ W) (α : Fin 2 → ℝ)
    (hA : ∀ i, A (b i) = α i • b i) :
    LinearMap.trace ℝ W A = α 0 + α 1 := by
  rw [LinearMap.trace_of_eigenbasis b A α hA, Fin.sum_univ_two]

/-- For an endomorphism diagonal in a 2D eigenbasis `b` with eigenvalues `α₀, α₁`,
`(tr A)² = α₀² + 2 α₀ α₁ + α₁²` and `tr(A²) = α₀² + α₁²`. -/
theorem trace_sq_and_sq_trace_of_eigenbasis {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : Module.Basis (Fin 2) ℝ W) (A : Module.End ℝ W) (α : Fin 2 → ℝ)
    (hA : ∀ i, A (b i) = α i • b i) :
    (LinearMap.trace ℝ W A) ^ 2 = α 0 ^ 2 + 2 * α 0 * α 1 + α 1 ^ 2 ∧
      LinearMap.trace ℝ W (A * A) = α 0 ^ 2 + α 1 ^ 2 :=
  LinearMap.trace_sq_and_sq_trace_of_eigenbasis b A α hA

/-- If `U` has eigenvalues `λᵢ` on an orthonormal basis `w`, then the Green–Lagrange strain tensor
`E = ½(U² - I)` has eigenvalues `½(λᵢ² - 1)` on `w`. -/
theorem strain_eigenvalue_of_stretch {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U E : Module.End ℝ W) (lam : Fin 2 → ℝ)
    (hU : ∀ i, U (w i) = lam i • w i) (hE : E = (1 / 2 : ℝ) • (U * U - LinearMap.id))
    (i : Fin 2) :
    E (w i) = ((1 / 2 : ℝ) * (lam i ^ 2 - 1)) • w i :=
  LinearMap.eigenvalue_half_sq_sub_one w U E lam hU hE i

/-- Specialization of `strain_eigenvalue_of_stretch` to the surface Green–Lagrange strain tensor
`strainTensor X x u` and right stretch tensor `stretchTensor X x u`. -/
theorem strainTensor_eigenvalue_of_stretchTensor (X x : E2 → E3) (u : E2)
    (w : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ X u).range) (lam : Fin 2 → ℝ)
    (hU : ∀ i, stretchTensor X x u (w i) = lam i • w i) (i : Fin 2) :
    strainTensor X x u (w i) = ((1 / 2 : ℝ) * (lam i ^ 2 - 1)) • w i := by
  refine strain_eigenvalue_of_stretch w (stretchTensor X x u) (strainTensor X x u) lam hU ?_ i
  rw [strainTensor_def, stretchTensor_def, Module.End.mul_eq_comp, LinearMap.operatorAbs_sq]

/-- For uniaxial stretch (`λ₀ = λ`, `λ₁ = 1`), both `tr(E²)` and `(tr E)²` equal
`(λ² - 1)² / 4`. -/
theorem strain_traces_of_uniaxial {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U E : Module.End ℝ W) (lam : Fin 2 → ℝ) (lam₀ : ℝ)
    (hU : ∀ i, U (w i) = lam i • w i) (hE : E = (1 / 2 : ℝ) • (U * U - LinearMap.id))
    (h0 : lam 0 = lam₀) (h1 : lam 1 = 1) :
    LinearMap.trace ℝ W (E * E) = (lam₀ ^ 2 - 1) ^ 2 / 4 ∧
      (LinearMap.trace ℝ W E) ^ 2 = (lam₀ ^ 2 - 1) ^ 2 / 4 :=
  LinearMap.uniaxial_trace_sq_eq w U E lam lam₀ hU hE h0 h1

/-- Exact rational evaluation and bounds for the uniaxial strain trace `(λ² - 1)² / 4` at the
Starling-resistor axial pre-strain `λ = 1.3`. -/
theorem uniaxial_trace_at_prestrain :
    ((13 / 10 : ℝ) ^ 2 - 1) ^ 2 / 4 = (4761 / 40000 : ℝ) ∧
      (1 / 10 : ℝ) < ((13 / 10 : ℝ) ^ 2 - 1) ^ 2 / 4 ∧
      ((13 / 10 : ℝ) ^ 2 - 1) ^ 2 / 4 < (1 / 8 : ℝ) :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end TraceAndStrain

/-! ### 2. Strain–Curvature Coupling -/

section StrainCurvatureCoupling

private lemma repr_two_eq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (x : W) :
    x = ⟪x, w 0⟫ • w 0 + ⟪x, w 1⟫ • w 1 := by
  have h := (w.sum_repr' x).symm
  rwa [Fin.sum_univ_two, real_inner_comm x (w 0), real_inner_comm x (w 1)] at h

/-- Action of `(U - id)` on a rank-one curvature operator `B(Y) = C (Y · Ê₂) Ê₂` expanded in the
principal stretch basis `{Ŵ₁, Ŵ₂}`. -/
theorem stretch_sub_id_rankOne_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W) (lam : Fin 2 → ℝ)
    (E_dir : W) (C : ℝ) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir) (Y : W) :
    (U - (LinearMap.id : Module.End ℝ W)) (B Y) =
      (C * ⟪Y, E_dir⟫) •
        ((lam 0 * ⟪E_dir, w 0⟫) • w 0 + (lam 1 * ⟪E_dir, w 1⟫) • w 1 - E_dir) :=
  LinearMap.rankOne_sub_id_apply w U B lam E_dir C hU hB Y

/-- When the principal curvature direction `Ê₂` is orthogonal to the primary stretch axis `Ŵ₁` and
the transverse stretch satisfies `λ₂ = 1`, the strain–curvature coupling `(U - id)(B Y)` vanishes
identically. -/
theorem stretch_sub_id_rankOne_eq_zero_of_aligned {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W)
    (lam : Fin 2 → ℝ) (E_dir : W) (C : ℝ) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir)
    (h0 : ⟪E_dir, w 0⟫ = 0) (hlam1 : lam 1 = 1) (Y : W) :
    (U - (LinearMap.id : Module.End ℝ W)) (B Y) = 0 :=
  LinearMap.rankOne_sub_id_eq_zero_of_aligned w U B lam E_dir C hU hB h0 hlam1 Y

/-- Norm stability bound for `(U - id)(B Y)` in terms of the curvature `|C|`, vector norm `‖Y‖`,
alignment error `|⟪E_dir, w 0⟫|`, transverse stretch error `|λ₂ - 1|`, and axis distance
`‖w 1 - E_dir‖`. -/
theorem norm_stretch_sub_id_rankOne_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (w : OrthonormalBasis (Fin 2) ℝ W) (U B : Module.End ℝ W) (lam : Fin 2 → ℝ)
    (E_dir : W) (C : ℝ) (hE_norm : ‖E_dir‖ = 1) (hU : ∀ i, U (w i) = lam i • w i)
    (hB : ∀ Y, B Y = (C * ⟪Y, E_dir⟫) • E_dir) (Y : W) :
    ‖(U - (LinearMap.id : Module.End ℝ W)) (B Y)‖ ≤
        |C| * ‖Y‖ * (|lam 0 - 1| * |⟪E_dir, w 0⟫| + |lam 1 - 1|) ∧
      ‖(U - (LinearMap.id : Module.End ℝ W)) (B Y)‖ ≤
        |C| * ‖Y‖ * (|lam 0 - 1| * ‖w 1 - E_dir‖ + |lam 1 - 1|) :=
  LinearMap.norm_rankOne_sub_id_le w U B lam E_dir C hE_norm hU hB Y

/-- Smooth undeformed cylinder witness (`cyl(u) = (u₀, a sin(u₁/a), a (1 - cos(u₁/a)))` with
inward unit normal `N(u) = (0, -sin(u₁/a), cos(u₁/a))`) at `u = 0`: `surfShapeOp cyl 0 (N 0)` is
rank-one along the azimuthal basis vector `w 1` with principal curvature `1 / a`, and an axial
pre-strain `U` (`λ₀ = 13/10`, `λ₁ = 1`) annihilates `(U - id)(B Y)`, witnessing non-vacuity of
`stretch_sub_id_rankOne_eq_zero_of_aligned` and `norm_stretch_sub_id_rankOne_le` on an actual
`surfShapeOp`. -/
theorem cylinder_rankOne_curvature_witness {a : ℝ} (ha : 0 < a) :
    let cyl : E2 → E3 := fun u ↦
      WithLp.toLp 2 ![u 0, a * Real.sin (u 1 / a), a * (1 - Real.cos (u 1 / a))]
    let N : E2 → E3 := fun u ↦
      WithLp.toLp 2 ![0, -Real.sin (u 1 / a), Real.cos (u 1 / a)]
    ∃ (w : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ cyl 0).range)
      (U : Module.End ℝ (fderiv ℝ cyl 0).range),
      ContDiff ℝ 2 cyl ∧
      Function.Injective (fderiv ℝ cyl 0) ∧
      (∀ y, ‖N y‖ = 1 ∧ N y ∈ (fderiv ℝ cyl y).rangeᗮ) ∧
      (w 0 : E3) = WithLp.toLp 2 ![1, 0, 0] ∧
      (w 1 : E3) = WithLp.toLp 2 ![0, 1, 0] ∧
      (∀ Y, surfShapeOp cyl 0 (N 0) Y = ((1 / a) * ⟪Y, w 1⟫) • w 1) ∧
      (U (w 0) = (13 / 10 : ℝ) • w 0 ∧ U (w 1) = (1 : ℝ) • w 1) ∧
      (∀ Y,
        (U - (LinearMap.id : Module.End ℝ (fderiv ℝ cyl 0).range))
          (surfShapeOp cyl 0 (N 0) Y) = 0) ∧
      (∀ Y,
        ‖(U - (LinearMap.id : Module.End ℝ (fderiv ℝ cyl 0).range))
          (surfShapeOp cyl 0 (N 0) Y)‖ ≤
          |1 / a| * ‖Y‖ * (|(13 / 10 : ℝ) - 1| * |⟪w 1, w 0⟫| + |(1 : ℝ) - 1|)) := by
  intro cyl N
  let e3 : (Fin 3 → ℝ) →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let Lcyl : E2 → E2 →L[ℝ] E3 := fun y ↦
    e3.comp (ContinuousLinearMap.pi
      ![p0, (Real.cos (y 1 / a)) • p1, (Real.sin (y 1 / a)) • p1])
  have hLcyl : ∀ (y v : E2) (k : Fin 3),
      (Lcyl y v) k = ![v 0, Real.cos (y 1 / a) * v 1, Real.sin (y 1 / a) * v 1] k := by
    intro y v k; fin_cases k <;> rfl
  have hp1_div : ∀ y : E2, HasFDerivAt (fun z : E2 ↦ z 1 / a) (a⁻¹ • p1) y := fun y ↦
    ((a⁻¹ • p1).hasFDerivAt (x := y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv, mul_comm, p1])
  have hcyl_hasFDeriv : ∀ y : E2, HasFDerivAt cyl (Lcyl y) y := fun y ↦ by
    refine e3.hasFDerivAt.comp y (hasFDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k <;> dsimp only
    · exact p0.hasFDerivAt
    · exact ((hp1_div y).sin.const_mul a).congr_fderiv (by
        ext v
        change a * (Real.cos (y 1 / a) * (a⁻¹ * p1 v)) = Real.cos (y 1 / a) * p1 v
        field_simp [ha.ne'])
    · exact (((hp1_div y).cos.const_sub 1).const_mul a).congr_fderiv (by
        ext v
        simp
        field_simp [ha.ne'])
  have hcyl_fderiv : ∀ y : E2, fderiv ℝ cyl y = Lcyl y := fun y ↦ (hcyl_hasFDeriv y).fderiv
  have hcyl_c2 : ContDiff ℝ 2 cyl := by
    refine e3.contDiff.comp (contDiff_pi.mpr fun k ↦ ?_)
    fin_cases k
    · exact p0.contDiff
    · exact contDiff_const.mul (Real.contDiff_sin.comp (p1.contDiff.div_const a))
    · exact contDiff_const.mul
        (contDiff_const.sub (Real.contDiff_cos.comp (p1.contDiff.div_const a)))
  have hcyl_inj : Function.Injective (fderiv ℝ cyl 0) := by
    rw [hcyl_fderiv 0]
    intro v₁ v₂ hv
    ext i
    fin_cases i
    · have h0 := congrArg (fun z : E3 ↦ z 0) hv
      simpa [hLcyl] using h0
    · have h1 := congrArg (fun z : E3 ↦ z 1) hv
      simpa [hLcyl] using h1
  have hN_unit : ∀ y : E2, ‖N y‖ = 1 ∧ N y ∈ (fderiv ℝ cyl y).rangeᗮ := fun y ↦ by
    refine ⟨?_, ?_⟩
    · have hsq : ‖N y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [N, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, neg_sq, zero_add, Real.sin_sq_add_cos_sq]
      nlinarith [norm_nonneg (N y)]
    · intro z hz
      obtain ⟨v, rfl⟩ := hz
      rw [hcyl_fderiv y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [star_trivial, Fin.isValue, ContinuousLinearMap.coe_coe]
      have hN0 : N y 0 = 0 := rfl
      have hN1 : N y 1 = -Real.sin (y 1 / a) := rfl
      have hN2 : N y 2 = Real.cos (y 1 / a) := rfl
      rw [hN0, hN1, hN2, hLcyl y v 1, hLcyl y v 2]
      change 0 * (Lcyl y v) 0 + (-Real.sin (y 1 / a)) * (Real.cos (y 1 / a) * v 1) +
        Real.cos (y 1 / a) * (Real.sin (y 1 / a) * v 1) = 0
      ring
  let dN : E2 →L[ℝ] E3 :=
    e3.comp (ContinuousLinearMap.pi ![0, (-(1 / a)) • p1, 0])
  have hdN : ∀ (v : E2) (k : Fin 3), (dN v) k = ![0, -(1 / a) * v 1, 0] k := by
    intro v k; fin_cases k <;> rfl
  have hN_hasFDeriv : HasFDerivAt N dN 0 := by
    refine e3.hasFDerivAt.comp 0 (hasFDerivAt_pi.mpr fun k ↦ ?_)
    fin_cases k <;> dsimp only
    · exact hasFDerivAt_const (0 : ℝ) 0
    · exact (hp1_div 0).sin.neg.congr_fderiv (by
        ext v
        simp [PiLp.zero_apply])
    · exact (hp1_div 0).cos.congr_fderiv (by
        ext v
        simp [PiLp.zero_apply])
  have hN_fderiv : fderiv ℝ N 0 = dN := hN_hasFDeriv.fderiv
  have hnorm_fd0 : ∀ v : E2, ‖fderiv ℝ cyl 0 v‖ = ‖v‖ := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, hcyl_fderiv 0, Fin.sum_univ_three, Fin.sum_univ_two,
      hLcyl 0 v 0, hLcyl 0 v 1, hLcyl 0 v 2]
    dsimp only
    simp [PiLp.zero_apply]
  let iso : E2 ≃ₗᵢ[ℝ] (fderiv ℝ cyl 0).range :=
    { toLinearEquiv := tangentEquiv cyl 0 hcyl_inj
      norm_map' := fun v ↦ by
        change ‖(tangentEquiv cyl 0 hcyl_inj v : E3)‖ = ‖v‖
        rw [coe_tangentEquiv_apply, hnorm_fd0 v] }
  let w : OrthonormalBasis (Fin 2) ℝ (fderiv ℝ cyl 0).range :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).map iso
  have hw0 : (w 0 : E3) = WithLp.toLp 2 ![1, 0, 0] := by
    simp only [w, OrthonormalBasis.map_apply, iso, LinearIsometryEquiv.coe_mk,
      coe_tangentEquiv_apply, hcyl_fderiv 0]
    ext k; fin_cases k <;> simp [hLcyl]
  have hw1 : (w 1 : E3) = WithLp.toLp 2 ![0, 1, 0] := by
    simp only [w, OrthonormalBasis.map_apply, iso, LinearIsometryEquiv.coe_mk,
      coe_tangentEquiv_apply, hcyl_fderiv 0]
    ext k; fin_cases k <;> simp [hLcyl]
  have hB_basis : ∀ i : Fin 2,
      surfShapeOp cyl 0 (N 0) (w i) = ((1 / a) * ⟪w i, w 1⟫) • w 1 := fun i ↦ by
    let ei : E2 := EuclideanSpace.basisFun (Fin 2) ℝ i
    have hwi : w i = ⟨fderiv ℝ cyl 0 ei, LinearMap.mem_range_self _ ei⟩ := Subtype.ext (by
      simp [w, OrthonormalBasis.map_apply, iso, ei])
    apply Subtype.ext
    conv_lhs =>
      rw [hwi, surfShapeOp_apply_eq_neg_fderiv_normal hcyl_c2.contDiffAt hcyl_inj
        hN_hasFDeriv.differentiableAt (Filter.Eventually.of_forall hN_unit) ei, hN_fderiv]
    fin_cases i
    · change -dN ei = ((1 / a * ⟪w 0, w 1⟫) • w 1 : E3)
      rw [w.orthonormal.2 (by decide), mul_zero, zero_smul]
      ext k; fin_cases k <;> simp [hdN, ei]
    · change -dN ei = ((1 / a * ⟪w 1, w 1⟫) • w 1 : E3)
      rw [real_inner_self_eq_norm_sq, w.orthonormal.1 1, one_pow, mul_one, hw1]
      ext k; fin_cases k <;> simp [hdN, ei]
  have hB : ∀ Y, surfShapeOp cyl 0 (N 0) Y = ((1 / a) * ⟪Y, w 1⟫) • w 1 := fun Y ↦ by
    have hY := repr_two_eq w Y
    conv_lhs => rw [hY]
    rw [map_add, map_smul, map_smul, hB_basis 0, hB_basis 1, w.orthonormal.2 (by decide), mul_zero,
      zero_smul, smul_zero, zero_add, real_inner_self_eq_norm_sq, w.orthonormal.1 1, one_pow,
      mul_one, smul_smul]
    congr 1
    conv_rhs => rw [hY]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, w.orthonormal.2 (by decide),
      real_inner_self_eq_norm_sq, w.orthonormal.1 1]
    ring
  let lam : Fin 2 → ℝ := ![13 / 10, 1]
  let U : Module.End ℝ (fderiv ℝ cyl 0).range :=
    { toFun := fun Y ↦ (lam 0 * ⟪Y, w 0⟫) • w 0 + (lam 1 * ⟪Y, w 1⟫) • w 1
      map_add' := fun X Y ↦ by
        simp only [inner_add_left, mul_add, add_smul]
        abel
      map_smul' := fun r Y ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]
        ring_nf }
  have hU : ∀ i : Fin 2, U (w i) = lam i • w i := fun i ↦ by
    fin_cases i
    · change (lam 0 * ⟪w 0, w 0⟫) • w 0 + (lam 1 * ⟪w 0, w 1⟫) • w 1 = lam 0 • w 0
      rw [real_inner_self_eq_norm_sq, w.orthonormal.1 0, one_pow, mul_one,
        w.orthonormal.2 (by decide), mul_zero, zero_smul, add_zero]
    · change (lam 0 * ⟪w 1, w 0⟫) • w 0 + (lam 1 * ⟪w 1, w 1⟫) • w 1 = lam 1 • w 1
      rw [w.orthonormal.2 (by decide), mul_zero, zero_smul, zero_add,
        real_inner_self_eq_norm_sq, w.orthonormal.1 1, one_pow, mul_one]
  refine ⟨w, U, hcyl_c2, hcyl_inj, hN_unit, hw0, hw1, hB, ⟨hU 0, hU 1⟩, ?_, ?_⟩
  · exact fun Y ↦ stretch_sub_id_rankOne_eq_zero_of_aligned w U (surfShapeOp cyl 0 (N 0)) lam
      (w 1) (1 / a) hU hB (w.orthonormal.2 (by decide)) rfl Y
  · intro Y
    simpa [lam] using (norm_stretch_sub_id_rankOne_le w U (surfShapeOp cyl 0 (N 0)) lam
      (w 1) (1 / a) (w.orthonormal.1 1) hU hB Y).1

end StrainCurvatureCoupling

/-! ### 3. Energy and Aspect-Ratio Scaling Comparison -/

section EnergyScalingComparison

/-- Pre-strain length ratio approximation `|25 / 19 - 1.3| < 1 / 60` (`Bending.tex:647-649`),
exact rescaling identity `(l / l₀) * a / (l / 2) = a / (l₀ / 2)` (`Bending.tex:764`), and the
nonnegative bound `arctan x ≤ x` justifying the linear small-angle overestimate (`Bending.tex:778`).
-/
theorem prestrain_length_ratio_and_arctan_bound :
    |(25 / 19 : ℝ) - 13 / 10| < 1 / 60 ∧
      (∀ {a l l₀ : ℝ}, l ≠ 0 → l₀ ≠ 0 → (l / l₀) * a / (l / 2) = a / (l₀ / 2)) ∧
      (∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x) :=
  ⟨by norm_num, fun {a l l₀} hl hl₀ ↦ by field_simp [hl, hl₀], fun _ hx ↦
    Real.arctan_le_self hx⟩

/-- Up to angles of `30°` (`0 ≤ θ ≤ π / 6`), `tan θ` lies above `θ` and within `10%` of `θ`
relative to `tan θ`: `θ ≤ tan θ` and `tan θ - θ ≤ (1 / 10) * tan θ` (`Bending.tex:762-763`). -/
theorem tan_within_ten_percent {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 6) :
    θ ≤ Real.tan θ ∧ Real.tan θ - θ ≤ (1 / 10 : ℝ) * Real.tan θ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_lt hθpi (by linarith)
  refine ⟨Real.le_tan hθ0 hθ_lt, ?_⟩
  let f : ℝ → ℝ := fun t ↦ t - (9 / 10 : ℝ) * Real.tan t
  have hcos_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 (by linarith)⟩
  have hf_hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 6),
      HasDerivAt f (1 - (9 / 10 : ℝ) * (1 / Real.cos t ^ 2)) t := fun t ht ↦
    (hasDerivAt_id t).sub ((Real.hasDerivAt_tan (hcos_pos t ht).ne').const_mul (9 / 10 : ℝ))
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) (Real.pi / 6)) := fun t ht ↦
    (hf_hasDeriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (Set.Icc (0 : ℝ) (Real.pi / 6)) := fun t ht ↦
    (hf_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have h_nonneg : 0 ≤ f θ := by
    by_cases hcos : (9 / 10 : ℝ) ≤ Real.cos θ ^ 2
    · have hmono : MonotoneOn f (Set.Icc 0 θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
          (hf_cont.mono (Set.Icc_subset_Icc_right hθpi))
          ((hf_diff.mono (Set.Icc_subset_Icc_right hθpi)).mono interior_subset) ?_
        intro s hs
        have hs' : s ∈ Set.Icc 0 θ := interior_subset hs
        have hs_full : s ∈ Set.Icc (0 : ℝ) (Real.pi / 6) :=
          Set.Icc_subset_Icc_right hθpi hs'
        rw [(hf_hasDeriv s hs_full).deriv]
        have hcos_θ_le : Real.cos θ ≤ Real.cos s :=
          Real.cos_le_cos_of_nonneg_of_le_pi hs'.1 (by linarith) hs'.2
        have hcos_sq : (9 / 10 : ℝ) ≤ Real.cos s ^ 2 := by
          have hsq : Real.cos θ ^ 2 ≤ Real.cos s ^ 2 :=
            pow_le_pow_left₀ (hcos_pos θ ⟨hθ0, hθpi⟩).le hcos_θ_le 2
          exact le_trans hcos hsq
        have hcos_s_pos : 0 < Real.cos s ^ 2 := sq_pos_of_pos (hcos_pos s hs_full)
        rw [sub_nonneg, mul_one_div, div_le_one hcos_s_pos]
        exact hcos_sq
      have h0θ : f 0 ≤ f θ := hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
      simpa [f, Real.tan_zero] using h0θ
    · have hcos_lt : Real.cos θ ^ 2 < 9 / 10 := lt_of_not_ge hcos
      have hanti : AntitoneOn f (Set.Icc θ (Real.pi / 6)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc θ (Real.pi / 6))
          (hf_cont.mono (Set.Icc_subset_Icc_left hθ0))
          ((hf_diff.mono (Set.Icc_subset_Icc_left hθ0)).mono interior_subset) ?_
        intro s hs
        have hs' : s ∈ Set.Icc θ (Real.pi / 6) := interior_subset hs
        have hs_full : s ∈ Set.Icc (0 : ℝ) (Real.pi / 6) :=
          Set.Icc_subset_Icc_left hθ0 hs'
        rw [(hf_hasDeriv s hs_full).deriv]
        have hcos_s_le : Real.cos s ≤ Real.cos θ :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [hs'.2]) hs'.1
        have hcos_sq : Real.cos s ^ 2 ≤ 9 / 10 := by
          have hsq : Real.cos s ^ 2 ≤ Real.cos θ ^ 2 :=
            pow_le_pow_left₀ (hcos_pos s hs_full).le hcos_s_le 2
          exact le_trans hsq hcos_lt.le
        have hcos_s_pos : 0 < Real.cos s ^ 2 := sq_pos_of_pos (hcos_pos s hs_full)
        rw [sub_nonpos, mul_one_div, one_le_div hcos_s_pos]
        exact hcos_sq
      have hθ_end : f (Real.pi / 6) ≤ f θ :=
        hanti ⟨le_rfl, hθpi⟩ ⟨hθpi, le_rfl⟩ hθpi
      have hsqrt3 : (1.732 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have htan_end : (9 / 10 : ℝ) * Real.tan (Real.pi / 6) < Real.pi / 6 := by
        rw [Real.tan_pi_div_six, mul_one_div]
        have hdiv : (9 / 10 : ℝ) / Real.sqrt 3 < (9 / 10 : ℝ) / 1.732 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt3
        linarith [Real.pi_gt_d4]
      have h_end_pos : 0 ≤ f (Real.pi / 6) := by
        change 0 ≤ Real.pi / 6 - (9 / 10 : ℝ) * Real.tan (Real.pi / 6)
        linarith
      exact le_trans h_end_pos hθ_end
  change 0 ≤ θ - (9 / 10 : ℝ) * Real.tan θ at h_nonneg
  linarith

/-- For `0 ≤ x ≤ 1 / √3 = tan(π / 6)`, `arctan x` satisfies `(9 / 10) * x ≤ arctan x ≤ x`,
justifying the small-angle replacement `arctan(a / (l / 2)) ≈ a / (l / 2)` up to `30°`
(`Bending.tex:759-764`). -/
theorem arctan_within_ten_percent {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / Real.sqrt 3) :
    (9 / 10 : ℝ) * x ≤ Real.arctan x ∧ Real.arctan x ≤ x := by
  have hθ0 : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx0
  have hθpi : Real.arctan x ≤ Real.pi / 6 := by
    calc Real.arctan x ≤ Real.arctan (1 / Real.sqrt 3) := Real.arctan_mono hx1
      _ = Real.arctan (Real.tan (Real.pi / 6)) := by rw [Real.tan_pi_div_six]
      _ = Real.pi / 6 :=
        Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  obtain ⟨hle, hdiff⟩ := tan_within_ten_percent hθ0 hθpi
  rw [Real.tan_arctan] at hle hdiff
  exact ⟨by linarith, hle⟩

/-- For a short-to-moderate flexible cylindrical tube of radius `a > 0` (matching the azimuthal
principal curvature `1 / a` of `cylinder_rankOne_curvature_witness`) and unstrained length
`l₀ ≥ 2a` (`Bending.tex:769-807`), the rotation-gradient estimates `(a / (l₀ / 2)) / (l₀ / 2) =
4a / l₀²` and `(π / 4) / (l₀ / 2) = π / (2l₀)` are bounded by the azimuthal gradient scale
`(π / 4) / (2πa / 8) = 1 / a`, and at `a = 3` mm the curvature-trace scale `(1 / a)² = 1 / 9`
lies in `(1 / 10, 1 / 8)`. -/
theorem aspect_ratio_gradient_scaling_bounds (a l₀ : ℝ) (ha : 0 < a) (hl : 2 * a ≤ l₀) :
    4 * a / l₀ ^ 2 ≤ 1 / a ∧
      Real.pi / (2 * l₀) ≤ Real.pi / (4 * a) ∧
      Real.pi / (2 * l₀) < 1 / a ∧
      (a / (l₀ / 2)) / (l₀ / 2) = 4 * a / l₀ ^ 2 ∧
      (Real.pi / 4) / (l₀ / 2) = Real.pi / (2 * l₀) ∧
      (Real.pi / 4) / (2 * Real.pi * a / 8) = 1 / a ∧
      (1 / (3 : ℝ)) ^ 2 = (1 / 9 : ℝ) ∧
      (1 / 10 : ℝ) < (1 / (3 : ℝ)) ^ 2 ∧
      (1 / (3 : ℝ)) ^ 2 < (1 / 8 : ℝ) := by
  have hl₀ : 0 < l₀ := by linarith
  have h2 : Real.pi / (2 * l₀) ≤ Real.pi / (4 * a) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have h3 : Real.pi / (2 * l₀) < 1 / a := by
    have hpi := div_lt_div_of_pos_right Real.pi_lt_four (show (0 : ℝ) < 4 * a by positivity)
    have h4 : (4 : ℝ) / (4 * a) = 1 / a := by field_simp [ha.ne']
    linarith
  exact ⟨by rw [div_le_div_iff₀ (by positivity) ha]; nlinarith, h2, h3,
    by field_simp [hl₀.ne']; ring, by field_simp [hl₀.ne']; ring,
    by field_simp [Real.pi_ne_zero, ha.ne']; ring, by norm_num, by norm_num, by norm_num⟩

/-- At the Starling-resistor parameters (`E = 1` N/mm², `ν = 1/2`, `h = 0.3` mm) and strain and
curvature trace scalings `tr(E²) = (tr E)² = tr(H²) = (tr H)² = 1/10`, the stretching energy is
`1/50 = 0.02`, the bending energy is `3/20000 = 1.5e-4`, and stretching energy exceeds bending
energy by more than two orders of magnitude. -/
theorem starling_energy_scaling_comparison {W : Type*} [AddCommGroup W] [Module ℝ W]
    (E_ten H_ten : Module.End ℝ W)
    (hE2 : LinearMap.trace ℝ W (E_ten * E_ten) = 1 / 10)
    (hE1 : (LinearMap.trace ℝ W E_ten) ^ 2 = 1 / 10)
    (hH2 : LinearMap.trace ℝ W (H_ten * H_ten) = 1 / 10)
    (hH1 : (LinearMap.trace ℝ W H_ten) ^ 2 = 1 / 10) :
    stretchingEnergy 1 (1 / 2) (3 / 10) E_ten = 1 / 50 ∧
      bendingEnergy 1 (1 / 2) (3 / 10) H_ten = 3 / 20000 ∧
      100 * bendingEnergy 1 (1 / 2) (3 / 10) H_ten <
        stretchingEnergy 1 (1 / 2) (3 / 10) E_ten := by
  have hS : stretchingEnergy 1 (1 / 2) (3 / 10) E_ten = 1 / 50 := by
    rw [stretchingEnergy_def, hE2, hE1]; norm_num
  have hB : bendingEnergy 1 (1 / 2) (3 / 10) H_ten = 3 / 20000 := by
    rw [bendingEnergy_def, hH2, hH1]; norm_num
  exact ⟨hS, hB, by rw [hS, hB]; norm_num⟩

/-- Non-vacuity witness for `starling_energy_scaling_comparison`: there exist symmetric
endomorphisms on `E2` attaining `tr(E²) = (tr E)² = tr(H²) = (tr H)² = 1/10`, with stretching
energy `1/50` and bending energy `3/20000`. -/
theorem starling_energy_scaling_nonvacuous :
    ∃ E_ten H_ten : Module.End ℝ E2,
      E_ten.IsSymmetric ∧ H_ten.IsSymmetric ∧
      LinearMap.trace ℝ E2 (E_ten * E_ten) = 1 / 10 ∧
      (LinearMap.trace ℝ E2 E_ten) ^ 2 = 1 / 10 ∧
      LinearMap.trace ℝ E2 (H_ten * H_ten) = 1 / 10 ∧
      (LinearMap.trace ℝ E2 H_ten) ^ 2 = 1 / 10 ∧
      stretchingEnergy 1 (1 / 2) (3 / 10) E_ten = 1 / 50 ∧
      bendingEnergy 1 (1 / 2) (3 / 10) H_ten = 3 / 20000 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let c : ℝ := 1 / Real.sqrt 10
  let E_ten : Module.End ℝ E2 :=
    { toFun := fun v ↦ (c * v 0) • b 0
      map_add' := fun u v ↦ by simp [mul_add, add_smul]
      map_smul' := fun r v ↦ by simp [mul_left_comm, smul_smul] }
  have hb0 : ∀ v : E2, ⟪b 0, v⟫ = v 0 := fun v ↦ by
    simpa [b] using EuclideanSpace.basisFun_inner (Fin 2) ℝ v 0
  have hE_sym : E_ten.IsSymmetric := fun u v ↦ by
    change ⟪(c * u 0) • b 0, v⟫ = ⟪u, (c * v 0) • b 0⟫
    rw [real_inner_smul_left, real_inner_smul_right, hb0 v, real_inner_comm (b 0) u, hb0 u]
    ring
  have hE_eig : ∀ i : Fin 2,
      E_ten (b.toBasis i) = (if i = 0 then c else 0) • b.toBasis i := fun i ↦ by
    fin_cases i
    · change (c * (b 0) 0) • b 0 = c • b 0
      simp [b]
    · change (c * (b 1) 0) • b 0 = (0 : ℝ) • b 1
      simp [b]
  obtain ⟨hsq, htr2⟩ := trace_sq_and_sq_trace_of_eigenbasis b.toBasis E_ten
    (fun i ↦ if i = 0 then c else 0) hE_eig
  have hc2 : c ^ 2 = 1 / 10 := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  have htr2' : LinearMap.trace ℝ E2 (E_ten * E_ten) = 1 / 10 := by
    simpa [hc2] using htr2
  have hsq' : (LinearMap.trace ℝ E2 E_ten) ^ 2 = 1 / 10 := by
    simpa [hc2] using hsq
  obtain ⟨hS, hB, _⟩ := starling_energy_scaling_comparison E_ten E_ten htr2' hsq' htr2' hsq'
  exact ⟨E_ten, E_ten, hE_sym, hE_sym, htr2', hsq', htr2', hsq', hS, hB⟩

end EnergyScalingComparison

end Papers.arxiv_1710_11542

end
