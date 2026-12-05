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
import Papers.arxiv_1710_11542.CliffordAlgebra3D
import Papers.arxiv_1710_11542.ShellKinematics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic

/-!
# Curvature Decomposition in Geometric Algebra

Formalization of the rotor-calculus and geometric-algebra curvature decomposition identities for
Gregory–Agarwal–Lasenby (*Using geometric algebra to represent curvature in shell theory with
applications to Starling resistors*, arXiv:1710.11542v1):

1. **Rotor Calculus**: `fderiv_reverse_rotor`, `transport_vector_derivative`,
   `transport_normal_defGrad`, `isPureBivector_fderiv_mul_reverse`, `fderiv_normal_rotor_eq`.
2. **Curvature Decomposition & Specializations**: `vecDotBivector_mem_tangent`,
   `adjoint_spatShapeOp_defGrad_eq`, `changeOfCurvature_rotor_decomp` (Eq. 9),
   `changeOfCurvature_const_rotor`, `changeOfCurvature_flat_plate`,
   `changeOfCurvature_eq_zero_of_flat_const_rotor`, `changeOfCurvature_exp_rotor_decomp`.
3. **Explicit Shell Witnesses**: `inflating_sphere_witness`, `commuting_axis_cylinder_witness`.
-/

public section

noncomputable section

open CliffordAlgebra LinearMap
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1710_11542

section RotorCalculus

private noncomputable def revCLM : Cl3 →L[ℝ] Cl3 :=
  (CliffordAlgebra.reverse (Q := TauCeti.realCliffordForm 3 0)).toContinuousLinearMap

private noncomputable def involuteCLM : Cl3 →L[ℝ] Cl3 :=
  (CliffordAlgebra.involute
    (Q := TauCeti.realCliffordForm 3 0)).toLinearMap.toContinuousLinearMap

private noncomputable def ιE3Inv : Cl3 →L[ℝ] E3 :=
  ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap.comp
    (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0))).toContinuousLinearMap

private lemma revCLM_apply (x : Cl3) : revCLM x = CliffordAlgebra.reverse x := rfl

private lemma involuteCLM_apply (x : Cl3) : involuteCLM x = CliffordAlgebra.involute x := rfl

private lemma ιE3Inv_ιE3 (v : E3) : ιE3Inv (ιE3 v) = v := by
  change WithLp.toLp 2 (CliffordAlgebra.ιInv (TauCeti.realCliffordForm 3 0) (ιE3 v)) = v
  rw [ιE3_apply, CliffordAlgebra.ιInv_ι]

private lemma clm_fderiv_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : E2 → F} {u : E2}
    (hf : DifferentiableAt ℝ f u) (v : E2) :
    fderiv ℝ (fun y ↦ L (f y)) u v = L (fderiv ℝ f u v) := by
  have h := (L.hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ L (f y)) u = _ at h
  rw [h]; rfl

private lemma involute_fderiv_comp {f : E2 → Cl3} {u : E2}
    (hf : DifferentiableAt ℝ f u) (v : E2) :
    fderiv ℝ (fun y ↦ CliffordAlgebra.involute (f y)) u v =
      CliffordAlgebra.involute (fderiv ℝ f u v) := by
  simpa only [involuteCLM_apply] using clm_fderiv_comp involuteCLM hf v

private lemma reverse_fderiv_comp {f : E2 → Cl3} {u : E2}
    (hf : DifferentiableAt ℝ f u) (v : E2) :
    fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (f y)) u v =
      CliffordAlgebra.reverse (fderiv ℝ f u v) := by
  simpa only [revCLM_apply] using clm_fderiv_comp revCLM hf v

/-- Derivative of the reversed rotor: `Y · ∂R~ = -R~ (Y · ∂R) R~`. -/
theorem fderiv_reverse_rotor {R : E2 → Cl3} {u : E2}
    (hR : DifferentiableAt ℝ R u)
    (hR_inv : ∀ᶠ y in 𝓝 u,
      CliffordAlgebra.reverse (R y) * R y = 1 ∧ R y * CliffordAlgebra.reverse (R y) = 1)
    (v : E2) :
    fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y)) u v =
      -CliffordAlgebra.reverse (R u) * fderiv ℝ R u v * CliffordAlgebra.reverse (R u) := by
  have hrev_diff : DifferentiableAt ℝ (fun y ↦ CliffordAlgebra.reverse (R y)) u :=
    (revCLM.hasFDerivAt.comp u hR.hasFDerivAt).differentiableAt
  have hprod_deriv : fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y) * R y) u v = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono hR_inv fun y hy ↦ hy.1)]; simp
  rw [fderiv_fun_mul' hrev_diff hR] at hprod_deriv
  have h1 : fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y)) u v * R u =
      -(CliffordAlgebra.reverse (R u) * fderiv ℝ R u v) :=
    eq_neg_of_add_eq_zero_right (by simpa [add_apply] using hprod_deriv)
  calc fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y)) u v
      = (fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y)) u v * R u) *
          CliffordAlgebra.reverse (R u) := by
        rw [mul_assoc, (Filter.Eventually.self_of_nhds hR_inv).2, mul_one]
    _ = -CliffordAlgebra.reverse (R u) * fderiv ℝ R u v * CliffordAlgebra.reverse (R u) := by
        rw [h1]; noncomm_ring

/-- Transport of directional derivatives under composition: `F(Y) · ∂e₃ = Y · ∂(e₃ ∘ φ)`. -/
theorem transport_vector_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e3S : F → E3} {φ : E2 → F} {u : E2}
    (he3 : DifferentiableAt ℝ e3S (φ u)) (hφ : DifferentiableAt ℝ φ u) (v : E2) :
    fderiv ℝ (e3S ∘ φ) u v = fderiv ℝ e3S (φ u) (fderiv ℝ φ u v) := by
  rw [(he3.hasFDerivAt.comp u hφ.hasFDerivAt).fderiv]; rfl

/-- For a differentiable `Spin(3)` rotor field `R`, `(Y · ∂R) R~` is a pure bivector in `Cl3`. -/
theorem isPureBivector_fderiv_mul_reverse
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {u : E2}
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u) (v : E2) :
    IsPureBivector (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)) := by
  have hinv_eq : (fun y ↦ CliffordAlgebra.involute (R y : Cl3)) = fun y ↦ (R y : Cl3) :=
    funext fun y ↦ CliffordAlgebra.involute_eq_of_mem_even (by
      rw [← CliffordAlgebra.even_toSubmodule]; exact _root_.spinGroup.mem_even (R y).2)
  have hderiv_even : fderiv ℝ (fun y ↦ (R y : Cl3)) u v ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule,
      ← CliffordAlgebra.involute_eq_self_iff, ← involute_fderiv_comp hR v, hinv_eq]
  have hrev_even : CliffordAlgebra.reverse (R u : Cl3) ∈
      CliffordAlgebra.even (TauCeti.realCliffordForm 3 0) := by
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule,
      CliffordAlgebra.reverse_mem_evenOdd_iff, ← CliffordAlgebra.even_toSubmodule,
      Subalgebra.mem_toSubmodule]
    exact _root_.spinGroup.mem_even (R u).2
  have hrev_diff : DifferentiableAt ℝ (fun y ↦ CliffordAlgebra.reverse (R y : Cl3)) u :=
    (revCLM.hasFDerivAt.comp u hR.hasFDerivAt).differentiableAt
  have hprod_deriv :
      fderiv ℝ (fun y ↦ (R y : Cl3) * CliffordAlgebra.reverse (R y : Cl3)) u v = 0 := by
    rw [show (fun y ↦ (R y : Cl3) * CliffordAlgebra.reverse (R y : Cl3)) = fun _ ↦ (1 : Cl3) from
      funext fun y ↦ spinGroup_self_mul_reverse (R y)]; simp
  rw [fderiv_fun_mul' hR hrev_diff] at hprod_deriv
  rw [isPureBivector_iff]
  refine ⟨Subalgebra.mul_mem _ hderiv_even hrev_even, ?_⟩
  rw [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse]
  exact eq_neg_of_add_eq_zero_left
    (by simpa [reverse_fderiv_comp hR v, add_apply] using hprod_deriv)

private lemma differentiableAt_spinAct_field
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y)) :
    DifferentiableAt ℝ e3_field u := by
  have hιE3_diff : DifferentiableAt ℝ (fun y ↦ ιE3 (E3_field y)) u :=
    (ιE3.hasFDerivAt.comp u hE3.hasFDerivAt).differentiableAt
  have hrev_diff : DifferentiableAt ℝ (fun y ↦ CliffordAlgebra.reverse (R y : Cl3)) u :=
    (revCLM.hasFDerivAt.comp u hR.hasFDerivAt).differentiableAt
  have hprod : DifferentiableAt ℝ
      (fun y ↦ (R y : Cl3) * ιE3 (E3_field y) * CliffordAlgebra.reverse (R y : Cl3)) u :=
    (hR.mul hιE3_diff).mul hrev_diff
  refine (ιE3Inv.hasFDerivAt.comp u hprod.hasFDerivAt).differentiableAt.congr_of_eventuallyEq
    (Filter.Eventually.mono he3_eq fun y hy ↦ ?_)
  dsimp only [Function.comp_def]; rw [hy, ← ιE3_spinAct, ιE3Inv_ιE3]

/-- Directional derivative of a rotor-transported normal vector field:
`Y · ∂e₃ = R (Y · ∂E₃) R~ - e₃ · [2 (Y · ∂R) R~]`. -/
theorem fderiv_normal_rotor_eq
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y)) (v : E2) :
    fderiv ℝ e3_field u v =
      spinAct (R u) (fderiv ℝ E3_field u v) -
        vecDotBivector (e3_field u)
          ((2 : ℝ) •
            (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3))) := by
  have he3_diff := differentiableAt_spinAct_field hR hE3 he3_eq
  have hrev_diff : DifferentiableAt ℝ (fun y ↦ CliffordAlgebra.reverse (R y : Cl3)) u :=
    (revCLM.hasFDerivAt.comp u hR.hasFDerivAt).differentiableAt
  have hιE3_diff : DifferentiableAt ℝ (fun y ↦ ιE3 (E3_field y)) u :=
    (ιE3.hasFDerivAt.comp u hE3.hasFDerivAt).differentiableAt
  have hRι_diff : DifferentiableAt ℝ (fun y ↦ (R y : Cl3) * ιE3 (E3_field y)) u :=
    hR.mul hιE3_diff
  have hev_cl : (fun y ↦ ιE3 (e3_field y)) =ᶠ[𝓝 u]
      fun y ↦ ((R y : Cl3) * ιE3 (E3_field y)) * CliffordAlgebra.reverse (R y : Cl3) :=
    Filter.Eventually.mono he3_eq fun y hy ↦ by dsimp only; rw [hy, ιE3_spinAct]
  have hrev_deriv : fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y : Cl3)) u v =
      -CliffordAlgebra.reverse (R u : Cl3) * fderiv ℝ (fun y ↦ (R y : Cl3)) u v *
        CliffordAlgebra.reverse (R u : Cl3) :=
    fderiv_reverse_rotor hR (Filter.Eventually.of_forall fun y ↦
      ⟨spinGroup_reverse_mul_self (R y), spinGroup_self_mul_reverse (R y)⟩) v
  have h_lhs : ιE3 (fderiv ℝ e3_field u v) =
      ((R u : Cl3) * ιE3 (E3_field u)) *
          fderiv ℝ (fun y ↦ CliffordAlgebra.reverse (R y : Cl3)) u v +
        ((R u : Cl3) * fderiv ℝ (fun y ↦ ιE3 (E3_field y)) u v +
          fderiv ℝ (fun y ↦ (R y : Cl3)) u v * ιE3 (E3_field u)) *
          CliffordAlgebra.reverse (R u : Cl3) := by
    rw [← clm_fderiv_comp ιE3 he3_diff v, Filter.EventuallyEq.fderiv_eq hev_cl,
      fderiv_fun_mul' hRι_diff hrev_diff]
    simp only [add_apply, fderiv_fun_mul' hR hιE3_diff]; rfl
  let dR := fderiv ℝ (fun y ↦ (R y : Cl3)) u v
  let Ω := dR * CliffordAlgebra.reverse (R u : Cl3)
  have he3u : ιE3 (e3_field u) =
      (R u : Cl3) * ιE3 (E3_field u) * CliffordAlgebra.reverse (R u : Cl3) := by
    rw [Filter.Eventually.self_of_nhds he3_eq, ιE3_spinAct]
  have hcomm_eq : ιE3 (vecDotBivector (e3_field u) ((2 : ℝ) • Ω)) =
      ιE3 (e3_field u) * Ω - Ω * ιE3 (e3_field u) := by
    rw [ιE3_vecDotBivector (e3_field u) ((isPureBivector_fderiv_mul_reverse hR v).smul 2),
      commProd_smul_right, commProd_def, smul_smul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  apply ιE3_injective
  rw [map_sub, h_lhs, hrev_deriv, clm_fderiv_comp ιE3 hE3 v, hcomm_eq, ιE3_spinAct]
  have hterm1 : dR * ιE3 (E3_field u) * CliffordAlgebra.reverse (R u : Cl3) =
      Ω * ιE3 (e3_field u) := by
    rw [he3u]; calc dR * ιE3 (E3_field u) * CliffordAlgebra.reverse (R u : Cl3)
        = dR * (CliffordAlgebra.reverse (R u : Cl3) * (R u : Cl3)) * ιE3 (E3_field u) *
            CliffordAlgebra.reverse (R u : Cl3) := by rw [spinGroup_reverse_mul_self, mul_one]
      _ = Ω * ((R u : Cl3) * ιE3 (E3_field u) * CliffordAlgebra.reverse (R u : Cl3)) := by
          dsimp [Ω]; noncomm_ring
  have hterm3 : (R u : Cl3) * ιE3 (E3_field u) *
      (-CliffordAlgebra.reverse (R u : Cl3) * dR * CliffordAlgebra.reverse (R u : Cl3)) =
      -(ιE3 (e3_field u) * Ω) := by rw [he3u]; dsimp [Ω]; noncomm_ring
  calc ((R u : Cl3) * ιE3 (E3_field u)) *
          (-CliffordAlgebra.reverse (R u : Cl3) * dR * CliffordAlgebra.reverse (R u : Cl3)) +
        ((R u : Cl3) * ιE3 (fderiv ℝ E3_field u v) + dR * ιE3 (E3_field u)) *
          CliffordAlgebra.reverse (R u : Cl3)
      = ((R u : Cl3) * ιE3 (E3_field u) *
            (-CliffordAlgebra.reverse (R u : Cl3) * dR * CliffordAlgebra.reverse (R u : Cl3))) +
          ((R u : Cl3) * ιE3 (fderiv ℝ E3_field u v) * CliffordAlgebra.reverse (R u : Cl3) +
            dR * ιE3 (E3_field u) * CliffordAlgebra.reverse (R u : Cl3)) := by noncomm_ring
    _ = (R u : Cl3) * ιE3 (fderiv ℝ E3_field u v) * CliffordAlgebra.reverse (R u : Cl3) -
          (ιE3 (e3_field u) * Ω - Ω * ιE3 (e3_field u)) := by rw [hterm3, hterm1]; noncomm_ring

/-- Inner product of a unit normal with its bivector contraction vanishes: `e₃ · (e₃ · B) = 0`. -/
theorem inner_normal_vecDotBivector_eq_zero (e3_vec : E3) {B : Cl3} (hB : IsPureBivector B) :
    ⟪e3_vec, vecDotBivector e3_vec B⟫ = 0 :=
  inner_vecDotBivector_self e3_vec hB

/-- Contraction of the spatial unit normal with any pure bivector lies in the spatial tangent
space. -/
theorem vecDotBivector_mem_tangent {x : E2 → E3} {u : E2} {e3_vec : E3} {B : Cl3}
    (hx : Function.Injective (fderiv ℝ x u))
    (he3_norm : ‖e3_vec‖ = 1) (he3_orth : e3_vec ∈ (fderiv ℝ x u).rangeᗮ)
    (hB : IsPureBivector B) :
    vecDotBivector e3_vec B ∈ (fderiv ℝ x u).range :=
  mem_range_of_inner_unit_normal_eq_zero hx he3_norm he3_orth
    (inner_normal_vecDotBivector_eq_zero e3_vec hB)

/-- Pullback identity for the spatial shape operator:
`F̄ b F(Y) = U B(Y) + F̄_amb(e₃ · [2 (Y · ∂R) R~])`. -/
theorem adjoint_spatShapeOp_defGrad_eq {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    (v : E2) :
    (defGrad X x u).adjoint
        (surfShapeOp x u (e3_field u)
          (defGrad X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩)) =
      stretchTensor X x u
          (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) +
        adjointAmb X x u
          (vecDotBivector (e3_field u)
            ((2 : ℝ) •
              (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)))) := by
  have he3_diff := differentiableAt_spinAct_field hR hE3 he3_eq
  let w : E3 := vecDotBivector (e3_field u)
    ((2 : ℝ) • (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)))
  have hw_mem : w ∈ (fderiv ℝ x u).range :=
    vecDotBivector_mem_tangent hx (Filter.Eventually.self_of_nhds he3_unit).1
      (Filter.Eventually.self_of_nhds he3_unit).2
      ((isPureBivector_fderiv_mul_reverse hR v).smul 2)
  have hdef : defGrad X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ =
      ⟨fderiv ℝ x u v, LinearMap.mem_range_self _ v⟩ :=
    Subtype.ext (defGrad_apply_fderiv X x u hX v)
  have h_eq_range : surfShapeOp x u (e3_field u)
      (defGrad X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) =
      polarRotOp X x u
        (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) +
        ⟨w, hw_mem⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_add, hdef, surfShapeOp_apply_eq_neg_fderiv_normal hx2 hx he3_diff he3_unit v,
      fderiv_normal_rotor_eq hR hE3 he3_eq v, hR_polar,
      surfShapeOp_apply_eq_neg_fderiv_normal hX2 hX hE3 hE3_unit v, map_neg, neg_sub]
    abel
  rw [h_eq_range, map_add, adjointAmb_apply_mem X x u hw_mem]
  have hU := LinearMap.congr_fun (adjoint_defGrad_comp_polarRotOp hX hx)
    (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩)
  rw [LinearMap.comp_apply] at hU; rw [hU]

/-- Rotor decomposition of the change-of-curvature tensor:
`H(Y) = (U - G) B(Y) + F̄_amb(e₃ · [2 (Y · ∂R) R~])`. -/
theorem changeOfCurvature_rotor_decomp {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    (v : E2) :
    changeOfCurvature X x u (E3_field u) (e3_field u)
        ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ =
      (stretchTensor X x u - LinearMap.id : _ →ₗ[ℝ] _)
          (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) +
        adjointAmb X x u
          (vecDotBivector (e3_field u)
            ((2 : ℝ) •
              (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)))) := by
  rw [changeOfCurvature_apply,
    adjoint_spatShapeOp_defGrad_eq hX2 hx2 hX hx hR hE3 hE3_unit he3_unit he3_eq hR_polar v]
  simp only [LinearMap.sub_apply, LinearMap.id_apply]; abel

end RotorCalculus

section SpecialCasesAndExp

private lemma adjointAmb_zero (X x : E2 → E3) (u : E2) : adjointAmb X x u 0 = 0 := by
  rw [adjointAmb_def, map_zero, map_zero]

private lemma adjointAmb_smul (X x : E2 → E3) (u : E2) (r : ℝ) (v : E3) :
    adjointAmb X x u (r • v) = r • adjointAmb X x u v := by
  simp only [adjointAmb_def, map_smul]

/-- Constant-rotor specialization (such as a uniformly inflating sphere): when the rotor derivative
vanishes, `H(Y) = (U - G) B(Y)`. -/
theorem changeOfCurvature_const_rotor {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    {v : E2} (hR0 : fderiv ℝ (fun y ↦ (R y : Cl3)) u v = 0) :
    changeOfCurvature X x u (E3_field u) (e3_field u)
        ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ =
      (stretchTensor X x u - LinearMap.id : _ →ₗ[ℝ] _)
        (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) := by
  rw [changeOfCurvature_rotor_decomp hX2 hx2 hX hx hR hE3 hE3_unit he3_unit he3_eq hR_polar v,
    hR0, zero_mul, smul_zero, vecDotBivector_zero, adjointAmb_zero, add_zero]

/-- Flat-plate specialization: when the reference normal derivative vanishes, `B(Y) = 0` and
`H(Y) = F̄_amb(e₃ · [2 (Y · ∂R) R~])`. -/
theorem changeOfCurvature_flat_plate {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    {v : E2} (hE3_0 : fderiv ℝ E3_field u v = 0) :
    surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ = 0 ∧
      changeOfCurvature X x u (E3_field u) (e3_field u)
          ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ =
        adjointAmb X x u
          (vecDotBivector (e3_field u)
            ((2 : ℝ) •
              (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)))) := by
  have hB0 : surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ = 0 :=
    Subtype.ext (by rw [surfShapeOp_apply_eq_neg_fderiv_normal hX2 hX hE3 hE3_unit v,
      hE3_0, neg_zero]; rfl)
  refine ⟨hB0, ?_⟩
  rw [changeOfCurvature_rotor_decomp hX2 hx2 hX hx hR hE3 hE3_unit he3_unit he3_eq hR_polar v,
    hB0, map_zero, zero_add]

private lemma expFDeriv_apply_of_commute {x y : Cl3} (hxy : Commute x y) :
    TauCeti.expFDeriv ℝ x y = y * NormedSpace.exp x := by
  rw [TauCeti.expFDeriv_apply]
  have hterm : ∀ n : ℕ, TauCeti.expFDerivTerm ℝ x n y = y * ((n.factorial⁻¹ : ℝ) • x ^ n) := by
    intro n; rw [TauCeti.expFDerivTerm_apply]
    have hsum : ∑ i ∈ Finset.range (n + 1), x ^ (n - i) * y * x ^ i =
        (n + 1 : ℕ) • (y * x ^ n) := by
      conv_rhs => rw [← Finset.card_range (n + 1), ← Finset.sum_const]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(hxy.pow_left (n - i)).eq, mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by have := Finset.mem_range.mp hi; omega)]
    rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ (n + 1), smul_smul, Nat.factorial_succ, Nat.cast_mul,
      mul_inv_rev, mul_assoc (n.factorial : ℝ)⁻¹ _ _,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one, mul_smul_comm]
  simp_rw [hterm]
  have hsum_exp : HasSum (fun n : ℕ ↦ (n.factorial⁻¹ : ℝ) • x ^ n) (NormedSpace.exp x) := by
    simpa only [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x
  exact (hsum_exp.map (ContinuousLinearMap.mul ℝ Cl3 y)
    (ContinuousLinearMap.mul ℝ Cl3 y).continuous).tsum_eq

/-- Directional derivative of `exp (-½ A)` when `A u` and `dA v` commute:
`fderiv (exp ∘ (-½ • A)) u v = (-½ • dA v) * exp (-½ A u)`. -/
theorem fderiv_exp_neg_half_of_commute {A : E2 → Cl3} {dA : E2 →L[ℝ] Cl3} {u : E2}
    (hA : HasFDerivAt A dA u) {v : E2} (hcomm : Commute (A u) (dA v)) :
    fderiv ℝ (fun y ↦ NormedSpace.exp ((-1 / 2 : ℝ) • A y)) u v =
      ((-1 / 2 : ℝ) • dA v) * NormedSpace.exp ((-1 / 2 : ℝ) • A u) := by
  have hf := ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((-1 / 2 : ℝ) • A u)).comp u
    (hA.const_smul (-1 / 2 : ℝ))).fderiv
  change fderiv ℝ (fun y ↦ NormedSpace.exp ((-1 / 2 : ℝ) • A y)) u = _ at hf; rw [hf]
  exact expFDeriv_apply_of_commute ((hcomm.smul_left (-1 / 2 : ℝ)).smul_right (-1 / 2 : ℝ))

/-- Fréchet derivative of `exp (-½ A)` when `A u` commutes with all values of `dA`. -/
theorem hasFDerivAt_exp_of_commute {A : E2 → Cl3} {dA : E2 →L[ℝ] Cl3} {u : E2}
    (hA : HasFDerivAt A dA u) (hcomm : ∀ w, Commute (A u) (dA w)) :
    HasFDerivAt (fun y ↦ NormedSpace.exp ((-1 / 2 : ℝ) • A y))
      (((ContinuousLinearMap.mul ℝ Cl3).flip (NormedSpace.exp ((-1 / 2 : ℝ) • A u))).comp
        ((-1 / 2 : ℝ) • dA)) u := by
  refine ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((-1 / 2 : ℝ) • A u)).comp u
    (hA.const_smul (-1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  exact expFDeriv_apply_of_commute (((hcomm v).smul_left (-1 / 2 : ℝ)).smul_right (-1 / 2 : ℝ))

/-- Directional derivative of `exp (-½ θ B₀)` along a fixed bivector axis `B₀`:
`fderiv (y ↦ exp (-½ θ(y) B₀)) u v = (-½ (dθ v) B₀) * exp (-½ θ(u) B₀)`. -/
theorem fderiv_exp_neg_half_const_axis {θ : E2 → ℝ} {dθ : E2 →L[ℝ] ℝ} {u : E2}
    (hθ : HasFDerivAt θ dθ u) (B₀ : Cl3) (v : E2) :
    fderiv ℝ (fun y ↦ NormedSpace.exp ((-1 / 2 : ℝ) • (θ y • B₀))) u v =
      ((-1 / 2 : ℝ) • (dθ v • B₀)) * NormedSpace.exp ((-1 / 2 : ℝ) • (θ u • B₀)) :=
  fderiv_exp_neg_half_of_commute (hθ.smul_const B₀)
    (((Commute.refl B₀).smul_left (θ u)).smul_right (dθ v))

/-- Change-of-curvature decomposition in terms of the bivector generator `A` when `R = exp(-½ A)`
and `A u` commutes with `Y · ∂A`: `H(Y) = (U - G) B(Y) - F̄_amb(e₃ · (Y · ∂A))`. -/
theorem changeOfCurvature_exp_rotor_decomp {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {A : E2 → Cl3} {dA : E2 →L[ℝ] Cl3} {u : E2}
    (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hA : HasFDerivAt A dA u)
    (hR_exp : ∀ᶠ y in 𝓝 u, (R y : Cl3) = NormedSpace.exp ((-1 / 2 : ℝ) • A y))
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    {v : E2} (hcomm : Commute (A u) (dA v)) :
    changeOfCurvature X x u (E3_field u) (e3_field u)
        ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ =
      (stretchTensor X x u - LinearMap.id : _ →ₗ[ℝ] _)
          (surfShapeOp X u (E3_field u) ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩) -
        adjointAmb X x u (vecDotBivector (e3_field u) (dA v)) := by
  have hR_diff : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u :=
    ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) ((-1 / 2 : ℝ) • A u)).comp u
      (hA.const_smul (-1 / 2 : ℝ))).differentiableAt.congr_of_eventuallyEq hR_exp
  have hterm : (2 : ℝ) •
      (fderiv ℝ (fun y ↦ (R y : Cl3)) u v * CliffordAlgebra.reverse (R u : Cl3)) = -dA v := by
    rw [Filter.EventuallyEq.fderiv_eq hR_exp, fderiv_exp_neg_half_of_commute hA hcomm,
      ← Filter.Eventually.self_of_nhds hR_exp, mul_assoc,
      spinGroup_self_mul_reverse (R u), mul_one, smul_smul]; norm_num
  rw [changeOfCurvature_rotor_decomp hX2 hx2 hX hx hR_diff hE3 hE3_unit he3_unit he3_eq hR_polar v,
    hterm, ← neg_one_smul ℝ (dA v), vecDotBivector_smul, adjointAmb_smul, neg_one_smul]
  simp only [sub_eq_add_neg]

/-- Transport of directional derivatives along the deformation gradient (Eq. 6b):
`F(Y) · ∂e₃ = Y · ∂(e₃ ∘ x)`. -/
theorem transport_normal_defGrad {X x : E2 → E3} {e3S : E3 → E3} {u : E2}
    (hX : Function.Injective (fderiv ℝ X u)) (he3 : DifferentiableAt ℝ e3S (x u))
    (hx : DifferentiableAt ℝ x u) (v : E2) :
    fderiv ℝ (e3S ∘ x) u v =
      fderiv ℝ e3S (x u)
        (defGrad X x u ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ : E3) := by
  rw [defGrad_apply_fderiv X x u hX v, transport_vector_derivative he3 hx v]

/-- Flat-plate with constant rotor specialization: when both the reference normal derivative and
the rotor derivative vanish in direction `v`, the change-of-curvature tensor vanishes. -/
theorem changeOfCurvature_eq_zero_of_flat_const_rotor {X x : E2 → E3}
    {R : E2 → spinGroup (TauCeti.realCliffordForm 3 0)} {E3_field e3_field : E2 → E3}
    {u : E2} (hX2 : ContDiffAt ℝ 2 X u) (hx2 : ContDiffAt ℝ 2 x u)
    (hX : Function.Injective (fderiv ℝ X u)) (hx : Function.Injective (fderiv ℝ x u))
    (hR : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u)
    (hE3 : DifferentiableAt ℝ E3_field u)
    (hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_field y‖ = 1 ∧ E3_field y ∈ (fderiv ℝ X y).rangeᗮ)
    (he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_field y‖ = 1 ∧ e3_field y ∈ (fderiv ℝ x y).rangeᗮ)
    (he3_eq : ∀ᶠ y in 𝓝 u, e3_field y = spinAct (R y) (E3_field y))
    (hR_polar : ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3))
    {v : E2} (hE3_0 : fderiv ℝ E3_field u v = 0)
    (hR0 : fderiv ℝ (fun y ↦ (R y : Cl3)) u v = 0) :
    changeOfCurvature X x u (E3_field u) (e3_field u)
        ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ = 0 := by
  rw [(changeOfCurvature_flat_plate hX2 hx2 hX hx hR hE3 hE3_unit he3_unit he3_eq hR_polar
    hE3_0).2, hR0, zero_mul, smul_zero, vecDotBivector_zero, adjointAmb_zero]

private lemma spinAct_one (z : E3) :
    spinAct (1 : spinGroup (TauCeti.realCliffordForm 3 0)) z = z := by
  apply ιE3_injective; rw [ιE3_spinAct]
  change (1 : Cl3) * ιE3 z * CliffordAlgebra.reverse (1 : Cl3) = ιE3 z; simp

private noncomputable def toE3CLM : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

private lemma hasFDerivAt_vec3 {f0 f1 f2 : E2 → ℝ} {c0 c1 c2 : E2 →L[ℝ] ℝ} {y : E2}
    (h0 : HasFDerivAt f0 c0 y) (h1 : HasFDerivAt f1 c1 y) (h2 : HasFDerivAt f2 c2 y) :
    HasFDerivAt (fun z ↦ WithLp.toLp 2 ![f0 z, f1 z, f2 z])
      (toE3CLM.comp (ContinuousLinearMap.pi ![c0, c1, c2])) y := by
  refine toE3CLM.hasFDerivAt.comp y (hasFDerivAt_pi.mpr fun i ↦ ?_)
  fin_cases i <;> simpa using ‹_›

/-- Inflating-sphere witness (`Bending.tex:337-343`): for the unit sphere patch `X` inflated to
`x = 2 • X` with constant rotor `R = 1` and outward normal `E3_f = e3_f = X`, all hypotheses of
`changeOfCurvature_const_rotor` hold at `u = 0`, while `surfShapeOp ≠ 0`, `stretchTensor ≠ id`,
and `changeOfCurvature ≠ 0`. -/
theorem inflating_sphere_witness :
    let X : E2 → E3 := fun y ↦
      WithLp.toLp 2 ![Real.cos (y 0) * Real.cos (y 1), Real.sin (y 0) * Real.cos (y 1),
        Real.sin (y 1)]
    let x : E2 → E3 := fun y ↦ (2 : ℝ) • X y
    let R : E2 → spinGroup (TauCeti.realCliffordForm 3 0) := fun _ ↦ 1
    let E3_f : E2 → E3 := X
    let e3_f : E2 → E3 := X
    let u : E2 := 0
    ContDiffAt ℝ 2 X u ∧ ContDiffAt ℝ 2 x u ∧
      Function.Injective (fderiv ℝ X u) ∧ Function.Injective (fderiv ℝ x u) ∧
      DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u ∧ DifferentiableAt ℝ E3_f u ∧
      (∀ᶠ y in 𝓝 u, ‖E3_f y‖ = 1 ∧ E3_f y ∈ (fderiv ℝ X y).rangeᗮ) ∧
      (∀ᶠ y in 𝓝 u, ‖e3_f y‖ = 1 ∧ e3_f y ∈ (fderiv ℝ x y).rangeᗮ) ∧
      (∀ᶠ y in 𝓝 u, e3_f y = spinAct (R y) (E3_f y)) ∧
      (∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3)) ∧
      (∀ v : E2, fderiv ℝ (fun y ↦ (R y : Cl3)) u v = 0) ∧
      surfShapeOp X u (E3_f u) ≠ 0 ∧
      stretchTensor X x u ≠ LinearMap.id ∧
      changeOfCurvature X x u (E3_f u) (e3_f u) ≠ 0 := by
  intro X x R E3_f e3_f u
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hX_cd : ContDiff ℝ 2 X := toE3CLM.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact (Real.contDiff_cos.comp p0.contDiff).mul (Real.contDiff_cos.comp p1.contDiff)
    · exact (Real.contDiff_sin.comp p0.contDiff).mul (Real.contDiff_cos.comp p1.contDiff)
    · exact Real.contDiff_sin.comp p1.contDiff)
  have hX2 : ContDiffAt ℝ 2 X u := hX_cd.contDiffAt
  have hx2 : ContDiffAt ℝ 2 x u := (hX_cd.const_smul (2 : ℝ)).contDiffAt
  let dX : E2 → (E2 →L[ℝ] E3) := fun y ↦ toE3CLM.comp (ContinuousLinearMap.pi
    ![Real.cos (y 0) • ((-Real.sin (y 1)) • p1) + Real.cos (y 1) • ((-Real.sin (y 0)) • p0),
      Real.sin (y 0) • ((-Real.sin (y 1)) • p1) + Real.cos (y 1) • (Real.cos (y 0) • p0),
      Real.cos (y 1) • p1])
  have hdX : ∀ y : E2, HasFDerivAt X (dX y) y := fun y ↦ hasFDerivAt_vec3
    (p0.hasFDerivAt.cos.mul p1.hasFDerivAt.cos) (p0.hasFDerivAt.sin.mul p1.hasFDerivAt.cos)
    p1.hasFDerivAt.sin
  have hfX : ∀ y : E2, fderiv ℝ X y = dX y := fun y ↦ (hdX y).fderiv
  have hfx : ∀ y : E2, fderiv ℝ x y = (2 : ℝ) • dX y := fun y ↦ ((hdX y).const_smul (2 : ℝ)).fderiv
  have hdX_apply : ∀ y v : E2, dX y v = WithLp.toLp 2
      ![Real.cos (y 0) * (-Real.sin (y 1) * v 1) + Real.cos (y 1) * (-Real.sin (y 0) * v 0),
        Real.sin (y 0) * (-Real.sin (y 1) * v 1) + Real.cos (y 1) * (Real.cos (y 0) * v 0),
        Real.cos (y 1) * v 1] := fun y v ↦ by ext i; fin_cases i <;> simp [dX, p0, p1, toE3CLM]
  have hdX0 : ∀ v : E2, dX u v = WithLp.toLp 2 ![0, v 0, v 1] := fun v ↦ by
    rw [hdX_apply]; ext i; fin_cases i <;> simp [u]
  have hX_inj : Function.Injective (fderiv ℝ X u) := fun v w hvw ↦ by
    rw [hfX u, hdX0, hdX0] at hvw
    have h1 : v 0 = w 0 := by simpa using congrArg (fun z : E3 ↦ z 1) hvw
    have h2 : v 1 = w 1 := by simpa using congrArg (fun z : E3 ↦ z 2) hvw
    ext i; fin_cases i <;> [exact h1; exact h2]
  have hx_inj : Function.Injective (fderiv ℝ x u) := fun v w hvw ↦ hX_inj (by
    rw [hfX u]; rw [hfx u] at hvw
    exact smul_right_injective E3 (by norm_num : (2 : ℝ) ≠ 0) hvw)
  have hR_diff : DifferentiableAt ℝ (fun y ↦ (R y : Cl3)) u := differentiableAt_const (1 : Cl3)
  have hE3_diff : DifferentiableAt ℝ E3_f u := (hdX u).differentiableAt
  have hnorm_X : ∀ y : E2, ‖X y‖ = 1 := fun y ↦ by
    have hsq : ‖X y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      nlinarith [Real.cos_sq_add_sin_sq (y 0), Real.cos_sq_add_sin_sq (y 1)]
    nlinarith [norm_nonneg (X y)]
  have horth_X : ∀ y : E2, X y ∈ (fderiv ℝ X y).rangeᗮ := fun y z ⟨v, hz⟩ ↦ by
    rw [← hz, hfX y]; change ⟪dX y v, X y⟫ = 0
    rw [hdX_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, star_trivial, X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination -Real.cos (y 1) * Real.sin (y 1) * v 1 * Real.cos_sq_add_sin_sq (y 0)
  have hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_f y‖ = 1 ∧ E3_f y ∈ (fderiv ℝ X y).rangeᗮ :=
    Filter.Eventually.of_forall fun y ↦ ⟨hnorm_X y, horth_X y⟩
  have he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_f y‖ = 1 ∧ e3_f y ∈ (fderiv ℝ x y).rangeᗮ :=
    Filter.Eventually.of_forall fun y ↦ ⟨hnorm_X y, fun z ⟨v, hz⟩ ↦ by
      rw [← hz, hfx y]; change ⟪((2 : ℝ) • dX y) v, e3_f y⟫ = 0
      rw [smul_apply, real_inner_smul_left, ← hfX y]
      exact mul_eq_zero_of_right 2 (horth_X y _ ⟨v, rfl⟩)⟩
  have he3_eq : ∀ᶠ y in 𝓝 u, e3_f y = spinAct (R y) (E3_f y) :=
    Filter.Eventually.of_forall fun y ↦ (spinAct_one (X y)).symm
  have hF_apply : ∀ Y : (fderiv ℝ X u).range, (defGrad X x u Y : E3) = (2 : ℝ) • (Y : E3) := by
    intro Y; obtain ⟨v, hv⟩ := Y.2
    rw [show Y = ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ from Subtype.ext hv.symm,
      defGrad_apply_fderiv X x u hX_inj v, hfx u, hfX u, smul_apply]
  have hU_eq : stretchTensor X x u = (2 : ℝ) • LinearMap.id := by
    rw [stretchTensor_def]
    refine ((LinearMap.isPositive_one.smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).eq_operatorAbs
      (LinearMap.ext fun Y ↦ ext_inner_right ℝ fun Z ↦ ?_)).symm
    rw [LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    change ⟪(2 : ℝ) • ((2 : ℝ) • (Y : E3)), (Z : E3)⟫ =
      ⟪(defGrad X x u Y : E3), (defGrad X x u Z : E3)⟫
    rw [hF_apply Y, hF_apply Z]
    simp only [real_inner_smul_left, real_inner_smul_right]
  have hR_polar :
      ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3) := fun Y ↦ by
    have hcomp := LinearMap.congr_fun (polarRotOp_comp_stretchTensor X x u) Y
    rw [LinearMap.comp_apply, hU_eq, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at hcomp
    exact (smul_right_injective E3 (by norm_num : (2 : ℝ) ≠ 0)
      ((congrArg Subtype.val hcomp).trans (hF_apply Y))).trans (spinAct_one _).symm
  have hR0 : ∀ v : E2, fderiv ℝ (fun y ↦ (R y : Cl3)) u v = 0 := fun _ ↦ by simp [R]
  let v₀ : E2 := WithLp.toLp 2 ![1, 0]
  let Y₀ : (fderiv ℝ X u).range := ⟨fderiv ℝ X u v₀, LinearMap.mem_range_self _ v₀⟩
  have hY₀_ne : (Y₀ : E3) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun z : E3 ↦ z 1) h0
    change (fderiv ℝ X u v₀) 1 = 0 at h1; rw [hfX u, hdX0] at h1; simp [v₀] at h1
  have hB_ne : surfShapeOp X u (E3_f u) ≠ 0 := fun h0 ↦ hY₀_ne (by
    have hB0 : (surfShapeOp X u (E3_f u) Y₀ : E3) = 0 := by rw [h0]; rfl
    rwa [surfShapeOp_apply_eq_neg_fderiv_normal hX2 hX_inj hE3_diff hE3_unit v₀,
      neg_eq_zero] at hB0)
  have hU_ne : stretchTensor X x u ≠ LinearMap.id := fun h0 ↦ hY₀_ne (by
    have h1 := congrArg (fun f : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range ↦ (f Y₀ : E3)) h0
    rw [hU_eq, LinearMap.smul_apply, LinearMap.id_apply, Submodule.coe_smul] at h1
    rw [show (Y₀ : E3) = (2 : ℝ) • (Y₀ : E3) - (Y₀ : E3) by module, h1, sub_self])
  have hH_ne : changeOfCurvature X x u (E3_f u) (e3_f u) ≠ 0 := fun h0 ↦ hY₀_ne (by
    have hH0 := congrArg (fun f : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range ↦ (f Y₀ : E3)) h0
    rw [changeOfCurvature_const_rotor hX2 hx2 hX_inj hx_inj hR_diff hE3_diff hE3_unit he3_unit
      he3_eq hR_polar (hR0 v₀), hU_eq, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_sub, Submodule.coe_smul,
      surfShapeOp_apply_eq_neg_fderiv_normal hX2 hX_inj hE3_diff hE3_unit v₀] at hH0
    change (2 : ℝ) • -(Y₀ : E3) - -(Y₀ : E3) =
      ((0 : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range) Y₀ : E3) at hH0
    rwa [show (2 : ℝ) • -(Y₀ : E3) - -(Y₀ : E3) = -(Y₀ : E3) by module, LinearMap.zero_apply,
      Submodule.coe_zero, neg_eq_zero] at hH0)
  exact ⟨hX2, hx2, hX_inj, hx_inj, hR_diff, hE3_diff, hE3_unit, he3_unit, he3_eq, hR_polar, hR0,
    hB_ne, hU_ne, hH_ne⟩

private lemma cyl_b20_sq : b20 * b20 = -1 := by
  simpa [b20_def, basisVec3_def] using (isPureBivector_div_sq 0 1 0).2

private lemma cyl_spin_mem (t : ℝ) :
    NormedSpace.exp ((t / 2) • b20) ∈ spinGroup (TauCeti.realCliffordForm 3 0) := by
  rw [exp_smul_of_sq_eq_neg_one b20 cyl_b20_sq (t / 2)]
  let Q := TauCeti.realCliffordForm 3 0
  let v₁ : Fin 3 → ℝ := Real.cos (t / 2) • Pi.single 2 1 - Real.sin (t / 2) • Pi.single 0 1
  have hQ1 : Q v₁ = 1 := by
    rw [TauCeti.realCliffordForm_three_zero_apply]
    simp only [v₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    norm_num [Real.cos_sq_add_sin_sq]
  have hmem := CliffordAlgebra.ι_mul_ι_mem_spinGroup_of_norm_mul_norm_eq_one v₁ (Pi.single 2 1)
    (by rw [hQ1, @TauCeti.realCliffordForm_zero_single_one 3 2, mul_one])
  have heq : CliffordAlgebra.ι Q v₁ * CliffordAlgebra.ι Q (Pi.single 2 1) =
      Real.cos (t / 2) • (1 : Cl3) + Real.sin (t / 2) • b20 := by
    have hi2 : CliffordAlgebra.ι Q (Pi.single 2 1) = ιE3 (basisVec3 2) := by
      dsimp [Q]; rw [basisVec3_def 2, ιE3_apply]
    have hi0 : CliffordAlgebra.ι Q (Pi.single 0 1) = ιE3 (basisVec3 0) := by
      dsimp [Q]; rw [basisVec3_def 0, ιE3_apply]
    dsimp [v₁]; rw [map_sub, map_smul, map_smul, hi2, hi0, sub_mul, smul_mul_assoc,
      smul_mul_assoc, ι_basisVec3_sq 2,
      show ιE3 (basisVec3 0) * ιE3 (basisVec3 2) = -b20 by
        rw [b20_eq, ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 0)],
      smul_neg, sub_neg_eq_add]
  rwa [← heq]

private lemma spinAct_exp_half_b20 {r : spinGroup (TauCeti.realCliffordForm 3 0)} {t : ℝ}
    (hr : (r : Cl3) = NormedSpace.exp ((t / 2) • b20)) :
    spinAct r (basisVec3 2) = (-Real.sin t) • basisVec3 0 + Real.cos t • basisVec3 2 := by
  apply ιE3_injective; rw [ιE3_spinAct, hr, exp_smul_of_sq_eq_neg_one b20 cyl_b20_sq (t / 2)]
  have hrev : CliffordAlgebra.reverse (Real.cos (t / 2) • (1 : Cl3) + Real.sin (t / 2) • b20) =
      Real.cos (t / 2) • (1 : Cl3) - Real.sin (t / 2) • b20 := by
    rw [map_add, map_smul, map_smul, CliffordAlgebra.reverse.map_one,
      show CliffordAlgebra.reverse b20 = -b20 by rw [b20_def]; exact reverse_bivectorE3 _ _,
      smul_neg, sub_eq_add_neg]
  have hb20_e2 : b20 * ιE3 (basisVec3 2) = -ιE3 (basisVec3 0) := by
    rw [b20_eq, mul_assoc, ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 0),
      mul_neg, ← mul_assoc, ι_basisVec3_sq 2, one_mul]
  have he2_b20 : ιE3 (basisVec3 2) * b20 = ιE3 (basisVec3 0) := by
    rw [b20_eq, ← mul_assoc, ι_basisVec3_sq 2, one_mul]
  have he0_b20 : ιE3 (basisVec3 0) * b20 = -ιE3 (basisVec3 2) := by
    rw [b20_eq, ← mul_assoc, ι_basisVec3_anticomm (by decide : (2 : Fin 3) ≠ 0),
      neg_mul, mul_assoc, ι_basisVec3_sq 0, mul_one]
  rw [hrev]; simp only [add_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    neg_mul, hb20_e2, he2_b20, he0_b20, smul_neg]
  have hcos : Real.cos (t / 2) * Real.cos (t / 2) - Real.sin (t / 2) * Real.sin (t / 2) =
      Real.cos t := by
    have h := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
    linear_combination -h - Real.cos_sq_add_sin_sq (t / 2)
  have hsin : Real.cos (t / 2) * Real.sin (t / 2) + Real.sin (t / 2) * Real.cos (t / 2) =
      Real.sin t := by
    have h := Real.sin_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at h
    linear_combination -h
  rw [map_add, map_smul, map_smul, ← hcos, ← hsin]; module

/-- Commuting-axis cylinder witness: for the flat plate `X(y) = (y₀, y₁, 0)` bent into the unit
cylinder `x(y) = (sin y₀, y₁, 1 - cos y₀)` with constant-axis bivector `A(y) = (-y₀) • (e₂ ∧ e₀)`
and `R(y) = exp(-½ A(y))`, all hypotheses of `changeOfCurvature_exp_rotor_decomp` hold at `u = 0`
(including `Commute (A 0) (dA v)` for all `v`) and `changeOfCurvature ≠ 0`. -/
theorem commuting_axis_cylinder_witness :
    let X : E2 → E3 := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 0]
    let x : E2 → E3 := fun y ↦ WithLp.toLp 2 ![Real.sin (y 0), y 1, 1 - Real.cos (y 0)]
    let e0 : E3 := WithLp.toLp 2 (Pi.single 0 1)
    let e2 : E3 := WithLp.toLp 2 (Pi.single 2 1)
    let b20' : Cl3 := bivectorE3 e2 e0
    let A : E2 → Cl3 := fun y ↦ (-y 0) • b20'
    let dA : E2 →L[ℝ] Cl3 := -(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b20'
    let E3_f : E2 → E3 := fun _ ↦ e2
    let e3_f : E2 → E3 := fun y ↦ WithLp.toLp 2 ![-Real.sin (y 0), 0, Real.cos (y 0)]
    let u : E2 := 0
    ∃ R : E2 → spinGroup (TauCeti.realCliffordForm 3 0),
      ContDiffAt ℝ 2 X u ∧ ContDiffAt ℝ 2 x u ∧
      Function.Injective (fderiv ℝ X u) ∧ Function.Injective (fderiv ℝ x u) ∧
      HasFDerivAt A dA u ∧
      (∀ᶠ y in 𝓝 u, (R y : Cl3) = NormedSpace.exp ((-1 / 2 : ℝ) • A y)) ∧
      DifferentiableAt ℝ E3_f u ∧
      (∀ᶠ y in 𝓝 u, ‖E3_f y‖ = 1 ∧ E3_f y ∈ (fderiv ℝ X y).rangeᗮ) ∧
      (∀ᶠ y in 𝓝 u, ‖e3_f y‖ = 1 ∧ e3_f y ∈ (fderiv ℝ x y).rangeᗮ) ∧
      (∀ᶠ y in 𝓝 u, e3_f y = spinAct (R y) (E3_f y)) ∧
      (∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3)) ∧
      (∀ v : E2, Commute (A u) (dA v)) ∧
      changeOfCurvature X x u (E3_f u) (e3_f u) ≠ 0 := by
  intro X x e0 e2 b20' A dA E3_f e3_f u
  have he0_eq : e0 = basisVec3 0 := (basisVec3_def 0).symm
  have he2_eq : e2 = basisVec3 2 := (basisVec3_def 2).symm
  have hb20_eq : b20' = b20 := by rw [b20_def, ← he0_eq, ← he2_eq]
  have hA_eq : ∀ y : E2, (-1 / 2 : ℝ) • A y = (y 0 / 2) • b20 := fun y ↦ by
    dsimp [A]; rw [hb20_eq, smul_smul]; congr 1; ring
  let R : E2 → spinGroup (TauCeti.realCliffordForm 3 0) := fun y ↦
    ⟨NormedSpace.exp ((-1 / 2 : ℝ) • A y), by rw [hA_eq y]; exact cyl_spin_mem (y 0)⟩
  refine ⟨R, ?_⟩
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let dX : E2 →L[ℝ] E3 := toE3CLM.comp (ContinuousLinearMap.pi ![p0, p1, 0])
  have hX_eq : X = ⇑dX := by ext y i; fin_cases i <;> simp [X, dX, p0, p1, toE3CLM]
  have hX2 : ContDiffAt ℝ 2 X u := by rw [hX_eq]; exact dX.contDiff.contDiffAt
  have hx2 : ContDiffAt ℝ 2 x u := (toE3CLM.contDiff.comp (contDiff_pi.mpr fun i ↦ by
    fin_cases i
    · exact Real.contDiff_sin.comp p0.contDiff
    · exact p1.contDiff
    · exact contDiff_const.sub (Real.contDiff_cos.comp p0.contDiff))).contDiffAt
  let dx : E2 → (E2 →L[ℝ] E3) := fun y ↦
    toE3CLM.comp (ContinuousLinearMap.pi ![Real.cos (y 0) • p0, p1, Real.sin (y 0) • p0])
  have hdx_apply : ∀ y v : E2,
      dx y v = WithLp.toLp 2 ![Real.cos (y 0) * v 0, v 1, Real.sin (y 0) * v 0] := fun y v ↦ by
    ext i; fin_cases i <;> simp [dx, p0, p1, toE3CLM]
  have hdx : ∀ y : E2, HasFDerivAt x (dx y) y := fun y ↦ hasFDerivAt_vec3 p0.hasFDerivAt.sin
    p1.hasFDerivAt (by
      have hsub := (hasFDerivAt_const (1 : ℝ) y).sub p0.hasFDerivAt.cos
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [p0])).congr_fderiv (by ext v; simp [p0]))
  have hfX : ∀ y : E2, fderiv ℝ X y = dX := fun y ↦ by rw [hX_eq, dX.fderiv]
  have hfx : ∀ y : E2, fderiv ℝ x y = dx y := fun y ↦ (hdx y).fderiv
  have hX_inj : Function.Injective (fderiv ℝ X u) := fun v w hvw ↦ by
    rw [hfX u] at hvw
    have h0 : v 0 = w 0 := by
      simpa [dX, p0, p1, toE3CLM] using congrArg (fun z : E3 ↦ z 0) hvw
    have h1 : v 1 = w 1 := by
      simpa [dX, p0, p1, toE3CLM] using congrArg (fun z : E3 ↦ z 1) hvw
    ext i; fin_cases i <;> [exact h0; exact h1]
  have hdx0 : dx u = dX := by ext v i; fin_cases i <;> simp [dx, dX, u, p0, p1, toE3CLM]
  have hx_inj : Function.Injective (fderiv ℝ x u) := by rwa [hfx u, hdx0, ← hfX u]
  have hA : HasFDerivAt A dA u := by
    convert dA.hasFDerivAt using 1
    ext y; simp only [A, dA, neg_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply, neg_smul]
  have hR_exp : ∀ᶠ y in 𝓝 u, (R y : Cl3) = NormedSpace.exp ((-1 / 2 : ℝ) • A y) :=
    Filter.Eventually.of_forall fun _ ↦ rfl
  have hE3_diff : DifferentiableAt ℝ E3_f u := differentiableAt_const e2
  have hnorm_e2 : ‖e2‖ = 1 := by rw [he2_eq]; exact basisVec3_norm 2
  have hE3_unit : ∀ᶠ y in 𝓝 u, ‖E3_f y‖ = 1 ∧ E3_f y ∈ (fderiv ℝ X y).rangeᗮ :=
    Filter.Eventually.of_forall fun y ↦ ⟨hnorm_e2, fun z ⟨v, hz⟩ ↦ by
      rw [← hz, hfX y]; change ⟪dX v, E3_f y⟫ = 0
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [E3_f, e2, dX, toE3CLM, p0, p1, dotProduct, Fin.sum_univ_three]⟩
  have he3_unit : ∀ᶠ y in 𝓝 u, ‖e3_f y‖ = 1 ∧ e3_f y ∈ (fderiv ℝ x y).rangeᗮ :=
    Filter.Eventually.of_forall fun y ↦ ⟨by
      have hsq : ‖e3_f y‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [e3_f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
        nlinarith [Real.sin_sq_add_cos_sq (y 0)]
      nlinarith [norm_nonneg (e3_f y)], fun z ⟨v, hz⟩ ↦ by
      rw [← hz, hfx y]; change ⟪dx y v, e3_f y⟫ = 0
      rw [hdx_apply, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
      simp [e3_f, dotProduct, Fin.sum_univ_three]; ring⟩
  have he3_eq : ∀ᶠ y in 𝓝 u, e3_f y = spinAct (R y) (E3_f y) :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [show E3_f y = basisVec3 2 from he2_eq,
        spinAct_exp_half_b20 (show (R y : Cl3) = NormedSpace.exp ((y 0 / 2) • b20) from by
          change NormedSpace.exp ((-1 / 2 : ℝ) • A y) = _; rw [hA_eq y]),
        basisVec3_def 0, basisVec3_def 2]
      ext i; fin_cases i <;> simp [e3_f]
  have hR0 : R u = 1 := Subtype.ext (by
    change NormedSpace.exp ((-1 / 2 : ℝ) • A u) = 1
    dsimp [A, u]; simp [NormedSpace.exp_zero])
  have hF_id : ∀ Y : (fderiv ℝ X u).range, (defGrad X x u Y : E3) = (Y : E3) := fun Y ↦ by
    obtain ⟨v, hv⟩ := Y.2
    rw [show Y = ⟨fderiv ℝ X u v, LinearMap.mem_range_self _ v⟩ from Subtype.ext hv.symm,
      defGrad_apply_fderiv X x u hX_inj v, hfx u, hdx0, ← hfX u]
  have hR_polar :
      ∀ Y : (fderiv ℝ X u).range, (polarRotOp X x u Y : E3) = spinAct (R u) (Y : E3) := fun Y ↦ by
    have hU : stretchTensor X x u = LinearMap.id := by
      rw [stretchTensor_def]
      refine (LinearMap.isPositive_one.eq_operatorAbs (LinearMap.ext fun Y₁ ↦
        ext_inner_right ℝ fun Y₂ ↦ ?_)).symm
      rw [LinearMap.comp_apply, one_apply_eq_self, one_apply_eq_self, LinearMap.comp_apply,
        LinearMap.adjoint_inner_left]
      change ⟪(Y₁ : E3), (Y₂ : E3)⟫ = ⟪(defGrad X x u Y₁ : E3), (defGrad X x u Y₂ : E3)⟫
      rw [hF_id Y₁, hF_id Y₂]
    have hcomp := LinearMap.congr_fun (polarRotOp_comp_stretchTensor X x u) Y
    rw [LinearMap.comp_apply, hU, LinearMap.id_apply] at hcomp
    exact (congrArg Subtype.val hcomp).trans ((hF_id Y).trans (by rw [hR0, spinAct_one]))
  have hcomm : ∀ v : E2, Commute (A u) (dA v) := fun v ↦ by
    dsimp [A, u]; simp [Commute.zero_left]
  have hH_ne : changeOfCurvature X x u (E3_f u) (e3_f u) ≠ 0 := fun h0 ↦ by
    let v₀ : E2 := WithLp.toLp 2 ![1, 0]
    let Y₀ : (fderiv ℝ X u).range := ⟨fderiv ℝ X u v₀, LinearMap.mem_range_self _ v₀⟩
    have hH0 := congrArg (fun f : (fderiv ℝ X u).range →ₗ[ℝ] (fderiv ℝ X u).range ↦ (f Y₀ : E3)) h0
    have hB0 : surfShapeOp X u (E3_f u) Y₀ = 0 := Subtype.ext (by
      rw [surfShapeOp_apply_eq_neg_fderiv_normal hX2 hX_inj hE3_diff hE3_unit v₀]; simp [E3_f])
    rw [changeOfCurvature_exp_rotor_decomp hX2 hx2 hX_inj hx_inj hA hR_exp hE3_diff hE3_unit
      he3_unit he3_eq hR_polar (hcomm v₀), hB0, map_zero, zero_sub,
      show dA v₀ = -b20' by dsimp [dA, v₀, p0]; simp] at hH0
    have hv : vecDotBivector (e3_f u) (-b20') = -e0 := by
      rw [show e3_f u = e2 by ext i; fin_cases i <;> simp [e3_f, e2, u],
        ← neg_one_smul ℝ b20', vecDotBivector_smul]; dsimp [b20']
      rw [vecDotBivector_bivectorE3,
        show ⟪e2, e2⟫ = 1 by rw [real_inner_self_eq_norm_sq, hnorm_e2, one_pow],
        show ⟪e0, e2⟫ = 0 by rw [he0_eq, he2_eq]; exact basisVec3_inner_ne (by decide),
        one_smul, zero_smul, sub_zero, neg_one_smul]
    have he0_mem : e0 ∈ (fderiv ℝ x u).range := ⟨v₀, by
      rw [hfx u, hdx0]; ext i; fin_cases i <;> simp [dX, toE3CLM, p0, p1, v₀, e0]⟩
    have he0_mem_X : e0 ∈ (fderiv ℝ X u).range := ⟨v₀, by
      rw [hfX u]; ext i; fin_cases i <;> simp [dX, toE3CLM, p0, p1, v₀, e0]⟩
    rw [hv, show adjointAmb X x u (-e0) = -adjointAmb X x u e0 by
      simp only [adjointAmb_def, map_neg], adjointAmb_apply_mem X x u he0_mem] at hH0
    simp only [neg_neg, LinearMap.zero_apply, Submodule.coe_zero] at hH0
    have hH0_val := congrArg (fun z : E3 ↦ ⟪z, e0⟫) hH0
    rw [inner_zero_left] at hH0_val
    change ⟪(defGrad X x u).adjoint ⟨e0, he0_mem⟩, ⟨e0, he0_mem_X⟩⟫ = 0 at hH0_val
    rw [LinearMap.adjoint_inner_left] at hH0_val
    change ⟪e0, (defGrad X x u ⟨e0, he0_mem_X⟩ : E3)⟫ = 0 at hH0_val
    rw [hF_id, real_inner_self_eq_norm_sq, he0_eq, basisVec3_norm 0, one_pow] at hH0_val
    norm_num at hH0_val
  exact ⟨hX2, hx2, hX_inj, hx_inj, hA, hR_exp, hE3_diff, hE3_unit, he3_unit, he3_eq, hR_polar,
    hcomm, hH_ne⟩

end SpecialCasesAndExp

end Papers.arxiv_1710_11542

end
