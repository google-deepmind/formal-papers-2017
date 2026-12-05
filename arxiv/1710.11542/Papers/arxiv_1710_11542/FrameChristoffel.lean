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
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Extended 3D Moving Frames, Christoffel Coefficients, and Eq. (18)

Formalization of the extended 3D moving frame, Christoffel coefficient identities, and tangential
rotation bivector contraction (Eq. 18) for Gregory–Agarwal–Lasenby (*Using geometric algebra to
represent curvature in shell theory with applications to Starling resistors*, arXiv:1710.11542v1),
proved under standard Lean axioms:

1. **Dual Frame Adjoint Property**: Proof of `adjoint_dualFrame_eq` (`F̄(eⁱ) = Eⁱ`) for
   convected dual frames (recalling `InnerProductGeometry.adjoint_dualFrame_eq`).
2. **3D Frame Extension & Christoffel Coefficients**: Definition of `γᵃᵢ_b = eᵃ · ∂ᵢe_b`, dual
   derivative identity `e_b · ∂ᵢeᵃ = -γᵃᵢ_b`, normal identity `γ³ᵢ₃ = 0`, and vanishing of
   tangential Christoffel coefficients under normal-aligned derivatives.
3. **Tangential Rotation Bivector Contraction (Eq. 18)**: Pure-bivector property of
   `A = θ₁ e¹ ∧ e₃ + θ₂ e² ∧ e₃`, biorthogonal frame expansion `eq_sum_inner_smul_of_biorthogonal`,
   exact evaluation of `e₃ · ∂ᵢ A` and `F̄(e₃ · (Y · ∂ A))` confirming algebraic cancellation of
   the `k = 3` normal Christoffel term prior to applying `F̄`, together with smooth
   cylindrical-frame witnesses where `γ¹₁₃ ≠ 0`.
-/

public section

noncomputable section

open LinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_1710_11542

/-! ### 1. Dual Frame Adjoint Property -/

section DualFrameAdjoint

/-- For a convected frame `e_j = F(E_j)` and reciprocal frames `e^i · e_j = E^i · E_j = δ^i_j`,
the adjoint `F̄` maps the spatial dual frame to the reference dual frame: `F̄(e^i) = E^i`. -/
theorem adjoint_dualFrame_eq
    {TB TS : Type*} [NormedAddCommGroup TB] [InnerProductSpace ℝ TB] [FiniteDimensional ℝ TB]
    [NormedAddCommGroup TS] [InnerProductSpace ℝ TS] [FiniteDimensional ℝ TS]
    (E_sub : Module.Basis (Fin 2) ℝ TB) (E_sup : Fin 2 → TB)
    (hE : ∀ i j, ⟪E_sup i, E_sub j⟫ = if i = j then 1 else 0)
    (F : TB →ₗ[ℝ] TS) (e_sup : Fin 2 → TS)
    (he : ∀ i j, ⟪e_sup i, F (E_sub j)⟫ = if i = j then 1 else 0) :
    ∀ i, F.adjoint (e_sup i) = E_sup i :=
  InnerProductGeometry.adjoint_dualFrame_eq E_sub E_sup hE F e_sup he

end DualFrameAdjoint

/-! ### 2. 3D Frame Extension and Christoffel Coefficients -/

section ChristoffelCoefficients

/-- Christoffel coefficient `γᵃᵢ_b = eᵃ · ∂e_b / ∂xⁱ` of an extended 3D moving frame along the
surface coordinate `i : Fin 2`. -/
def christoffel (e_sub e_sup : E2 → Fin 3 → E3) (u : E2) (i : Fin 2) (a b : Fin 3) : ℝ :=
  ⟪e_sup u a, fderiv ℝ (fun y ↦ e_sub y b) u (WithLp.toLp 2 (Pi.single i 1))⟫

theorem christoffel_def (e_sub e_sup : E2 → Fin 3 → E3) (u : E2) (i : Fin 2) (a b : Fin 3) :
    christoffel e_sub e_sup u i a b =
      ⟪e_sup u a, fderiv ℝ (fun y ↦ e_sub y b) u (WithLp.toLp 2 (Pi.single i 1))⟫ := by
  rw [christoffel]

/-- Reciprocal-frame derivative identity `e_b · ∂eᵃ / ∂xⁱ = -γᵃᵢ_b`. -/
theorem inner_frame_fderiv_dual_eq_neg_christoffel
    (e_sub e_sup : E2 → Fin 3 → E3) (u : E2) (i : Fin 2) (a b : Fin 3)
    (he_sub : DifferentiableAt ℝ (fun y ↦ e_sub y b) u)
    (he_sup : DifferentiableAt ℝ (fun y ↦ e_sup y a) u)
    (hdual : ∀ᶠ y in 𝓝 u, ⟪e_sup y a, e_sub y b⟫ = if a = b then 1 else 0) :
    ⟪e_sub u b, fderiv ℝ (fun y ↦ e_sup y a) u (WithLp.toLp 2 (Pi.single i 1))⟫ =
      -christoffel e_sub e_sup u i a b := by
  have h1 := HasFDerivAt.inner ℝ he_sup.hasFDerivAt he_sub.hasFDerivAt
  have h0 : HasFDerivAt (fun y ↦ ⟪e_sup y a, e_sub y b⟫) (0 : E2 →L[ℝ] ℝ) u :=
    (hasFDerivAt_const (if a = b then (1 : ℝ) else 0) u).congr_of_eventuallyEq hdual
  have hval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (WithLp.toLp 2 (Pi.single i 1))) (h1.unique h0)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply] at hval
  rw [christoffel_def, real_inner_comm (fderiv ℝ (fun y ↦ e_sup y a) u _) (e_sub u b)]
  linarith

/-- For a unit normal `e₃ = e³`, the normal–normal Christoffel coefficient vanishes:
`γ³ᵢ₃ = 0`. -/
theorem christoffel_normal_normal_eq_zero
    (e_sub e_sup : E2 → Fin 3 → E3) (u : E2) (i : Fin 2)
    (hunit : ∀ᶠ y in 𝓝 u, ‖e_sub y 2‖ = 1)
    (hnormal : e_sup u 2 = e_sub u 2)
    (hdiff : DifferentiableAt ℝ (fun y ↦ e_sub y 2) u) :
    christoffel e_sub e_sup u i 2 2 = 0 := by
  have hinner : ∀ᶠ y in 𝓝 u, ⟪e_sub y 2, e_sub y 2⟫ = (1 : ℝ) := by
    filter_upwards [hunit] with y hy
    rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have h1 := HasFDerivAt.inner ℝ hdiff.hasFDerivAt hdiff.hasFDerivAt
  have h0 : HasFDerivAt (fun y ↦ ⟪e_sub y 2, e_sub y 2⟫) (0 : E2 →L[ℝ] ℝ) u :=
    (hasFDerivAt_const (1 : ℝ) u).congr_of_eventuallyEq hinner
  have hval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (WithLp.toLp 2 (Pi.single i 1))) (h1.unique h0)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, zero_apply,
    real_inner_comm (e_sub u 2) (fderiv ℝ (fun y ↦ e_sub y 2) u _)] at hval
  rw [christoffel_def, hnormal]
  linarith

/-- If a frame vector derivative `∂ᵢe_b` is purely aligned with the normal `e₃` and `eʲ ⊥ e₃`,
then the corresponding tangential Christoffel coefficient `γʲᵢ_b` vanishes. -/
theorem christoffel_eq_zero_of_fderiv_normal_aligned
    (e_sub e_sup : E2 → Fin 3 → E3) (u : E2) (i j : Fin 2) (b : Fin 3) (c : ℝ)
    (hortho : ⟪e_sup u (Fin.castSucc j), e_sub u 2⟫ = 0)
    (halign : fderiv ℝ (fun y ↦ e_sub y b) u (WithLp.toLp 2 (Pi.single i 1)) = c • e_sub u 2) :
    christoffel e_sub e_sup u i (Fin.castSucc j) b = 0 := by
  rw [christoffel_def, halign, real_inner_smul_right, hortho, mul_zero]

end ChristoffelCoefficients

/-! ### 3. Tangential Rotation Bivector Contraction -/

section RotationBivectorContraction

/-- Tangential rotation bivector `A = θ₁ e¹ ∧ e₃ + θ₂ e² ∧ e₃` on the deformed surface. -/
def rotBivector (e_sub e_sup : E2 → Fin 3 → E3) (theta : E2 → Fin 2 → ℝ) (y : E2) : Cl3 :=
  ∑ j : Fin 2, theta y j • bivectorE3 (e_sup y (Fin.castSucc j)) (e_sub y 2)

theorem rotBivector_def (e_sub e_sup : E2 → Fin 3 → E3) (theta : E2 → Fin 2 → ℝ) (y : E2) :
    rotBivector e_sub e_sup theta y =
      ∑ j : Fin 2, theta y j • bivectorE3 (e_sup y (Fin.castSucc j)) (e_sub y 2) := by
  rw [rotBivector]

/-- The tangential rotation bivector `A = θ₁ e¹ ∧ e₃ + θ₂ e² ∧ e₃` is a pure bivector in `Cl3`. -/
theorem isPureBivector_rotBivector (e_sub e_sup : E2 → Fin 3 → E3)
    (theta : E2 → Fin 2 → ℝ) (y : E2) :
    IsPureBivector (rotBivector e_sub e_sup theta y) := by
  rw [rotBivector_def]
  refine Finset.sum_induction _ (fun B ↦ IsPureBivector B)
    (fun _ _ hA hB ↦ hA.add hB) isPureBivector_zero fun j _ ↦ ?_
  exact (isPureBivector_bivectorE3 _ _).smul _

/-- Any biorthogonal pair of triples `(e_sub, e_sup)` in 3D Euclidean space gives a dual-frame
expansion `v = ∑ k, ⟪e_k, v⟫ e^k`. -/
theorem eq_sum_inner_smul_of_biorthogonal (e_sub e_sup : Fin 3 → E3)
    (hdual : ∀ a b, ⟪e_sup a, e_sub b⟫ = if a = b then 1 else 0) (v : E3) :
    v = ∑ k : Fin 3, ⟪e_sub k, v⟫ • e_sup k :=
  InnerProductGeometry.eq_sum_inner_smul_of_biorthogonal
    (by simp) e_sub e_sup hdual v

private lemma vecDotBivector_sum {ι : Type*} (x : E3) (s : Finset ι) (f : ι → Cl3) :
    vecDotBivector x (∑ i ∈ s, f i) = ∑ i ∈ s, vecDotBivector x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vecDotBivector_add, ih]

private lemma adjointAmb_add (X x : E2 → E3) (u : E2) (v w : E3) :
    adjointAmb X x u (v + w) = adjointAmb X x u v + adjointAmb X x u w := by
  rw [adjointAmb_def, adjointAmb_def, adjointAmb_def, map_add, map_add]

private lemma adjointAmb_smul (X x : E2 → E3) (u : E2) (r : ℝ) (v : E3) :
    adjointAmb X x u (r • v) = r • adjointAmb X x u v := by
  rw [adjointAmb_def, adjointAmb_def, map_smul, map_smul]

private lemma adjointAmb_sum {ι : Type*} (X x : E2 → E3) (u : E2) (s : Finset ι) (f : ι → E3) :
    adjointAmb X x u (∑ i ∈ s, f i) = ∑ i ∈ s, adjointAmb X x u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, adjointAmb_def, map_zero, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, adjointAmb_add, ih]

private lemma hasFDerivAt_bivectorE3 {f g : E2 → E3} {u : E2}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    ∃ D : E2 →L[ℝ] Cl3, HasFDerivAt (fun y ↦ bivectorE3 (f y) (g y)) D u ∧
      ∀ v : E2, D v = bivectorE3 (fderiv ℝ f u v) (g u) + bivectorE3 (f u) (fderiv ℝ g u v) := by
  have hιf := ιE3.hasFDerivAt.comp u hf.hasFDerivAt
  have hιg := ιE3.hasFDerivAt.comp u hg.hasFDerivAt
  have hfg := ((ContinuousLinearMap.mul ℝ Cl3).hasFDerivAt.comp u hιf).clm_apply hιg
  have hgf := ((ContinuousLinearMap.mul ℝ Cl3).hasFDerivAt.comp u hιg).clm_apply hιf
  let D : E2 →L[ℝ] Cl3 := (1 / 2 : ℝ) •
    (((ContinuousLinearMap.mul ℝ Cl3 (ιE3 (f u))).comp (ιE3.comp (fderiv ℝ g u)) +
      ((ContinuousLinearMap.mul ℝ Cl3).comp (ιE3.comp (fderiv ℝ f u))).flip (ιE3 (g u))) -
    ((ContinuousLinearMap.mul ℝ Cl3 (ιE3 (g u))).comp (ιE3.comp (fderiv ℝ f u)) +
      ((ContinuousLinearMap.mul ℝ Cl3).comp (ιE3.comp (fderiv ℝ g u))).flip (ιE3 (f u))))
  have hsub := ((hfg.sub hgf).const_smul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ bivectorE3_def (f y) (g y))
  refine ⟨D, hsub, fun v ↦ ?_⟩
  simp only [D, smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [bivectorE3_def, bivectorE3_def, ← smul_add]; congr 1; abel

private lemma fderiv_rotBivector_apply (e_sub e_sup : E2 → Fin 3 → E3)
    (theta : E2 → Fin 2 → ℝ) (u : E2)
    (he_sub2 : DifferentiableAt ℝ (fun y ↦ e_sub y 2) u)
    (he_sup : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u)
    (htheta : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ theta y j) u) (v : E2) :
    fderiv ℝ (rotBivector e_sub e_sup theta) u v =
      ∑ j : Fin 2,
        (fderiv ℝ (fun y ↦ theta y j) u v • bivectorE3 (e_sup u (Fin.castSucc j)) (e_sub u 2) +
          theta u j •
            (bivectorE3 (fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u v) (e_sub u 2) +
              bivectorE3 (e_sup u (Fin.castSucc j)) (fderiv ℝ (fun y ↦ e_sub y 2) u v))) := by
  choose D hD hDv using fun j : Fin 2 ↦ hasFDerivAt_bivectorE3 (he_sup j) he_sub2
  have hsum := HasFDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) ↦
    (htheta j).hasFDerivAt.smul (hD j)
  change HasFDerivAt (rotBivector e_sub e_sup theta) _ u at hsum
  rw [hsum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hDv j, add_comm]

/-- Coordinate derivative contraction `e₃ · ∂ᵢ A` for a tangential rotation bivector
`A = θ₁ e¹ ∧ e₃ + θ₂ e² ∧ e₃`. The normal (`k = 3`) Christoffel component cancels algebraically
before applying `F̄`, leaving strictly a tangential `Fin 2` sum. -/
theorem normal_dot_fderiv_rotBivector_coord
    (e_sub e_sup : E2 → Fin 3 → E3) (theta : E2 → Fin 2 → ℝ) (u : E2) (i : Fin 2)
    (he_sub : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sub y a) u)
    (he_sup : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sup y a) u)
    (htheta : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ theta y j) u)
    (hdual : ∀ᶠ y in 𝓝 u, ∀ a b : Fin 3, ⟪e_sup y a, e_sub y b⟫ = if a = b then 1 else 0)
    (hunit : ∀ᶠ y in 𝓝 u, ‖e_sub y 2‖ = 1)
    (hnormal : e_sup u 2 = e_sub u 2) :
    let d_i : E2 := WithLp.toLp 2 (Pi.single i 1)
    vecDotBivector (e_sub u 2) (fderiv ℝ (rotBivector e_sub e_sup theta) u d_i) =
      ∑ j : Fin 2,
        (-(fderiv ℝ (fun y ↦ theta y j) u d_i) • e_sup u (Fin.castSucc j) +
          theta u j • ∑ k : Fin 2,
            christoffel e_sub e_sup u i (Fin.castSucc j) (Fin.castSucc k) •
              e_sup u (Fin.castSucc k)) := by
  intro d_i
  have hdual_u := hdual.self_of_nhds
  have hnorm_sq : ⟪e_sub u 2, e_sub u 2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit.self_of_nhds, one_pow]
  have hgam33 : ⟪e_sub u 2, fderiv ℝ (fun y ↦ e_sub y 2) u d_i⟫ = 0 := by
    have h0 := christoffel_normal_normal_eq_zero e_sub e_sup u i hunit hnormal (he_sub 2)
    rwa [christoffel_def, hnormal] at h0
  rw [fderiv_rotBivector_apply e_sub e_sup theta u (he_sub 2)
    (fun j ↦ he_sup (Fin.castSucc j)) htheta d_i, vecDotBivector_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hortho_j : ⟪e_sup u (Fin.castSucc j), e_sub u 2⟫ = 0 := by
    rw [hdual_u (Fin.castSucc j) 2]
    split_ifs with h
    · exact absurd h (Fin.castSucc_ne_last j)
    · rfl
  rw [vecDotBivector_add, vecDotBivector_smul, vecDotBivector_smul, vecDotBivector_add,
    vecDotBivector_bivectorE3, vecDotBivector_bivectorE3, vecDotBivector_bivectorE3,
    hortho_j, hnorm_sq, real_inner_comm (e_sub u 2) (fderiv ℝ (fun y ↦ e_sub y 2) u d_i),
    hgam33]
  simp only [zero_smul, one_smul, zero_sub, sub_zero, add_zero, smul_neg, neg_smul]
  congr 2
  have hexp := eq_sum_inner_smul_of_biorthogonal (e_sub u) (e_sup u) hdual_u
    (fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u d_i)
  rw [Fin.sum_univ_castSucc] at hexp
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [hlast, hnormal] at hexp
  have hdiff_sub :
      ⟪fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u d_i, e_sub u 2⟫ • e_sub u 2 -
          fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u d_i =
        -(∑ k : Fin 2,
          ⟪e_sub u (Fin.castSucc k), fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u d_i⟫ •
            e_sup u (Fin.castSucc k)) := by
    rw [real_inner_comm (e_sub u 2) (fderiv ℝ (fun y ↦ e_sup y (Fin.castSucc j)) u d_i)]
    conv_lhs => rhs; rw [hexp]
    abel
  rw [hdiff_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg := inner_frame_fderiv_dual_eq_neg_christoffel e_sub e_sup u i
    (Fin.castSucc j) (Fin.castSucc k) (he_sub (Fin.castSucc k)) (he_sup (Fin.castSucc j))
    (hdual.mono fun y hy ↦ hy (Fin.castSucc j) (Fin.castSucc k))
  rw [hneg, neg_smul, neg_neg]

/-- Evaluation of `F̄(e₃ · (Y · ∂A))` for a tangential rotation bivector
`A = θ₁ e¹ ∧ e₃ + θ₂ e² ∧ e₃` and tangent direction `Y = Yⁱ ∂ᵢ`, with the Christoffel sum index
`k` ranging strictly over the tangential indices `Fin 2`. -/
theorem eq18_adjoint_normal_dot_rotBivector
    (X x : E2 → E3) (u : E2) (e_sub e_sup : E2 → Fin 3 → E3)
    (E_sub : Module.Basis (Fin 2) ℝ (fderiv ℝ X u).range)
    (E_sup : Fin 2 → (fderiv ℝ X u).range)
    (theta : E2 → Fin 2 → ℝ) (Y_coord : Fin 2 → ℝ)
    (he_sub : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sub y a) u)
    (he_sup : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sup y a) u)
    (htheta : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ theta y j) u)
    (hdual : ∀ᶠ y in 𝓝 u, ∀ a b : Fin 3, ⟪e_sup y a, e_sub y b⟫ = if a = b then 1 else 0)
    (hunit : ∀ᶠ y in 𝓝 u, ‖e_sub y 2‖ = 1)
    (hnormal : e_sup u 2 = e_sub u 2)
    (hconv : ∀ j : Fin 2, (defGrad X x u (E_sub j) : E3) = e_sub u (Fin.castSucc j))
    (he_mem : ∀ j : Fin 2, e_sup u (Fin.castSucc j) ∈ (fderiv ℝ x u).range)
    (hE_dual : ∀ i j : Fin 2, ⟪E_sup i, E_sub j⟫ = if i = j then 1 else 0) :
    adjointAmb X x u
        (vecDotBivector (e_sub u 2)
          (fderiv ℝ (rotBivector e_sub e_sup theta) u
            (∑ i : Fin 2, Y_coord i • WithLp.toLp 2 (Pi.single i 1)))) =
      ∑ i : Fin 2, Y_coord i • ∑ j : Fin 2,
        (-(fderiv ℝ (fun y ↦ theta y j) u (WithLp.toLp 2 (Pi.single i 1))) • E_sup j +
          theta u j • ∑ k : Fin 2,
            christoffel e_sub e_sup u i (Fin.castSucc j) (Fin.castSucc k) • E_sup k) := by
  have hdual_u := hdual.self_of_nhds
  have hadj : ∀ j : Fin 2, adjointAmb X x u (e_sup u (Fin.castSucc j)) = E_sup j := fun j ↦ by
    rw [adjointAmb_apply_mem X x u (he_mem j)]
    refine adjoint_dualFrame_eq E_sub E_sup hE_dual (defGrad X x u)
      (fun k ↦ ⟨e_sup u (Fin.castSucc k), he_mem k⟩) (fun a b ↦ ?_) j
    change ⟪e_sup u (Fin.castSucc a), (defGrad X x u (E_sub b) : E3)⟫ = if a = b then 1 else 0
    rw [hconv b, hdual_u (Fin.castSucc a) (Fin.castSucc b)]; simp
  rw [map_sum, vecDotBivector_sum, adjointAmb_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, vecDotBivector_smul, adjointAmb_smul]
  congr 1
  rw [normal_dot_fderiv_rotBivector_coord e_sub e_sup theta u i he_sub he_sup htheta hdual hunit
    hnormal, adjointAmb_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjointAmb_add, adjointAmb_smul, adjointAmb_smul, adjointAmb_sum, hadj j]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [adjointAmb_smul, hadj k]

private noncomputable def cylFrame (y : E2) (a : Fin 3) : E3 :=
  WithLp.toLp 2 <| match a with
    | 0 => ![-Real.sin (y 0), Real.cos (y 0), 0]
    | 1 => ![0, 0, 1]
    | 2 => ![Real.cos (y 0), Real.sin (y 0), 0]

private lemma differentiable_cylFrame (a : Fin 3) :
    Differentiable ℝ (fun y ↦ cylFrame y a) := by
  have hcoord : Differentiable ℝ (fun y : E2 ↦ y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).differentiable
  have hpi : ∀ f : E2 → Fin 3 → ℝ, (∀ k, Differentiable ℝ (fun y ↦ f y k)) →
      Differentiable ℝ (fun y ↦ WithLp.toLp 2 (f y)) := fun f hf ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiable.comp
      (differentiable_pi.mpr hf)
  fin_cases a <;> refine hpi _ fun k ↦ ?_ <;> fin_cases k
  all_goals first
    | exact (Real.differentiable_sin.comp hcoord).neg
    | exact Real.differentiable_sin.comp hcoord
    | exact Real.differentiable_cos.comp hcoord
    | exact differentiable_const _

/-- Smooth cylindrical-frame witness satisfying all 3D moving-frame hypotheses globally while
having `γ¹₁₃ = 1 ≠ 0`, confirming that the `k = 3` normal Christoffel term vanishes from the
contraction by algebraic cancellation rather than by vanishing of `γʲᵢ₃`. -/
theorem christoffel_tangent_normal_nonzero_witness :
    ∃ (e_sub e_sup : E2 → Fin 3 → E3),
      (∀ a, Differentiable ℝ (fun y ↦ e_sub y a)) ∧
      (∀ a, Differentiable ℝ (fun y ↦ e_sup y a)) ∧
      (∀ y a b, ⟪e_sup y a, e_sub y b⟫ = if a = b then 1 else 0) ∧
      (∀ y, ‖e_sub y 2‖ = 1) ∧
      (∀ y, e_sup y 2 = e_sub y 2) ∧
      christoffel e_sub e_sup 0 0 0 2 ≠ 0 := by
  refine ⟨cylFrame, cylFrame, differentiable_cylFrame, differentiable_cylFrame, ?_, ?_,
    fun _ ↦ rfl, ?_⟩
  · intro y a b
    fin_cases a <;> fin_cases b <;>
      simp only [cylFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    all_goals first
      | (simp only [ite_true]; nlinarith [Real.sin_sq_add_cos_sq (y 0)])
      | (rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; ring)
  · intro y
    have hsq : ‖cylFrame y 2‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [cylFrame,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (cylFrame y 2)]
  · let d0 : E2 := WithLp.toLp 2 (Pi.single 0 1)
    let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hcoord0 : HasFDerivAt (fun y : E2 ↦ y 0) p0 0 := p0.hasFDerivAt
    have hpi : HasFDerivAt (fun y : E2 ↦ ![Real.cos (y 0), Real.sin (y 0), (0 : ℝ)])
        (ContinuousLinearMap.pi
          ![(-Real.sin ((0 : E2) 0)) • p0, (Real.cos ((0 : E2) 0)) • p0, 0]) 0 := by
      rw [hasFDerivAt_pi]; intro k; fin_cases k
      · exact hcoord0.cos
      · exact hcoord0.sin
      · exact hasFDerivAt_const 0 0
    have hfd := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hpi
    change HasFDerivAt (fun y : E2 ↦ cylFrame y 2) _ 0 at hfd
    have hval : fderiv ℝ (fun y : E2 ↦ cylFrame y 2) 0 d0 = cylFrame 0 0 := by
      rw [hfd.fderiv]; ext k; fin_cases k <;> simp [cylFrame, d0, p0]
    rw [christoffel_def, hval]
    simp only [cylFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

private noncomputable def unitCylFrame (y : E2) (a : Fin 3) : E3 :=
  WithLp.toLp 2 <| match a with
    | 0 => ![Real.cos (y 0), 0, Real.sin (y 0)]
    | 1 => ![0, 1, 0]
    | 2 => ![-Real.sin (y 0), 0, Real.cos (y 0)]

/-- Joint non-vacuity witness showing that all hypotheses of `eq18_adjoint_normal_dot_rotBivector`
hold simultaneously on the flat reference plane `X(y) = (y₀, y₁, 0)` and curved unit cylinder
`x(y) = (sin y₀, y₁, 1 - cos y₀)` at `u = 0`, with nonzero output and `γ¹₁₃ = -1 ≠ 0`. -/
theorem eq18_hypotheses_nonvacuous :
    ∃ (X x : E2 → E3) (u : E2) (e_sub e_sup : E2 → Fin 3 → E3)
      (E_sub : Module.Basis (Fin 2) ℝ (fderiv ℝ X u).range)
      (E_sup : Fin 2 → (fderiv ℝ X u).range) (theta : E2 → Fin 2 → ℝ) (Y_coord : Fin 2 → ℝ),
      u = 0 ∧ (∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sub y a) u) ∧
      (∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ e_sup y a) u) ∧
      (∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ theta y j) u) ∧
      (∀ᶠ y in 𝓝 u, ∀ a b : Fin 3, ⟪e_sup y a, e_sub y b⟫ = if a = b then 1 else 0) ∧
      (∀ᶠ y in 𝓝 u, ‖e_sub y 2‖ = 1) ∧ e_sup u 2 = e_sub u 2 ∧
      (∀ j : Fin 2, (defGrad X x u (E_sub j) : E3) = e_sub u (Fin.castSucc j)) ∧
      (∀ j : Fin 2, e_sup u (Fin.castSucc j) ∈ (fderiv ℝ x u).range) ∧
      (∀ i j : Fin 2, ⟪E_sup i, E_sub j⟫ = if i = j then 1 else 0) ∧
      adjointAmb X x u (vecDotBivector (e_sub u 2) (fderiv ℝ (rotBivector e_sub e_sup theta) u
        (∑ i : Fin 2, Y_coord i • WithLp.toLp 2 (Pi.single i 1)))) ≠ 0 ∧
      christoffel e_sub e_sup 0 0 0 2 ≠ 0 := by
  let e3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let p0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let L0 : E2 →L[ℝ] E3 := e3.comp (ContinuousLinearMap.pi ![p0, p1, 0])
  let X : E2 → E3 := fun y ↦ L0 y
  let x : E2 → E3 := fun y ↦ WithLp.toLp 2 ![Real.sin (y 0), y 1, 1 - Real.cos (y 0)]
  have hX_fd : fderiv ℝ X 0 = L0 := L0.hasFDerivAt.fderiv
  have hx_fd : fderiv ℝ x 0 = L0 := by
    refine (e3.hasFDerivAt.comp 0 (hasFDerivAt_pi.mpr fun k ↦ ?_)).fderiv
    fin_cases k
    · have h := (p0.hasFDerivAt (x := 0)).sin
      rwa [show Real.cos (p0 0) • p0 = p0 by simp [p0]] at h
    · exact p1.hasFDerivAt
    · have h := (p0.hasFDerivAt (x := 0)).cos.const_sub (1 : ℝ)
      rwa [show -(-Real.sin (p0 0) • p0) = (0 : E2 →L[ℝ] ℝ) by simp [p0]] at h
  have hX_inj : Function.Injective (fderiv ℝ X 0) := by
    rw [hX_fd]; intro v w hvw; ext i; fin_cases i
    · simpa [L0, e3, p0, p1] using congrArg (fun z : E3 ↦ z 0) hvw
    · simpa [L0, e3, p0, p1] using congrArg (fun z : E3 ↦ z 1) hvw
  let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let E_sub : Module.Basis (Fin 2) ℝ (fderiv ℝ X 0).range := b2.map (tangentEquiv X 0 hX_inj)
  let theta : E2 → Fin 2 → ℝ := fun y j ↦ y j
  let Y_coord : Fin 2 → ℝ := ![1, 0]
  have he_sub : ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ unitCylFrame y a) 0 := fun a ↦ by
    have hp0 : Differentiable ℝ (fun y : E2 ↦ y 0) := p0.differentiable
    refine Differentiable.differentiableAt ?_
    fin_cases a <;> exact e3.differentiable.comp (differentiable_pi.mpr fun k ↦ by
      fin_cases k <;> first | exact (Real.differentiable_sin.comp hp0).neg |
        exact Real.differentiable_sin.comp hp0 | exact Real.differentiable_cos.comp hp0 |
        exact differentiable_const _)
  have htheta : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ theta y j) 0 :=
    fun j ↦ (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).differentiableAt
  have hdual : ∀ y a b, ⟪unitCylFrame y a, unitCylFrame y b⟫ = if a = b then 1 else 0 := by
    intro y a b; fin_cases a <;> fin_cases b <;>
      simp only [unitCylFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    all_goals first
      | (simp only [ite_true]; nlinarith [Real.sin_sq_add_cos_sq (y 0)])
      | (rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; ring)
  have hunit : ∀ y : E2, ‖unitCylFrame y 2‖ = 1 := fun y ↦ by
    have h := hdual y 2 2; simp only [ite_true, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (unitCylFrame y 2)]
  have hE_val : ∀ j : Fin 2, (E_sub j : E3) = unitCylFrame 0 (Fin.castSucc j) := fun j ↦ by
    simp only [E_sub, Module.Basis.map_apply, b2, OrthonormalBasis.coe_toBasis,
      coe_tangentEquiv_apply, hX_fd]
    fin_cases j <;> ext k <;> fin_cases k <;> simp [L0, e3, p0, p1, unitCylFrame]
  have hconv : ∀ j : Fin 2,
      (defGrad X x 0 (E_sub j) : E3) = unitCylFrame 0 (Fin.castSucc j) := fun j ↦ by
    have hm : E_sub j = ⟨fderiv ℝ X 0 (b2 j), LinearMap.mem_range_self _ (b2 j)⟩ :=
      Subtype.ext (by simp [E_sub, Module.Basis.map_apply])
    rw [hm, defGrad_apply_fderiv X x 0 hX_inj (b2 j), hx_fd, ← hX_fd, ← hE_val j]
    simp [E_sub, Module.Basis.map_apply]
  have he_mem : ∀ j : Fin 2, unitCylFrame 0 (Fin.castSucc j) ∈ (fderiv ℝ x 0).range :=
    fun j ↦ ⟨b2 j, by rw [hx_fd, ← hX_fd, ← hE_val j]; simp [E_sub, Module.Basis.map_apply]⟩
  have hE_dual : ∀ i j : Fin 2, ⟪E_sub i, E_sub j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    change ⟪(E_sub i : E3), (E_sub j : E3)⟫ = if i = j then 1 else 0
    rw [hE_val i, hE_val j, hdual 0 (Fin.castSucc i) (Fin.castSucc j)]; simp
  refine ⟨X, x, 0, unitCylFrame, unitCylFrame, E_sub, E_sub, theta, Y_coord, rfl, he_sub, he_sub,
    htheta, Filter.Eventually.of_forall hdual, Filter.Eventually.of_forall hunit, rfl, hconv,
    he_mem, hE_dual, ?_, ?_⟩
  · rw [eq18_adjoint_normal_dot_rotBivector X x 0 unitCylFrame unitCylFrame E_sub E_sub theta
      Y_coord he_sub he_sub htheta (Filter.Eventually.of_forall hdual)
      (Filter.Eventually.of_forall hunit) rfl hconv he_mem hE_dual]
    have hth0 : ∀ j : Fin 2, theta 0 j = 0 := fun j ↦ by simp [theta]
    have hdf : ∀ i j : Fin 2,
        fderiv ℝ (fun y ↦ theta y j) 0 (WithLp.toLp 2 (Pi.single i 1)) =
          if i = j then 1 else 0 := fun i j ↦ by
      rw [show (fun y ↦ theta y j) = (EuclideanSpace.proj j : E2 →L[ℝ] ℝ) from rfl,
        (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).hasFDerivAt.fderiv, PiLp.proj_apply,
        WithLp.ofLp_toLp]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    simp only [hth0, zero_smul, add_zero, Fin.sum_univ_two, Y_coord, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_smul, hdf, ↓reduceIte, neg_smul, one_ne_zero, zero_ne_one, neg_zero]
    intro hzero
    have h0 := congrArg (fun z : (fderiv ℝ X 0).range ↦ (z : E3) 0) hzero
    have hE0 := congrArg (fun z : E3 ↦ z 0) (hE_val 0)
    simp [unitCylFrame] at h0 hE0; linarith
  · have hpi : HasFDerivAt (fun y : E2 ↦ ![-Real.sin (y 0), 0, Real.cos (y 0)])
        (ContinuousLinearMap.pi ![-p0, 0, 0]) 0 := by
      refine hasFDerivAt_pi.mpr fun k ↦ ?_; fin_cases k
      · have h := (p0.hasFDerivAt (x := 0)).sin.neg
        rw [show -(Real.cos (p0 0) • p0) = -p0 by simp [p0]] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      · exact hasFDerivAt_const 0 0
      · have h := (p0.hasFDerivAt (x := 0)).cos
        rwa [show -Real.sin (p0 0) • p0 = (0 : E2 →L[ℝ] ℝ) by simp [p0]] at h
    have hfd := e3.hasFDerivAt.comp 0 hpi
    change HasFDerivAt (fun y : E2 ↦ unitCylFrame y 2) _ 0 at hfd
    have hval : fderiv ℝ (fun y : E2 ↦ unitCylFrame y 2) 0 (WithLp.toLp 2 (Pi.single 0 1)) =
        WithLp.toLp 2 ![-1, 0, 0] := by
      rw [hfd.fderiv]; ext k; fin_cases k <;> simp [e3, p0]
    rw [christoffel_def, hval]
    simp only [unitCylFrame, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, star_trivial, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

end RotationBivectorContraction

end Papers.arxiv_1710_11542

end
