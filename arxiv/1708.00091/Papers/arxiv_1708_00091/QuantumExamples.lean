module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Arthur J. Parzygnat, "Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem", arXiv:1708.00091
(v2), https://arxiv.org/abs/1708.00091. Original paper copyright (c) 2017 Arthur
J. Parzygnat, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Papers.arxiv_1708_00091.CStarMaps

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.CStarAlgebra.Exponential

/-!
# Quantum Evolution, Measurement, and Bit-Flip Channel Examples

Formalization of Section 2.7 (Examples 2.93, 2.99, and 2.102)
of Arthur J. Parzygnat, *"Discrete probabilistic and algebraic
dynamics: a stochastic commutative Gelfand-Naimark Theorem"*, `arXiv:1708.00091v2`
(`states_arXiv_v2.tex`, lines 2115–2302).

## Main declarations

* **Unitary evolution**: `timeEvolutionUnitary`, `heisenbergAut`, `heisenbergHom`,
  `hasDerivAt_heisenbergAut`, `hasDerivAt_liouvilleState`, `hilbertTraceFunctional`,
  `hilbertTraceState`, `pullback_hilbertTraceFunctional_heisenbergHom`.
* **Projective measurement**: `measurementHom`, `measurementHom_funBasis`, `measurementProb`,
  `pullback_measurementHom_apply`.
* **Bit-flip quantum channel**: `bitFlipE`, `bitFlipF`, `bitFlipChannel`,
  `bitFlipChannel_not_mul_preserving`, `bitFlipChannel_zero_mul`, `bitFlipChannel_one_mul`,
  `bitFlipDualMatrix`, `traceFunctional_comp_bitFlipChannel`, `spinUpMatrix`, `spinDownMatrix`,
  `spinUpDensity`, `spinDownDensity`, `bitFlipDualMatrix_spinUp`, `bitFlipDualMatrix_spinDown`,
  `pullback_spinUp_bitFlipChannel`, `pullback_spinDown_bitFlipChannel`.

## Source correspondence

* `states_arXiv_v2.tex` (Section 2.7, lines 2115–2302):
  * Example 2.93, Equation (2.96): `timeEvolutionUnitary`,
    `heisenbergAut`, `heisenbergHom`, `hilbertTraceState`,
    `pullback_hilbertTraceFunctional_heisenbergHom`, `hasDerivAt_heisenbergAut`,
    `hasDerivAt_liouvilleState`.
  * Example 2.99: `measurementHom`, `measurementHom_funBasis`, `measurementProb`,
    `pullback_measurementHom_apply`.
  * Example 2.102, Equation (2.103): `bitFlipE`, `bitFlipF`,
    `bitFlipChannel`, `bitFlipChannel_not_mul_preserving`, `bitFlipChannel_zero_mul`,
    `bitFlipChannel_one_mul`, `traceFunctional_comp_bitFlipChannel`,
    `bitFlipDualMatrix_spinUp`, `bitFlipDualMatrix_spinDown`, `pullback_spinUp_bitFlipChannel`,
    `pullback_spinDown_bitFlipChannel`.

-/

@[expose] public section

open scoped BigOperators ComplexOrder

namespace Papers.arxiv_1708_00091

section QuantumExamples

section UnitaryEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unitary time-evolution operator $U(t) = \exp(-i t H / \hbar)$
(Example 2.93). -/
noncomputable def timeEvolutionUnitary [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H))
    (ℏ t : ℝ) : unitary (H →L[ℂ] H) := selfAdjoint.expUnitary ((-t / ℏ) • H_op)
/-- Heisenberg evolution $A \mapsto \exp(itH/\hbar) A \exp(-itH/\hbar)$
as a $*$-automorphism (Example 2.93). -/
noncomputable def heisenbergAut [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H)) (ℏ t : ℝ) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H) :=
  Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (star (timeEvolutionUnitary H_op ℏ t))
/-- Heisenberg evolution as a unital $*$-homomorphism (Example 2.93). -/
noncomputable def heisenbergHom [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H)) (ℏ t : ℝ) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) := (heisenbergAut H_op ℏ t).toStarAlgHom
@[simp] lemma heisenbergAut_apply [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H)) (ℏ t : ℝ)
    (A : H →L[ℂ] H) :
    heisenbergAut H_op ℏ t A = (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H) * A *
      (timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) := by simp [heisenbergAut]
@[simp] lemma heisenbergHom_apply [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H)) (ℏ t : ℝ)
    (A : H →L[ℂ] H) :
    heisenbergHom H_op ℏ t A = (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H) * A *
      (timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) := by simp [heisenbergHom]

private lemma star_timeEvolutionUnitary_coe [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H))
    (ℏ t : ℝ) :
    (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H) =
      NormedSpace.exp (t • ((1 / ℏ : ℝ) • (Complex.I • (H_op : H →L[ℂ] H)))) := by
  rw [timeEvolutionUnitary, ← Unitary.coe_star, selfAdjoint.star_expUnitary,
    selfAdjoint.expUnitary_coe]
  congr 1; rw [NegMemClass.coe_neg, smul_neg]
  change -(Complex.I • ((-t / ℏ : ℝ) • (H_op : H →L[ℂ] H))) = _
  rw [smul_comm Complex.I, neg_div, neg_smul, neg_neg, div_eq_mul_one_div, mul_smul]

private lemma timeEvolutionUnitary_coe [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H))
    (ℏ t : ℝ) :
    (timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) =
      NormedSpace.exp (t • (-((1 / ℏ : ℝ) • (Complex.I • (H_op : H →L[ℂ] H))))) := by
  rw [timeEvolutionUnitary, selfAdjoint.expUnitary_coe]
  congr 1; change Complex.I • ((-t / ℏ : ℝ) • (H_op : H →L[ℂ] H)) = _
  rw [smul_comm Complex.I, neg_div, neg_smul, div_eq_mul_one_div, mul_smul, ← smul_neg]

private lemma hasDerivAt_exp_conj_commutator [CompleteSpace H] (K X : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K) * X * NormedSpace.exp (s • (-K)))
      (K * (NormedSpace.exp (t • K) * X * NormedSpace.exp (t • (-K))) -
        (NormedSpace.exp (t • K) * X * NormedSpace.exp (t • (-K))) * K) t := by
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  refine (((hasDerivAt_exp_smul_const' K t).mul_const X).mul
    (hasDerivAt_exp_smul_const (-K) t)).congr_deriv ?_
  simp only [mul_neg, mul_assoc, sub_eq_add_neg]

private lemma inv_I_mul_smul_comm {H_op X : H →L[ℂ] H} {ℏ : ℝ} (hℏ : ℏ ≠ 0) :
    ((Complex.I / (ℏ : ℂ)) • H_op) * X - X * ((Complex.I / (ℏ : ℂ)) • H_op) =
      (1 / (Complex.I * (ℏ : ℂ))) • (X * H_op - H_op * X) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hcoef : (1 / (Complex.I * (ℏ : ℂ))) = -(Complex.I / (ℏ : ℂ)) := by
    field_simp; simp [Complex.I_sq]
  rw [hcoef, smul_mul_assoc, mul_smul_comm, ← smul_sub, neg_smul, ← smul_neg, neg_sub]

private lemma real_one_div_smul_I (H_op : H →L[ℂ] H) (ℏ : ℝ) :
    ((1 / ℏ : ℝ) • (Complex.I • H_op)) = (Complex.I / (ℏ : ℂ)) • H_op := by
  change ((1 / ℏ : ℝ) : ℂ) • (Complex.I • H_op) = _
  rw [smul_smul]; congr 1; push_cast; ring

/-- The Heisenberg differential equation $\frac{d}{dt} A(t) = \frac{1}{i\hbar}[A(t), H]$
(Example 2.93). -/
theorem hasDerivAt_heisenbergAut [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H))
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s ↦ heisenbergAut H_op ℏ s A)
      ((1 / (Complex.I * ℏ)) •
        (heisenbergAut H_op ℏ t A * (H_op : H →L[ℂ] H) -
          (H_op : H →L[ℂ] H) * heisenbergAut H_op ℏ t A)) t := by
  let K : H →L[ℂ] H := (1 / ℏ : ℝ) • (Complex.I • (H_op : H →L[ℂ] H))
  have hfn : (fun s ↦ heisenbergAut H_op ℏ s A) =
      fun s : ℝ ↦ NormedSpace.exp (s • K) * A * NormedSpace.exp (s • (-K)) := by
    ext1 s; rw [heisenbergAut_apply, star_timeEvolutionUnitary_coe, timeEvolutionUnitary_coe]
  rw [hfn]; refine (hasDerivAt_exp_conj_commutator K A t).congr_deriv ?_
  have hAt : heisenbergAut H_op ℏ t A =
      NormedSpace.exp (t • K) * A * NormedSpace.exp (t • (-K)) := by
    rw [heisenbergAut_apply, star_timeEvolutionUnitary_coe, timeEvolutionUnitary_coe]
  set At := NormedSpace.exp (t • K) * A * NormedSpace.exp (t • (-K))
  have hK : K = (Complex.I / (ℏ : ℂ)) • (H_op : H →L[ℂ] H) := real_one_div_smul_I _ _
  rw [hAt]; change K * At - At * K = _; rw [hK]; exact inv_I_mul_smul_comm hℏ

/-- The quantum Liouville equation $\frac{d}{dt} \rho(t) = \frac{1}{i\hbar}[H, \rho(t)]$
(Example 2.93). -/
theorem hasDerivAt_liouvilleState [CompleteSpace H] (H_op : selfAdjoint (H →L[ℂ] H))
    {ℏ : ℝ} (hℏ : ℏ ≠ 0) (ρ : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s ↦ (timeEvolutionUnitary H_op ℏ s : H →L[ℂ] H) * ρ *
        (star (timeEvolutionUnitary H_op ℏ s) : H →L[ℂ] H))
      ((1 / (Complex.I * ℏ)) •
        ((H_op : H →L[ℂ] H) * ((timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) * ρ *
            (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H)) -
          ((timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) * ρ *
            (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H)) * (H_op : H →L[ℂ] H))) t := by
  let K : H →L[ℂ] H := (1 / ℏ : ℝ) • (Complex.I • (H_op : H →L[ℂ] H))
  have hfn : (fun s ↦ (timeEvolutionUnitary H_op ℏ s : H →L[ℂ] H) * ρ *
        (star (timeEvolutionUnitary H_op ℏ s) : H →L[ℂ] H)) =
      fun s : ℝ ↦ NormedSpace.exp (s • (-K)) * ρ * NormedSpace.exp (s • K) := by
    ext1 s; rw [star_timeEvolutionUnitary_coe, timeEvolutionUnitary_coe]
  rw [hfn]; have hderiv := hasDerivAt_exp_conj_commutator (-K) ρ t; simp only [neg_neg] at hderiv
  refine hderiv.congr_deriv ?_
  have hρt : (timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) * ρ *
        (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H) =
      NormedSpace.exp (t • (-K)) * ρ * NormedSpace.exp (t • K) := by
    rw [star_timeEvolutionUnitary_coe, timeEvolutionUnitary_coe]
  set ρt := NormedSpace.exp (t • (-K)) * ρ * NormedSpace.exp (t • K)
  have hK : K = (Complex.I / (ℏ : ℂ)) • (H_op : H →L[ℂ] H) := real_one_div_smul_I _ _
  rw [hρt, neg_mul, mul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
    ← neg_sub (K * ρt) (ρt * K), hK]
  exact (congrArg Neg.neg (inv_I_mul_smul_comm (X := ρt) (H_op := (H_op : H →L[ℂ] H)) hℏ)).trans
    (by rw [← smul_neg, neg_sub])

section FiniteDimTrace

variable [FiniteDimensional ℂ H]

/-- The trace functional $A \mapsto \mathrm{tr}(\rho A)$ on $\mathcal{B}(\mathcal{H})$. -/
noncomputable def hilbertTraceFunctional (ρ : H →L[ℂ] H) : WeakDual ℂ (H →L[ℂ] H) :=
  StrongDual.toWeakDual (LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.trace ℂ H (ρ * A).toLinearMap
      map_add' := fun A B ↦ by
        change LinearMap.trace ℂ H (ρ.toLinearMap * (A.toLinearMap + B.toLinearMap)) = _
        rw [mul_add, map_add]; rfl
      map_smul' := fun c A ↦ by
        change LinearMap.trace ℂ H (ρ.toLinearMap * (c • A.toLinearMap)) = _
        rw [mul_smul_comm, map_smul]; rfl })
@[simp] lemma hilbertTraceFunctional_apply (ρ A : H →L[ℂ] H) :
    hilbertTraceFunctional ρ A = LinearMap.trace ℂ H (ρ * A).toLinearMap := rfl

/-- A positive operator $\rho$ with $\mathrm{tr}(\rho) = 1$ defines a state on
$\mathcal{B}(\mathcal{H})$ (Example 2.93). -/
noncomputable def hilbertTraceState (ρ : H →L[ℂ] H) (hρ0 : 0 ≤ ρ)
    (hρtr : LinearMap.trace ℂ H ρ.toLinearMap = 1) : TauCeti.stateSpace (H →L[ℂ] H) :=
  ⟨hilbertTraceFunctional ρ,
    TauCeti.mem_stateSpace_iff_map_one.mpr
      ⟨fun A hA ↦ by
        obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ0
        obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
        have hcyc : LinearMap.trace ℂ H ((star R * R) * (star S * S)).toLinearMap =
            LinearMap.trace ℂ H (star (S * star R) * (S * star R)).toLinearMap := by
          have hl : ((star R * R) * (star S * S)).toLinearMap =
              (star R).toLinearMap * (R * (star S * S)).toLinearMap := rfl
          have hr : (R * (star S * S) * star R).toLinearMap =
              (star (S * star R) * (S * star R)).toLinearMap := by
            rw [star_mul, star_star]; simp only [mul_assoc]
          rw [hl, LinearMap.trace_mul_comm, ← hr]; rfl
        rw [hilbertTraceFunctional_apply, hcyc]
        exact ((ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (star_mul_self_nonneg _))).trace_nonneg,
        by simp [hilbertTraceFunctional_apply, hρtr]⟩⟩
@[simp] lemma hilbertTraceState_apply (ρ : H →L[ℂ] H) (hρ0 : 0 ≤ ρ)
    (hρtr : LinearMap.trace ℂ H ρ.toLinearMap = 1) (A : H →L[ℂ] H) :
    (hilbertTraceState ρ hρ0 hρtr).1 A = LinearMap.trace ℂ H (ρ * A).toLinearMap := rfl

/-- Cyclicity of trace for unitary time evolution (Example 2.93,
Equation (2.96)). -/
theorem pullback_hilbertTraceFunctional_heisenbergHom
    (H_op : selfAdjoint (H →L[ℂ] H)) (ℏ t : ℝ) (ρ : H →L[ℂ] H) :
    TauCeti.pullbackFunctional (H →L[ℂ] H) (heisenbergHom H_op ℏ t) (hilbertTraceFunctional ρ) =
      hilbertTraceFunctional ((timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H) * ρ *
        (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H)) := by
  refine DFunLike.ext _ _ fun A ↦ ?_
  rw [TauCeti.pullbackFunctional_apply, hilbertTraceFunctional_apply,
    hilbertTraceFunctional_apply, heisenbergHom_apply]
  let U : H →L[ℂ] H := (timeEvolutionUnitary H_op ℏ t : H →L[ℂ] H)
  let Us : H →L[ℂ] H := (star (timeEvolutionUnitary H_op ℏ t) : H →L[ℂ] H)
  have h1 : (ρ * (Us * A * U)).toLinearMap = (ρ * Us * A).toLinearMap * U.toLinearMap := by
    ext v; simp [ContinuousLinearMap.mul_def]
  have h2 : (U * ρ * Us * A).toLinearMap = U.toLinearMap * (ρ * Us * A).toLinearMap := by
    ext v; simp [ContinuousLinearMap.mul_def]
  rw [h1, LinearMap.trace_mul_comm, ← h2]

end FiniteDimTrace

end UnitaryEvolution

section MeasurementExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma eigenspaceProj_mul_eq_ite {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (μ ν : Module.End.Eigenvalues A) :
    (Module.End.eigenspace A μ).starProjection * (Module.End.eigenspace A ν).starProjection =
      if μ = ν then (Module.End.eigenspace A μ).starProjection else 0 := by
  classical
  by_cases hμν : μ = ν
  · subst hμν; simp only [↓reduceIte]
    exact (isStarProjection_starProjection (U := Module.End.eigenspace A μ)).isIdempotentElem.eq
  · simp only [hμν, ↓reduceIte]; ext x; simp only [mul_apply_eq_comp, zero_apply]
    have hortho := hA.orthogonalFamily_eigenspaces'.isOrtho (Ne.symm hμν)
      (Submodule.starProjection_apply_mem _ x)
    rw [Submodule.starProjection_apply,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hortho, Submodule.coe_zero]

private lemma sum_eigenspaceProj_eq_one {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    (∑ μ : Module.End.Eigenvalues A, (Module.End.eigenspace A μ).starProjection) = 1 := by
  ext x; simp only [sum_apply, one_apply_eq_self]
  have hx : x ∈ ⨆ μ : Module.End.Eigenvalues A, Module.End.eigenspace A μ := by
    rw [hA.direct_sum_isInternal.submodule_iSup_eq_top]; exact Submodule.mem_top
  exact hA.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup x hx

/-- The measurement $*$-homomorphism $m : \mathbb{C}^{\sigma(A)} \to \mathcal{B}(\mathcal{H})$
(Example 2.99). -/
noncomputable def measurementHom {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric) :
    (Module.End.Eigenvalues A → ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun f := ∑ μ : Module.End.Eigenvalues A, f μ • (Module.End.eigenspace A μ).starProjection
  map_one' := by simp [sum_eigenspaceProj_eq_one hA]
  map_mul' f g := by
    classical
    have hterm (μ ν : Module.End.Eigenvalues A) :
        (f μ • (Module.End.eigenspace A μ).starProjection) *
          (g ν • (Module.End.eigenspace A ν).starProjection) =
        if μ = ν then (f μ * g μ) • (Module.End.eigenspace A μ).starProjection else 0 := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, eigenspaceProj_mul_eq_ite hA]
      by_cases h : μ = ν
      · subst h; simp only [↓reduceIte]
      · simp [h]
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.mul_apply]
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  commutes' c := by
    simp [← Finset.smul_sum, sum_eigenspaceProj_eq_one hA, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    simp_rw [star_sum, star_smul, Pi.star_apply, (isSelfAdjoint_starProjection _).star_eq]

@[simp] lemma measurementHom_apply {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (f : Module.End.Eigenvalues A → ℂ) : measurementHom hA f =
      ∑ μ : Module.End.Eigenvalues A, f μ • (Module.End.eigenspace A μ).starProjection := rfl

/-- Evaluating `measurementHom hA` on $e_\lambda$ gives $P_\lambda$ (Example 2.99). -/
theorem measurementHom_funBasis {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    [DecidableEq (Module.End.Eigenvalues A)] (μ : Module.End.Eigenvalues A) :
    measurementHom hA (funBasis μ) = (Module.End.eigenspace A μ).starProjection := by
  rw [measurementHom_apply, Finset.sum_eq_single μ]
  · simp
  · intro ν _ hν; simp [hν]
  · intro hμ; exact (hμ (Finset.mem_univ μ)).elim

/-- The probability distribution on $\sigma(A)$ obtained by pulling back $\omega$ along
`measurementHom hA` (Example 2.99). -/
noncomputable def measurementProb {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (ω : TauCeti.stateSpace (H →L[ℂ] H)) : FinProbMeas (Module.End.Eigenvalues A) where
  val μ := (ω.1 ((Module.End.eigenspace A μ).starProjection)).re
  nonneg μ := by
    have hproj : 0 ≤ (Module.End.eigenspace A μ).starProjection :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection)
    exact (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace ω.2 hproj)).1
  sum_eq_one := by
    have hsum : ∑ μ : Module.End.Eigenvalues A,
        ω.1 ((Module.End.eigenspace A μ).starProjection) = 1 := by
      rw [← map_sum, sum_eigenspaceProj_eq_one hA, TauCeti.map_one_of_mem_stateSpace ω.2]
    simpa using congrArg Complex.re hsum
@[simp] lemma measurementProb_apply {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (ω : TauCeti.stateSpace (H →L[ℂ] H)) (μ : Module.End.Eigenvalues A) :
    measurementProb hA ω μ = (ω.1 ((Module.End.eigenspace A μ).starProjection)).re := rfl

/-- The pullback state $\omega \circ m$ on $\mathbb{C}^{\sigma(A)}$ integrates functions against
`measurementProb hA ω` (Example 2.99). -/
theorem pullback_measurementHom_apply {A : H →ₗ[ℂ] H} (hA : A.IsSymmetric)
    (ω : TauCeti.stateSpace (H →L[ℂ] H)) (f : Module.End.Eigenvalues A → ℂ) :
    TauCeti.pullbackFunctional (Module.End.Eigenvalues A → ℂ) (measurementHom hA) ω.1 f =
      ∑ μ : Module.End.Eigenvalues A, f μ * (measurementProb hA ω μ : ℂ) := by
  rw [TauCeti.pullbackFunctional_apply, measurementHom_apply, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change (WeakDual.toStrongDual ω.1) (f μ • (Module.End.eigenspace A μ).starProjection) = _
  rw [map_smul, smul_eq_mul, WeakDual.toStrongDual_apply]
  have hproj : 0 ≤ (Module.End.eigenspace A μ).starProjection :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection isStarProjection_starProjection)
  have him := (Complex.nonneg_iff.mp (TauCeti.map_nonneg_of_mem_stateSpace ω.2 hproj)).2
  have hreal : (measurementProb hA ω μ : ℂ) = ω.1 ((Module.End.eigenspace A μ).starProjection) :=
    Complex.ext rfl (by simpa using him)
  rw [hreal]

end MeasurementExample

section BitFlipChannel

/-- First Kraus operator $E = \sqrt{p}\, I_2$ (Example 2.102). -/
noncomputable def bitFlipE (p : ℝ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i = j then (Real.sqrt p : ℂ) else 0)
/-- Second Kraus operator $F = \sqrt{1-p}\, \sigma_x$ (Example 2.102). -/
noncomputable def bitFlipF (p : ℝ) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ if i ≠ j then (Real.sqrt (1 - p) : ℂ) else 0)
lemma bitFlipE_apply (p : ℝ) (i j : Fin 2) :
    bitFlipE p i j = if i = j then (Real.sqrt p : ℂ) else 0 := rfl
lemma bitFlipF_apply (p : ℝ) (i j : Fin 2) :
    bitFlipF p i j = if i ≠ j then (Real.sqrt (1 - p) : ℂ) else 0 := rfl
@[simp] lemma star_bitFlipE (p : ℝ) : star (bitFlipE p) = bitFlipE p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply, bitFlipE_apply]
@[simp] lemma star_bitFlipF (p : ℝ) : star (bitFlipF p) = bitFlipF p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.star_apply, bitFlipF_apply]

private lemma sqrt_mul_self_complex {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]

/-- The bit-flip quantum channel $A \mapsto E^* A E + F^* A F$ on $M_2(\mathbb{C})$ as a
`UnitalCPHom` for $p \in [0, 1]$ (Example 2.102). -/
noncomputable def bitFlipChannel (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    UnitalCPHom (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  toCompletelyPositiveMap :=
    CStarMatrix.krausMap (fun b : Bool ↦ cond b (bitFlipE p) (bitFlipF p))
  map_one' := by
    change ∑ b : Bool, (cond b (bitFlipE p) (bitFlipF p)).conjTranspose * 1 *
        cond b (bitFlipE p) (bitFlipF p) = 1
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_one,
      ← CStarMatrix.star_eq_conjTranspose]
    have h1 := sqrt_mul_self_complex hp.1; have h2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, bitFlipE_apply, bitFlipF_apply, Fin.sum_univ_two, h1, h2]

@[simp] lemma bitFlipChannel_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel p hp A =
      star (bitFlipE p) * A * bitFlipE p + star (bitFlipF p) * A * bitFlipF p := by
  change ∑ b : Bool, (cond b (bitFlipE p) (bitFlipF p)).conjTranspose * A *
      cond b (bitFlipE p) (bitFlipF p) = _
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, ← CStarMatrix.star_eq_conjTranspose]

/-- The bit-flip channel is not a $*$-homomorphism when $p \in (0, 1)$
(Example 2.102). -/
theorem bitFlipChannel_not_mul_preserving {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (∀ A B : CStarMatrix (Fin 2) (Fin 2) ℂ,
      bitFlipChannel p ⟨hp.1.le, hp.2.le⟩ (A * B) =
        bitFlipChannel p ⟨hp.1.le, hp.2.le⟩ A * bitFlipChannel p ⟨hp.1.le, hp.2.le⟩ B) := by
  intro hmul; let hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  let E00 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  have hAA : E00 * E00 = E00 := by simp [E00]
  have heq := congrArg (fun M ↦ M 0 0) (hmul E00 E00); rw [hAA] at heq
  have h1 := sqrt_mul_self_complex hpIcc.1
  have h2 := sqrt_mul_self_complex (sub_nonneg.mpr hpIcc.2)
  have hdiag : bitFlipChannel p hpIcc E00 =
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (p : ℂ) else (1 - p : ℝ)) else 0) := by
    ext i j; rw [bitFlipChannel_apply]; fin_cases i <;> fin_cases j <;>
      simp [E00, CStarMatrix.mul_apply, bitFlipE_apply, bitFlipF_apply, Fin.sum_univ_two, h1, h2]
  change bitFlipChannel p hpIcc E00 0 0 =
    (bitFlipChannel p hpIcc E00 * bitFlipChannel p hpIcc E00) 0 0 at heq
  rw [hdiag] at heq
  simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero] at heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  nlinarith [hp.1, hp.2]

/-- At the endpoint `p = 0`, `bitFlipChannel` reduces to conjugation by `σ_x` and is
multiplicative (witnessing sharpness of `p ∈ (0, 1)` in `bitFlipChannel_not_mul_preserving`). -/
theorem bitFlipChannel_zero_mul (A B : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel 0 (Set.left_mem_Icc.mpr zero_le_one) (A * B) =
      bitFlipChannel 0 (Set.left_mem_Icc.mpr zero_le_one) A *
        bitFlipChannel 0 (Set.left_mem_Icc.mpr zero_le_one) B := by
  rw [bitFlipChannel_apply, bitFlipChannel_apply, bitFlipChannel_apply]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.mul_apply, bitFlipE_apply, bitFlipF_apply, Fin.sum_univ_two] <;> ring

/-- At the endpoint `p = 1`, `bitFlipChannel` is the identity map and is multiplicative
(witnessing sharpness of `p ∈ (0, 1)` in `bitFlipChannel_not_mul_preserving`). -/
theorem bitFlipChannel_one_mul (A B : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    bitFlipChannel 1 (Set.right_mem_Icc.mpr zero_le_one) (A * B) =
      bitFlipChannel 1 (Set.right_mem_Icc.mpr zero_le_one) A *
        bitFlipChannel 1 (Set.right_mem_Icc.mpr zero_le_one) B := by
  have hid (X : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      bitFlipChannel 1 (Set.right_mem_Icc.mpr zero_le_one) X = X := by
    rw [bitFlipChannel_apply]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, bitFlipE_apply, bitFlipF_apply]
  rw [hid, hid, hid]

/-- Dual Kraus action on density matrices $\rho \mapsto E \rho E^* + F \rho F^*$
(Example 2.102). -/
noncomputable def bitFlipDualMatrix (p : ℝ) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    CStarMatrix (Fin 2) (Fin 2) ℂ :=
  bitFlipE p * ρ * star (bitFlipE p) + bitFlipF p * ρ * star (bitFlipF p)

/-- Pullback of a trace functional along `bitFlipChannel` equals the trace functional of
`bitFlipDualMatrix` (Example 2.102). -/
theorem traceFunctional_comp_bitFlipChannel (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ρ A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    traceFunctional (CStarMatrix.ofMatrix.symm ρ) (bitFlipChannel p hp A) =
      traceFunctional (CStarMatrix.ofMatrix.symm (bitFlipDualMatrix p ρ)) A := by
  simp only [traceFunctional_apply, bitFlipChannel_apply, bitFlipDualMatrix]
  have hadd : ∀ X Y : CStarMatrix (Fin 2) (Fin 2) ℂ,
      CStarMatrix.ofMatrix.symm (X + Y) =
        CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y := fun _ _ ↦ rfl
  rw [hadd, hadd, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
  simp only [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
  congr 1
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (CStarMatrix.ofMatrix.symm (bitFlipE p)),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (CStarMatrix.ofMatrix.symm (bitFlipF p)),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Spin-up projection $|\!\uparrow\rangle\langle\uparrow\!| = E_{00}$
(Example 2.102). -/
noncomputable def spinUpMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
/-- Spin-down projection $|\!\downarrow\rangle\langle\downarrow\!| = E_{11}$
(Example 2.102). -/
noncomputable def spinDownMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 1 1
/-- `spinUpMatrix` as a `DensityMatrix (Fin 2)` (Example 2.102). -/
noncomputable def spinUpDensity : DensityMatrix (Fin 2) :=
  ⟨spinUpMatrix, CStarMatrix.stdBasis_diag_nonneg 0, by
    simp [spinUpMatrix, CStarMatrix.stdBasis_def, Matrix.trace]⟩
/-- `spinDownMatrix` as a `DensityMatrix (Fin 2)` (Example 2.102). -/
noncomputable def spinDownDensity : DensityMatrix (Fin 2) :=
  ⟨spinDownMatrix, CStarMatrix.stdBasis_diag_nonneg 1, by
    simp [spinDownMatrix, CStarMatrix.stdBasis_def, Matrix.trace]⟩

/-- Exact spin-up output (Equation (2.103)):
$|\!\uparrow\rangle\langle\uparrow\!| \mapsto p |\!\uparrow\rangle\langle\uparrow\!| +
(1-p) |\!\downarrow\rangle\langle\downarrow\!|$. -/
theorem bitFlipDualMatrix_spinUp {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bitFlipDualMatrix p spinUpMatrix =
      (p : ℂ) • spinUpMatrix + ((1 - p : ℝ) : ℂ) • spinDownMatrix := by
  have h1 := sqrt_mul_self_complex hp.1; have h2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext i j; rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bitFlipDualMatrix, spinUpMatrix, spinDownMatrix, CStarMatrix.mul_apply,
      bitFlipE_apply, bitFlipF_apply, Fin.sum_univ_two, h1, h2]

/-- Exact spin-down output (Equation (2.103)):
$|\!\downarrow\rangle\langle\downarrow\!| \mapsto (1-p) |\!\uparrow\rangle\langle\uparrow\!| +
p |\!\downarrow\rangle\langle\downarrow\!|$. -/
theorem bitFlipDualMatrix_spinDown {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    bitFlipDualMatrix p spinDownMatrix =
      ((1 - p : ℝ) : ℂ) • spinUpMatrix + (p : ℂ) • spinDownMatrix := by
  have h1 := sqrt_mul_self_complex hp.1; have h2 := sqrt_mul_self_complex (sub_nonneg.mpr hp.2)
  ext i j; rw [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [bitFlipDualMatrix, spinUpMatrix, spinDownMatrix, CStarMatrix.mul_apply,
      bitFlipE_apply, bitFlipF_apply, Fin.sum_univ_two, h1, h2]

/-- Pullback of the spin-up density state under `bitFlipChannel` (Equation (2.103)). -/
theorem pullback_spinUp_bitFlipChannel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    (densityMatrixEquivState (Fin 2) spinUpDensity).1 (bitFlipChannel p hp A) =
      traceFunctional (CStarMatrix.ofMatrix.symm
        ((p : ℂ) • spinUpMatrix + ((1 - p : ℝ) : ℂ) • spinDownMatrix)) A := by
  rw [densityMatrixEquivState_apply_eval, ← traceFunctional_apply]
  change traceFunctional (CStarMatrix.ofMatrix.symm spinUpMatrix) (bitFlipChannel p hp A) = _
  rw [traceFunctional_comp_bitFlipChannel p hp, bitFlipDualMatrix_spinUp hp]

/-- Pullback of the spin-down density state under `bitFlipChannel` (Equation (2.103)). -/
theorem pullback_spinDown_bitFlipChannel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (A : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    (densityMatrixEquivState (Fin 2) spinDownDensity).1 (bitFlipChannel p hp A) =
      traceFunctional (CStarMatrix.ofMatrix.symm
        (((1 - p : ℝ) : ℂ) • spinUpMatrix + (p : ℂ) • spinDownMatrix)) A := by
  rw [densityMatrixEquivState_apply_eval, ← traceFunctional_apply]
  change traceFunctional (CStarMatrix.ofMatrix.symm spinDownMatrix) (bitFlipChannel p hp A) = _
  rw [traceFunctional_comp_bitFlipChannel p hp, bitFlipDualMatrix_spinDown hp]

end BitFlipChannel

end QuantumExamples

end Papers.arxiv_1708_00091
