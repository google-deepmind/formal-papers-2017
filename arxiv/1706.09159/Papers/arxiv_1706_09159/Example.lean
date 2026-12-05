module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal, "Invariant submanifolds of
(LCS)_n-Manifolds with respect to quarter symmetric metric connection", arXiv:1706.09159 (v1),
https://arxiv.org/abs/1706.09159v1. Original paper copyright (c) 2017 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_1706_09159.InvariantSubmanifold

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.LocalIsometry
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Explicit `(LCS)_5` Punctured Euclidean Submanifold Example and Ricci Dimension Disproof

Formalization of Example 4.1 (Section 4) together with the connected `m = 3 < n = 5` counterexample
refuting the ambient-dimension factor `(n - 1)` in Eq. `(2.39)` of Shyamal Kumar
Hui, Laurian-Ioan Piscoran, and Tanumoy Pal, *Invariant submanifolds of $(LCS)_n$-Manifolds with
respect to quarter symmetric metric connection* (`arXiv:1706.09159v1`).

## Main declarations

- `Papers.arxiv_1706_09159.restrictOpenLCS`: restriction of any smooth `(LCS)_n` structure
  to an open submanifold `U : Opens M`.
- `Papers.arxiv_1706_09159.exampleAmbientOpens`,
  `Papers.arxiv_1706_09159.exampleSubmanifoldOpens`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS`,
  `Papers.arxiv_1706_09159.exampleSubmanifoldLCS`,
  `Papers.arxiv_1706_09159.exampleImmersion`,
  `Papers.arxiv_1706_09159.exampleIsInvariantSubmanifold`: the connected `5`-dimensional
  `(LCS)_5`-manifold `ℝ⁵ \ {0}` with `α = e^{-2z}`, `ρ = 2 e^{-4z}`, its pseudo-orthonormal frame
  `{e₁, e₂, e₃, e₄, e₅}`, and its connected `3`-dimensional invariant submanifold `ℝ³ \ {0}`.
- `Papers.arxiv_1706_09159.exampleAmbientLCS_g_frame`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS_leviCivita_frame`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS_qsmcConnection_frame`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS_g_sum_frame`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS_leviCivita_sum_frame`,
  `Papers.arxiv_1706_09159.exampleAmbientLCS_qsmcConnection_sum_frame`,
  `Papers.arxiv_1706_09159.example_isTotallyGeodesic`,
  `Papers.arxiv_1706_09159.example_secondFundForm_qsmc_eq_zero`,
  `Papers.arxiv_1706_09159.example_meanCurvature_qsmc_eq_zero`,
  `Papers.arxiv_1706_09159.example_isMinimal_qsmc`,
  `Papers.arxiv_1706_09159.example_isTotallyUmbilical_qsmc`: verification of the metric,
  Levi-Civita connection, quarter-symmetric metric connection, coordinate expansions, second
  fundamental form, mean curvature, minimality, and total umbilicity on Example 4.1.
- `Papers.arxiv_1706_09159.exists_counterexample_printed_submanifold_ricci_ambient_dim`:
  counterexample on Example 4.1 (`m = 3 < n = 5`, connected) refuting the ambient factor `(n - 1)`
  in place of `(m - 1)` in the submanifold Ricci identity.

## Source correspondence

- `main.tex` (`arXiv:1706.09159v1`):
  - Section 4, Example 4.1, Eqs. `(4.6)`–`(4.8)` (`lines 561–657`):
    `exampleAmbientOpens`, `exampleSubmanifoldOpens`, `exampleAmbientLCS`, `exampleFrame`,
    `exampleAmbientLCS_g_frame`, `exampleAmbientLCS_leviCivita_frame`,
    `exampleAmbientLCS_qsmcConnection_frame`, `exampleAmbientLCS_g_sum_frame`,
    `exampleAmbientLCS_leviCivita_sum_frame`, `exampleAmbientLCS_qsmcConnection_sum_frame`,
    `exampleSubmanifoldLCS`, `exampleImmersion`, `exampleIsInvariantSubmanifold`,
    `example_isTotallyGeodesic`, `example_secondFundForm_qsmc_eq_zero`,
    `example_meanCurvature_qsmc_eq_zero`, `example_isMinimal_qsmc`,
    `example_isTotallyUmbilical_qsmc`.
  - Section 2, Eq. `(2.39)` (`line 421`) counterexample:
    `exists_counterexample_printed_submanifold_ricci_ambient_dim`.

## Formalization notes

- Disproves the `(n - 1)` ambient-dimension factor in Eq. `(2.39)` (`main.tex:421`)
  directly on the connected `3`-dimensional invariant submanifold of the connected `5`-dimensional
  `(LCS)_5`-manifold of Example 4.1 (`m = 3 < n = 5`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_1706_09159

/-! ### 1. Open Restriction of `(LCS)_n` Structures and Exponential Coordinate Model -/

section OpenRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Restriction of a smooth Lorentzian concircular structure `S` on `M` to an open submanifold
`U : Opens M`. -/
def restrictOpenLCS (S : LorentzianConcircularStructure I M) (U : Opens M) :
    LorentzianConcircularStructure I U where
  g := S.g.restrictOpenTangentSpace U
  isLorentzian := S.isLorentzian.restrictOpen U
  ξ := mpullback I I Subtype.val S.ξ
  contMDiff_ξ :=
    S.contMDiff_ξ.mpullback_vectorField contMDiff_subtype_val
      (S.g.isLocalIsometry_subtype_val U).isInvertible_mfderiv le_rfl
  g_ξ_ξ x := by rw [(S.g.isLocalIsometry_subtype_val U).apply_mpullback, S.g_ξ_ξ]
  α := S.α ∘ Subtype.val
  contMDiff_α := S.contMDiff_α.comp contMDiff_subtype_val
  α_ne_zero x := S.α_ne_zero x.1
  leviCivita_ξ x u := by
    apply (tangentSpaceOpenEquiv (I := I) x).injective
    have hlc :=
      ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
        S.g (S.g.restrictOpenTangentSpace U).isLeviCivitaConnection_leviCivitaConnection
        S.g.isLeviCivitaConnection_leviCivitaConnection (S.mdifferentiableAt_ξ x.1) u
    have hξ : tangentSpaceOpenEquiv (I := I) x (mpullback I I Subtype.val S.ξ x) = S.ξ x.1 := by
      simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
        (S.g.isLocalIsometry_subtype_val U).mfderiv_apply_mpullback S.ξ x
    rw [hlc, S.leviCivita_ξ, map_smul, map_add, map_smul, hξ,
      ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, hξ]
    rfl
  mvfderiv_α x u := by
    have hsub : MDifferentiableAt I I (Subtype.val : U → M) x :=
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)) x).mdifferentiableAt (by simp)
    have hξ : mfderiv I I Subtype.val x (mpullback I I Subtype.val S.ξ x) = S.ξ x.1 :=
      (S.g.isLocalIsometry_subtype_val U).mfderiv_apply_mpullback S.ξ x
    have hdu : mvfderiv I (S.α ∘ Subtype.val) x u =
        mvfderiv I S.α x.1 (mfderiv I I Subtype.val x u) :=
      mfderiv_comp_apply x (S.mdifferentiableAt_α x.1) hsub u
    have hdξ : mvfderiv I (S.α ∘ Subtype.val) x (mpullback I I Subtype.val S.ξ x) =
        mvfderiv I S.α x.1 (S.ξ x.1) :=
      (mfderiv_comp_apply x (S.mdifferentiableAt_α x.1) hsub _).trans
        (congrArg (mvfderiv I S.α x.1) hξ)
    rw [hdu, hdξ, (S.g.isLocalIsometry_subtype_val U).apply_mfderiv x u
      (mpullback I I Subtype.val S.ξ x) |>.symm, hξ]
    exact S.mvfderiv_α x.1 (mfderiv I I Subtype.val x u)

@[simp]
theorem restrictOpenLCS_g (S : LorentzianConcircularStructure I M) (U : Opens M) :
    (restrictOpenLCS S U).g = S.g.restrictOpenTangentSpace U := by rfl

@[simp]
theorem restrictOpenLCS_α (S : LorentzianConcircularStructure I M) (U : Opens M) (x : U) :
    (restrictOpenLCS S U).α x = S.α x.1 := by rfl

/-- Under `tangentSpaceOpenEquiv`, the restricted Reeb vector field of `restrictOpenLCS S U` at
`x : U` evaluates to `S.ξ x.1`. -/
theorem restrictOpenLCS_ξ_openEquiv (S : LorentzianConcircularStructure I M) (U : Opens M)
    (x : U) :
    tangentSpaceOpenEquiv (I := I) x ((restrictOpenLCS S U).ξ x) = S.ξ x.1 := by
  unfold restrictOpenLCS
  simpa only [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] using
    (S.g.isLocalIsometry_subtype_val U).mfderiv_apply_mpullback S.ξ x

@[simp]
theorem restrictOpenLCS_ρ (S : LorentzianConcircularStructure I M) (U : Opens M) (x : U) :
    (restrictOpenLCS S U).ρ x = S.ρ x.1 := by
  rw [LorentzianConcircularStructure.ρ_def, LorentzianConcircularStructure.ρ_def]
  have hsub : MDifferentiableAt I I (Subtype.val : U → M) x :=
    ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)) x).mdifferentiableAt (by simp)
  have hα_def : (restrictOpenLCS S U).α = S.α ∘ Subtype.val := by rfl
  have hd : mvfderiv I (restrictOpenLCS S U).α x ((restrictOpenLCS S U).ξ x) =
      mvfderiv I S.α x.1 (mfderiv I I Subtype.val x ((restrictOpenLCS S U).ξ x)) := by
    rw [hα_def]
    exact mfderiv_comp_apply x (S.mdifferentiableAt_α x.1) hsub _
  rw [hd, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, restrictOpenLCS_ξ_openEquiv]

end OpenRestriction

section ExpCoordModel

private def openModelEquiv {d : ℕ} (U : Opens (EuclideanSpace ℝ (Fin d))) (p : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) p).trans
    (NormedSpace.fromTangentSpace p.1)

private def coordProjBilin {d : ℕ} (i₀ : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i₀)

private def realInnerBilin {d : ℕ} :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  innerSL ℝ (E := EuclideanSpace ℝ (Fin d))

private def expCoordBilin {d : ℕ} (i₀ : Fin d) (p : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  Real.exp (2 * p i₀) • (realInnerBilin - coordProjBilin i₀) -
    Real.exp (4 * p i₀) • coordProjBilin i₀

private lemma expCoordBilin_apply {d : ℕ} (i₀ : Fin d) (p v w : EuclideanSpace ℝ (Fin d)) :
    expCoordBilin i₀ p v w =
      Real.exp (2 * p i₀) * (inner ℝ v w - v i₀ * w i₀) -
        Real.exp (4 * p i₀) * (v i₀ * w i₀) := by
  simp only [expCoordBilin, realInnerBilin, coordProjBilin, sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, innerSL_apply_apply ℝ, smul_eq_mul]

private lemma contDiff_expCoordBilin {d : ℕ} (i₀ : Fin d) :
    ContDiff ℝ ∞ (expCoordBilin i₀) := by
  unfold expCoordBilin
  have hp : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) ↦ p i₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff
  exact ((Real.contDiff_exp.comp ((contDiff_const (c := (2 : ℝ))).mul hp)).smul
    contDiff_const).sub
    ((Real.contDiff_exp.comp ((contDiff_const (c := (4 : ℝ))).mul hp)).smul contDiff_const)

private def expCoordMetric {d : ℕ} (i₀ : Fin d) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (M := EuclideanSpace ℝ (Fin d)) where
  toContMDiffSection :=
    ⟨fun p ↦ (expCoordBilin i₀ p :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p →L[ℝ] ℝ),
     fun a ↦ by
      let E := EuclideanSpace ℝ (Fin d)
      rw [contMDiffAt_hom_bundle]
      refine ⟨contMDiffAt_id,
        ((contDiff_expCoordBilin i₀).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_⟩
      filter_upwards [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) a),
        (trivializationAt (E →L[ℝ] ℝ)
          (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
          (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a)] with x _ hx₂
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := expCoordBilin i₀ x u
      change ((trivializationAt (E →L[ℝ] ℝ)
          (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm p := ⟨fun v w ↦ by
    let v0 : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace p v
    let w0 : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace p w
    change expCoordBilin i₀ p v0 w0 = expCoordBilin i₀ p w0 v0
    rw [expCoordBilin_apply, expCoordBilin_apply, real_inner_comm]
    ring⟩
  nondegenerate p := by
    have hleft : ∀ v : EuclideanSpace ℝ (Fin d),
        (∀ w : EuclideanSpace ℝ (Fin d), expCoordBilin i₀ p v w = 0) → v = 0 := by
      intro v hv
      ext j
      simp only [PiLp.zero_apply]
      by_cases hj : j = i₀
      · subst hj
        have h1 := hv (EuclideanSpace.single j 1)
        rw [expCoordBilin_apply] at h1
        have hin : inner ℝ v (EuclideanSpace.single j 1) = v j := by
          rw [EuclideanSpace.inner_single_right]; simp
        have h1j : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) j = 1 := by simp
        rw [hin, h1j] at h1
        have h2 : -(Real.exp (4 * p j) * v j) = 0 := by linarith
        exact (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_left (Real.exp_pos _).ne'
      · have h1 := hv (EuclideanSpace.single j 1)
        rw [expCoordBilin_apply] at h1
        have hin : inner ℝ v (EuclideanSpace.single j 1) = v j := by
          rw [EuclideanSpace.inner_single_right]; simp
        have h0i : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i₀ = 0 := by
          simp [Ne.symm hj]
        rw [hin, h0i] at h1
        have h2 : Real.exp (2 * p i₀) * v j = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
    refine ⟨fun v hv ↦ (NormedSpace.fromTangentSpace p).injective ?_,
      fun w hw ↦ (NormedSpace.fromTangentSpace p).injective ?_⟩
    · rw [map_zero]
      exact hleft (NormedSpace.fromTangentSpace p v) fun w ↦
        hv ((NormedSpace.fromTangentSpace p).symm w)
    · rw [map_zero]
      refine hleft (NormedSpace.fromTangentSpace p w) fun v ↦ ?_
      have hwv : expCoordBilin i₀ p v (NormedSpace.fromTangentSpace p w) = 0 :=
        hw ((NormedSpace.fromTangentSpace p).symm v)
      rw [expCoordBilin_apply] at hwv ⊢
      rw [real_inner_comm]
      linear_combination hwv

private lemma expCoordMetric_apply {d : ℕ} (i₀ : Fin d) (p : EuclideanSpace ℝ (Fin d))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    expCoordMetric i₀ p v w =
      let v₀ := NormedSpace.fromTangentSpace p v
      let w₀ := NormedSpace.fromTangentSpace p w
      Real.exp (2 * p i₀) * (inner ℝ v₀ w₀ - v₀ i₀ * w₀ i₀) -
        Real.exp (4 * p i₀) * (v₀ i₀ * w₀ i₀) :=
  expCoordBilin_apply i₀ p (NormedSpace.fromTangentSpace p v) (NormedSpace.fromTangentSpace p w)

private def expCoordGamma {d : ℕ} (i₀ : Fin d) (p u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (u i₀) • v + (v i₀) • u +
    (Real.exp (-2 * p i₀) * (inner ℝ u v - u i₀ * v i₀)) • EuclideanSpace.single i₀ (1 : ℝ)

private lemma expCoordGamma_comm {d : ℕ} (i₀ : Fin d) (p u v : EuclideanSpace ℝ (Fin d)) :
    expCoordGamma i₀ p u v = expCoordGamma i₀ p v u := by
  simp only [expCoordGamma, real_inner_comm u v, mul_comm (u i₀) (v i₀), add_comm ((u i₀) • v)]

private def expCoordGammaCLM {d : ℕ} (i₀ : Fin d) (p v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight v + (v i₀) • ContinuousLinearMap.id ℝ _ +
    (Real.exp (-2 * p i₀) •
      ((innerSL ℝ v) - (v i₀) • EuclideanSpace.proj (𝕜 := ℝ) i₀)).smulRight
      (EuclideanSpace.single i₀ (1 : ℝ))

private lemma expCoordGammaCLM_apply {d : ℕ} (i₀ : Fin d) (p v u : EuclideanSpace ℝ (Fin d)) :
    expCoordGammaCLM i₀ p v u = expCoordGamma i₀ p u v := by
  simp only [expCoordGammaCLM, expCoordGamma, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, sub_apply,
    coe_innerSL_apply, PiLp.proj_apply, real_inner_comm v u, smul_eq_mul]
  module

private def expCoordCov {d : ℕ} (i₀ : Fin d) :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) → Type _) where
  toFun Y p :=
    (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ (Y q : EuclideanSpace ℝ (Fin d))) p +
      expCoordGammaCLM i₀ p (Y p) :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p)
  isCovariantDerivativeOnUniv :=
    { add := fun {Y₁ Y₂ p} hY₁ hY₂ _ ↦ by
        let Y₁₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Y₁
        let Y₂₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Y₂
        have hd₁ : DifferentiableAt ℝ Y₁₀ p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₁
        have hd₂ : DifferentiableAt ℝ Y₂₀ p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY₂
        apply ContinuousLinearMap.ext fun u ↦ ?_
        let u₀ : EuclideanSpace ℝ (Fin d) := u
        have hfadd : fderiv ℝ (Y₁₀ + Y₂₀) p u₀ = fderiv ℝ Y₁₀ p u₀ + fderiv ℝ Y₂₀ p u₀ := by
          rw [fderiv_add hd₁ hd₂, add_apply]
        change fderiv ℝ (Y₁₀ + Y₂₀) p u₀ + expCoordGammaCLM i₀ p (Y₁₀ p + Y₂₀ p) u₀ =
          (fderiv ℝ Y₁₀ p u₀ + expCoordGammaCLM i₀ p (Y₁₀ p) u₀) +
            (fderiv ℝ Y₂₀ p u₀ + expCoordGammaCLM i₀ p (Y₂₀ p) u₀)
        rw [hfadd, expCoordGammaCLM_apply, expCoordGammaCLM_apply, expCoordGammaCLM_apply]
        simp only [expCoordGamma, PiLp.add_apply, inner_add_right]
        module
      leibniz := fun {Y φ p} hY hφ _ ↦ by
        let Y0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Y
        have hdY : DifferentiableAt ℝ Y0 p :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
        have hdφ : DifferentiableAt ℝ φ p := mdifferentiableAt_iff_differentiableAt.1 hφ
        apply ContinuousLinearMap.ext fun u ↦ ?_
        let u0 : EuclideanSpace ℝ (Fin d) := u
        have hsm : fderiv ℝ (φ • Y0) p u0 = φ p • fderiv ℝ Y0 p u0 + fderiv ℝ φ p u0 • Y0 p := by
          have h1 := congrArg (fun M ↦ M u0) (hdφ.hasFDerivAt.smul hdY.hasFDerivAt).fderiv
          simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using h1
        have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ p u = fderiv ℝ φ p u0 := by
          rw [mvfderiv_eq_fderiv]; rfl
        change fderiv ℝ (φ • Y0) p u0 + expCoordGammaCLM i₀ p (φ p • Y0 p) u0 =
          φ p • (fderiv ℝ Y0 p u0 + expCoordGammaCLM i₀ p (Y0 p) u0) +
            mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) φ p u • Y0 p
        rw [hsm, hmv, expCoordGammaCLM_apply, expCoordGammaCLM_apply]
        simp only [expCoordGamma, PiLp.smul_apply, smul_eq_mul, inner_smul_right]
        module }

private lemma isLeviCivitaConnection_expCoordCov {d : ℕ} (i₀ : Fin d) :
    (expCoordMetric i₀).IsLeviCivitaConnection (expCoordCov i₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  refine ⟨?_, ?_⟩
  · rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro p Y Z hY hZ u
    let Y0 : E → E := Y
    let Z0 : E → E := Z
    let u0 : E := u
    have hdY : DifferentiableAt ℝ Y0 p :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hdZ : DifferentiableAt ℝ Z0 p :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hY_i : HasFDerivAt (fun q : E ↦ Y0 q i₀)
        ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp (fderiv ℝ Y0 p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.comp p hdY.hasFDerivAt
    have hZ_i : HasFDerivAt (fun q : E ↦ Z0 q i₀)
        ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp (fderiv ℝ Z0 p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.comp p hdZ.hasFDerivAt
    have hin := hdY.hasFDerivAt.inner ℝ hdZ.hasFDerivAt
    have hexp2 : HasFDerivAt (fun q : E ↦ Real.exp (2 * q i₀))
        ((Real.exp (2 * p i₀) * 2) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
      have h1 : HasFDerivAt (fun q : E ↦ 2 * q i₀)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.const_mul (2 : ℝ)
      simpa [mul_comm, smul_smul] using h1.exp
    have hexp4 : HasFDerivAt (fun q : E ↦ Real.exp (4 * q i₀))
        ((Real.exp (4 * p i₀) * 4) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
      have h1 : HasFDerivAt (fun q : E ↦ 4 * q i₀)
          ((4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.const_mul (4 : ℝ)
      simpa [mul_comm, smul_smul] using h1.exp
    have hprod_i : HasFDerivAt (fun q : E ↦ Y0 q i₀ * Z0 q i₀)
        (Y0 p i₀ • ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp (fderiv ℝ Z0 p)) +
          Z0 p i₀ • ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp (fderiv ℝ Y0 p))) p :=
      hY_i.mul hZ_i
    have htot := (hexp2.mul (hin.sub hprod_i)).sub (hexp4.mul hprod_i)
    have hfun : (fun q : E ↦ expCoordMetric i₀ q (Y q) (Z q)) =
        ((fun q : E ↦ Real.exp (2 * q i₀)) *
            ((fun q : E ↦ inner ℝ (Y0 q) (Z0 q)) - (fun q : E ↦ Y0 q i₀ * Z0 q i₀)) -
          (fun q : E ↦ Real.exp (4 * q i₀)) * (fun q : E ↦ Y0 q i₀ * Z0 q i₀)) :=
      funext fun q ↦ expCoordMetric_apply i₀ q (Y q) (Z q)
    have hmvf : mvfderiv 𝓘(ℝ, E) (fun q : E ↦ expCoordMetric i₀ q (Y q) (Z q)) p u =
        fderiv ℝ (fun q : E ↦ expCoordMetric i₀ q (Y q) (Z q)) p u0 := by
      rw [mvfderiv_eq_fderiv]; rfl
    rw [hmvf, hfun, htot.fderiv]
    let dY : E := fderiv ℝ Y0 p u0
    let dZ : E := fderiv ℝ Z0 p u0
    have hrhs : expCoordMetric i₀ p (expCoordCov i₀ Y p u) (Z p) +
        expCoordMetric i₀ p (Y p) (expCoordCov i₀ Z p u) =
        expCoordBilin i₀ p (dY + expCoordGamma i₀ p u0 (Y0 p)) (Z0 p) +
          expCoordBilin i₀ p (Y0 p) (dZ + expCoordGamma i₀ p u0 (Z0 p)) := by
      change expCoordBilin i₀ p (dY + expCoordGammaCLM i₀ p (Y0 p) u0) (Z0 p) +
          expCoordBilin i₀ p (Y0 p) (dZ + expCoordGammaCLM i₀ p (Z0 p) u0) = _
      rw [expCoordGammaCLM_apply, expCoordGammaCLM_apply]
    rw [hrhs, expCoordBilin_apply, expCoordBilin_apply]
    simp only [Pi.sub_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_eq_mul]
    have hΓi (a : E) : (expCoordGamma i₀ p u0 a) i₀ =
        u0 i₀ * a i₀ + a i₀ * u0 i₀ +
          Real.exp (-2 * p i₀) * (inner ℝ u0 a - u0 i₀ * a i₀) := by
      simp [expCoordGamma]
    have hΓin_left (a b : E) : inner ℝ (expCoordGamma i₀ p u0 a) b =
        u0 i₀ * inner ℝ a b + a i₀ * inner ℝ u0 b +
          Real.exp (-2 * p i₀) * (inner ℝ u0 a - u0 i₀ * a i₀) * b i₀ := by
      rw [expCoordGamma, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, EuclideanSpace.inner_single_left]
      simp
    have hΓin_right (a b : E) : inner ℝ a (expCoordGamma i₀ p u0 b) =
        u0 i₀ * inner ℝ a b + b i₀ * inner ℝ a u0 +
          Real.exp (-2 * p i₀) * (inner ℝ u0 b - u0 i₀ * b i₀) * a i₀ := by
      rw [expCoordGamma, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, EuclideanSpace.inner_single_right]
      simp
    have hexp_cancel : Real.exp (4 * p i₀) * Real.exp (-2 * p i₀) = Real.exp (2 * p i₀) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [dY, dZ, E]
    simp only [PiLp.proj_apply, PiLp.add_apply, inner_add_left, inner_add_right, hΓi, hΓin_left,
      hΓin_right, real_inner_comm u0 (Y0 p)]
    linear_combination
      ((inner ℝ u0 (Y0 p) - u0 i₀ * Y0 p i₀) * Z0 p i₀ +
          Y0 p i₀ * (inner ℝ u0 (Z0 p) - u0 i₀ * Z0 p i₀)) * hexp_cancel
  · rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y p _ _
    rw [VectorField.mlieBracket_eq_lieBracket]
    let X0 : E → E := X
    let Y0 : E → E := Y
    change (fderiv ℝ Y0 p (X0 p) + expCoordGammaCLM i₀ p (Y0 p) (X0 p)) -
      (fderiv ℝ X0 p (Y0 p) + expCoordGammaCLM i₀ p (X0 p) (Y0 p)) =
      fderiv ℝ Y0 p (X0 p) - fderiv ℝ X0 p (Y0 p)
    rw [expCoordGammaCLM_apply, expCoordGammaCLM_apply, expCoordGamma_comm i₀ p (X0 p) (Y0 p)]
    abel

private lemma expCoordMetric_leviCivita_apply {d : ℕ} (i₀ : Fin d)
    {Y : Π p : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p}
    {p : EuclideanSpace ℝ (Fin d)} (hY : MDiffAt (T% Y) p)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    NormedSpace.fromTangentSpace p ((expCoordMetric i₀).leviCivitaConnection Y p u) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ (Y q : EuclideanSpace ℝ (Fin d))) p
        (NormedSpace.fromTangentSpace p u) +
        expCoordGamma i₀ p (NormedSpace.fromTangentSpace p u)
          (NormedSpace.fromTangentSpace p (Y p)) := by
  have hu := (expCoordMetric i₀).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    (isLeviCivitaConnection_expCoordCov i₀) hY u
  rw [hu]
  change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ (Y q : EuclideanSpace ℝ (Fin d))) p
      (NormedSpace.fromTangentSpace p u) +
      expCoordGammaCLM i₀ p (NormedSpace.fromTangentSpace p (Y p))
        (NormedSpace.fromTangentSpace p u) = _
  rw [expCoordGammaCLM_apply]

private lemma isLorentzianMetric_expCoordMetric {d : ℕ} (i₀ : Fin d) :
    IsLorentzianMetric (d - 1) (expCoordMetric i₀) := by
  rw [isLorentzianMetric_iff]
  intro p
  let B := (expCoordMetric i₀ p).toBilinForm
  have hsymm : B.IsSymm := (expCoordMetric i₀).symm p
  have hnd : B.toQuadraticMap.Nondegenerate :=
    ((expCoordMetric i₀).nondegenerate p).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp hsymm)
  have hsum : _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap = d := by
    have hs := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap hnd
    have hfr : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) = d := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d
      rw [finrank_euclideanSpace, Fintype.card_fin]
    exact hs.trans hfr
  let vPos : { j : Fin d // j ≠ i₀ } → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p :=
    fun j ↦ (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.single j.1 (1 : ℝ))
  have hvPos_ortho : B.iIsOrtho vPos := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
    change expCoordMetric i₀ p (vPos j) (vPos k) = 0
    rw [expCoordMetric_apply]
    dsimp only [vPos]
    simp [ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_single_right,
      Ne.symm hne, j.2, k.2]
  have hvPos_pos : ∀ j, 0 < B (vPos j) (vPos j) := fun j ↦ by
    change 0 < expCoordMetric i₀ p (vPos j) (vPos j)
    rw [expCoordMetric_apply]
    dsimp only [vPos]
    simp [ContinuousLinearEquiv.apply_symm_apply, j.2, Real.exp_pos]
  have hpos_ge : d - 1 ≤ _root_.sigPos B.toQuadraticMap := by
    have hc : Fintype.card { j : Fin d // j ≠ i₀ } = d - 1 := by
      simp [ne_eq]
    rw [← hc]
    exact LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho B hvPos_ortho hvPos_pos
  let vNeg : Unit → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p :=
    fun _ ↦ (NormedSpace.fromTangentSpace p).symm (EuclideanSpace.single i₀ (1 : ℝ))
  have hvNeg_ortho : B.iIsOrtho vNeg := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro a b hab
    exact False.elim (hab (Subsingleton.elim a b))
  have hvNeg_neg : ∀ a, B (vNeg a) (vNeg a) < 0 := fun _ ↦ by
    change expCoordMetric i₀ p (vNeg ()) (vNeg ()) < 0
    rw [expCoordMetric_apply]
    dsimp only [vNeg]
    simp [ContinuousLinearEquiv.apply_symm_apply, Real.exp_pos]
  have hneg_ge : 1 ≤ _root_.sigNeg B.toQuadraticMap := by
    simpa using
      LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho B hvNeg_ortho hvNeg_neg
  have hd : 0 < d := i₀.pos
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst]
    change _root_.sigPos B.toQuadraticMap = d - 1; omega
  · rw [ContMDiffNondegenerateMetric.signature_snd]
    change _root_.sigNeg B.toQuadraticMap = 1; omega

private lemma hasFDerivAt_exp_neg_two_coord {d : ℕ} (i₀ : Fin d)
    (p : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀))
      ((Real.exp (-2 * p i₀) * (-2)) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ -2 * q i₀)
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i₀) p := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt.const_mul (-2 : ℝ)
  simpa [mul_comm, smul_smul] using h1.exp

private lemma expCoordMetric_ξ_right {d : ℕ} (i₀ : Fin d)
    (p : EuclideanSpace ℝ (Fin d))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p) :
    expCoordMetric i₀ p u
        ((NormedSpace.fromTangentSpace p).symm
          (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ))) =
      -(Real.exp (2 * p i₀) * (NormedSpace.fromTangentSpace p u) i₀) := by
  let u₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace p u
  rw [expCoordMetric_apply]
  change Real.exp (2 * p i₀) *
      (inner ℝ u₀ (NormedSpace.fromTangentSpace p _) -
        u₀ i₀ * (NormedSpace.fromTangentSpace p _) i₀) -
      Real.exp (4 * p i₀) * (u₀ i₀ * (NormedSpace.fromTangentSpace p _) i₀) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have hin : inner ℝ u₀ (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) =
      u₀ i₀ * Real.exp (-2 * p i₀) := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
  have hi : (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ) :
      EuclideanSpace ℝ (Fin d)) i₀ = Real.exp (-2 * p i₀) := by simp
  have hexp : Real.exp (4 * p i₀) * Real.exp (-2 * p i₀) = Real.exp (2 * p i₀) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hin, hi]
  linear_combination -(u₀ i₀) * hexp

private def expCoordLCSAux {d : ℕ} (i₀ : Fin d) :
    LorentzianConcircularStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) where
  g := expCoordMetric i₀
  isLorentzian := by
    simpa [finrank_euclideanSpace] using isLorentzianMetric_expCoordMetric i₀
  ξ p := (NormedSpace.fromTangentSpace p).symm
    (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ))
  contMDiff_ξ :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun p : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ))).2
      ((Real.contDiff_exp.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff)).smul contDiff_const)
  g_ξ_ξ p := by
    rw [expCoordMetric_ξ_right, ContinuousLinearEquiv.apply_symm_apply]
    have hi : (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)) i₀ = Real.exp (-2 * p i₀) := by simp
    have hexp : Real.exp (2 * p i₀) * Real.exp (-2 * p i₀) = 1 := by
      rw [← Real.exp_add]; simp
    rw [hi, hexp]
  α p := Real.exp (-2 * p i₀)
  contMDiff_α :=
    (Real.contDiff_exp.comp (contDiff_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff)).contMDiff
  α_ne_zero p := (Real.exp_pos _).ne'
  leviCivita_ξ p u := by
    let ξ₀ : Π q : EuclideanSpace ℝ (Fin d), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) q :=
      fun q ↦ (NormedSpace.fromTangentSpace q).symm
        (Real.exp (-2 * q i₀) • EuclideanSpace.single i₀ (1 : ℝ))
    have hξ_cd : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-2 * q i₀) • EuclideanSpace.single i₀ (1 : ℝ)) :=
      (Real.contDiff_exp.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff)).smul contDiff_const
    have hξ_md : MDiffAt (T% ξ₀) p :=
      ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
        (V := fun q : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-2 * q i₀) • EuclideanSpace.single i₀ (1 : ℝ))).2 hξ_cd).mdifferentiableAt
        (by simp)
    apply (NormedSpace.fromTangentSpace p).injective
    rw [expCoordMetric_leviCivita_apply i₀ hξ_md u]
    have hfd : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin d) ↦
          Real.exp (-2 * q i₀) • EuclideanSpace.single i₀ (1 : ℝ))
        (((Real.exp (-2 * p i₀) * (-2)) • EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight
          (EuclideanSpace.single i₀ (1 : ℝ))) p := by
      simpa [mul_comm, smul_smul] using
        (hasFDerivAt_exp_neg_two_coord i₀ p).smul_const (EuclideanSpace.single i₀ (1 : ℝ))
    let u₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace p u
    change fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-2 * q i₀) • EuclideanSpace.single i₀ (1 : ℝ)) p u₀ +
        expCoordGamma i₀ p u₀ (NormedSpace.fromTangentSpace p (ξ₀ p)) =
      NormedSpace.fromTangentSpace p
        (Real.exp (-2 * p i₀) • (u + expCoordMetric i₀ p u (ξ₀ p) • ξ₀ p))
    rw [hfd.fderiv, expCoordMetric_ξ_right, map_smul, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    have hin : inner ℝ u₀ (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) =
        u₀ i₀ * Real.exp (-2 * p i₀) := by
      rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp [mul_comm]
    have hexp1 : Real.exp (2 * p i₀) * Real.exp (-2 * p i₀) = 1 := by
      rw [← Real.exp_add]; simp
    change (((Real.exp (-2 * p i₀) * (-2)) • EuclideanSpace.proj (𝕜 := ℝ) i₀).smulRight
        (EuclideanSpace.single i₀ (1 : ℝ))) u₀ +
      expCoordGamma i₀ p u₀ (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) =
      Real.exp (-2 * p i₀) • (u₀ + (-(Real.exp (2 * p i₀) * u₀ i₀)) •
        (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)))
    ext j
    simp only [expCoordGamma, ContinuousLinearMap.smulRight_apply, smul_apply,
      PiLp.proj_apply, hin, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul]
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, mul_one]
      linear_combination (u₀ j * Real.exp (-2 * p j)) * hexp1
    · simp only [hj, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  mvfderiv_α p u := by
    let u₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.fromTangentSpace p u
    let ξp : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p :=
      (NormedSpace.fromTangentSpace p).symm
        (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ))
    have hmv1 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p u =
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p u₀ := by
      rw [mvfderiv_eq_fderiv]; rfl
    have hmv2 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p ξp =
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p
          (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) := by
      rw [mvfderiv_eq_fderiv]; simp [ξp]
    change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p u =
      -(mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
          (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p ξp) *
        expCoordMetric i₀ p u ξp
    rw [hmv1, hmv2, (hasFDerivAt_exp_neg_two_coord i₀ p).fderiv, expCoordMetric_ξ_right]
    have hpr : EuclideanSpace.proj (𝕜 := ℝ) i₀
        (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) = Real.exp (-2 * p i₀) := by
      simp
    have hpu : EuclideanSpace.proj (𝕜 := ℝ) i₀ u₀ = u₀ i₀ := rfl
    have hexp1 : Real.exp (-2 * p i₀) * Real.exp (2 * p i₀) = 1 := by
      rw [← Real.exp_add]; simp
    rw [smul_apply, smul_apply, hpr, hpu, smul_eq_mul, smul_eq_mul]
    linear_combination (2 * Real.exp (-2 * p i₀) * u₀ i₀) * hexp1

private lemma expCoordLCSAux_ρ {d : ℕ} (i₀ : Fin d) (p : EuclideanSpace ℝ (Fin d)) :
    (expCoordLCSAux i₀).ρ p = 2 * Real.exp (-4 * p i₀) := by
  rw [LorentzianConcircularStructure.ρ_def]
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p
      ((expCoordLCSAux i₀).ξ p) =
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p
        (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) := by
    rw [mvfderiv_eq_fderiv]; simp [expCoordLCSAux]
  have hpr : EuclideanSpace.proj (𝕜 := ℝ) i₀
      (Real.exp (-2 * p i₀) • EuclideanSpace.single i₀ (1 : ℝ)) = Real.exp (-2 * p i₀) := by
    simp
  have hexp : Real.exp (-2 * p i₀) * Real.exp (-2 * p i₀) = Real.exp (-4 * p i₀) := by
    rw [← Real.exp_add]; congr 1; ring
  change -(mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun q : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-2 * q i₀)) p
      ((expCoordLCSAux i₀).ξ p)) = 2 * Real.exp (-4 * p i₀)
  rw [hmv, (hasFDerivAt_exp_neg_two_coord i₀ p).fderiv, smul_apply, hpr, smul_eq_mul]
  linarith

end ExpCoordModel

/-! ### 2. Punctured `ℝ⁵` / `ℝ³` `(LCS)_5` Submanifold Example and Ricci Erratum Disproof -/

section PuncturedExample

/-- Punctured `5`-dimensional Euclidean open submanifold
`M̃ = {(x, y, z, u, v) ∈ ℝ⁵ : (x, y, z, u, v) ≠ 0}`. -/
def exampleAmbientOpens : Opens (EuclideanSpace ℝ (Fin 5)) :=
  ⟨{p | p ≠ 0}, isOpen_ne⟩

/-- Punctured `3`-dimensional Euclidean open submanifold
`M = {(x, y, z) ∈ ℝ³ : (x, y, z) ≠ 0}`. -/
def exampleSubmanifoldOpens : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{q | q ≠ 0}, isOpen_ne⟩

/-- Connectedness of the `5`-dimensional punctured manifold `exampleAmbientOpens`. -/
instance instConnectedSpaceExampleAmbientOpens : ConnectedSpace exampleAmbientOpens := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 5)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank hr (0 : EuclideanSpace ℝ (Fin 5)))

/-- Connectedness of the `3`-dimensional punctured manifold `exampleSubmanifoldOpens`. -/
instance instConnectedSpaceExampleSubmanifoldOpens : ConnectedSpace exampleSubmanifoldOpens := by
  have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  exact isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank hr (0 : EuclideanSpace ℝ (Fin 3)))

private def ambientSpaceLCS :
    LorentzianConcircularStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)) :=
  expCoordLCSAux (2 : Fin 5)

private def submanifoldSpaceLCS :
    LorentzianConcircularStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  expCoordLCSAux (2 : Fin 3)

/-- The smooth `(LCS)_5` structure on `ℝ⁵ \ {0}` with `e₁ = e^{-z} ∂_x`, `e₂ = e^{-z} ∂_y`,
`e₃ = ξ = e^{-2z} ∂_z`, `e₄ = e^{-z} ∂_u`, `e₅ = e^{-z} ∂_v`, `α = e^{-2z}`, and `ρ = 2 e^{-4z}`. -/
def exampleAmbientLCS :
    LorentzianConcircularStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) exampleAmbientOpens :=
  restrictOpenLCS ambientSpaceLCS exampleAmbientOpens

/-- The induced smooth `(LCS)_3` structure on `ℝ³ \ {0}`. -/
def exampleSubmanifoldLCS :
    LorentzianConcircularStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) exampleSubmanifoldOpens :=
  restrictOpenLCS submanifoldSpaceLCS exampleSubmanifoldOpens

/-- Concircular factor `α(x, y, z, u, v) = exp (-2 z)` on `exampleAmbientLCS`. -/
@[simp]
theorem exampleAmbientLCS_α (p : exampleAmbientOpens) :
    exampleAmbientLCS.α p = Real.exp (-2 * p.1 2) := by rfl

/-- Auxiliary scalar `ρ(x, y, z, u, v) = 2 exp (-4 z)` on `exampleAmbientLCS`. -/
@[simp]
theorem exampleAmbientLCS_ρ (p : exampleAmbientOpens) :
    exampleAmbientLCS.ρ p = 2 * Real.exp (-4 * p.1 2) := by
  unfold exampleAmbientLCS
  rw [restrictOpenLCS_ρ]
  exact expCoordLCSAux_ρ (2 : Fin 5) p.1

/-- The global pseudo-orthonormal frame `{e₀, e₁, e₂, e₃, e₄}` (indexing `1..5` as `0..4`, with
timelike Reeb vector `e₂ = ξ = e^{-2z} ∂_z` and spacelike vectors `e_i = e^{-z} ∂_{x_i}` for
`i ≠ 2`) on `exampleAmbientOpens`. -/
def exampleFrame (i : Fin 5) (p : exampleAmbientOpens) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
  (openModelEquiv exampleAmbientOpens p).symm
    ((if i = 2 then Real.exp (-2 * p.1 2) else Real.exp (-p.1 2)) •
      EuclideanSpace.single i (1 : ℝ))

private lemma openModelEquiv_exampleFrame (i : Fin 5) (p : exampleAmbientOpens) :
    openModelEquiv exampleAmbientOpens p (exampleFrame i p) =
      (if i = 2 then Real.exp (-2 * p.1 2) else Real.exp (-p.1 2)) •
        EuclideanSpace.single i (1 : ℝ) :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- Smoothness of each frame vector field `exampleFrame i` on `exampleAmbientOpens`. -/
theorem contMDiff_exampleFrame (i : Fin 5) : CMDiff ∞ (T% (exampleFrame i)) := by
  let V : Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
    fun q ↦ (NormedSpace.fromTangentSpace q).symm
      ((if i = 2 then Real.exp (-2 * q 2) else Real.exp (-q 2)) • EuclideanSpace.single i (1 : ℝ))
  have hV_cd : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 5) ↦
      (if i = 2 then Real.exp (-2 * q 2) else Real.exp (-q 2)) •
        EuclideanSpace.single i (1 : ℝ)) := by
    by_cases hi : i = 2
    · simp only [hi, ↓reduceIte]
      exact (Real.contDiff_exp.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff)).smul contDiff_const
    · simp only [hi, ↓reduceIte]
      exact (Real.contDiff_exp.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.neg).smul contDiff_const
  have hV : CMDiff ∞ (T% V) :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun q : EuclideanSpace ℝ (Fin 5) ↦
        (if i = 2 then Real.exp (-2 * q 2) else Real.exp (-q 2)) •
          EuclideanSpace.single i (1 : ℝ))).2 hV_cd
  have heq : exampleFrame i = mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Subtype.val V := by
    funext p
    apply (openModelEquiv exampleAmbientOpens p).injective
    have hm :=
      (ambientSpaceLCS.g.isLocalIsometry_subtype_val exampleAmbientOpens).mfderiv_apply_mpullback
        V p
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
    have hm' := congrArg (NormedSpace.fromTangentSpace p.1) hm
    rw [openModelEquiv_exampleFrame]
    exact hm'.symm.trans (ContinuousLinearEquiv.apply_symm_apply _ _)
  rw [heq]
  exact hV.mpullback_vectorField contMDiff_subtype_val
    (ambientSpaceLCS.g.isLocalIsometry_subtype_val exampleAmbientOpens).isInvertible_mfderiv le_rfl

/-- The third frame vector `exampleFrame 2` coincides with `exampleAmbientLCS.ξ`. -/
theorem exampleFrame_two_eq_ξ (p : exampleAmbientOpens) :
    exampleFrame 2 p = exampleAmbientLCS.ξ p := by
  apply (openModelEquiv exampleAmbientOpens p).injective
  rw [openModelEquiv_exampleFrame]
  unfold openModelEquiv exampleAmbientLCS
  rw [ContinuousLinearEquiv.trans_apply, restrictOpenLCS_ξ_openEquiv]
  simp [ambientSpaceLCS, expCoordLCSAux]

/-- Pseudo-orthonormal Gram table of `exampleFrame` on `exampleAmbientLCS`:
`g̃(e_i, e_j) = -1` if `i = j = 2`, `1` if `i = j ≠ 2`, and `0` if `i ≠ j`. -/
theorem exampleAmbientLCS_g_frame (p : exampleAmbientOpens) (i j : Fin 5) :
    exampleAmbientLCS.g p (exampleFrame i p) (exampleFrame j p) =
      if i = j then (if i = 2 then -1 else 1) else 0 := by
  unfold exampleAmbientLCS
  rw [restrictOpenLCS_g, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
  change expCoordMetric (2 : Fin 5) p.1 (tangentSpaceOpenEquiv p (exampleFrame i p))
    (tangentSpaceOpenEquiv p (exampleFrame j p)) = _
  rw [expCoordMetric_apply]
  change Real.exp (2 * p.1 2) *
      (inner ℝ (openModelEquiv exampleAmbientOpens p (exampleFrame i p))
          (openModelEquiv exampleAmbientOpens p (exampleFrame j p)) -
        (openModelEquiv exampleAmbientOpens p (exampleFrame i p)) 2 *
          (openModelEquiv exampleAmbientOpens p (exampleFrame j p)) 2) -
      Real.exp (4 * p.1 2) * ((openModelEquiv exampleAmbientOpens p (exampleFrame i p)) 2 *
        (openModelEquiv exampleAmbientOpens p (exampleFrame j p)) 2) = _
  rw [openModelEquiv_exampleFrame, openModelEquiv_exampleFrame]
  have hexp2 : Real.exp (2 * p.1 2) * (Real.exp (-p.1 2) * Real.exp (-p.1 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show 2 * p.1 2 + (-p.1 2 + -p.1 2) = 0 by ring,
      Real.exp_zero]
  have hexp4 : Real.exp (4 * p.1 2) * (Real.exp (-2 * p.1 2) * Real.exp (-2 * p.1 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show 4 * p.1 2 + (-2 * p.1 2 + -2 * p.1 2) = 0 by ring,
      Real.exp_zero]
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 2
    · subst hi
      simp only [↓reduceIte, PiLp.smul_apply, PiLp.single_apply, conj_trivial, smul_eq_mul,
        mul_one, sub_self, mul_zero, zero_sub]
      linarith [hexp4]
    · simp only [hi, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply, Ne.symm hi, conj_trivial,
        smul_eq_mul, mul_one, mul_zero, sub_zero]
      exact hexp2
  · by_cases hi : (2 : Fin 5) = i
    · subst hi
      simp only [hij, Ne.symm hij, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply, map_zero,
        smul_eq_mul, mul_zero, sub_self]
    · simp only [hij, Ne.symm hij, hi, ↓reduceIte, PiLp.smul_apply, PiLp.single_apply, map_zero,
        smul_eq_mul, mul_zero, zero_mul, sub_self]

/-- Explicit Levi-Civita connection table on `exampleFrame`:
`∇̃_{e_i} e_i = e^{-2z} e_2` and `∇̃_{e_i} e_2 = e^{-2z} e_i` for `i ≠ 2`, and `0` for all other
pairs `(i, j)`. -/
theorem exampleAmbientLCS_leviCivita_frame (p : exampleAmbientOpens) (i j : Fin 5) :
    exampleAmbientLCS.g.leviCivitaConnection (exampleFrame j) p (exampleFrame i p) =
      if i ≠ 2 ∧ j = i then Real.exp (-2 * p.1 2) • exampleFrame 2 p
      else if i ≠ 2 ∧ j = 2 then Real.exp (-2 * p.1 2) • exampleFrame i p
      else 0 := by
  let V₀ : Fin 5 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) := fun k q ↦
    (if k = 2 then Real.exp (-2 * q 2) else Real.exp (-q 2)) • EuclideanSpace.single k (1 : ℝ)
  let V : Fin 5 → Π q : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) q :=
    fun k q ↦ (NormedSpace.fromTangentSpace q).symm (V₀ k q)
  have hV_cd (k : Fin 5) : ContDiff ℝ ∞ (V₀ k) := by
    by_cases hk : k = 2 <;> simp only [V₀, hk, ↓reduceIte]
    · exact (Real.contDiff_exp.comp (contDiff_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff)).smul contDiff_const
    · exact (Real.contDiff_exp.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).contDiff.neg).smul contDiff_const
  have hV_md (k : Fin 5) : MDiffAt (T% (V k)) p.1 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := V₀ k)).2
      (hV_cd k)).mdifferentiableAt (by simp)
  have heq_pb (k : Fin 5) : exampleFrame k = mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Subtype.val (V k) := by
    funext q; apply (openModelEquiv exampleAmbientOpens q).injective
    have hm := (ambientSpaceLCS.g.isLocalIsometry_subtype_val
      exampleAmbientOpens).mfderiv_apply_mpullback (V k) q
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
    rw [openModelEquiv_exampleFrame]
    exact (congrArg (NormedSpace.fromTangentSpace q.1) hm).symm.trans
      (ContinuousLinearEquiv.apply_symm_apply _ _)
  apply (openModelEquiv exampleAmbientOpens p).injective
  have hlc :=
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      ambientSpaceLCS.g exampleAmbientLCS.g.isLeviCivitaConnection_leviCivitaConnection
      ambientSpaceLCS.g.isLeviCivitaConnection_leviCivitaConnection (hV_md j) (exampleFrame i p)
  have hlc' : openModelEquiv exampleAmbientOpens p
      (exampleAmbientLCS.g.leviCivitaConnection (exampleFrame j) p (exampleFrame i p)) =
      NormedSpace.fromTangentSpace p.1 ((expCoordMetric (2 : Fin 5)).leviCivitaConnection (V j) p.1
        (tangentSpaceOpenEquiv p (exampleFrame i p))) := by
    unfold openModelEquiv; rw [ContinuousLinearEquiv.trans_apply, heq_pb j, hlc]; rfl
  rw [hlc', expCoordMetric_leviCivita_apply (2 : Fin 5) (hV_md j)]
  change fderiv ℝ (V₀ j) p.1 (openModelEquiv exampleAmbientOpens p (exampleFrame i p)) +
    expCoordGamma (2 : Fin 5) p.1 (openModelEquiv exampleAmbientOpens p (exampleFrame i p))
      (V₀ j p.1) = _
  rw [openModelEquiv_exampleFrame]
  have hfd_2 : fderiv ℝ (V₀ 2) p.1 =
      (((Real.exp (-2 * p.1 2) * (-2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
        (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))) := by
    have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 5) ↦ -2 * q 2)
        ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)) p.1 := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).hasFDerivAt.const_mul (-2 : ℝ)
    have h2 : HasFDerivAt (V₀ 2)
        (((Real.exp (-2 * p.1 2) * (-2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
          (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))) p.1 := by
      simpa [V₀, mul_comm, smul_smul] using
        (h1.exp).smul_const (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))
    exact h2.fderiv
  have hfd_ne (k : Fin 5) (hk : k ≠ 2) : fderiv ℝ (V₀ k) p.1 =
      (((-Real.exp (-p.1 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
        (EuclideanSpace.single k (1 : ℝ))) := by
    have hsub : V₀ k = fun q : EuclideanSpace ℝ (Fin 5) ↦
        Real.exp (-q 2) • EuclideanSpace.single k (1 : ℝ) := by funext q; simp [V₀, hk]
    have h2 : HasFDerivAt (V₀ k)
        (((-Real.exp (-p.1 2)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).smulRight
          (EuclideanSpace.single k (1 : ℝ))) p.1 := by
      rw [hsub]
      simpa [smul_smul] using
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).hasFDerivAt.neg.exp).smul_const
          (EuclideanSpace.single k (1 : ℝ))
    exact h2.fderiv
  have hexp_sq : Real.exp (-p.1 2) * Real.exp (-p.1 2) = Real.exp (-2 * p.1 2) := by
    rw [← Real.exp_add]; congr 1; ring
  by_cases hi : i = 2
  · subst hi
    by_cases hj : j = 2
    · subst hj
      rw [hfd_2]
      dsimp only [V₀, expCoordGamma]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, map_zero,
        ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply,
        PiLp.smul_apply, PiLp.single_apply, real_inner_smul_right,
        EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, mul_one]
      module
    · rw [hfd_ne j hj]
      dsimp only [V₀, expCoordGamma]
      simp only [ne_eq, not_true_eq_false, false_and, hj, Ne.symm hj, ↓reduceIte, map_zero,
        ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply,
        PiLp.smul_apply, PiLp.single_apply, real_inner_smul_right,
        EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul, mul_one]
      module
  · by_cases hj : j = 2
    · subst hj
      rw [hfd_2]
      dsimp only [V₀, expCoordGamma]
      simp only [ne_eq, hi, not_false_eq_true, Ne.symm hi, true_and, ↓reduceIte, map_smul,
        openModelEquiv_exampleFrame, ContinuousLinearMap.smulRight_apply, smul_apply,
        PiLp.proj_apply, PiLp.smul_apply, PiLp.single_apply,
        real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul,
        mul_one]
      module
    · rw [hfd_ne j hj]
      dsimp only [V₀, expCoordGamma]
      by_cases hij : j = i
      · subst hij
        simp only [ne_eq, hi, not_false_eq_true, and_self, ↓reduceIte, map_smul,
          openModelEquiv_exampleFrame, ContinuousLinearMap.smulRight_apply, smul_apply,
          PiLp.proj_apply, PiLp.smul_apply, PiLp.single_apply, Ne.symm hi,
          real_inner_smul_right, EuclideanSpace.inner_single_right,
          conj_trivial, smul_eq_mul, mul_one, one_mul, hexp_sq]
        module
      · simp only [ne_eq, hi, not_false_eq_true, hij, hj, and_false, ↓reduceIte, map_zero,
          ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.proj_apply,
          PiLp.smul_apply, PiLp.single_apply, Ne.symm hi, Ne.symm hj,
          real_inner_smul_right, EuclideanSpace.inner_single_right,
          smul_eq_mul, mul_zero]
        module

/-- Explicit quarter-symmetric metric connection table on `exampleFrame`:
`∇̄̃_{e_i} e_i = (e^{-2z} - 1) • e_2` and `∇̄̃_{e_i} e_2 = (e^{-2z} - 1) • e_i` for `i ≠ 2`, and `0`
for all other pairs `(i, j)`. -/
theorem exampleAmbientLCS_qsmcConnection_frame (p : exampleAmbientOpens) (i j : Fin 5) :
    exampleAmbientLCS.qsmcConnection (exampleFrame j) p (exampleFrame i p) =
      if i ≠ 2 ∧ j = i then (Real.exp (-2 * p.1 2) - 1) • exampleFrame 2 p
      else if i ≠ 2 ∧ j = 2 then (Real.exp (-2 * p.1 2) - 1) • exampleFrame i p
      else 0 := by
  rw [exampleAmbientLCS.qsmcConnection_apply, exampleAmbientLCS_leviCivita_frame,
    LorentzianConcircularStructure.η_apply, ← exampleFrame_two_eq_ξ,
    exampleAmbientLCS.g_φ_eq_add, LorentzianConcircularStructure.φ_apply,
    LorentzianConcircularStructure.η_apply, LorentzianConcircularStructure.η_apply,
    ← exampleFrame_two_eq_ξ, exampleAmbientLCS_g_frame, exampleAmbientLCS_g_frame,
    exampleAmbientLCS_g_frame]
  fin_cases i <;> fin_cases j <;> simp <;> module

/-- Coordinate expansion `g̃(X, Y) = x₀ y₀ + x₁ y₁ - x₂ y₂ + x₃ y₃ + x₄ y₄` for linear combinations
`X = ∑_i x_i e_i` and `Y = ∑_j y_j e_j` of `exampleFrame`. -/
theorem exampleAmbientLCS_g_sum_frame (p : exampleAmbientOpens) (x y : Fin 5 → ℝ) :
    exampleAmbientLCS.g p (∑ i : Fin 5, x i • exampleFrame i p)
        (∑ j : Fin 5, y j • exampleFrame j p) =
      x 0 * y 0 + x 1 * y 1 - x 2 * y 2 + x 3 * y 3 + x 4 * y 4 := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, exampleAmbientLCS_g_frame]
  norm_num; ring

private lemma cov_const_smul_frame
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) : exampleAmbientOpens → Type _))
    (p : exampleAmbientOpens) (c : ℝ) (j : Fin 5) :
    cov (fun q ↦ c • exampleFrame j q) p = c • cov (exampleFrame j) p := by
  have heq : (fun q ↦ c • exampleFrame j q) =
      ((fun _ : exampleAmbientOpens ↦ c) • exampleFrame j) := rfl
  rw [heq, cov.isCovariantDerivativeOnUniv.leibniz
    ((contMDiff_exampleFrame j).mdifferentiable (by simp) p)
    ((contMDiff_const (n := ∞)).mdifferentiable (by simp) p) (mem_univ p)]
  ext u; simp [mvfderiv_const]

private lemma cov_sum_frame
    (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) : exampleAmbientOpens → Type _))
    (p : exampleAmbientOpens) (y : Fin 5 → ℝ)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :
    cov (fun q ↦ ∑ j : Fin 5, y j • exampleFrame j q) p u =
      ∑ j : Fin 5, y j • cov (exampleFrame j) p u := by
  have hsum : (fun q ↦ ∑ j : Fin 5, y j • exampleFrame j q) =
      ((fun q ↦ y 0 • exampleFrame 0 q) + (fun q ↦ y 1 • exampleFrame 1 q) +
        (fun q ↦ y 2 • exampleFrame 2 q) + (fun q ↦ y 3 • exampleFrame 3 q) +
        (fun q ↦ y 4 • exampleFrame 4 q)) := by
    funext q; rw [Fin.sum_univ_five]; simp [Pi.add_apply, add_assoc]
  have hsm (k : Fin 5) : CMDiff ∞ (T% (fun q ↦ y k • exampleFrame k q)) :=
    (contMDiff_const (n := ∞)).smul_section (contMDiff_exampleFrame k)
  have h01 := (hsm 0).add_section (hsm 1)
  have h012 := h01.add_section (hsm 2)
  have h0123 := h012.add_section (hsm 3)
  rw [hsum,
    cov.isCovariantDerivativeOnUniv.add (h0123.mdifferentiable (by simp) p)
      ((hsm 4).mdifferentiable (by simp) p) (mem_univ p),
    cov.isCovariantDerivativeOnUniv.add (h012.mdifferentiable (by simp) p)
      ((hsm 3).mdifferentiable (by simp) p) (mem_univ p),
    cov.isCovariantDerivativeOnUniv.add (h01.mdifferentiable (by simp) p)
      ((hsm 2).mdifferentiable (by simp) p) (mem_univ p),
    cov.isCovariantDerivativeOnUniv.add ((hsm 0).mdifferentiable (by simp) p)
      ((hsm 1).mdifferentiable (by simp) p) (mem_univ p),
    Fin.sum_univ_five]
  simp only [add_apply, cov_const_smul_frame, smul_apply]

/-- Coordinate expansion of the Levi-Civita connection `∇̃_X Y` for constant-coefficient frame
combinations `X = ∑_i x_i e_i` and `Y = ∑_j y_j e_j` on `exampleAmbientLCS`. -/
theorem exampleAmbientLCS_leviCivita_sum_frame (p : exampleAmbientOpens) (x y : Fin 5 → ℝ) :
    exampleAmbientLCS.g.leviCivitaConnection (fun q ↦ ∑ j : Fin 5, y j • exampleFrame j q) p
        (∑ i : Fin 5, x i • exampleFrame i p) =
      Real.exp (-2 * p.1 2) •
        ((x 0 * y 2) • exampleFrame 0 p + (x 1 * y 2) • exampleFrame 1 p +
          (x 0 * y 0 + x 1 * y 1 + x 3 * y 3 + x 4 * y 4) • exampleFrame 2 p +
          (x 3 * y 2) • exampleFrame 3 p + (x 4 * y 2) • exampleFrame 4 p) := by
  rw [cov_sum_frame, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [map_add, map_smul, exampleAmbientLCS_leviCivita_frame]
  norm_num; module

/-- Coordinate expansion of the quarter-symmetric metric connection `∇̄̃_X Y` for
constant-coefficient frame combinations `X = ∑_i x_i e_i` and `Y = ∑_j y_j e_j` on
`exampleAmbientLCS`. -/
theorem exampleAmbientLCS_qsmcConnection_sum_frame (p : exampleAmbientOpens) (x y : Fin 5 → ℝ) :
    exampleAmbientLCS.qsmcConnection (fun q ↦ ∑ j : Fin 5, y j • exampleFrame j q) p
        (∑ i : Fin 5, x i • exampleFrame i p) =
      Real.exp (-2 * p.1 2) •
        ((x 0 * y 2) • exampleFrame 0 p + (x 1 * y 2) • exampleFrame 1 p +
          (x 0 * y 0 + x 1 * y 1 + x 3 * y 3 + x 4 * y 4) • exampleFrame 2 p +
          (x 3 * y 2) • exampleFrame 3 p + (x 4 * y 2) • exampleFrame 4 p) -
        y 2 • (x 0 • exampleFrame 0 p + x 1 • exampleFrame 1 p +
          x 3 • exampleFrame 3 p + x 4 • exampleFrame 4 p) -
        (x 0 * y 0 + x 1 * y 1 + x 3 * y 3 + x 4 * y 4) • exampleFrame 2 p := by
  rw [cov_sum_frame, Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [map_add, map_smul, exampleAmbientLCS_qsmcConnection_frame]
  norm_num; module

private def exampleLinearInclusion : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 5) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 5) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 5) 1)

private lemma exampleLinearInclusion_apply (q : EuclideanSpace ℝ (Fin 3)) (k : Fin 5) :
    exampleLinearInclusion q k = if h : k.1 < 3 then q ⟨k.1, h⟩ else 0 := by
  fin_cases k <;> simp [exampleLinearInclusion]

private lemma exampleLinearInclusion_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) :
    exampleLinearInclusion q ≠ 0 := by
  intro h0; apply hq; ext i; fin_cases i
  · simpa [exampleLinearInclusion_apply] using congrArg (fun v ↦ v 0) h0
  · simpa [exampleLinearInclusion_apply] using congrArg (fun v ↦ v 1) h0
  · simpa [exampleLinearInclusion_apply] using congrArg (fun v ↦ v 2) h0

/-- Smooth isometric inclusion `f(x, y, z) = (x, y, z, 0, 0)` from `ℝ³ \ {0}` into `ℝ⁵ \ {0}`. -/
def exampleImmersion :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), exampleSubmanifoldOpens;
      𝓘(ℝ, EuclideanSpace ℝ (Fin 5)), exampleAmbientOpens⟯ :=
  ⟨fun q ↦ ⟨exampleLinearInclusion q.1, exampleLinearInclusion_ne_zero q.2⟩,
    (TauCeti.ContMDiff.subtypeVal_comp_iff exampleAmbientOpens _).mp
      (exampleLinearInclusion.contDiff.contMDiff.comp contMDiff_subtype_val)⟩

private lemma exampleImmersion_coe (q : exampleSubmanifoldOpens) :
    (exampleImmersion q).1 = exampleLinearInclusion q.1 := rfl

private lemma mfderiv_exampleImmersion (q : exampleSubmanifoldOpens)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :
    openModelEquiv exampleAmbientOpens (exampleImmersion q)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          exampleImmersion q u) =
      exampleLinearInclusion (openModelEquiv exampleSubmanifoldOpens q u) := by
  have hcomp : Subtype.val ∘ (exampleImmersion : exampleSubmanifoldOpens → exampleAmbientOpens) =
      exampleLinearInclusion ∘ Subtype.val := by rfl
  have hsub₅ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      (Subtype.val : exampleAmbientOpens → EuclideanSpace ℝ (Fin 5)) (exampleImmersion q) :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))) (n := ∞)
      (U := exampleAmbientOpens)) (exampleImmersion q)).mdifferentiableAt (by simp)
  have hsub₃ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Subtype.val : exampleSubmanifoldOpens → EuclideanSpace ℝ (Fin 3)) q :=
    ((contMDiff_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)
      (U := exampleSubmanifoldOpens)) q).mdifferentiableAt (by simp)
  have hm := mfderiv_comp_apply q hsub₅ (exampleImmersion.contMDiff.mdifferentiable (by simp) q) u
  have hm' := mfderiv_comp_apply q
    ((exampleLinearInclusion.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp) q.1) hsub₃ u
  have hlin : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      exampleLinearInclusion q.1 = exampleLinearInclusion := by
    ext v
    simp only [mfderiv_eq_fderiv, exampleLinearInclusion.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    rfl
  rw [← hcomp] at hm'
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, hlin] at hm'
  unfold openModelEquiv; simp only [ContinuousLinearEquiv.trans_apply]
  exact congrArg (NormedSpace.fromTangentSpace (exampleImmersion q).1) (hm.symm.trans hm')

/-- `exampleImmersion` is a pseudo-isometric immersion from `exampleSubmanifoldLCS.g` into
`exampleAmbientLCS.g`. -/
theorem example_isPseudoIsometricImmersion :
    IsPseudoIsometricImmersion exampleSubmanifoldLCS.g exampleAmbientLCS.g exampleImmersion := by
  rw [isPseudoIsometricImmersion_def]; intro q u v
  unfold exampleAmbientLCS exampleSubmanifoldLCS
  rw [restrictOpenLCS_g, restrictOpenLCS_g,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
  change expCoordMetric (2 : Fin 5) (exampleImmersion q).1 _ _ = expCoordMetric (2 : Fin 3) q.1 _ _
  rw [expCoordMetric_apply, expCoordMetric_apply]
  set a : EuclideanSpace ℝ (Fin 3) := openModelEquiv exampleSubmanifoldOpens q u
  set b : EuclideanSpace ℝ (Fin 3) := openModelEquiv exampleSubmanifoldOpens q v
  have hua : NormedSpace.fromTangentSpace (exampleImmersion q).1
      (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q u)) =
      exampleLinearInclusion a := mfderiv_exampleImmersion q u
  have hvb : NormedSpace.fromTangentSpace (exampleImmersion q).1
      (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q v)) =
      exampleLinearInclusion b := mfderiv_exampleImmersion q v
  change Real.exp (2 * (exampleImmersion q).1 2) *
      (inner ℝ (NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q u)))
          (NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q v))) -
        (NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q u))) 2 *
        (NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q v))) 2) -
      Real.exp (4 * (exampleImmersion q).1 2) *
        ((NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q u))) 2 *
        (NormedSpace.fromTangentSpace (exampleImmersion q).1
          (tangentSpaceOpenEquiv (exampleImmersion q) (mfderiv _ _ exampleImmersion q v))) 2) =
    Real.exp (2 * q.1 2) * (inner ℝ a b - a 2 * b 2) - Real.exp (4 * q.1 2) * (a 2 * b 2)
  rw [hua, hvb]
  have hq2 : (exampleImmersion q).1 2 = q.1 2 := by
    rw [exampleImmersion_coe]; simp [exampleLinearInclusion_apply]
  have ha2 : exampleLinearInclusion a 2 = a 2 := by simp [exampleLinearInclusion_apply]
  have hb2 : exampleLinearInclusion b 2 = b 2 := by simp [exampleLinearInclusion_apply]
  have hin : inner ℝ (exampleLinearInclusion a) (exampleLinearInclusion b) = inner ℝ a b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]
    simp [exampleLinearInclusion_apply]
  rw [hq2, ha2, hb2, hin]

private lemma example_mfderiv_ξ (q : exampleSubmanifoldOpens) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) exampleImmersion q
        (exampleSubmanifoldLCS.ξ q) = exampleAmbientLCS.ξ (exampleImmersion q) := by
  apply (openModelEquiv exampleAmbientOpens (exampleImmersion q)).injective
  rw [mfderiv_exampleImmersion]
  unfold openModelEquiv exampleSubmanifoldLCS exampleAmbientLCS
  simp only [ContinuousLinearEquiv.trans_apply, restrictOpenLCS_ξ_openEquiv]
  ext k
  have hq2 : (exampleImmersion q).1 2 = q.1 2 := by
    rw [exampleImmersion_coe]; simp [exampleLinearInclusion_apply]
  fin_cases k <;> simp [submanifoldSpaceLCS, ambientSpaceLCS, expCoordLCSAux,
    exampleLinearInclusion_apply, hq2]

/-- `ℝ³ \ {0}` immersed via `f(x, y, z) = (x, y, z, 0, 0)` is an invariant submanifold of the
`(LCS)_5`-manifold `exampleAmbientLCS`. -/
theorem exampleIsInvariantSubmanifold :
    IsInvariantSubmanifold exampleAmbientLCS exampleSubmanifoldLCS.g exampleImmersion :=
  IsInvariantSubmanifold.of_ξ_tan example_isPseudoIsometricImmersion fun q ↦
    ⟨exampleSubmanifoldLCS.ξ q, example_mfderiv_ξ q⟩

/-- `exampleImmersion` is totally geodesic (`σ = 0`) with respect to the Levi-Civita connection. -/
theorem example_isTotallyGeodesic :
    IsTotallyGeodesic exampleAmbientLCS.g.leviCivitaConnection exampleSubmanifoldLCS.g
      exampleAmbientLCS.g exampleImmersion := by
  rw [isTotallyGeodesic_iff]; intro q u v
  let v₃ : EuclideanSpace ℝ (Fin 3) := openModelEquiv exampleSubmanifoldOpens q v
  let w₅ : EuclideanSpace ℝ (Fin 5) := exampleLinearInclusion v₃
  let c₃ : Π r : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r :=
    fun r ↦ (NormedSpace.fromTangentSpace r).symm v₃
  let Y₃ : Π r : exampleSubmanifoldOpens, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) r :=
    fun r ↦ (openModelEquiv exampleSubmanifoldOpens r).symm v₃
  have hY₃_eq : Y₃ = mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      Subtype.val c₃ := by
    funext r; apply (openModelEquiv exampleSubmanifoldOpens r).injective
    have hm := (submanifoldSpaceLCS.g.isLocalIsometry_subtype_val
      exampleSubmanifoldOpens).mfderiv_apply_mpullback c₃ r
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
    exact (ContinuousLinearEquiv.apply_symm_apply _ _).trans
      ((ContinuousLinearEquiv.apply_symm_apply _ _).symm.trans
        (congrArg (NormedSpace.fromTangentSpace r.1) hm).symm)
  have hY₃_sm : CMDiff ∞ (T% Y₃) := by
    rw [hY₃_eq]
    have hc : CMDiff ∞ (T% c₃) := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 3) ↦ v₃)).2 contDiff_const
    exact hc.mpullback_vectorField contMDiff_subtype_val
      (submanifoldSpaceLCS.g.isLocalIsometry_subtype_val
        exampleSubmanifoldOpens).isInvertible_mfderiv le_rfl
  have hY₃_q : Y₃ q = v := ContinuousLinearEquiv.symm_apply_apply _ v
  let c₅ : Π p : EuclideanSpace ℝ (Fin 5), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
    fun p ↦ (NormedSpace.fromTangentSpace p).symm w₅
  let W₅ : Π p : exampleAmbientOpens, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
    fun p ↦ (openModelEquiv exampleAmbientOpens p).symm w₅
  have hW₅_eq : W₅ = mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
      Subtype.val c₅ := by
    funext p; apply (openModelEquiv exampleAmbientOpens p).injective
    have hm := (ambientSpaceLCS.g.isLocalIsometry_subtype_val
      exampleAmbientOpens).mfderiv_apply_mpullback c₅ p
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hm
    exact (ContinuousLinearEquiv.apply_symm_apply _ _).trans
      ((ContinuousLinearEquiv.apply_symm_apply _ _).symm.trans
        (congrArg (NormedSpace.fromTangentSpace p.1) hm).symm)
  have hW₅_sm : CMDiff ∞ (T% W₅) := by
    rw [hW₅_eq]
    have hc : CMDiff ∞ (T% c₅) := (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 5) ↦ w₅)).2 contDiff_const
    exact hc.mpullback_vectorField contMDiff_subtype_val
      (ambientSpaceLCS.g.isLocalIsometry_subtype_val exampleAmbientOpens).isInvertible_mfderiv
      le_rfl
  have hpush : pushforwardVec exampleImmersion Y₃ = fun r ↦ W₅ (exampleImmersion r) := by
    funext r; apply (openModelEquiv exampleAmbientOpens (exampleImmersion r)).injective
    rw [pushforwardVec_def, mfderiv_exampleImmersion]; dsimp only [Y₃, W₅, w₅]
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hY₃_q, secondFundForm_eq_norProj_pullback exampleAmbientLCS.g.leviCivitaConnection
      exampleSubmanifoldLCS.g exampleAmbientLCS.g exampleImmersion
      example_isPseudoIsometricImmersion (hY₃_sm.mdifferentiable (by simp) q) u]
  have hpb : ((exampleAmbientLCS.g.leviCivitaConnection.pullback
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) exampleImmersion)
      (pushforwardVec exampleImmersion Y₃) q u :
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (exampleImmersion q)) =
      exampleAmbientLCS.g.leviCivitaConnection W₅ (exampleImmersion q)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          exampleImmersion q u) := by
    rw [hpush]
    exact pullback_comp_apply exampleAmbientLCS.g.leviCivitaConnection exampleImmersion
      (exampleImmersion.contMDiff.mdifferentiable (by simp) q)
      (hW₅_sm.mdifferentiable (by simp) (exampleImmersion q)) u
  rw [congrArg (norProj exampleSubmanifoldLCS.g exampleAmbientLCS.g exampleImmersion q) hpb]
  have hc5 : MDiffAt (T% c₅) (exampleImmersion q).1 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 5) ↦ w₅)).2 contDiff_const).mdifferentiableAt (by simp)
  have hlc :=
    ContMDiffNondegenerateMetric.IsLeviCivitaConnection.tangentSpaceOpenEquiv_apply_mpullback
      ambientSpaceLCS.g exampleAmbientLCS.g.isLeviCivitaConnection_leviCivitaConnection
      ambientSpaceLCS.g.isLeviCivitaConnection_leviCivitaConnection hc5
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) exampleImmersion q u)
  rw [← hW₅_eq] at hlc
  let u₃ : EuclideanSpace ℝ (Fin 3) := openModelEquiv exampleSubmanifoldOpens q u
  have hΓ_tan : NormedSpace.fromTangentSpace (exampleImmersion q).1
      (ambientSpaceLCS.g.leviCivitaConnection c₅ (exampleImmersion q).1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))) (exampleImmersion q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
            exampleImmersion q u))) =
      exampleLinearInclusion (expCoordGamma (2 : Fin 3) q.1 u₃ v₃) := by
    change NormedSpace.fromTangentSpace (exampleImmersion q).1
      ((expCoordMetric (2 : Fin 5)).leviCivitaConnection c₅ (exampleImmersion q).1 _) = _
    rw [expCoordMetric_leviCivita_apply (2 : Fin 5) hc5]
    change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 5) ↦ w₅) (exampleImmersion q).1
        (openModelEquiv exampleAmbientOpens (exampleImmersion q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
            exampleImmersion q u)) +
      expCoordGamma (2 : Fin 5) (exampleImmersion q).1
        (openModelEquiv exampleAmbientOpens (exampleImmersion q)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
            exampleImmersion q u)) w₅ = _
    rw [(hasFDerivAt_const w₅ _).fderiv, zero_apply, zero_add, mfderiv_exampleImmersion]
    have hq2 : (exampleImmersion q).1 2 = q.1 2 := by
      rw [exampleImmersion_coe]; simp [exampleLinearInclusion_apply]
    have hu2 : exampleLinearInclusion u₃ 2 = u₃ 2 := by simp [exampleLinearInclusion_apply]
    have hv2 : w₅ 2 = v₃ 2 := by simp [w₅, exampleLinearInclusion_apply]
    have hin : inner ℝ (exampleLinearInclusion u₃) w₅ = inner ℝ u₃ v₃ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three]
      simp [w₅, exampleLinearInclusion_apply]
    ext k; fin_cases k <;>
      simp [expCoordGamma, hq2, hu2, hv2, hin, w₅, exampleLinearInclusion_apply, u₃]
  have htan : exampleAmbientLCS.g.leviCivitaConnection W₅ (exampleImmersion q)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
        exampleImmersion q u) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) exampleImmersion q
        ((openModelEquiv exampleSubmanifoldOpens q).symm
          (expCoordGamma (2 : Fin 3) q.1 u₃ v₃)) := by
    apply (openModelEquiv exampleAmbientOpens (exampleImmersion q)).injective
    rw [mfderiv_exampleImmersion, ContinuousLinearEquiv.apply_symm_apply]
    unfold openModelEquiv; rw [ContinuousLinearEquiv.trans_apply, hlc, hΓ_tan]
  rw [htan, norProj_mfderiv example_isPseudoIsometricImmersion]

/-- Equality and vanishing `σ̄(u, v) = σ(u, v) = 0` of both second fundamental forms on
`exampleImmersion`. -/
theorem example_secondFundForm_qsmc_eq_zero (q : exampleSubmanifoldOpens)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q) :
    secondFundForm exampleAmbientLCS.qsmcConnection exampleSubmanifoldLCS.g
      exampleAmbientLCS.g exampleImmersion q u v = 0 := by
  rw [exampleIsInvariantSubmanifold.secondFundForm_qsmcConnection_eq]
  exact (isTotallyGeodesic_iff _ _ _ _).mp example_isTotallyGeodesic q u v

/-- Vanishing `H̄ = H = 0` of the mean curvature vectors with respect to both connections on
`exampleImmersion`. -/
theorem example_meanCurvature_qsmc_eq_zero (q : exampleSubmanifoldOpens) :
    meanCurvature exampleAmbientLCS.qsmcConnection exampleSubmanifoldLCS.g
        exampleAmbientLCS.g exampleImmersion exampleIsInvariantSubmanifold.isometric q = 0 ∧
      meanCurvature exampleAmbientLCS.g.leviCivitaConnection exampleSubmanifoldLCS.g
        exampleAmbientLCS.g exampleImmersion exampleIsInvariantSubmanifold.isometric q = 0 := by
  have hH : meanCurvature exampleAmbientLCS.g.leviCivitaConnection exampleSubmanifoldLCS.g
      exampleAmbientLCS.g exampleImmersion exampleIsInvariantSubmanifold.isometric q = 0 :=
    (isMinimal_iff _ _ _ _ exampleIsInvariantSubmanifold.isometric).mp
      (isMinimal_of_isTotallyGeodesic _ _ _ _ exampleIsInvariantSubmanifold.isometric
        example_isTotallyGeodesic) q
  exact ⟨(exampleIsInvariantSubmanifold.meanCurvature_qsmcConnection_eq q).trans hH, hH⟩

/-- `exampleImmersion` is minimal with respect to `exampleAmbientLCS.qsmcConnection`. -/
theorem example_isMinimal_qsmc :
    IsMinimal exampleAmbientLCS.qsmcConnection exampleSubmanifoldLCS.g
      exampleAmbientLCS.g exampleImmersion exampleIsInvariantSubmanifold.isometric :=
  exampleIsInvariantSubmanifold.isMinimal_qsmcConnection_iff.mpr
    (isMinimal_of_isTotallyGeodesic _ _ _ _ exampleIsInvariantSubmanifold.isometric
      example_isTotallyGeodesic)

/-- `exampleImmersion` is totally umbilical with respect to `exampleAmbientLCS.qsmcConnection`. -/
theorem example_isTotallyUmbilical_qsmc :
    IsTotallyUmbilical exampleAmbientLCS.qsmcConnection exampleSubmanifoldLCS.g
      exampleAmbientLCS.g exampleImmersion exampleIsInvariantSubmanifold.isometric :=
  exampleIsInvariantSubmanifold.isTotallyUmbilical_qsmcConnection_iff.mpr
    (isTotallyUmbilical_of_isTotallyGeodesic _ _ _ _ exampleIsInvariantSubmanifold.isometric
      example_isTotallyGeodesic)

/-- **Counterexample to the ambient-dimension factor `(n - 1)` in the submanifold Ricci formula**:
on the connected `3`-dimensional invariant submanifold `exampleSubmanifoldOpens` (`m = 3`) of the
connected `5`-dimensional `(LCS)_5`-manifold `exampleAmbientOpens` (`n = 5 > 2`, `m < n`), at
`q₀ = (1, 0, 0)` (`z = 0`, `α = 1`, `ρ = 2`), the intrinsic Ricci tensor satisfies
`Ric_M(ξ_M, ξ_M) = 2 = (3 - 1)(α² - ρ) η_M(ξ_M) ≠ 4 = (5 - 1)(α² - ρ) η_M(ξ_M)`. -/
theorem exists_counterexample_printed_submanifold_ricci_ambient_dim :
    let gM := exampleSubmanifoldLCS.g
    let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
      gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    ∃ (q₀ : exampleSubmanifoldOpens),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 5 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      gM.leviCivitaConnection.ricciTensor q₀
          (exampleIsInvariantSubmanifold.ξ q₀) (exampleIsInvariantSubmanifold.ξ q₀) ≠
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ) - 1) *
          (exampleAmbientLCS.α (exampleImmersion q₀) ^ 2 -
            exampleAmbientLCS.ρ (exampleImmersion q₀)) *
          exampleIsInvariantSubmanifold.inducedLCS.η q₀ (exampleIsInvariantSubmanifold.ξ q₀) := by
  let gM := exampleSubmanifoldLCS.g
  let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
    gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  let q₀ : exampleSubmanifoldOpens := ⟨EuclideanSpace.single (0 : Fin 3) 1, fun h ↦ by
    have : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 0 :=
      congrArg (fun v ↦ v 0) h
    simp at this⟩
  refine ⟨q₀, by rw [finrank_euclideanSpace, Fintype.card_fin],
    by rw [finrank_euclideanSpace, Fintype.card_fin], ?_⟩
  have htrue := exampleIsInvariantSubmanifold.ricciTensor_ξ_right q₀
    (exampleIsInvariantSubmanifold.ξ q₀)
  have hz : (exampleImmersion q₀).1 2 = 0 := by
    rw [exampleImmersion_coe]; simp [q₀, exampleLinearInclusion_apply]
  have hα : exampleAmbientLCS.α (exampleImmersion q₀) = 1 := by
    rw [exampleAmbientLCS_α, hz, mul_zero, Real.exp_zero]
  have hρ : exampleAmbientLCS.ρ (exampleImmersion q₀) = 2 := by
    rw [exampleAmbientLCS_ρ, hz, mul_zero, Real.exp_zero, mul_one]
  have hη : exampleIsInvariantSubmanifold.inducedLCS.η q₀
      (exampleIsInvariantSubmanifold.ξ q₀) = -1 := by
    rw [← exampleIsInvariantSubmanifold.inducedLCS_ξ, exampleIsInvariantSubmanifold.inducedLCS.η_ξ]
  rw [htrue, finrank_euclideanSpace, Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin,
    hα, hρ, hη]
  norm_num

end PuncturedExample

end Papers.arxiv_1706_09159

end
