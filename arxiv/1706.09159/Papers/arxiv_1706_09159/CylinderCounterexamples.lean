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

public import Papers.arxiv_1706_09159.RecurrentSubmanifold

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Circular Cylinder Witnesses, Normal Gauss--Codazzi Counterexample, and `α = 1` Recurrence Disproof

Constructs connected `2`-dimensional circular-cylinder and linear-plane invariant submanifolds
inside the connected `4`-dimensional `(LCS)_4` warped products
`expGrwLorentzianConcircularStructure c hc` (`n = 4 > 2`, `m = 2 < 4`) for Shyamal Kumar Hui,
Laurian-Ioan Piscoran, and Tanumoy Pal, *Invariant submanifolds of $(LCS)_n$-Manifolds with respect
to quarter symmetric metric connection* (`arXiv:1706.09159v1`).

## Main declarations

- `Papers.arxiv_1706_09159.cylSubLCS`,
  `Papers.arxiv_1706_09159.cylImmersion`,
  `Papers.arxiv_1706_09159.cyl_isPseudoIsometricImmersion`,
  `Papers.arxiv_1706_09159.cylInvariant`,
  `Papers.arxiv_1706_09159.cyl_not_isTotallyGeodesic`: connected `2`-dimensional
  non-totally-geodesic circular cylinder invariant submanifold inside
  `expGrwLorentzianConcircularStructure c hc` (`n = 4 > 2`).
- `Papers.arxiv_1706_09159.cyl_isRecurrentSFF_alpha_eq_one`: in the LP-Sasakian case
  `c = 1` (`α = 1`), the second fundamental form of `cylImmersion` is `1`-form recurrent with
  respect to `S.qsmcConnection` with recurrence `1`-form `θ = η_M`.
- `Papers.arxiv_1706_09159.exists_counterexample_printed_qsmc_gauss_nor`: counterexample
  (`m = 2 < n = 4`, connected) refuting the printed `+ η(Z) σ(X, φ Z) - η(Z) σ(Y, φ Z)` normal
  terms in Eq. `(4.13)`.
- `Papers.arxiv_1706_09159.exists_counterexample_printed_thm54_alpha_eq_one`: LP-Sasakian
  (`α = 1`) counterexample (`m = 2 < n = 4`, connected) with QSMC-recurrent `σ` that is not totally
  geodesic, showing necessity of `α ≠ 1` in item `(1)` of Theorem 5.4.
- `Papers.arxiv_1706_09159.exists_nonvacuity_qsmc_recurrent_dichotomy`: two-sided joint
  non-vacuity witness (`n = 4 > 2`, `m = 2 < 4`, connected, `∀ x, S.α (f x) ≠ 1`) exhibiting both a
  totally geodesic invariant submanifold (`f_pos`) satisfying all four QSMC recurrence conditions
  and a non-totally-geodesic invariant submanifold (`f_neg`) refuting all four.

## Source correspondence

- `main.tex` (`arXiv:1706.09159v1`):
  - Section 4, Theorem 4.3, Eq. `(4.13)` (`lines 690–694`) normal counterexample:
    `exists_counterexample_printed_qsmc_gauss_nor`.
  - Section 5, Theorem 5.4 (`lines 828–830`) `α = 1` counterexample and `α ≠ 1` non-vacuity:
    `cyl_isRecurrentSFF_alpha_eq_one`, `exists_counterexample_printed_thm54_alpha_eq_one`,
    `exists_nonvacuity_qsmc_recurrent_dichotomy`.

## Formalization notes

- Disproves the nonzero `+ η(Z) σ(X, φ Z) - η(Z) σ(Y, φ Z)` normal residue in Eq. `(4.13)`
  (`main.tex:691–693`) and the omission of `α ≠ 1` in item `(1)` of Theorem 5.4
  (`main.tex:828–830`) on connected `m = 2 < n = 4` invariant submanifolds.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_1706_09159

section CylinderWitness

/-- Induced `(LCS)_2` structure on the `2`-dimensional domain
`M_cyl = (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)` with warping function `exp (c * t)`. -/
def cylSubLCS (c : ℝ) (hc : c ≠ 0) :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  grwLorentzianConcircularStructure (⊤ : Opens ℝ)
    (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.1))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_subtype_val)
    (fun _ ↦ Real.exp_pos _)
    (fun t ↦ by
      have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (c * r)) t.1 :=
        (differentiableAt_id.const_mul c).exp
      have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (c * s.1)) t =
          deriv (fun r : ℝ ↦ Real.exp (c * r)) t.1 :=
        timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (c * r)) hdiff
      have hderiv : deriv (fun r : ℝ ↦ Real.exp (c * r)) t.1 = Real.exp (c * t.1) * c := by
        simpa using (((hasDerivAt_id t.1).const_mul c).exp).deriv
      rw [htd, hderiv]
      exact mul_ne_zero (Real.exp_pos _).ne' hc)
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 1))).ofLE (by simp))

private lemma cylSubLCS_g_apply (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    (cylSubLCS c hc).g p v w =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p w).1)) +
        Real.exp (c * p.1.1) ^ 2 *
          inner ℝ (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)
            (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) := by
  unfold cylSubLCS
  rw [grwLorentzianConcircularStructure_g, grwWarpedMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma cylSubLCS_ξ (c : ℝ) (hc : c ≠ 0) :
    (cylSubLCS c hc).ξ =
      grwUnitTimeField (JF := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (⊤ : Opens ℝ) (EuclideanSpace ℝ (Fin 1)) := by
  unfold cylSubLCS
  rw [grwLorentzianConcircularStructure_ξ]

private lemma cylSubLCS_α (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (cylSubLCS c hc).α p = c := by
  unfold cylSubLCS
  rw [grwLorentzianConcircularStructure_α]
  have hdiff : DifferentiableAt ℝ (fun r : ℝ ↦ Real.exp (c * r)) p.1.1 :=
    (differentiableAt_id.const_mul c).exp
  have htd : timeDeriv (⊤ : Opens ℝ) (fun s : (⊤ : Opens ℝ) ↦ Real.exp (c * s.1)) p.1 =
      deriv (fun r : ℝ ↦ Real.exp (c * r)) p.1.1 :=
    timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (c * r)) hdiff
  have hderiv : deriv (fun r : ℝ ↦ Real.exp (c * r)) p.1.1 = Real.exp (c * p.1.1) * c := by
    simpa using (((hasDerivAt_id p.1.1).const_mul c).exp).deriv
  rw [htd, hderiv, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

attribute [local irreducible] cylSubLCS

private def cylCircleMap (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  Real.cos (s 0) • EuclideanSpace.single (0 : Fin 3) 1 +
    Real.sin (s 0) • EuclideanSpace.single (1 : Fin 3) 1

private def cylCircleTan (s : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 3) :=
  (-Real.sin (s 0)) • EuclideanSpace.single (0 : Fin 3) 1 +
    Real.cos (s 0) • EuclideanSpace.single (1 : Fin 3) 1

private lemma hasFDerivAt_cylCircleMap (s : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cylCircleMap
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (cylCircleTan s)) s := by
  unfold cylCircleMap cylCircleTan
  have hc : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (x 0))
      ((-Real.sin (s 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) s := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.cos
  have hs : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0))
      (Real.cos (s 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) s := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sin
  convert (hc.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hs.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) using 1
  ext v k
  simp [smul_add, mul_comm]

private lemma contDiff_cylCircleMap : ContDiff ℝ ∞ cylCircleMap := by
  unfold cylCircleMap
  have hp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  exact ((Real.contDiff_cos.comp hp).smul contDiff_const).add
    ((Real.contDiff_sin.comp hp).smul contDiff_const)

/-- Smooth circular-cylinder immersion `(t, s) ↦ (t, (cos s, sin s, 0))` from
`(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)` into `(⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)`. -/
def cylImmersion :
    C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
      𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨fun p ↦ (p.1, cylCircleMap p.2),
    contMDiff_fst.prodMk (contDiff_cylCircleMap.contMDiff.comp contMDiff_snd)⟩

private lemma cylImmersion_snd (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (cylImmersion p).2 = cylCircleMap p.2 := rfl

private lemma mfderiv_cylImmersion (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    tangentSpaceProdEquiv (cylImmersion p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylImmersion p u) =
      ((tangentSpaceProdEquiv p u).1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (cylImmersion p).2).symm
          (((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0) •
            cylCircleTan p.2)) := by
  have hdf₁ := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p
  have hdf₂ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦ cylCircleMap q.2) p
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (cylCircleTan p.2)).comp
        (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2))) :=
    (hasFDerivAt_cylCircleMap p.2).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p)
  have hdf := (hdf₁.prodMk hdf₂).mfderiv
  rw [show (cylImmersion : _ → _) = fun q ↦ (q.1, cylCircleMap q.2) from rfl, hdf,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

private lemma inner_cylCircleTan_self (s : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (cylCircleTan s) (cylCircleTan s) = 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [cylCircleTan, smul_eq_mul]
  have hcs := Real.sin_sq_add_cos_sq (s 0)
  linarith

/-- `cylImmersion` is a pseudo-isometric immersion for every `c ≠ 0`. -/
theorem cyl_isPseudoIsometricImmersion (c : ℝ) (hc : c ≠ 0) :
    IsPseudoIsometricImmersion (cylSubLCS c hc).g
      (expGrwLorentzianConcircularStructure c hc).g cylImmersion := by
  rw [isPseudoIsometricImmersion_def]
  intro p u v
  have hfst : (cylImmersion p).1 = p.1 := rfl
  rw [expGrwLorentzianConcircularStructure_g_apply, cylSubLCS_g_apply,
    mfderiv_cylImmersion p u, mfderiv_cylImmersion p v,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hfst]
  congr 2
  rw [real_inner_smul_left, real_inner_smul_right, inner_cylCircleTan_self, mul_one,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one, star_trivial]
  change (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0 *
      (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0 =
    (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0 *
      (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0
  ring

private lemma cyl_mfderiv_ξ (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) cylImmersion p ((cylSubLCS c hc).ξ p) =
      (expGrwLorentzianConcircularStructure c hc).ξ (cylImmersion p) := by
  apply (tangentSpaceProdEquiv (cylImmersion p)).injective
  rw [mfderiv_cylImmersion p ((cylSubLCS c hc).ξ p), expGrwLorentzianConcircularStructure_ξ,
    cylSubLCS_ξ, tangentSpaceProdEquiv_grwUnitTimeField,
    tangentSpaceProdEquiv_grwUnitTimeField]
  simp only [map_zero, PiLp.zero_apply, zero_smul]
  exact Prod.ext (by cases p; rfl) rfl

/-- `cylImmersion` is an invariant submanifold of `expGrwLorentzianConcircularStructure c hc` for
every `c ≠ 0`. -/
theorem cylInvariant (c : ℝ) (hc : c ≠ 0) :
    IsInvariantSubmanifold (expGrwLorentzianConcircularStructure c hc)
      (cylSubLCS c hc).g cylImmersion :=
  IsInvariantSubmanifold.of_ξ_tan (cyl_isPseudoIsometricImmersion c hc) fun p ↦
    ⟨(cylSubLCS c hc).ξ p, cyl_mfderiv_ξ c hc p⟩

private lemma cylInvariant_ξ_eq (c : ℝ) (hc : c ≠ 0) :
    (cylInvariant c hc).ξ = (cylSubLCS c hc).ξ := by
  funext p
  apply (cylInvariant c hc).isometric.injective_mfderiv p
  rw [(cylInvariant c hc).mfderiv_ξ, cyl_mfderiv_ξ]

private def cylEs : Π p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1),
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p :=
  prodVectorField (0 : Π _ : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) _)
    (TauCeti.constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

private lemma contMDiff_cylEs : CMDiff ∞ (T% cylEs) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    (TauCeti.contMDiff_constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))

private lemma cylSubLCS_η_Es (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (cylSubLCS c hc).η p (cylEs p) = 0 := by
  rw [LorentzianConcircularStructure.η_apply, cylSubLCS_g_apply, cylSubLCS_ξ,
    cylEs, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_grwUnitTimeField]
  simp [map_zero]

private lemma cylSubLCS_decomp_tangent (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    u = (-((cylSubLCS c hc).η p u)) • (cylSubLCS c hc).ξ p +
      ((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0) • cylEs p := by
  have hη : (cylSubLCS c hc).η p u =
      -(NormedSpace.fromTangentSpace p.1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1)) := by
    rw [LorentzianConcircularStructure.η_apply, cylSubLCS_g_apply, cylSubLCS_ξ,
      tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
    simp [map_zero]
  rw [hη, neg_neg, cylSubLCS_ξ]
  apply (tangentSpaceProdEquiv p).injective
  rw [map_add, map_smul, map_smul, tangentSpaceProdEquiv_grwUnitTimeField, cylEs,
    tangentSpaceProdEquiv_prodVectorField]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.zero_apply, smul_zero, add_zero]
    exact eq_smul_openRealUnitField (⊤ : Opens ℝ) p.1 (tangentSpaceProdEquiv p u).1
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]
    apply (NormedSpace.fromTangentSpace p.2).injective
    rw [map_smul, TauCeti.constVectorField_apply]
    ext i
    fin_cases i
    simp

private def rotCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (-(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)

private def radCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) 1)

private def ambientRotField : Π q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ (NormedSpace.fromTangentSpace y).symm (rotCLM y))

private def ambientRadField : Π q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦ (NormedSpace.fromTangentSpace y).symm (radCLM y))

private lemma contMDiff_ambientRotField : CMDiff ∞ (T% ambientRotField) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun y : EuclideanSpace ℝ (Fin 3) ↦ rotCLM y)).2 rotCLM.contDiff)

private lemma contMDiff_ambientRadField : CMDiff ∞ (T% ambientRadField) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun y : EuclideanSpace ℝ (Fin 3) ↦ radCLM y)).2 radCLM.contDiff)

private def cylNormal (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (cylImmersion p) :=
  ambientRadField (cylImmersion p)

private lemma isNormalAt_cylNormal (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    IsNormalAt (expGrwLorentzianConcircularStructure c hc).g cylImmersion p (cylNormal p) := by
  rw [isNormalAt_def]
  intro v
  rw [expGrwLorentzianConcircularStructure_g_apply, cylNormal, ambientRadField,
    tangentSpaceProdEquiv_prodVectorField, mfderiv_cylImmersion]
  simp only [Pi.zero_apply, map_zero, zero_mul, neg_zero, zero_add,
    ContinuousLinearEquiv.apply_symm_apply, real_inner_smul_right]
  have horth : inner ℝ (radCLM (cylImmersion p).2) (cylCircleTan p.2) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [radCLM, cylImmersion, cylCircleMap, cylCircleTan]
    ring
  rw [horth, mul_zero, mul_zero]

private lemma pushforwardVec_cylEs :
    pushforwardVec cylImmersion cylEs = fun p ↦ ambientRotField (cylImmersion p) := by
  funext p
  apply (tangentSpaceProdEquiv (cylImmersion p)).injective
  rw [ambientRotField, tangentSpaceProdEquiv_prodVectorField, pushforwardVec_def,
    mfderiv_cylImmersion]
  have hEs : tangentSpaceProdEquiv p (cylEs p) =
      (0, TauCeti.constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p.2) := by
    rw [cylEs, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [hEs]
  refine Prod.ext (by cases p; rfl) ?_
  apply (NormedSpace.fromTangentSpace (cylImmersion p).2).injective
  simp only [TauCeti.constVectorField_apply, ContinuousLinearEquiv.apply_symm_apply,
    cylImmersion_snd]
  ext k
  fin_cases k <;> simp [cylCircleTan, rotCLM, cylCircleMap]

private def flatE3Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).ofLE (by simp)).toNondegenerateMetric

private lemma koszul_flatEuclidean3
    {X₀ Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX₀ : ContDiff ℝ ∞ X₀) (hY₀ : ContDiff ℝ ∞ Y₀)
    (y : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) :
    let X₂ : Π z : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z :=
      fun z ↦ (NormedSpace.fromTangentSpace z).symm (X₀ z)
    let Y₂ : Π z : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) z :=
      fun z ↦ (NormedSpace.fromTangentSpace z).symm (Y₀ z)
    flatE3Metric.koszul X₂ Y₂ (extend (EuclideanSpace ℝ (Fin 3)) v) y =
      2 * inner ℝ (fderiv ℝ Y₀ y (X₀ y)) (NormedSpace.fromTangentSpace y v) := by
  intro X₂ Y₂
  have hX₂ : MDiffAt (T% X₂) y :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := X₀)).2 hX₀).mdifferentiableAt
      (by simp)
  have hY₂ : MDiffAt (T% Y₂) y :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := Y₀)).2 hY₀).mdifferentiableAt
      (by simp)
  have hZ₂ := mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) v
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    innerSL ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hsym : B.toBilinForm.IsSymm := ⟨fun u w ↦ real_inner_comm w u⟩
  have hnd : B.toBilinForm.Nondegenerate := by
    constructor <;>
    · intro u hu
      by_contra hu0
      exact (real_inner_self_pos.mpr hu0).ne' (hu u)
  have hgE_eq : flatE3Metric = constNondegenerateMetric B hsym hnd := by
    ext z u w
    change flatE3Metric z u w =
      B (NormedSpace.fromTangentSpace z u) (NormedSpace.fromTangentSpace z w)
    dsimp only [flatE3Metric]
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  have hfY : DifferentiableAt ℝ Y₂ y := hY₀.differentiable (by simp) y
  have hY' : NormedSpace.fromTangentSpace y
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y₂ y
        (X₂ y)) = fderiv ℝ Y₀ y (X₀ y) :=
    leviCivitaConnection_eq_fderiv_model_space (x := y) hfY (X₀ y)
  rw [← flatE3Metric.two_apply_leviCivitaConnection_eq_koszul hX₂ hY₂ hZ₂, extend_apply_self,
    hgE_eq, leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hY₂]
  change 2 * B (NormedSpace.fromTangentSpace y
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) Y₂ y
        (X₂ y))) (NormedSpace.fromTangentSpace y v) =
    2 * inner ℝ (fderiv ℝ Y₀ y (X₀ y)) (NormedSpace.fromTangentSpace y v)
  rw [hY']
  rfl

private def expWarpFn (c : ℝ) (t : (⊤ : Opens ℝ)) : ℝ := Real.exp (c * t.1)

private lemma contMDiff_expWarpFn (c : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (expWarpFn c) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_subtype_val

private lemma expWarpFn_ne_zero (c : ℝ) (t : (⊤ : Opens ℝ)) : expWarpFn c t ≠ 0 :=
  (Real.exp_pos (c * t.1)).ne'

private def expWarpedMetric (c : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  warpedNondegenerateMetric (negTimeMetric (⊤ : Opens ℝ)) (expWarpFn c)
    (contMDiff_expWarpFn c) (expWarpFn_ne_zero c) flatE3Metric

private lemma expGrw_g_eq_expWarpedMetric (c : ℝ) (hc : c ≠ 0) :
    (expGrwLorentzianConcircularStructure c hc).g = expWarpedMetric c := by
  ext p v w
  dsimp only [expWarpedMetric, expWarpFn, flatE3Metric]
  rw [expGrwLorentzianConcircularStructure_g_apply, warpedNondegenerateMetric_apply,
    negTimeMetric_apply, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.ofLE_inner]
  rfl

private lemma koszul_expWarped_vertical (c : ℝ)
    {X₀ Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX₀ : ContDiff ℝ ∞ X₀) (hY₀ : ContDiff ℝ ∞ Y₀)
    (q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
    (v₁ : TangentSpace 𝓘(ℝ, ℝ) q.1)
    (v₂ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2) :
    (expWarpedMetric c).koszul
        (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
          (fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)))
        (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
          (fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)))
        (prodVectorField
          (extend ℝ v₁ : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
          (extend (EuclideanSpace ℝ (Fin 3)) v₂ :
            Π y : EuclideanSpace ℝ (Fin 3),
              TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)) q =
      2 * expWarpFn c q.1 ^ 2 *
          inner ℝ (fderiv ℝ Y₀ q.2 (X₀ q.2)) (NormedSpace.fromTangentSpace q.2 v₂) -
        2 * expWarpFn c q.1 *
          (NormedSpace.fromTangentSpace q.1.1
              (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 v₁) *
            (Real.exp (c * q.1.1) * c) * inner ℝ (X₀ q.2) (Y₀ q.2)) := by
  let X₂ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)
  let Y₂ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)
  have h0₁ : MDiffAt (T% (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)) q.1 :=
    (contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt (by simp)
  have hX₂ : MDiffAt (T% X₂) q.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := X₀)).2 hX₀).mdifferentiableAt
      (by simp)
  have hY₂ : MDiffAt (T% Y₂) q.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := Y₀)).2 hY₀).mdifferentiableAt
      (by simp)
  have hZ₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) v₁
  have hZ₂ := mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) v₂
  have hkos₁ : (negTimeMetric (⊤ : Opens ℝ)).koszul 0 0 (extend ℝ v₁) q.1 = 0 := by
    rw [← (negTimeMetric (⊤ : Opens ℝ)).two_apply_leviCivitaConnection_eq_koszul h0₁ h0₁ hZ₁,
      (negTimeMetric (⊤ : Opens ℝ)).leviCivitaConnection.isCovariantDerivativeOnUniv.zero]
    simp
  have hkos₂ : flatE3Metric.koszul X₂ Y₂ (extend (EuclideanSpace ℝ (Fin 3)) v₂) q.2 =
      2 * inner ℝ (fderiv ℝ Y₀ q.2 (X₀ q.2)) (NormedSpace.fromTangentSpace q.2 v₂) :=
    koszul_flatEuclidean3 hX₀ hY₀ q.2 v₂
  have hmv0 : mvfderiv 𝓘(ℝ, ℝ) (expWarpFn c) q.1 0 = 0 := map_zero _
  have hmvZ : mvfderiv 𝓘(ℝ, ℝ) (expWarpFn c) q.1 v₁ =
      NormedSpace.fromTangentSpace q.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 v₁) *
        (Real.exp (c * q.1.1) * c) := by
    rw [mvfderiv_openReal_eq_mul_timeDeriv]
    have htd : timeDeriv (⊤ : Opens ℝ) (expWarpFn c) q.1 =
        deriv (fun r : ℝ ↦ Real.exp (c * r)) q.1.1 :=
      timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (h := fun r : ℝ ↦ Real.exp (c * r))
        (differentiableAt_id.const_mul c).exp
    have hder : deriv (fun r : ℝ ↦ Real.exp (c * r)) q.1.1 = Real.exp (c * q.1.1) * c := by
      simpa using (((hasDerivAt_id q.1.1).const_mul c).exp).deriv
    rw [htd, hder]
  have hgE_XY : flatE3Metric q.2 (X₂ q.2) (Y₂ q.2) = inner ℝ (X₀ q.2) (Y₀ q.2) := by
    dsimp only [flatE3Metric]
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  dsimp only [expWarpedMetric]
  rw [koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric (⊤ : Opens ℝ))
      (contMDiff_expWarpFn c) (expWarpFn_ne_zero c) flatE3Metric h0₁ h0₁ hZ₁ hX₂ hY₂ hZ₂,
    hkos₁, hkos₂, Pi.zero_apply, hmv0, extend_apply_self, extend_apply_self, hmvZ, hgE_XY]
  ring

private lemma leviCivita_expWarped_vertical (c : ℝ)
    {X₀ Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX₀ : ContDiff ℝ ∞ X₀) (hY₀ : ContDiff ℝ ∞ Y₀)
    (q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceProdEquiv q
        ((expWarpedMetric c).leviCivitaConnection
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)))
          q
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)) q)) =
      ((c * Real.exp (2 * c * q.1.1) * inner ℝ (X₀ q.2) (Y₀ q.2)) •
          openRealUnitField (⊤ : Opens ℝ) q.1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (fderiv ℝ Y₀ q.2 (X₀ q.2))) := by
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q
  let X₂ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)
  let Y₂ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
    fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)
  have h0₁ : MDiffAt (T% (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)) q.1 :=
    (contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ, ℝ))).mdifferentiableAt (by simp)
  have hX₂ : MDiffAt (T% X₂) q.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := X₀)).2 hX₀).mdifferentiableAt
      (by simp)
  have hY₂ : MDiffAt (T% Y₂) q.2 :=
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞) (V := Y₀)).2 hY₀).mdifferentiableAt
      (by simp)
  let rhsPair : TangentSpace 𝓘(ℝ, ℝ) q.1 × TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) q.2 :=
    ((c * Real.exp (2 * c * q.1.1) * inner ℝ (X₀ q.2) (Y₀ q.2)) •
        openRealUnitField (⊤ : Opens ℝ) q.1,
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (fderiv ℝ Y₀ q.2 (X₀ q.2)))
  change e _ = rhsPair
  apply e.symm.injective
  apply (expWarpedMetric c).injective_apply_mdifferentiableAt_vectorField q
  ext Z hZ
  have hZ₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e (Z q)).1
  have hZ₂ := mdifferentiableAt_extend 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (e (Z q)).2
  have hZq : prodVectorField
      (extend ℝ (e (Z q)).1 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
      (extend (EuclideanSpace ℝ (Fin 3)) (e (Z q)).2 :
        Π y : EuclideanSpace ℝ (Fin 3),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) q = Z q := by
    apply e.injective
    rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self]
  have hkos := (expWarpedMetric c).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField h0₁ hX₂)
    (mdifferentiableAt_prodVectorField h0₁ hY₂)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  rw [koszul_expWarped_vertical c hX₀ hY₀ q (e (Z q)).1 (e (Z q)).2, hZq] at hkos
  rw [e.symm_apply_apply]
  let lhsVec := (expWarpedMetric c).leviCivitaConnection (prodVectorField 0 Y₂) q
    (prodVectorField 0 X₂ q)
  have hgw_lhs : expWarpedMetric c q lhsVec (Z q) =
      (negTimeMetric (⊤ : Opens ℝ)) q.1 (e lhsVec).1 (e (Z q)).1 +
        expWarpFn c q.1 ^ 2 * flatE3Metric q.2 (e lhsVec).2 (e (Z q)).2 :=
    warpedNondegenerateMetric_apply (negTimeMetric (⊤ : Opens ℝ)) (expWarpFn c)
      (contMDiff_expWarpFn c) (expWarpFn_ne_zero c) flatE3Metric q lhsVec (Z q)
  have hgw_rhs : expWarpedMetric c q (e.symm rhsPair) (Z q) =
      -(c * Real.exp (2 * c * q.1.1) * inner ℝ (X₀ q.2) (Y₀ q.2) *
          NormedSpace.fromTangentSpace q.1.1
            (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (e (Z q)).1)) +
        expWarpFn c q.1 ^ 2 *
          inner ℝ (fderiv ℝ Y₀ q.2 (X₀ q.2)) (NormedSpace.fromTangentSpace q.2 (e (Z q)).2) := by
    dsimp only [expWarpedMetric, flatE3Metric, rhsPair]
    rw [warpedNondegenerateMetric_apply, e.apply_symm_apply]
    dsimp only
    rw [negTimeMetric_apply, map_smul, map_smul, fromTangentSpace_openRealUnitField, smul_eq_mul,
      mul_one, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      ContMDiffRiemannianMetric.ofLE_inner]
    rfl
  change expWarpedMetric c q lhsVec (Z q) = expWarpedMetric c q (e.symm rhsPair) (Z q)
  change 2 * expWarpedMetric c q lhsVec (Z q) = _ at hkos
  rw [hgw_lhs] at hkos ⊢
  rw [hgw_rhs]
  have hexp_mul : expWarpFn c q.1 * Real.exp (c * q.1.1) = Real.exp (2 * c * q.1.1) := by
    dsimp only [expWarpFn]
    rw [← Real.exp_add]
    congr 1; ring
  linear_combination (1 / 2 : ℝ) * hkos -
    (NormedSpace.fromTangentSpace q.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) q.1 (e (Z q)).1) *
      c * inner ℝ (X₀ q.2) (Y₀ q.2)) * hexp_mul

private lemma leviCivita_expGrw_vertical (c : ℝ) (hc : c ≠ 0)
    {X₀ Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hX₀ : ContDiff ℝ ∞ X₀) (hY₀ : ContDiff ℝ ∞ Y₀)
    (q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :
    tangentSpaceProdEquiv q
        ((expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)))
          q
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)) q)) =
      ((c * Real.exp (2 * c * q.1.1) * inner ℝ (X₀ q.2) (Y₀ q.2)) •
          openRealUnitField (⊤ : Opens ℝ) q.1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q.2).symm (fderiv ℝ Y₀ q.2 (X₀ q.2))) :=
  (congrArg
    (fun g : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) ↦
      tangentSpaceProdEquiv q
        (g.leviCivitaConnection
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (Y₀ y)))
          q
          (prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
            (fun y ↦ (NormedSpace.fromTangentSpace y).symm (X₀ y)) q)))
    (expGrw_g_eq_expWarpedMetric c hc)).trans
    (leviCivita_expWarped_vertical c hX₀ hY₀ q)

private lemma cyl_secondFundForm_Es_Es (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    secondFundForm (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
      (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g cylImmersion p
      (cylEs p) (cylEs p) = -cylNormal p := by
  let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let JN := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  let S := expGrwLorentzianConcircularStructure c hc
  let SM := cylSubLCS c hc
  have hiso := cyl_isPseudoIsometricImmersion c hc
  rw [secondFundForm_eq_norProj_pullback S.g.leviCivitaConnection SM.g S.g cylImmersion hiso
    (contMDiff_cylEs.mdifferentiable (by simp) p) (cylEs p)]
  have hmf : mfderiv IM JN cylImmersion p (cylEs p) = ambientRotField (cylImmersion p) :=
    (pushforwardVec_def cylImmersion cylEs p).symm.trans (congrFun pushforwardVec_cylEs p)
  have hpb : ((S.g.leviCivitaConnection.pullback IM cylImmersion)
      (pushforwardVec cylImmersion cylEs) p (cylEs p) : TangentSpace JN (cylImmersion p)) =
      S.g.leviCivitaConnection ambientRotField (cylImmersion p)
        (ambientRotField (cylImmersion p)) := by
    rw [pushforwardVec_cylEs]
    exact (pullback_comp_apply S.g.leviCivitaConnection cylImmersion
      (cylImmersion.contMDiff.mdifferentiable (by simp) p)
      (contMDiff_ambientRotField.mdifferentiable (by simp) (cylImmersion p)) (cylEs p)).trans
      (congrArg (S.g.leviCivitaConnection ambientRotField (cylImmersion p)) hmf)
  rw [congrArg (norProj SM.g S.g cylImmersion p) hpb]
  have hrot_sq : rotCLM (rotCLM (cylImmersion p).2) = -(radCLM (cylImmersion p).2) := by
    ext k
    fin_cases k <;> simp [rotCLM, radCLM, cylImmersion_snd, cylCircleMap]
  have hdecomp : S.g.leviCivitaConnection ambientRotField (cylImmersion p)
      (ambientRotField (cylImmersion p)) =
      (c * Real.exp (2 * c * (cylImmersion p).1.1) *
        inner ℝ (rotCLM (cylImmersion p).2) (rotCLM (cylImmersion p).2)) •
        mfderiv IM JN cylImmersion p (SM.ξ p) - cylNormal p := by
    apply (tangentSpaceProdEquiv (cylImmersion p)).injective
    dsimp only [ambientRotField, cylNormal, ambientRadField]
    rw [leviCivita_expGrw_vertical c hc rotCLM.contDiff rotCLM.contDiff (cylImmersion p),
      rotCLM.fderiv, cyl_mfderiv_ξ c hc p, expGrwLorentzianConcircularStructure_ξ,
      map_sub, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      tangentSpaceProdEquiv_prodVectorField, hrot_sq, map_neg]
    simp
  rw [hdecomp, sub_eq_add_neg, norProj_add, norProj_smul, norProj_mfderiv hiso, smul_zero, zero_add,
    ← neg_one_smul ℝ (cylNormal p), norProj_smul,
    norProj_of_isNormalAt SM.g S.g cylImmersion (isNormalAt_cylNormal c hc p), neg_one_smul]

private lemma cylNormal_ne_zero (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    cylNormal p ≠ 0 := by
  intro h0
  have h1 := congrArg (fun w ↦ NormedSpace.fromTangentSpace (cylImmersion p).2
    (tangentSpaceProdEquiv (cylImmersion p) w).2) h0
  dsimp only [cylNormal, ambientRadField] at h1
  rw [tangentSpaceProdEquiv_prodVectorField, map_zero, Prod.snd_zero, map_zero,
    ContinuousLinearEquiv.apply_symm_apply] at h1
  have hc0 : Real.cos (p.2 0) = 0 := by
    simpa [radCLM, cylImmersion, cylCircleMap] using congrArg (fun v ↦ v 0) h1
  have hs0 : Real.sin (p.2 0) = 0 := by
    simpa [radCLM, cylImmersion, cylCircleMap] using congrArg (fun v ↦ v 1) h1
  have hsq := Real.sin_sq_add_cos_sq (p.2 0)
  rw [hc0, hs0] at hsq
  norm_num at hsq

/-- For every `c ≠ 0`, the circular cylinder `cylImmersion` is not totally geodesic. -/
theorem cyl_not_isTotallyGeodesic (c : ℝ) (hc : c ≠ 0) :
    ¬ IsTotallyGeodesic (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
        (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g cylImmersion := by
  intro htg
  let p₀ : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) := (⟨0, trivial⟩, 0)
  have h0 := (isTotallyGeodesic_iff _ _ _ _).mp htg p₀ (cylEs p₀) (cylEs p₀)
  rw [cyl_secondFundForm_Es_Es c hc p₀, neg_eq_zero] at h0
  exact cylNormal_ne_zero p₀ h0

private lemma cyl_η_Es (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (cylInvariant c hc).inducedLCS.η p (cylEs p) = 0 := by
  rw [(cylInvariant c hc).inducedLCS_η_apply, ← (cylInvariant c hc).gM_ξ_right,
    cylInvariant_ξ_eq, ← LorentzianConcircularStructure.η_apply]
  exact cylSubLCS_η_Es c hc p

private lemma cyl_decomp_tangent (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    u = (-((cylInvariant c hc).inducedLCS.η p u)) • (cylInvariant c hc).ξ p +
      ((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0) • cylEs p := by
  have hη : (cylInvariant c hc).inducedLCS.η p u = (cylSubLCS c hc).η p u := by
    rw [(cylInvariant c hc).inducedLCS_η_apply, ← (cylInvariant c hc).gM_ξ_right,
      cylInvariant_ξ_eq, LorentzianConcircularStructure.η_apply]
  rw [hη, cylInvariant_ξ_eq]
  exact cylSubLCS_decomp_tangent c hc p u

private lemma cyl_normalConn_cylNormal (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    normalConn (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
      (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g cylImmersion
      cylNormal p u =
      (-c * (cylInvariant c hc).inducedLCS.η p u) • cylNormal p := by
  let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let JN := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  let S := expGrwLorentzianConcircularStructure c hc
  let SM := cylSubLCS c hc
  have hiso := cyl_isPseudoIsometricImmersion c hc
  have hξ_dir : normalConn S.g.leviCivitaConnection SM.g S.g cylImmersion cylNormal p
      ((cylInvariant c hc).ξ p) = c • cylNormal p := by
    have hpb : ((S.g.leviCivitaConnection.pullback IM cylImmersion) cylNormal p
        ((cylInvariant c hc).ξ p) : TangentSpace JN (cylImmersion p)) =
        S.g.leviCivitaConnection ambientRadField (cylImmersion p)
          (S.ξ (cylImmersion p)) := by
      exact (pullback_comp_apply S.g.leviCivitaConnection cylImmersion
        (cylImmersion.contMDiff.mdifferentiable (by simp) p)
        (contMDiff_ambientRadField.mdifferentiable (by simp) (cylImmersion p))
        ((cylInvariant c hc).ξ p)).trans
        (congrArg (S.g.leviCivitaConnection ambientRadField (cylImmersion p))
          ((cylInvariant c hc).mfderiv_ξ p))
    have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) (⊤ : Opens ℝ) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (minSmoothness ℝ 2)
        (EuclideanSpace ℝ (Fin 3)) := by
      rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
    have : IsManifold JN 2 ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
      IsManifold.of_le (n := ∞) (by simp)
    have hbr : mlieBracket JN S.ξ ambientRadField (cylImmersion p) = 0 := by
      have hξ_def : S.ξ = prodVectorField (openRealUnitField (⊤ : Opens ℝ))
          (0 : Π t : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) t) := by
        rw [expGrwLorentzianConcircularStructure_ξ, grwUnitTimeField_def]; rfl
      rw [hξ_def]
      dsimp only [ambientRadField]
      exact mlieBracket_prodVectorField_horizontal_vertical
        ((contMDiff_openRealUnitField (⊤ : Opens ℝ) (cylImmersion p).1).mdifferentiableAt
          (by simp))
        (((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
          (V := fun y : EuclideanSpace ℝ (Fin 3) ↦ radCLM y)).2
          radCLM.contDiff (cylImmersion p).2).mdifferentiableAt (by simp))
    have htor := (S.g.leviCivitaConnection.torsion_eq_zero_iff.mp
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (S.contMDiff_ξ.mdifferentiable (by simp) (cylImmersion p))
      (contMDiff_ambientRadField.mdifferentiable (by simp) (cylImmersion p))
    rw [hbr, sub_eq_zero] at htor
    have hφN : S.φ (cylImmersion p) (cylNormal p) = cylNormal p :=
      (cylInvariant c hc).φ_of_isNormalAt (isNormalAt_cylNormal c hc p)
    have hval : S.g.leviCivitaConnection ambientRadField (cylImmersion p)
        (S.ξ (cylImmersion p)) = c • cylNormal p := by
      rw [htor, S.leviCivita_ξ_eq_α_smul_φ, expGrwLorentzianConcircularStructure_α]
      exact congrArg (c • ·) hφN
    rw [normalConn_def, congrArg (norProj SM.g S.g cylImmersion p) (hpb.trans hval),
      norProj_smul, norProj_of_isNormalAt SM.g S.g cylImmersion (isNormalAt_cylNormal c hc p)]
  have hEs_dir : normalConn S.g.leviCivitaConnection SM.g S.g cylImmersion cylNormal p
      (cylEs p) = 0 := by
    have hmf : mfderiv IM JN cylImmersion p (cylEs p) = ambientRotField (cylImmersion p) :=
      (pushforwardVec_def cylImmersion cylEs p).symm.trans (congrFun pushforwardVec_cylEs p)
    have hpb : ((S.g.leviCivitaConnection.pullback IM cylImmersion) cylNormal p
        (cylEs p) : TangentSpace JN (cylImmersion p)) =
        S.g.leviCivitaConnection ambientRadField (cylImmersion p)
          (ambientRotField (cylImmersion p)) := by
      exact (pullback_comp_apply S.g.leviCivitaConnection cylImmersion
        (cylImmersion.contMDiff.mdifferentiable (by simp) p)
        (contMDiff_ambientRadField.mdifferentiable (by simp) (cylImmersion p))
        (cylEs p)).trans
        (congrArg (S.g.leviCivitaConnection ambientRadField (cylImmersion p)) hmf)
    have horth : inner ℝ (rotCLM (cylImmersion p).2) (radCLM (cylImmersion p).2) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [rotCLM, radCLM, cylImmersion, cylCircleMap]
      ring
    have hrr : radCLM (rotCLM (cylImmersion p).2) = rotCLM (cylImmersion p).2 := by
      ext k; fin_cases k <;> simp [radCLM, rotCLM]
    have htan : S.g.leviCivitaConnection ambientRadField (cylImmersion p)
        (ambientRotField (cylImmersion p)) = mfderiv IM JN cylImmersion p (cylEs p) := by
      rw [hmf]
      apply (tangentSpaceProdEquiv (cylImmersion p)).injective
      dsimp only [ambientRadField, ambientRotField]
      rw [leviCivita_expGrw_vertical c hc rotCLM.contDiff radCLM.contDiff (cylImmersion p),
        radCLM.fderiv, horth, mul_zero, zero_smul, hrr, tangentSpaceProdEquiv_prodVectorField]
      rfl
    rw [normalConn_def, congrArg (norProj SM.g S.g cylImmersion p) (hpb.trans htan),
      norProj_mfderiv hiso]
  conv_lhs => rw [cyl_decomp_tangent c hc p u]
  rw [normalConn_add_dir, normalConn_smul_dir, normalConn_smul_dir, hξ_dir, hEs_dir,
    smul_zero, add_zero, smul_smul]
  congr 1
  ring

private lemma cyl_leviCivita_Es_ξ (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (cylSubLCS c hc).g.leviCivitaConnection cylEs p ((cylInvariant c hc).ξ p) =
      c • cylEs p := by
  let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let SM := cylSubLCS c hc
  have : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) (⊤ : Opens ℝ) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (minSmoothness ℝ 2)
      (EuclideanSpace ℝ (Fin 1)) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 2 ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hbr : mlieBracket IM SM.ξ cylEs p = 0 := by
    have hξ_def : SM.ξ = prodVectorField (openRealUnitField (⊤ : Opens ℝ))
        (0 : Π t : EuclideanSpace ℝ (Fin 1), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) t) := by
      rw [cylSubLCS_ξ, grwUnitTimeField_def]; rfl
    rw [hξ_def]
    dsimp only [cylEs]
    exact mlieBracket_prodVectorField_horizontal_vertical
      ((contMDiff_openRealUnitField (⊤ : Opens ℝ) p.1).mdifferentiableAt (by simp))
      ((TauCeti.contMDiff_constVectorField (n := ∞) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        p.2).mdifferentiableAt (by simp))
  have htor := (SM.g.leviCivitaConnection.torsion_eq_zero_iff.mp
    SM.g.isLeviCivitaConnection_leviCivitaConnection.torsion)
    (SM.contMDiff_ξ.mdifferentiable (by simp) p)
    (contMDiff_cylEs.mdifferentiable (by simp) p)
  rw [hbr, sub_eq_zero] at htor
  rw [cylInvariant_ξ_eq, htor, SM.leviCivita_ξ_eq_α_smul_φ, cylSubLCS_α]
  rw [SM.φ_apply, cylSubLCS_η_Es c hc p, zero_smul, add_zero]

private lemma cyl_leviCivita_Es_Es_ξ_mul (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    ∃ r : ℝ,
      (cylSubLCS c hc).g.leviCivitaConnection cylEs p (cylEs p) =
        r • (cylInvariant c hc).ξ p := by
  let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let SM := cylSubLCS c hc
  let hinv := cylInvariant c hc
  let w := SM.g.leviCivitaConnection cylEs p (cylEs p)
  have hEs_ortho : SM.g p w (cylEs p) = 0 := by
    have hm := SM.g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (contMDiff_cylEs.mdifferentiable (by simp) p)
      (contMDiff_cylEs.mdifferentiable (by simp) p) (cylEs p)
    have hg_eq : (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦
        SM.g q (cylEs q) (cylEs q)) =
        (fun t : (⊤ : Opens ℝ) ↦ Real.exp (c * t.1) ^ 2) ∘ Prod.fst := by
      funext q
      rw [cylSubLCS_g_apply, cylEs, tangentSpaceProdEquiv_prodVectorField]
      simp [map_zero, TauCeti.constVectorField_apply]
    have hmv : mvfderiv IM (fun q ↦ SM.g q (cylEs q) (cylEs q)) p (cylEs p) = 0 := by
      rw [hg_eq, TauCeti.mvfderiv_comp_fst_apply, cylEs, prodVectorField_fst, Pi.zero_apply,
        map_zero]
    rw [hmv, SM.g.apply_comm p (cylEs p)] at hm
    dsimp only [w]
    linarith
  have hg_ξ_Es : SM.g p (hinv.ξ p) (cylEs p) = 0 := by
    rw [SM.g.apply_comm p (hinv.ξ p), cylInvariant_ξ_eq, ← LorentzianConcircularStructure.η_apply]
    exact cylSubLCS_η_Es c hc p
  have hg_Es_Es : SM.g p (cylEs p) (cylEs p) = Real.exp (c * p.1.1) ^ 2 := by
    rw [cylSubLCS_g_apply, cylEs, tangentSpaceProdEquiv_prodVectorField]
    simp [map_zero, TauCeti.constVectorField_apply]
  refine ⟨-(hinv.inducedLCS.η p w), ?_⟩
  have hd : w = (-(hinv.inducedLCS.η p w)) • hinv.ξ p +
      ((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) 0) • cylEs p :=
    cyl_decomp_tangent c hc p w
  have hb0 : (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) 0 = 0 := by
    have hg : SM.g p w (cylEs p) = 0 := hEs_ortho
    rw [hd, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, hg_ξ_Es, hg_Es_Es, mul_zero, zero_add] at hg
    exact (mul_eq_zero.mp hg).resolve_right (pow_ne_zero 2 (Real.exp_pos _).ne')
  exact hd.trans (by rw [hb0, zero_smul, add_zero])

private lemma cyl_leviCivita_sub_Es (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    secondFundForm (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
      (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g cylImmersion p
      ((cylInvariant c hc).inducedLCS.qsmcConnection cylEs p u) (cylEs p) =
      (-c * (cylInvariant c hc).inducedLCS.η p u) •
        secondFundForm (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
          (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g cylImmersion p
          (cylEs p) (cylEs p) := by
  let S := expGrwLorentzianConcircularStructure c hc
  let SM := cylSubLCS c hc
  let hinv := cylInvariant c hc
  have hqsmc : hinv.inducedLCS.qsmcConnection cylEs p u =
      SM.g.leviCivitaConnection cylEs p u -
        SM.g p (hinv.inducedLCS.φ p u) (cylEs p) • hinv.ξ p := by
    rw [hinv.inducedLCS.qsmcConnection_apply, hinv.inducedLCS_g, cyl_η_Es c hc p, zero_smul,
      add_zero, hinv.inducedLCS_ξ]
  obtain ⟨r, hr⟩ := cyl_leviCivita_Es_Es_ξ_mul c hc p
  let a := -(hinv.inducedLCS.η p u)
  let b := (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) 0
  have hdu : SM.g.leviCivitaConnection cylEs p u =
      (a * c) • cylEs p + (b * r) • hinv.ξ p := by
    calc SM.g.leviCivitaConnection cylEs p u
        = SM.g.leviCivitaConnection cylEs p (a • hinv.ξ p + b • cylEs p) :=
          congrArg (SM.g.leviCivitaConnection cylEs p) (cyl_decomp_tangent c hc p u)
      _ = a • SM.g.leviCivitaConnection cylEs p (hinv.ξ p) +
            b • SM.g.leviCivitaConnection cylEs p (cylEs p) := by
          rw [map_add, map_smul, map_smul]
      _ = a • (c • cylEs p) + b • (r • hinv.ξ p) := by
          rw [cyl_leviCivita_Es_ξ c hc p, hr]
      _ = (a * c) • cylEs p + (b * r) • hinv.ξ p :=
          congrArg₂ (· + ·) (smul_smul a c (cylEs p)) (smul_smul b r (hinv.ξ p))
  let c₃ := -(SM.g p (hinv.inducedLCS.φ p u) (cylEs p))
  have hqsmc' : hinv.inducedLCS.qsmcConnection cylEs p u =
      ((a * c) • cylEs p + (b * r) • hinv.ξ p) + c₃ • hinv.ξ p :=
    (hqsmc.trans (congrArg (fun v ↦ v - SM.g p (hinv.inducedLCS.φ p u) (cylEs p) • hinv.ξ p)
      hdu)).trans ((sub_eq_add_neg _ _).trans (congrArg (_ + ·) (neg_smul _ _).symm))
  let σ₀ := secondFundForm S.g.leviCivitaConnection SM.g S.g cylImmersion p
  change σ₀ (hinv.inducedLCS.qsmcConnection cylEs p u) (cylEs p) =
    (-c * hinv.inducedLCS.η p u) • σ₀ (cylEs p) (cylEs p)
  have hξ0 : σ₀ (hinv.ξ p) (cylEs p) = 0 := hinv.secondFundForm_ξ_left p (cylEs p)
  calc σ₀ (hinv.inducedLCS.qsmcConnection cylEs p u) (cylEs p)
      = σ₀ (((a * c) • cylEs p + (b * r) • hinv.ξ p) + c₃ • hinv.ξ p) (cylEs p) :=
        congrArg (σ₀ · (cylEs p)) hqsmc'
    _ = σ₀ ((a * c) • cylEs p + (b * r) • hinv.ξ p) (cylEs p) +
          σ₀ (c₃ • hinv.ξ p) (cylEs p) :=
        secondFundForm_add_left S.g.leviCivitaConnection SM.g S.g cylImmersion p _ _ _
    _ = (σ₀ ((a * c) • cylEs p) (cylEs p) + σ₀ ((b * r) • hinv.ξ p) (cylEs p)) +
          c₃ • σ₀ (hinv.ξ p) (cylEs p) :=
        congrArg₂ (· + ·)
          (secondFundForm_add_left S.g.leviCivitaConnection SM.g S.g cylImmersion p _ _ _)
          (secondFundForm_smul_left S.g.leviCivitaConnection SM.g S.g cylImmersion p _ _ _)
    _ = ((a * c) • σ₀ (cylEs p) (cylEs p) + (b * r) • σ₀ (hinv.ξ p) (cylEs p)) +
          c₃ • σ₀ (hinv.ξ p) (cylEs p) :=
        congrArg (· + c₃ • σ₀ (hinv.ξ p) (cylEs p))
          (congrArg₂ (· + ·)
            (secondFundForm_smul_left S.g.leviCivitaConnection SM.g S.g cylImmersion p _ _ _)
            (secondFundForm_smul_left S.g.leviCivitaConnection SM.g S.g cylImmersion p _ _ _))
    _ = (a * c) • σ₀ (cylEs p) (cylEs p) := by
        rw [hξ0, smul_zero, smul_zero, add_zero, add_zero]
    _ = (-c * hinv.inducedLCS.η p u) • σ₀ (cylEs p) (cylEs p) :=
        congrArg (· • σ₀ (cylEs p) (cylEs p)) (by dsimp only [a]; ring)

private lemma cyl_covDerivSFF_Es_Es_alpha_eq_one
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    covDerivSFF (expGrwLorentzianConcircularStructure 1 one_ne_zero).qsmcConnection
      (cylSubLCS 1 one_ne_zero).g (expGrwLorentzianConcircularStructure 1 one_ne_zero).g
      cylImmersion (cylInvariant 1 one_ne_zero).isometric p u (cylEs p) (cylEs p) =
      (cylInvariant 1 one_ne_zero).inducedLCS.η p u •
        secondFundForm (expGrwLorentzianConcircularStructure 1 one_ne_zero).qsmcConnection
          (cylSubLCS 1 one_ne_zero).g (expGrwLorentzianConcircularStructure 1 one_ne_zero).g
          cylImmersion p (cylEs p) (cylEs p) := by
  let S := expGrwLorentzianConcircularStructure 1 one_ne_zero
  let SM := cylSubLCS 1 one_ne_zero
  let hinv := cylInvariant 1 one_ne_zero
  have hsff_fun : (fun q ↦ secondFundForm S.g.leviCivitaConnection SM.g S.g cylImmersion q
      (cylEs q) (cylEs q)) = -cylNormal :=
    funext fun q ↦ cyl_secondFundForm_Es_Es 1 one_ne_zero q
  have hnc_neg : normalConn S.g.leviCivitaConnection SM.g S.g cylImmersion (-cylNormal) p u =
      -(normalConn S.g.leviCivitaConnection SM.g S.g cylImmersion cylNormal p u) := by
    let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    let JN := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    let EN := ℝ × EuclideanSpace ℝ (Fin 3)
    have hneg : (-cylNormal : Π q, TangentSpace JN (cylImmersion q)) =
        (fun _ : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦ (-1 : ℝ)) • cylNormal := by
      funext q; simp
    have hcomp : MDifferentiableAt IM (JN.prod 𝓘(ℝ, EN))
        (fun q ↦ TotalSpace.mk' EN (E := TangentSpace JN) (cylImmersion q)
          (ambientRadField (cylImmersion q))) p :=
      (contMDiff_ambientRadField.mdifferentiable (by simp) (cylImmersion p)).comp p
        (cylImmersion.contMDiff.mdifferentiable (by simp) p)
    let cylNormalPull : Π q, ((cylImmersion : _ → _) *ᵖ (TangentSpace JN)) q := cylNormal
    have hmd : MDifferentiableAt IM (IM.prod 𝓘(ℝ, EN))
        (fun q ↦ TotalSpace.mk' EN (E := (cylImmersion : _ → _) *ᵖ (TangentSpace JN)) q
          (cylNormal q)) p := by
      rw [mdifferentiableAt_section (IB := IM) (F := EN) (s := cylNormalPull)]
      exact ((mdifferentiableAt_totalSpace (IB := JN) (F := EN) (E := TangentSpace JN)
        (fun q ↦ TotalSpace.mk' EN (E := TangentSpace JN) (cylImmersion q)
          (ambientRadField (cylImmersion q)))).mp hcomp).2
    rw [hneg, normalConn_smul_section S.g.leviCivitaConnection SM.g S.g cylImmersion
      ((contMDiff_const (n := ∞)).mdifferentiable (by simp) p) hmd
      (isNormalAt_cylNormal 1 one_ne_zero p) u, mvfderiv_const, zero_apply, zero_smul, add_zero,
      neg_one_smul]
  change covDerivSFF S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p u
      (cylEs p) (cylEs p) =
    hinv.inducedLCS.η p u •
      secondFundForm S.qsmcConnection SM.g S.g cylImmersion p (cylEs p) (cylEs p)
  rw [hinv.covDerivSFF_qsmcConnection_apply contMDiff_cylEs contMDiff_cylEs p u, hsff_fun,
    hnc_neg, cyl_normalConn_cylNormal 1 one_ne_zero p u,
    cyl_leviCivita_sub_Es 1 one_ne_zero p u,
    secondFundForm_comm_of_torsion_eq_zero S.g.leviCivitaConnection SM.g S.g cylImmersion
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion hinv.isometric p (cylEs p)
      (hinv.inducedLCS.qsmcConnection cylEs p u),
    cyl_leviCivita_sub_Es 1 one_ne_zero p u,
    hinv.secondFundForm_qsmcConnection_eq, cyl_secondFundForm_Es_Es 1 one_ne_zero p]
  module

private lemma cyl_secondFundForm_qsmc_eq_smul_Es
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    secondFundForm (expGrwLorentzianConcircularStructure 1 one_ne_zero).qsmcConnection
      (cylSubLCS 1 one_ne_zero).g (expGrwLorentzianConcircularStructure 1 one_ne_zero).g
      cylImmersion p v w =
      (((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0) *
        ((NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) 0)) •
        secondFundForm (expGrwLorentzianConcircularStructure 1 one_ne_zero).qsmcConnection
          (cylSubLCS 1 one_ne_zero).g (expGrwLorentzianConcircularStructure 1 one_ne_zero).g
          cylImmersion p (cylEs p) (cylEs p) := by
  let S := expGrwLorentzianConcircularStructure 1 one_ne_zero
  let SM := cylSubLCS 1 one_ne_zero
  let hinv := cylInvariant 1 one_ne_zero
  let av := -(hinv.inducedLCS.η p v)
  let bv := (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0
  let aw := -(hinv.inducedLCS.η p w)
  let bw := (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) 0
  let σ := secondFundForm S.qsmcConnection SM.g S.g cylImmersion p
  change σ v w = (bv * bw) • σ (cylEs p) (cylEs p)
  have hv : σ v w = bv • σ (cylEs p) w := by
    calc σ v w = σ (av • hinv.ξ p + bv • cylEs p) w :=
          congrArg (σ · w) (cyl_decomp_tangent 1 one_ne_zero p v)
      _ = σ (av • hinv.ξ p) w + σ (bv • cylEs p) w :=
          secondFundForm_add_left S.qsmcConnection SM.g S.g cylImmersion p _ _ _
      _ = av • σ (hinv.ξ p) w + bv • σ (cylEs p) w :=
          congrArg₂ (· + ·)
            (secondFundForm_smul_left S.qsmcConnection SM.g S.g cylImmersion p _ _ _)
            (secondFundForm_smul_left S.qsmcConnection SM.g S.g cylImmersion p _ _ _)
      _ = bv • σ (cylEs p) w := by
          dsimp only [σ]
          rw [hinv.secondFundForm_qsmcConnection_ξ_left p w, smul_zero, zero_add]
  have hw : σ (cylEs p) w = bw • σ (cylEs p) (cylEs p) := by
    calc σ (cylEs p) w = σ (cylEs p) (aw • hinv.ξ p + bw • cylEs p) :=
          congrArg (σ (cylEs p)) (cyl_decomp_tangent 1 one_ne_zero p w)
      _ = σ (cylEs p) (aw • hinv.ξ p) + σ (cylEs p) (bw • cylEs p) :=
          secondFundForm_add_right S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p _ _ _
      _ = aw • σ (cylEs p) (hinv.ξ p) + bw • σ (cylEs p) (cylEs p) :=
          congrArg₂ (· + ·)
            (secondFundForm_smul_right S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ _ _)
            (secondFundForm_smul_right S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ _ _)
      _ = bw • σ (cylEs p) (cylEs p) := by
          dsimp only [σ]
          rw [hinv.secondFundForm_qsmcConnection_ξ_right p (cylEs p), smul_zero, zero_add]
  exact (hv.trans (congrArg (bv • ·) hw)).trans (smul_smul bv bw _)

/-- When `c = 1` (LP-Sasakian case `α = 1`), the second fundamental form of `cylImmersion` is
`1`-form recurrent with respect to `(expGrwLorentzianConcircularStructure 1 _).qsmcConnection` with
recurrence `1`-form `θ = hinv.inducedLCS.η`: `(∇̄̃_u σ̄)(v, w) = η_M(u) • σ̄(v, w)`. -/
theorem cyl_isRecurrentSFF_alpha_eq_one :
    IsRecurrentSFF (expGrwLorentzianConcircularStructure 1 one_ne_zero).qsmcConnection
      (cylSubLCS 1 one_ne_zero).g (expGrwLorentzianConcircularStructure 1 one_ne_zero).g
      cylImmersion (cylInvariant 1 one_ne_zero).isometric := by
  let S := expGrwLorentzianConcircularStructure 1 one_ne_zero
  let SM := cylSubLCS 1 one_ne_zero
  let hinv := cylInvariant 1 one_ne_zero
  rw [isRecurrentSFF_def]
  refine ⟨hinv.inducedLCS.η, fun hX ↦ hinv.inducedLCS.contMDiff_η_apply hX, fun p u v w ↦ ?_⟩
  let av := -(hinv.inducedLCS.η p v)
  let bv := (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2) 0
  let aw := -(hinv.inducedLCS.η p w)
  let bw := (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2) 0
  let D := covDerivSFF S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p u
  let σ₀ := secondFundForm S.qsmcConnection SM.g S.g cylImmersion p (cylEs p) (cylEs p)
  have hξ_r (a : TangentSpace _ p) : D a (hinv.ξ p) = 0 := by
    dsimp only [D]
    rw [hinv.covDerivSFF_qsmcConnection_ξ_right, expGrwLorentzianConcircularStructure_α,
      sub_self, neg_zero, zero_smul]
  have hξ_l (b : TangentSpace _ p) : D (hinv.ξ p) b = 0 := by
    dsimp only [D]
    rw [hinv.covDerivSFF_qsmcConnection_ξ_left, expGrwLorentzianConcircularStructure_α,
      sub_self, neg_zero, zero_smul]
  have hDv : D v w = bv • D (cylEs p) w := by
    calc D v w = D (av • hinv.ξ p + bv • cylEs p) w :=
          congrArg (D · w) (cyl_decomp_tangent 1 one_ne_zero p v)
      _ = D (av • hinv.ξ p) w + D (bv • cylEs p) w :=
          covDerivSFF_add_second S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p u _ _ _
      _ = av • D (hinv.ξ p) w + bv • D (cylEs p) w :=
          congrArg₂ (· + ·)
            (covDerivSFF_smul_second S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ u _ _)
            (covDerivSFF_smul_second S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ u _ _)
      _ = bv • D (cylEs p) w := by rw [hξ_l w, smul_zero, zero_add]
  have hDw : D (cylEs p) w = bw • D (cylEs p) (cylEs p) := by
    calc D (cylEs p) w = D (cylEs p) (aw • hinv.ξ p + bw • cylEs p) :=
          congrArg (D (cylEs p)) (cyl_decomp_tangent 1 one_ne_zero p w)
      _ = D (cylEs p) (aw • hinv.ξ p) + D (cylEs p) (bw • cylEs p) :=
          covDerivSFF_add_third S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p u _ _ _
      _ = aw • D (cylEs p) (hinv.ξ p) + bw • D (cylEs p) (cylEs p) :=
          congrArg₂ (· + ·)
            (covDerivSFF_smul_third S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ u _ _)
            (covDerivSFF_smul_third S.qsmcConnection SM.g S.g cylImmersion hinv.isometric p
              _ u _ _)
      _ = bw • D (cylEs p) (cylEs p) := by rw [hξ_r (cylEs p), smul_zero, zero_add]
  change D v w = hinv.inducedLCS.η p u •
    secondFundForm S.qsmcConnection SM.g S.g cylImmersion p v w
  calc D v w = (bv * bw) • D (cylEs p) (cylEs p) :=
        (hDv.trans (congrArg (bv • ·) hDw)).trans (smul_smul bv bw _)
    _ = (bv * bw) • (hinv.inducedLCS.η p u • σ₀) :=
        congrArg ((bv * bw) • ·) (cyl_covDerivSFF_Es_Es_alpha_eq_one p u)
    _ = ((bv * bw) * hinv.inducedLCS.η p u) • σ₀ := smul_smul _ _ _
    _ = (hinv.inducedLCS.η p u * (bv * bw)) • σ₀ :=
        congrArg (· • σ₀) (mul_comm _ _)
    _ = hinv.inducedLCS.η p u • ((bv * bw) • σ₀) := (smul_smul _ _ _).symm
    _ = hinv.inducedLCS.η p u • secondFundForm S.qsmcConnection SM.g S.g cylImmersion p v w :=
        congrArg (hinv.inducedLCS.η p u • ·) (cyl_secondFundForm_qsmc_eq_smul_Es p v w).symm

/-! ### Totally Geodesic Linear Plane Witness in `expGrwLorentzianConcircularStructure` -/

private def tgSubIota : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight (EuclideanSpace.single (0 : Fin 3) 1)

private def tgSubImmersion :
    C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
      𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯ :=
  ⟨fun p ↦ (p.1, tgSubIota p.2),
    contMDiff_fst.prodMk (tgSubIota.contDiff.contMDiff.comp contMDiff_snd)⟩

private lemma mfderiv_tgSubImmersion (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1))
    (u : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p) :
    tangentSpaceProdEquiv (tgSubImmersion p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
          (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) tgSubImmersion p u) =
      ((tangentSpaceProdEquiv p u).1,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (tgSubImmersion p).2).symm
          (tgSubIota (NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2))) := by
  have hdf₁ := hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p
  have hdf₂ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) ↦ tgSubIota q.2) p
      (tgSubIota.comp
        (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p.2))) :=
    (tgSubIota.hasFDerivAt).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p)
  have hdf := (hdf₁.prodMk hdf₂).mfderiv
  rw [show (tgSubImmersion : _ → _) = fun q ↦ (q.1, tgSubIota q.2) from rfl, hdf,
    tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_apply]
  rfl

private lemma tgSub_isPseudoIsometricImmersion (c : ℝ) (hc : c ≠ 0) :
    IsPseudoIsometricImmersion (cylSubLCS c hc).g
      (expGrwLorentzianConcircularStructure c hc).g tgSubImmersion := by
  rw [isPseudoIsometricImmersion_def]
  intro p u v
  have hfst : (tgSubImmersion p).1 = p.1 := rfl
  rw [expGrwLorentzianConcircularStructure_g_apply, cylSubLCS_g_apply,
    mfderiv_tgSubImmersion p u, mfderiv_tgSubImmersion p v,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hfst]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one]
  simp [tgSubIota]

private lemma tgSub_mfderiv_ξ (c : ℝ) (hc : c ≠ 0)
    (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) tgSubImmersion p ((cylSubLCS c hc).ξ p) =
      (expGrwLorentzianConcircularStructure c hc).ξ (tgSubImmersion p) := by
  apply (tangentSpaceProdEquiv (tgSubImmersion p)).injective
  rw [mfderiv_tgSubImmersion p ((cylSubLCS c hc).ξ p), expGrwLorentzianConcircularStructure_ξ,
    cylSubLCS_ξ, tangentSpaceProdEquiv_grwUnitTimeField,
    tangentSpaceProdEquiv_grwUnitTimeField]
  simp only [map_zero]
  exact Prod.ext (by cases p; rfl) rfl

private lemma tgSubInvariant (c : ℝ) (hc : c ≠ 0) :
    IsInvariantSubmanifold (expGrwLorentzianConcircularStructure c hc)
      (cylSubLCS c hc).g tgSubImmersion :=
  IsInvariantSubmanifold.of_ξ_tan (tgSub_isPseudoIsometricImmersion c hc) fun p ↦
    ⟨(cylSubLCS c hc).ξ p, tgSub_mfderiv_ξ c hc p⟩

private lemma tgSubInvariant_ξ_eq (c : ℝ) (hc : c ≠ 0) :
    (tgSubInvariant c hc).ξ = (cylSubLCS c hc).ξ := by
  funext p
  apply (tgSubInvariant c hc).isometric.injective_mfderiv p
  rw [(tgSubInvariant c hc).mfderiv_ξ, tgSub_mfderiv_ξ]

private def ambientE0Field : Π q : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3),
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) q :=
  prodVectorField (0 : Π t : (⊤ : Opens ℝ), TangentSpace 𝓘(ℝ, ℝ) t)
    (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (NormedSpace.fromTangentSpace y).symm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

private lemma contMDiff_ambientE0Field : CMDiff ∞ (T% ambientE0Field) :=
  contMDiff_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)))
    ((contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
      (V := fun _ : EuclideanSpace ℝ (Fin 3) ↦ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).2
      contDiff_const)

private lemma pushforwardVec_tgSub_cylEs :
    pushforwardVec tgSubImmersion cylEs = fun p ↦ ambientE0Field (tgSubImmersion p) := by
  funext p
  apply (tangentSpaceProdEquiv (tgSubImmersion p)).injective
  rw [ambientE0Field, tangentSpaceProdEquiv_prodVectorField, pushforwardVec_def,
    mfderiv_tgSubImmersion]
  have hEs : tangentSpaceProdEquiv p (cylEs p) =
      (0, TauCeti.constVectorField (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) p.2) := by
    rw [cylEs, tangentSpaceProdEquiv_prodVectorField]; rfl
  rw [hEs]
  refine Prod.ext (by cases p; rfl) ?_
  apply (NormedSpace.fromTangentSpace (tgSubImmersion p).2).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, TauCeti.constVectorField_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  ext k
  fin_cases k <;> simp [tgSubIota]

private lemma tgSub_isTotallyGeodesic (c : ℝ) (hc : c ≠ 0) :
    IsTotallyGeodesic (expGrwLorentzianConcircularStructure c hc).g.leviCivitaConnection
      (cylSubLCS c hc).g (expGrwLorentzianConcircularStructure c hc).g tgSubImmersion := by
  let IM := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
  let JN := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  let S := expGrwLorentzianConcircularStructure c hc
  let SM := cylSubLCS c hc
  let hinv := tgSubInvariant c hc
  have hiso := tgSub_isPseudoIsometricImmersion c hc
  have hEs_Es (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
      secondFundForm S.g.leviCivitaConnection SM.g S.g tgSubImmersion p (cylEs p) (cylEs p) =
        0 := by
    rw [secondFundForm_eq_norProj_pullback S.g.leviCivitaConnection SM.g S.g tgSubImmersion hiso
      (contMDiff_cylEs.mdifferentiable (by simp) p) (cylEs p)]
    have hmf : mfderiv IM JN tgSubImmersion p (cylEs p) = ambientE0Field (tgSubImmersion p) :=
      (pushforwardVec_def tgSubImmersion cylEs p).symm.trans (congrFun pushforwardVec_tgSub_cylEs p)
    have hpb : ((S.g.leviCivitaConnection.pullback IM tgSubImmersion)
        (pushforwardVec tgSubImmersion cylEs) p (cylEs p) :
        TangentSpace JN (tgSubImmersion p)) =
        S.g.leviCivitaConnection ambientE0Field (tgSubImmersion p)
          (ambientE0Field (tgSubImmersion p)) := by
      rw [pushforwardVec_tgSub_cylEs]
      exact (pullback_comp_apply S.g.leviCivitaConnection tgSubImmersion
        (tgSubImmersion.contMDiff.mdifferentiable (by simp) p)
        (contMDiff_ambientE0Field.mdifferentiable (by simp) (tgSubImmersion p)) (cylEs p)).trans
        (congrArg (S.g.leviCivitaConnection ambientE0Field (tgSubImmersion p)) hmf)
    rw [congrArg (norProj SM.g S.g tgSubImmersion p) hpb]
    have htan : S.g.leviCivitaConnection ambientE0Field (tgSubImmersion p)
        (ambientE0Field (tgSubImmersion p)) =
        (c * Real.exp (2 * c * (tgSubImmersion p).1.1) *
          inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) •
          mfderiv IM JN tgSubImmersion p (SM.ξ p) := by
      apply (tangentSpaceProdEquiv (tgSubImmersion p)).injective
      dsimp only [ambientE0Field]
      rw [leviCivita_expGrw_vertical c hc contDiff_const contDiff_const
        (tgSubImmersion p), (hasFDerivAt_const _ _).fderiv, zero_apply, map_zero,
        tgSub_mfderiv_ξ c hc p, expGrwLorentzianConcircularStructure_ξ, map_smul,
        tangentSpaceProdEquiv_grwUnitTimeField, Prod.smul_mk, smul_zero]
    rw [htan, norProj_smul, norProj_mfderiv hiso, smul_zero]
  rw [isTotallyGeodesic_iff]
  intro p u v
  rw [cylSubLCS_decomp_tangent c hc p u, cylSubLCS_decomp_tangent c hc p v,
    ← tgSubInvariant_ξ_eq c hc,
    secondFundForm_add_left, secondFundForm_smul_left, secondFundForm_smul_left,
    hinv.secondFundForm_ξ_left, smul_zero, zero_add,
    secondFundForm_add_right S.g.leviCivitaConnection SM.g S.g tgSubImmersion hiso,
    secondFundForm_smul_right S.g.leviCivitaConnection SM.g S.g tgSubImmersion hiso,
    secondFundForm_smul_right S.g.leviCivitaConnection SM.g S.g tgSubImmersion hiso,
    hinv.secondFundForm_ξ_right, smul_zero, zero_add, hEs_Es, smul_zero, smul_zero]

/-! ### Packaged Witnesses and Existential Theorems -/

private def cylS2 :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  expGrwLorentzianConcircularStructure 2 (by norm_num)

private def cylSM2 :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  cylSubLCS 2 (by norm_num)

private lemma cylInv2 : IsInvariantSubmanifold cylS2 cylSM2.g cylImmersion :=
  cylInvariant 2 (by norm_num)

private lemma tgInv2 : IsInvariantSubmanifold cylS2 cylSM2.g tgSubImmersion :=
  tgSubInvariant 2 (by norm_num)

private lemma tgInv2_tg :
    IsTotallyGeodesic cylS2.g.leviCivitaConnection cylSM2.g cylS2.g tgSubImmersion :=
  tgSub_isTotallyGeodesic 2 (by norm_num)

private lemma tgInv2_α_ne_one (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    cylS2.α (tgSubImmersion p) ≠ 1 := by
  rw [cylS2, expGrwLorentzianConcircularStructure_α]
  norm_num

private lemma cylInv2_not_tg :
    ¬ IsTotallyGeodesic cylS2.g.leviCivitaConnection cylSM2.g cylS2.g cylImmersion :=
  cyl_not_isTotallyGeodesic 2 (by norm_num)

private lemma cylInv2_α_ne_one (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    cylS2.α (cylImmersion p) ≠ 1 := by
  rw [cylS2, expGrwLorentzianConcircularStructure_α]
  norm_num

private def cylS1 :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)) :=
  expGrwLorentzianConcircularStructure 1 one_ne_zero

private def cylSM1 :
    LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
      ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :=
  cylSubLCS 1 one_ne_zero

private lemma cylInv1 : IsInvariantSubmanifold cylS1 cylSM1.g cylImmersion :=
  cylInvariant 1 one_ne_zero

private lemma cylInv1_rec :
    IsRecurrentSFF cylS1.qsmcConnection cylSM1.g cylS1.g cylImmersion cylInv1.isometric :=
  cyl_isRecurrentSFF_alpha_eq_one

private lemma cylInv1_not_tg :
    ¬ IsTotallyGeodesic cylS1.g.leviCivitaConnection cylSM1.g cylS1.g cylImmersion :=
  cyl_not_isTotallyGeodesic 1 one_ne_zero

private lemma cylInv1_α_eq_one (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    cylS1.α (cylImmersion p) = 1 :=
  expGrwLorentzianConcircularStructure_α 1 one_ne_zero (cylImmersion p)

private lemma cylInv2_sff_Es_ne_zero :
    let p₀ : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) := (⟨0, trivial⟩, 0)
    secondFundForm cylS2.g.leviCivitaConnection cylSM2.g cylS2.g cylImmersion p₀
      (cylEs p₀) (cylEs p₀) ≠ 0 := by
  intro p₀ h0
  rw [cylS2, cylSM2, cyl_secondFundForm_Es_Es 2 (by norm_num) p₀, neg_eq_zero] at h0
  exact cylNormal_ne_zero p₀ h0

private lemma cylInv2_η_Es (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)) :
    cylInv2.inducedLCS.η p (cylEs p) = 0 :=
  cyl_η_Es 2 (by norm_num) p

attribute [local irreducible] cylS2 cylSM2 cylS1 cylSM1 cylImmersion tgSubImmersion

/-- **Counterexample to the `+ η(Z) σ(X, φ Z) - η(Z) σ(Y, φ Z)` normal curvature formula**:
on the connected `2`-dimensional circular cylinder (`m = 2`) in the connected `4`-dimensional
(`n = 4 > 2`, `m < n`) `(LCS)_4`-manifold `expGrwLorentzianConcircularStructure 2`, there exist
smooth tangent vector fields `X, Y, Z` and a point `x` at which adding
`+ η(Z) σ(X, φ Z) - η(Z) σ(Y, φ Z)` to the normal Gauss--Codazzi formula fails. -/
theorem exists_counterexample_printed_qsmc_gauss_nor :
    ∃ (S : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))
      (gM : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)))
      (f : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
        𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯)
      (hinv : IsInvariantSubmanifold S gM f)
      (X Y Z : Π x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1),
        TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) x)
      (x : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 ∧
      CMDiff ∞ (T% X) ∧ CMDiff ∞ (T% Y) ∧ CMDiff ∞ (T% Z) ∧
      norProj gM S.g f x
          (S.qsmcConnection.curvatureTensor (f x)
            (mfderiv _ _ f x (X x)) (mfderiv _ _ f x (Y x)) (mfderiv _ _ f x (Z x))) ≠
        secondFundForm S.g.leviCivitaConnection gM S.g f x (X x)
            (gM.leviCivitaConnection Z x (Y x)) -
          secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x)
            (gM.leviCivitaConnection Z x (X x)) +
          normalConn S.g.leviCivitaConnection gM S.g f
            (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (Z y)) x (X x) -
          normalConn S.g.leviCivitaConnection gM S.g f
            (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (X y) (Z y)) x (Y x) +
          hinv.inducedLCS.η x (Z x) •
            secondFundForm S.g.leviCivitaConnection gM S.g f x (X x)
              (hinv.inducedLCS.φ x (Z x)) -
          hinv.inducedLCS.η x (Z x) •
            secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x)
              (hinv.inducedLCS.φ x (Z x)) -
          secondFundForm S.g.leviCivitaConnection gM S.g f x (mlieBracket _ X Y x) (Z x) := by
  let p₀ : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1) := (⟨0, trivial⟩, 0)
  let Z : Π p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1),
      TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) p := cylEs + cylInv2.ξ
  have hZ : CMDiff ∞ (T% Z) := contMDiff_cylEs.add_section cylInv2.contMDiff_ξ
  refine ⟨cylS2, cylSM2.g, cylImmersion, cylInv2, cylEs, cylInv2.ξ, Z, p₀, ?_, ?_,
    contMDiff_cylEs, cylInv2.contMDiff_ξ, hZ, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  · intro hbad
    have htrue := cylInv2.norProj_curvatureTensor_qsmcConnection_eq contMDiff_cylEs
      cylInv2.contMDiff_ξ hZ p₀
    have hcancel : ∀ {V : Type} [AddCommGroup V] (a u₁ u₂ b : V),
        a - b = a + u₁ - u₂ - b → u₁ - u₂ = 0 := by
      intros V _ a u₁ u₂ b h
      exact eq_of_sub_eq_zero (by
        calc (u₁ - u₂) - 0 = (a + u₁ - u₂ - b) - (a - b) := by abel
          _ = 0 := sub_eq_zero.mpr h.symm)
    have hextra : cylInv2.inducedLCS.η p₀ (Z p₀) •
          secondFundForm cylS2.g.leviCivitaConnection cylSM2.g cylS2.g cylImmersion p₀ (cylEs p₀)
            (cylInv2.inducedLCS.φ p₀ (Z p₀)) -
        cylInv2.inducedLCS.η p₀ (Z p₀) •
          secondFundForm cylS2.g.leviCivitaConnection cylSM2.g cylS2.g cylImmersion p₀
            (cylInv2.ξ p₀) (cylInv2.inducedLCS.φ p₀ (Z p₀)) = 0 :=
      hcancel _ _ _ _ (htrue.symm.trans hbad)
    have hηZ : cylInv2.inducedLCS.η p₀ (Z p₀) = -1 := by
      change cylInv2.inducedLCS.η p₀ (cylEs p₀ + cylInv2.ξ p₀) = -1
      rw [map_add, cylInv2_η_Es, ← cylInv2.inducedLCS_ξ, cylInv2.inducedLCS.η_ξ, zero_add]
    have hφZ : cylInv2.inducedLCS.φ p₀ (Z p₀) = cylEs p₀ := by
      change cylInv2.inducedLCS.φ p₀ (cylEs p₀ + cylInv2.ξ p₀) = cylEs p₀
      rw [map_add, ← cylInv2.inducedLCS_ξ, cylInv2.inducedLCS.φ_ξ, add_zero,
        LorentzianConcircularStructure.φ_apply, cylInv2_η_Es, zero_smul, add_zero]
    rw [hηZ, hφZ, cylInv2.secondFundForm_ξ_left, smul_zero, sub_zero, neg_one_smul,
      neg_eq_zero] at hextra
    exact cylInv2_sff_Es_ne_zero hextra

/-- **Counterexample showing necessity of `α ≠ 1` in QSMC recurrence equivalence**:
on the connected `2`-dimensional circular cylinder (`m = 2`) in the connected `4`-dimensional
LP-Sasakian (`α = 1`, `n = 4 > 2`, `m < n`) manifold `expGrwLorentzianConcircularStructure 1`, the
second fundamental form is `1`-form recurrent with respect to `S.qsmcConnection` yet `M` is not
totally geodesic. -/
theorem exists_counterexample_printed_thm54_alpha_eq_one :
    ∃ (S : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))
      (gM : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)))
      (f : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
        𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯)
      (hinv : IsInvariantSubmanifold S gM f),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 ∧
      (∀ x, S.α (f x) = 1) ∧
      IsRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ∧
      ¬ IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f :=
  ⟨cylS1, cylSM1.g, cylImmersion, cylInv1,
    by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin],
    by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin],
    cylInv1_α_eq_one, cylInv1_rec, cylInv1_not_tg⟩

/-- **Two-sided joint intended-domain non-vacuity of the five-way QSMC recurrence equivalence**:
on the connected `4`-dimensional `(LCS)_4`-manifold `expGrwLorentzianConcircularStructure 2`
(`n = 4 > 2`, `α = 2 ≠ 1`) and connected `2`-dimensional submanifold domain (`m = 2 < 4`), there
exist both:
- a totally geodesic invariant submanifold `f_pos` with `∀ x, S.α (f_pos x) ≠ 1` satisfying all
  four QSMC recurrence conditions, and
- a non-totally-geodesic invariant submanifold `f_neg` with `∀ x, S.α (f_neg x) ≠ 1` refuting all
  four QSMC recurrence conditions. -/
theorem exists_nonvacuity_qsmc_recurrent_dichotomy :
    ∃ (S : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))
      (gM : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
        (M := (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1)))
      (f_pos f_neg : C^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 1);
        𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)⟯)
      (hinv_pos : IsInvariantSubmanifold S gM f_pos)
      (hinv_neg : IsInvariantSubmanifold S gM f_neg),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 ∧
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 ∧
      (∀ x, S.α (f_pos x) ≠ 1) ∧
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f_pos ∧
      IsRecurrentSFF S.qsmcConnection gM S.g f_pos hinv_pos.isometric ∧
      IsTwoRecurrentSFF S.qsmcConnection gM S.g f_pos hinv_pos.isometric ∧
      IsGeneralizedTwoRecurrentSFF S.qsmcConnection gM S.g f_pos hinv_pos.isometric ∧
      HasParallelThirdFundForm S.qsmcConnection gM S.g f_pos hinv_pos.isometric ∧
      (∀ x, S.α (f_neg x) ≠ 1) ∧
      ¬ IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f_neg ∧
      ¬ IsRecurrentSFF S.qsmcConnection gM S.g f_neg hinv_neg.isometric ∧
      ¬ IsTwoRecurrentSFF S.qsmcConnection gM S.g f_neg hinv_neg.isometric ∧
      ¬ IsGeneralizedTwoRecurrentSFF S.qsmcConnection gM S.g f_neg hinv_neg.isometric ∧
      ¬ HasParallelThirdFundForm S.qsmcConnection gM S.g f_neg hinv_neg.isometric := by
  refine ⟨cylS2, cylSM2.g, tgSubImmersion, cylImmersion, tgInv2, cylInv2,
    by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin],
    by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin],
    tgInv2_α_ne_one, tgInv2_tg,
    (tgInv2.isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic tgInv2_α_ne_one).mpr tgInv2_tg,
    (tgInv2.isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic tgInv2_α_ne_one).mpr tgInv2_tg,
    (tgInv2.isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
      tgInv2_α_ne_one).mpr tgInv2_tg,
    (tgInv2.hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic
      tgInv2_α_ne_one).mpr tgInv2_tg,
    cylInv2_α_ne_one, cylInv2_not_tg,
    fun h ↦ cylInv2_not_tg ((cylInv2.isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
      cylInv2_α_ne_one).mp h),
    fun h ↦ cylInv2_not_tg ((cylInv2.isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
      cylInv2_α_ne_one).mp h),
    fun h ↦ cylInv2_not_tg
      ((cylInv2.isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
        cylInv2_α_ne_one).mp h),
    fun h ↦ cylInv2_not_tg ((cylInv2.hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic
      cylInv2_α_ne_one).mp h)⟩

end CylinderWitness

end Papers.arxiv_1706_09159

end
