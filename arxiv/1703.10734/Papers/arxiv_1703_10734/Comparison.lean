module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.PpWaveSymmetry
public import Papers.arxiv_1703_10734.PureRadiationType
public import Papers.arxiv_1703_10734.PureRadiationWeakSymm

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: Comparison of Pure Radiation and pp-Wave Metrics and Joint Non-Vacuity

Formalizes the Section 4 comparison (`main.tex` lines 563–588) between the pure radiation metric
`\eqref{prm}` (`prmMetric`) and the pp-wave metric `\eqref{ppwm}` (`ppWaveMetric`), covering:
* rank-1 energy-momentum decomposition and exact rank formulas for nonzero `T`;
* unconditional equivalence between cyclic parallel and covariantly constant energy-momentum
  tensor `T` for `prmMetric` (correcting the discrepancy in Theorem 3.2(iii) and Dissimilarity 3);
* **Similarities 1–12** (`comparison_similarity_1` through `comparison_similarity_12`), including
  both Mantica–Molinari `IsCompatible04` and first-slot `IsCompatibleLiteral04` compatibility for
  `R` and `C` in Similarity 6, and `R · T = 0` in Similarity 12;
* **Dissimilarities 1–3** (`comparison_dissimilarity_1` through `comparison_dissimilarity_3`);
* a concrete smooth joint non-vacuity witness `nonVacuityPoly(u, r, x, y) = x³ / 6 + x² + x y +
  y² / 2` realizing Lorentzian signature, all 12 similarities, the valid dissimilarities, and
  simultaneous non-vanishing of `R`, `S`, `C`, `P`, `T`, `P · ℛ`, `P · P`, `div R`, `div C`, and
  `div P` (`comparison_joint_nonvacuity`).

## Main declarations

* `Papers.«arxiv-1703.10734».bilinRank_smul_oneFormTensorProduct`,
  `Papers.«arxiv-1703.10734».energyMomentumTensor_prmMetric_eq_smul_du`,
  `Papers.«arxiv-1703.10734».energyMomentumTensor_ppWaveMetric_eq_smul_du`,
  `Papers.«arxiv-1703.10734».bilinRank_energyMomentum_prmMetric_eq_one`,
  `Papers.«arxiv-1703.10734».bilinRank_energyMomentum_ppWaveMetric_eq_one`,
  `isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02_uncond`
* **Similarities 1–12** (`comparison_similarity_1` through `comparison_similarity_12`)
* **Dissimilarities 1–3** (`comparison_dissimilarity_1` through `comparison_dissimilarity_3`)
* `Papers.«arxiv-1703.10734».nonVacuityPoly`,
  `Papers.«arxiv-1703.10734».comparison_joint_nonvacuity`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 563–588).

## Formalization Notes

* **Similarities 7, 8, 10 (`main.tex` L574–575, L577)**: require the nowhere-vanishing
  hypotheses (`w₃₃ + w₄₄ ≠ 0` and `4 w₃₄² + (w₄₄ - w₃₃)² ≠ 0`, and analogously for `h`).
* **Dissimilarity 3 (`main.tex` L587)**: claims that `T` being cyclic parallel iff parallel holds
  for `ppWaveMetric` but fails for `prmMetric`;
  `isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02_uncond` shows the equivalence
  holds unconditionally for `prmMetric` as well (see `PureRadiationErrata.lean` and
  `Papers/arxiv-1703.10734/README.md`).

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Rank-One Energy-Momentum Helpers and Unconditional `T` Equivalence -/

section ComparisonHelpers

/-- A nonzero scalar multiple of a rank-1 symmetric square `η ⊗ η` (`η ≠ 0`) has bilinear rank 1.
-/
theorem bilinRank_smul_oneFormTensorProduct {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {α : ℝ} (hα : α ≠ 0) {η : V →ₗ[ℝ] ℝ} (hη : η ≠ 0) :
    bilinRank (α • oneFormTensorProduct η η) = 1 := by
  let B := α • oneFormTensorProduct η η
  have hle : bilinRank B ≤ 1 := by
    let S₀ : Submodule ℝ (V →ₗ[ℝ] ℝ) := Submodule.span ℝ {η}
    have hrange : LinearMap.range B ≤ S₀ := by
      rintro _ ⟨u, rfl⟩
      have hline : B u = (α * η u) • η := by
        ext v; simp [B, LinearMap.smul_apply, oneFormTensorProduct_apply, smul_eq_mul, mul_assoc]
      rw [hline]
      exact Submodule.smul_mem S₀ _ (Submodule.subset_span rfl)
    exact (bilinRank_le_of_range_le hrange).trans (finrank_span_singleton hη).le
  have hpos : 0 < bilinRank B := by
    obtain ⟨u, hu⟩ : ∃ u : V, η u ≠ 0 := by
      by_contra h0; push Not at h0; exact hη (LinearMap.ext h0)
    have hBu : B u ≠ 0 := by
      intro h0
      have h0' := LinearMap.congr_fun h0 u
      simp only [B, LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply,
        LinearMap.zero_apply] at h0'
      exact hu (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hα))
    have hnt : Nontrivial (LinearMap.range B) :=
      ⟨⟨⟨B u, ⟨u, rfl⟩⟩, 0, fun h ↦ hBu (congrArg Subtype.val h)⟩⟩
    rw [bilinRank_def]
    exact Module.finrank_pos
  exact le_antisymm hle hpos

/-- Closed-form `T = ρ (du ⊗ du)` expression for `prmMetric`. -/
theorem energyMomentumTensor_prmMetric_eq_smul_du (w : Coord4 → ℝ)
    (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) (c G_grav : ℝ) (z : halfSpace4) :
    energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z =
      (-(c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1)) /
          (16 * Real.pi * G_grav)) •
        oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [energyMomentumTensor_prmMetric_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp

/-- Closed-form `T = ρ (du ⊗ du)` expression for `ppWaveMetric`. -/
theorem energyMomentumTensor_ppWaveMetric_eq_smul_du (h : Coord4 → ℝ)
    (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (c G_grav : ℝ) (z : halfSpace4) :
    energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav z =
      (c ^ 4 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) / (16 * Real.pi * G_grav)) •
        oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [energyMomentumTensor_ppWaveMetric_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp

/-- Whenever `c ≠ 0`, `G_grav ≠ 0`, and `(w₃₃ + w₄₄)(z) ≠ 0`, the energy-momentum tensor of
`prmMetric` has bilinear rank `1` at `z`. -/
theorem bilinRank_energyMomentum_prmMetric_eq_one (w : Coord4 → ℝ)
    (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) {c G_grav : ℝ} (hc : c ≠ 0) (hG : G_grav ≠ 0) {z : halfSpace4}
    (hw_nz : pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0) :
    bilinRank (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z) = 1 := by
  rw [energyMomentumTensor_prmMetric_eq_smul_du]
  have hnum : -(c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc)
      (pow_ne_zero 2 hp)) (halfSpace4_x_ne_zero z)) hw_nz)
  have hden : 16 * Real.pi * G_grav ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  exact bilinRank_smul_oneFormTensorProduct (div_ne_zero hnum hden) (coordOneForm4_ne_zero 0 z)

/-- Whenever `c ≠ 0`, `G_grav ≠ 0`, and `(h₃₃ + h₄₄)(z) ≠ 0`, the energy-momentum tensor of
`ppWaveMetric` has bilinear rank `1` at `z`. -/
theorem bilinRank_energyMomentum_ppWaveMetric_eq_one (h : Coord4 → ℝ)
    (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    {c G_grav : ℝ} (hc : c ≠ 0) (hG : G_grav ≠ 0) {z : halfSpace4}
    (hh_nz : pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    bilinRank (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav z) = 1 := by
  rw [energyMomentumTensor_ppWaveMetric_eq_smul_du]
  have hnum : c ^ 4 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 hc) hh_nz
  have hden : 16 * Real.pi * G_grav ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  exact bilinRank_smul_oneFormTensorProduct (div_ne_zero hnum hden) (coordOneForm4_ne_zero 0 z)

/-- Unconditional equivalence on `prmMetric`: for every `c, G_grav : ℝ`, the energy-momentum tensor
`T` is cyclic parallel if and only if it is covariantly constant (`∇T = 0`). -/
theorem isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02_uncond
    (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) (c G_grav : ℝ) :
    IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      IsSymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) := by
  by_cases hk : c ^ 4 / (8 * Real.pi * G_grav) = 0
  · refine ⟨fun _ ↦ ?_, fun h ↦ h.isCyclicParallelSumBilin⟩
    rw [isSymmetric02_iff]; intro z v x₁ x₂
    rw [covDeriv02_coord_expand]
    refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covDeriv02_prm_energyMomentum_eq, prmNablaTEntry_def, hk, zero_mul, mul_zero]
  · have hc : c ≠ 0 := fun h0 ↦ hk (by simp [h0])
    have hG : G_grav ≠ 0 := fun h0 ↦ hk (by simp [h0])
    exact isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02 w hw_smooth hw_indep_r
      p hp c G_grav hc hG

end ComparisonHelpers

/-! ### 2. Section 4 Comparison: Similarities 1–12 and Dissimilarities 1–3 -/

section ComparisonMain

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)
  (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
  (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)

/-- Similarity 1 (`main.tex` line 568): both `prmMetric` and `ppWaveMetric` have vanishing scalar
curvature. -/
theorem comparison_similarity_1 :
    (∀ z : halfSpace4, scalarCurv (prmMetric w hw_smooth hw_indep_r p hp) z = 0) ∧
      (∀ z : halfSpace4, scalarCurv (ppWaveMetric h hh_smooth hh_indep_r) z = 0) :=
  ⟨scalarCurv_prmMetric_eq_zero w hw_smooth hw_indep_r p hp,
    scalarCurv_ppWaveMetric_eq_zero h hh_smooth hh_indep_r⟩

/-- Similarity 2 (`main.tex` line 569): both `prmMetric` and `ppWaveMetric` are `R`-spaces by Venzi
as well as `C`-spaces by Venzi. -/
theorem comparison_similarity_2 :
    IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsVenziSpace (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsVenziSpace (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  ⟨isVenziSpace_prmMetric_riemann w hw_smooth hw_indep_r p hp,
    isVenziSpace_prmMetric_conformal w hw_smooth hw_indep_r p hp,
    isVenziSpace_ppWaveMetric_riemann h hh_smooth hh_indep_r,
    isVenziSpace_ppWaveMetric_conformal h hh_smooth hh_indep_r⟩

/-- Similarity 3 (`main.tex` line 570): both `prmMetric` and `ppWaveMetric` are semisymmetric
(`R · R = 0`) and conformally semisymmetric (`R · C = C · R = C · C = 0`). -/
theorem comparison_similarity_3 :
    (IsSemisymmetricManifold (prmMetric w hw_smooth hw_indep_r p hp) ∧
      IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))) ∧
    (IsSemisymmetricManifold (ppWaveMetric h hh_smooth hh_indep_r) ∧
      IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))) :=
  ⟨⟨isSemisymmetricManifold_prmMetric w hw_smooth hw_indep_r p hp,
      isSemisymmetric04_prm_riemann_conformal w hw_smooth hw_indep_r p hp,
      isSemisymmetric04_prm_conformal_riemann w hw_smooth hw_indep_r p hp,
      isSemisymmetric04_prm_conformal_conformal w hw_smooth hw_indep_r p hp⟩,
    ⟨isSemisymmetricManifold_ppWaveMetric h hh_smooth hh_indep_r,
      isSemisymmetric04_ppWave_riemann_conformal h hh_smooth hh_indep_r,
      isSemisymmetric04_ppWave_conformal_riemann h hh_smooth hh_indep_r,
      isSemisymmetric04_ppWave_conformal_conformal h hh_smooth hh_indep_r⟩⟩

/-- Similarity 4 (`main.tex` line 571): `Q(S, R) = Q(S, C) = 0` identically for both metrics. -/
theorem comparison_similarity_4 :
    (∀ z : halfSpace4,
      tachibanaQ04 (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
          (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0 ∧
        tachibanaQ04 (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
          (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) = 0) ∧
    (∀ z : halfSpace4,
      tachibanaQ04 (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
          (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 ∧
        tachibanaQ04 (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
          (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0) :=
  ⟨fun z ↦ ⟨tachibanaQ04_ricci_riemann_prmMetric_eq_zero w hw_smooth hw_indep_r p hp z,
      tachibanaQ04_ricci_conformal_prmMetric_eq_zero w hw_smooth hw_indep_r p hp z⟩,
    fun z ↦ ⟨tachibanaQ04_ricci_riemann_ppWaveMetric_eq_zero h hh_smooth hh_indep_r z,
      tachibanaQ04_ricci_conformal_ppWaveMetric_eq_zero h hh_smooth hh_indep_r z⟩⟩

/-- Similarity 5 (`main.tex` line 572): both `prmMetric` and `ppWaveMetric` are Ricci simple. -/
theorem comparison_similarity_5 :
    IsRicciSimple (prmMetric w hw_smooth hw_indep_r p hp) ∧
      IsRicciSimple (ppWaveMetric h hh_smooth hh_indep_r) :=
  ⟨isRicciSimple_prmMetric w hw_smooth hw_indep_r p hp,
    isRicciSimple_ppWaveMetric h hh_smooth hh_indep_r⟩

/-- Similarity 6 (`main.tex` line 573): the Ricci tensors of both `prmMetric` and `ppWaveMetric`
are Riemann compatible and conformal compatible in both Mantica–Molinari fourth-slot
(`IsCompatible04`) and literal first-slot (`IsCompatibleLiteral04`) senses. -/
theorem comparison_similarity_6 :
    (IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsCompatibleLiteral04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsCompatible04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsCompatibleLiteral04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp))) ∧
    (IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsCompatibleLiteral04 (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsCompatibleLiteral04 (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r))) :=
  have hprmR := isCompatible04_prmMetric_ricci_riemann w hw_smooth hw_indep_r p hp
  have hprmC := isCompatible04_prmMetric_ricci_conformal w hw_smooth hw_indep_r p hp
  have hppR := isCompatible04_ppWaveMetric_ricci_riemann h hh_smooth hh_indep_r
  have hppC := isCompatible04_ppWaveMetric_ricci_conformal h hh_smooth hh_indep_r
  ⟨⟨hprmR, (isCompatible04_riemann_iff_literal _ _).mp hprmR,
      hprmC, (isCompatible04_conformal_iff_literal _ _).mp hprmC⟩,
    ⟨hppR, (isCompatible04_riemann_iff_literal _ _).mp hppR,
      hppC, (isCompatible04_conformal_iff_literal _ _).mp hppC⟩⟩

/-- Similarity 7 (`main.tex` line 574): whenever `w₃₃ + w₄₄` and `h₃₃ + h₄₄` are nowhere zero,
the Ricci 1-forms `Λ_{(S)l}` of both metrics are recurrent. -/
theorem comparison_similarity_7
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0)
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    AreOneFormsRecurrent (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      AreOneFormsRecurrent (ppWaveMetric h hh_smooth hh_indep_r)
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  ⟨areOneFormsRecurrent_prmMetric_ricci w hw_smooth hw_indep_r p hp hw_nz,
    areOneFormsRecurrent_ppWaveMetric_ricci h hh_smooth hh_indep_r hh_nz⟩

/-- Similarity 8 (`main.tex` line 575): whenever `4 w₃₄² + (w₄₄ - w₃₃)²` and
`4 h₃₄² + (h₄₄ - h₃₃)²` are nowhere zero, the conformal 2-forms `Ω_{(C)l}^m` of both metrics are
recurrent. -/
theorem comparison_similarity_8
    (hw_den : ∀ z : halfSpace4,
      4 * pd [2, 3] w z.1 ^ 2 + (pd [3, 3] w z.1 - pd [2, 2] w z.1) ^ 2 ≠ 0)
    (hh_den : ∀ z : halfSpace4,
      4 * pd [2, 3] h z.1 ^ 2 + (pd [3, 3] h z.1 - pd [2, 2] h z.1) ^ 2 ≠ 0) :
    AreCurvatureTwoFormsRecurrent (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      AreCurvatureTwoFormsRecurrent (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  ⟨areCurvatureTwoFormsRecurrent_prmMetric_conformal w hw_smooth hw_indep_r p hp hw_den,
    areCurvatureTwoFormsRecurrent_ppWaveMetric_conformal h hh_smooth hh_indep_r hh_den⟩

/-- Similarity 9 (`main.tex` line 576): for both metrics, `P · R = 0` unconditionally while
`P · ℛ ≠ 0` at every point with nonzero Ricci tensor. -/
theorem comparison_similarity_9 :
    (IsSemisymmetric04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp))
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      (∀ z : halfSpace4,
        ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0 →
        deszcz13 (prmMetric w hw_smooth hw_indep_r p hp) z
          (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
          (riemannOp (prmMetric w hw_smooth hw_indep_r p hp) z) ≠ 0)) ∧
    (IsSemisymmetric04 (ppWaveMetric h hh_smooth hh_indep_r)
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      (∀ z : halfSpace4,
        ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z ≠ 0 →
        deszcz13 (ppWaveMetric h hh_smooth hh_indep_r) z
          (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
          (riemannOp (ppWaveMetric h hh_smooth hh_indep_r) z) ≠ 0)) :=
  ⟨⟨isSemisymmetric04_prm_projective_riemann w hw_smooth hw_indep_r p hp,
      fun z ↦ (deszcz13_prm_projective_riemannOp_ne_zero_iff w hw_smooth hw_indep_r p hp z).mpr⟩,
    ⟨isSemisymmetric04_ppWave_projective_riemann h hh_smooth hh_indep_r,
      fun z ↦ (deszcz13_ppWave_projective_riemannOp_ne_zero_iff h hh_smooth hh_indep_r z).mpr⟩⟩

/-- Similarity 10 (`main.tex` line 577): whenever `w₃₃ + w₄₄` and `h₃₃ + h₄₄` are nowhere zero,
both metrics are weakly Ricci symmetric and hence weakly cyclic Ricci symmetric. -/
theorem comparison_similarity_10
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0)
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    IsWeaklyZSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) ∧
      IsWeaklyCyclicRicciSymmetric (prmMetric w hw_smooth hw_indep_r p hp) ∧
      IsWeaklyZSymmetric (ppWaveMetric h hh_smooth hh_indep_r)
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) ∧
      IsWeaklyCyclicRicciSymmetric (ppWaveMetric h hh_smooth hh_indep_r) :=
  ⟨isWeaklyZSymmetric_prmMetric_ricci w hw_smooth hw_indep_r p hp hw_nz,
    isWeaklyCyclicRicciSymmetric_prmMetric w hw_smooth hw_indep_r p hp hw_nz,
    isWeaklyZSymmetric_ppWaveMetric_ricci h hh_smooth hh_indep_r,
    isWeaklyCyclicRicciSymmetric_ppWaveMetric h hh_smooth hh_indep_r hh_nz⟩

/-- Similarity 11 (`main.tex` line 578): both `prmMetric` and `ppWaveMetric` satisfy
`P · P = -(1 / 3) Q(S, P)` identically. -/
theorem comparison_similarity_11 :
    (∀ z : halfSpace4,
      deszcz04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z) =
      -(1 / 3 : ℝ) • tachibanaQ04
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z)) ∧
    (∀ z : halfSpace4,
      deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) =
      -(1 / 3 : ℝ) • tachibanaQ04
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)) :=
  ⟨deszcz04_prm_projective_projective_eq w hw_smooth hw_indep_r p hp,
    deszcz04_ppWave_projective_projective_eq h hh_smooth hh_indep_r⟩

/-- Similarity 12 (`main.tex` line 579): the energy-momentum tensors `T` of both `prmMetric` and
`ppWaveMetric` are semisymmetric (`R · T = 0`). -/
theorem comparison_similarity_12 (c G_grav : ℝ) :
    IsSemisymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ∧
      IsSemisymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) :=
  ⟨isSemisymmetric02_prm_riemann_energyMomentum w hw_smooth hw_indep_r p hp c G_grav,
    isSemisymmetric02_ppWave_riemann_energyMomentum h hh_smooth hh_indep_r c G_grav⟩

/-- Dissimilarity 1 (`main.tex` line 585): for nonzero `T`, both metrics represent pure radiation
with rank-1 energy-momentum tensor `T = ρ (du ⊗ du)` along the null 1-form `du = coordOneForm4 0`,
which is non-parallel (`∇ du ≠ 0`) on `prmMetric` and covariantly constant (`∇ du = 0`) on
`ppWaveMetric`. -/
theorem comparison_dissimilarity_1 (c G_grav : ℝ) (hc : c ≠ 0) (hG : G_grav ≠ 0)
    (hw_nz : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 ≠ 0)
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    (RepresentsPureRadiation (prmMetric w hw_smooth hw_indep_r p hp) c G_grav ∧
      (∀ z : halfSpace4,
        energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z =
          (-(c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1)) /
              (16 * Real.pi * G_grav)) •
            oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) ∧
        bilinRank (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z) = 1 ∧
        IsNullOneForm (prmMetric w hw_smooth hw_indep_r p hp) z (coordOneForm4 0 z) ∧
        covDeriv01 (prmMetric w hw_smooth hw_indep_r p hp) (coordOneForm4 0) z ≠ 0)) ∧
    (RepresentsPureRadiation (ppWaveMetric h hh_smooth hh_indep_r) c G_grav ∧
      (∀ z : halfSpace4,
        energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav z =
          (c ^ 4 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) / (16 * Real.pi * G_grav)) •
            oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) ∧
        bilinRank (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav z) = 1 ∧
        IsNullOneForm (ppWaveMetric h hh_smooth hh_indep_r) z (coordOneForm4 0 z) ∧
        covDeriv01 (ppWaveMetric h hh_smooth hh_indep_r) (coordOneForm4 0) z = 0)) :=
  ⟨⟨representsPureRadiation_prmMetric w hw_smooth hw_indep_r p hp c G_grav, fun z ↦
      ⟨energyMomentumTensor_prmMetric_eq_smul_du w hw_smooth hw_indep_r p hp c G_grav z,
        bilinRank_energyMomentum_prmMetric_eq_one w hw_smooth hw_indep_r p hp hc hG (hw_nz z),
        isNullOneForm_prm_du w hw_smooth hw_indep_r p hp z,
        covDeriv01_prm_du_ne_zero w hw_smooth hw_indep_r p hp z⟩⟩,
    ⟨representsPureRadiation_ppWaveMetric h hh_smooth hh_indep_r c G_grav, fun z ↦
      ⟨energyMomentumTensor_ppWaveMetric_eq_smul_du h hh_smooth hh_indep_r c G_grav z,
        bilinRank_energyMomentum_ppWaveMetric_eq_one h hh_smooth hh_indep_r hc hG (hh_nz z),
        isNullOneForm_ppWave_du h hh_smooth hh_indep_r z,
        covDeriv01_ppWave_du_eq_zero h hh_smooth hh_indep_r z⟩⟩⟩

/-- Dissimilarity 2 (`main.tex` line 586): `ppWaveMetric` is Ricci recurrent unconditionally,
whereas `prmMetric` is not Ricci recurrent whenever `S ≠ 0` somewhere. -/
theorem comparison_dissimilarity_2
    (hS : ∃ z : halfSpace4, ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    IsRicciRecurrent (ppWaveMetric h hh_smooth hh_indep_r) ∧
      ¬ IsRicciRecurrent (prmMetric w hw_smooth hw_indep_r p hp) :=
  ⟨isRicciRecurrent_ppWaveMetric h hh_smooth hh_indep_r,
    not_isRicciRecurrent_prmMetric w hw_smooth hw_indep_r p hp hS⟩

/-- Dissimilarity 3 (`main.tex` line 587, with statement correction): for **both** `ppWaveMetric`
and `prmMetric`, the energy-momentum tensor `T` is cyclic parallel if and only if it is parallel
(`∇T = 0`), unconditionally for every `(c, G_grav)`. -/
theorem comparison_dissimilarity_3 (c G_grav : ℝ) :
    (IsCyclicParallelSumBilin (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) ↔
      IsSymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav)) ∧
    (IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      IsSymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav)) :=
  ⟨isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff_isSymmetric02 h hh_smooth hh_indep_r
      c G_grav,
    isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02_uncond w hw_smooth
      hw_indep_r p hp c G_grav⟩

end ComparisonMain

/-! ### 3. Joint Non-Vacuity Witness `nonVacuityPoly` -/

section JointNonVacuity

/-- Concrete smooth profile `x³ / 6 + x² + x y + y² / 2` witnessing all non-vacuity and
non-degeneracy assumptions across Sections 3 and 4 simultaneously. -/
def nonVacuityPoly (z : Coord4) : ℝ :=
  z 2 ^ 3 / 6 + z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2 / 2

theorem nonVacuityPoly_def (z : Coord4) :
    nonVacuityPoly z = z 2 ^ 3 / 6 + z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2 / 2 := by rfl

theorem nonVacuityPoly_contDiffOn : ContDiffOn ℝ ∞ nonVacuityPoly halfSpace4 := by
  have hx : ContDiff ℝ ∞ (fun z : Coord4 ↦ z 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff
  have hy : ContDiff ℝ ∞ (fun z : Coord4 ↦ z 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff
  exact ((((hx.pow 3).div_const 6).add (hx.pow 2)).add (hx.mul hy)).add
    ((hy.pow 2).div_const 2) |>.contDiffOn

theorem nonVacuityPoly_indep_r (z₁ z₂ : Coord4) (_ : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2)
    (h3 : z₁ 3 = z₂ 3) : nonVacuityPoly z₁ = nonVacuityPoly z₂ := by
  simp [nonVacuityPoly, h2, h3]

private theorem pd_nonVacuityPoly_2 :
    partialDeriv 2 nonVacuityPoly = fun z : Coord4 ↦ z 2 ^ 2 / 2 + 2 * z 2 + z 3 := by
  funext z
  have hx := differentiableAt_proj 2 z
  have hy := differentiableAt_proj 3 z
  have h1 : partialDeriv 2 (fun y : Coord4 ↦ y 2 ^ 3 / 6) z = z 2 ^ 2 / 2 := by
    rw [show (fun y : Coord4 ↦ y 2 ^ 3 / 6) = fun y ↦ (1 / 6 : ℝ) * y 2 ^ 3 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hx.fun_pow 3), partialDeriv_pow_three hx,
      partialDeriv_proj]
    simp; ring
  have h2 : partialDeriv 2 (fun y : Coord4 ↦ y 2 ^ 2) z = 2 * z 2 := by
    rw [partialDeriv_pow_two hx, partialDeriv_proj]; simp
  have h3 : partialDeriv 2 (fun y : Coord4 ↦ y 2 * y 3) z = z 3 := by
    rw [partialDeriv_mul hx hy, partialDeriv_proj, partialDeriv_proj]; simp
  have h4 : partialDeriv 2 (fun y : Coord4 ↦ y 3 ^ 2 / 2) z = 0 := by
    rw [show (fun y : Coord4 ↦ y 3 ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * y 3 ^ 2 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hy.fun_pow 2), partialDeriv_pow_two hy,
      partialDeriv_proj]
    simp
  have hd23 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6) z :=
    differentiableAt_div (differentiableAt_pow_proj 2 3 z) (differentiableAt_const (6 : ℝ))
      (by norm_num)
  have hd32 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 3 ^ 2 / 2) z :=
    differentiableAt_div (differentiableAt_pow_proj 3 2 z) (differentiableAt_const (2 : ℝ))
      (by norm_num)
  have ha12 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6 + y 2 ^ 2) z :=
    hd23.fun_add (hx.fun_pow 2)
  have ha123 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6 + y 2 ^ 2 + y 2 * y 3) z :=
    ha12.fun_add (hx.fun_mul hy)
  change partialDeriv 2 (fun y : Coord4 ↦
    (y 2 ^ 3 / 6 + y 2 ^ 2 + y 2 * y 3) + y 3 ^ 2 / 2) z = _
  rw [partialDeriv_add ha123 hd32, partialDeriv_add ha12 (hx.fun_mul hy),
    partialDeriv_add hd23 (hx.fun_pow 2), h1, h2, h3, h4]
  ring

private theorem pd_nonVacuityPoly_3 :
    partialDeriv 3 nonVacuityPoly = fun z : Coord4 ↦ z 2 + z 3 := by
  funext z
  have hx := differentiableAt_proj 2 z
  have hy := differentiableAt_proj 3 z
  have h1 : partialDeriv 3 (fun y : Coord4 ↦ y 2 ^ 3 / 6) z = 0 := by
    rw [show (fun y : Coord4 ↦ y 2 ^ 3 / 6) = fun y ↦ (1 / 6 : ℝ) * y 2 ^ 3 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hx.fun_pow 3), partialDeriv_pow_three hx,
      partialDeriv_proj]
    simp
  have h2 : partialDeriv 3 (fun y : Coord4 ↦ y 2 ^ 2) z = 0 := by
    rw [partialDeriv_pow_two hx, partialDeriv_proj]; simp
  have h3 : partialDeriv 3 (fun y : Coord4 ↦ y 2 * y 3) z = z 2 := by
    rw [partialDeriv_mul hx hy, partialDeriv_proj, partialDeriv_proj]; simp
  have h4 : partialDeriv 3 (fun y : Coord4 ↦ y 3 ^ 2 / 2) z = z 3 := by
    rw [show (fun y : Coord4 ↦ y 3 ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * y 3 ^ 2 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hy.fun_pow 2), partialDeriv_pow_two hy,
      partialDeriv_proj]
    simp
  have hd23 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6) z :=
    differentiableAt_div (differentiableAt_pow_proj 2 3 z) (differentiableAt_const (6 : ℝ))
      (by norm_num)
  have hd32 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 3 ^ 2 / 2) z :=
    differentiableAt_div (differentiableAt_pow_proj 3 2 z) (differentiableAt_const (2 : ℝ))
      (by norm_num)
  have ha12 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6 + y 2 ^ 2) z :=
    hd23.fun_add (hx.fun_pow 2)
  have ha123 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 3 / 6 + y 2 ^ 2 + y 2 * y 3) z :=
    ha12.fun_add (hx.fun_mul hy)
  change partialDeriv 3 (fun y : Coord4 ↦
    (y 2 ^ 3 / 6 + y 2 ^ 2 + y 2 * y 3) + y 3 ^ 2 / 2) z = _
  rw [partialDeriv_add ha123 hd32, partialDeriv_add ha12 (hx.fun_mul hy),
    partialDeriv_add hd23 (hx.fun_pow 2), h1, h2, h3, h4]
  ring

private theorem pd_nonVacuityPoly_22 :
    pd [2, 2] nonVacuityPoly = fun z : Coord4 ↦ z 2 + 2 := by
  funext z
  have hx := differentiableAt_proj 2 z
  have hy := differentiableAt_proj 3 z
  rw [pd_cons, pd_nonVacuityPoly_2, pd_cons, pd_nil]
  have h1 : partialDeriv 2 (fun y : Coord4 ↦ y 2 ^ 2 / 2) z = z 2 := by
    rw [show (fun y : Coord4 ↦ y 2 ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * y 2 ^ 2 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hx.fun_pow 2), partialDeriv_pow_two hx,
      partialDeriv_proj]
    simp
  have h2 : partialDeriv 2 (fun y : Coord4 ↦ 2 * y 2) z = 2 := by
    rw [partialDeriv_const_mul hx, partialDeriv_proj]; simp
  have hd1 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 2 / 2) z :=
    differentiableAt_div (differentiableAt_pow_proj 2 2 z) (differentiableAt_const (2 : ℝ))
      (by norm_num)
  rw [partialDeriv_add (hd1.fun_add (hx.const_mul 2)) hy,
    partialDeriv_add hd1 (hx.const_mul 2), h1, h2, partialDeriv_proj]
  simp

private theorem pd_nonVacuityPoly_23 :
    pd [2, 3] nonVacuityPoly = fun _ : Coord4 ↦ 1 := by
  funext z
  have hx := differentiableAt_proj 2 z
  have hy := differentiableAt_proj 3 z
  rw [pd_cons, pd_nonVacuityPoly_2, pd_cons, pd_nil]
  have h1 : partialDeriv 3 (fun y : Coord4 ↦ y 2 ^ 2 / 2) z = 0 := by
    rw [show (fun y : Coord4 ↦ y 2 ^ 2 / 2) = fun y ↦ (1 / 2 : ℝ) * y 2 ^ 2 from
      funext fun y ↦ by ring, partialDeriv_const_mul (hx.fun_pow 2), partialDeriv_pow_two hx,
      partialDeriv_proj]
    simp
  have h2 : partialDeriv 3 (fun y : Coord4 ↦ 2 * y 2) z = 0 := by
    rw [partialDeriv_const_mul hx, partialDeriv_proj]; simp
  have hd1 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2 ^ 2 / 2) z :=
    differentiableAt_div (differentiableAt_pow_proj 2 2 z) (differentiableAt_const (2 : ℝ))
      (by norm_num)
  rw [partialDeriv_add (hd1.fun_add (hx.const_mul 2)) hy,
    partialDeriv_add hd1 (hx.const_mul 2), h1, h2, partialDeriv_proj]
  simp

private theorem pd_nonVacuityPoly_33 :
    pd [3, 3] nonVacuityPoly = fun _ : Coord4 ↦ 1 := by
  funext z
  have hx := differentiableAt_proj 2 z
  have hy := differentiableAt_proj 3 z
  rw [pd_cons, pd_nonVacuityPoly_3, pd_cons, pd_nil, partialDeriv_add hx hy,
    partialDeriv_proj, partialDeriv_proj]
  simp

/-- Closed-form derivative table for `nonVacuityPoly` on `halfSpace4`: `w₃₃ = x + 2`, `w₃₄ = 1`,
`w₄₄ = 1`, `w₃₃₃ = 1`, `w₂₃₃ = w₃₃₄ = w₄₄₄ = 0`. -/
theorem nonVacuityPoly_pd_table (z : halfSpace4) :
    pd [2, 2] nonVacuityPoly z.1 = z.1 2 + 2 ∧
    pd [2, 3] nonVacuityPoly z.1 = 1 ∧
    pd [3, 3] nonVacuityPoly z.1 = 1 ∧
    pd [2, 2, 2] nonVacuityPoly z.1 = 1 ∧
    pd [2, 3, 3] nonVacuityPoly z.1 = 0 ∧
    pd [2, 2, 3] nonVacuityPoly z.1 = 0 ∧
    pd [3, 3, 3] nonVacuityPoly z.1 = 0 := by
  refine ⟨congrFun pd_nonVacuityPoly_22 z.1, congrFun pd_nonVacuityPoly_23 z.1,
    congrFun pd_nonVacuityPoly_33 z.1, ?_, ?_, ?_, ?_⟩
  · rw [show ([2, 2, 2] : List (Fin 4)) = [2, 2] ++ [2] from rfl, pd_append,
      pd_nonVacuityPoly_22, pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z.1) (differentiableAt_const 2),
      partialDeriv_proj, partialDeriv_const]
    simp
  · rw [show ([2, 3, 3] : List (Fin 4)) = [2, 3] ++ [3] from rfl, pd_append,
      pd_nonVacuityPoly_23, pd_cons, pd_nil, partialDeriv_const]
  · rw [show ([2, 2, 3] : List (Fin 4)) = [2, 2] ++ [3] from rfl, pd_append,
      pd_nonVacuityPoly_22, pd_cons, pd_nil,
      partialDeriv_add (differentiableAt_proj 2 z.1) (differentiableAt_const 2),
      partialDeriv_proj, partialDeriv_const]
    simp
  · rw [show ([3, 3, 3] : List (Fin 4)) = [3, 3] ++ [3] from rfl, pd_append,
      pd_nonVacuityPoly_33, pd_cons, pd_nil, partialDeriv_const]

/-- Joint non-vacuity of the main theorems and comparison results on `nonVacuityPoly` with
`p = 1`, `c = 1`, `G_grav = 1`: Lorentzian signatures, all 12 similarities, Dissimilarities 1–2,
simultaneous non-vanishing of `R`, `S`, `C`, `P`, `T`, `P · ℛ`, `P · P`, `div R`, `div C`, and
`div P`, and all structure negations from Theorem 3.1. -/
theorem comparison_joint_nonvacuity :
    let g_prm := prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn nonVacuityPoly_indep_r 1
      one_ne_zero
    let g_pp := ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn nonVacuityPoly_indep_r
    (IsLorentzianMetric 3 (negNondegenerateMetric g_prm) ∧ IsLorentzianMetric 3 g_pp) ∧
    (∀ z : halfSpace4,
      riemannTensor04 g_prm z ≠ 0 ∧ ricciTensor02 g_prm z ≠ 0 ∧
      conformalCurvature04 g_prm z ≠ 0 ∧ projectiveCurvature04 g_prm z ≠ 0 ∧
      energyMomentumTensor g_prm 1 1 z ≠ 0 ∧
      deszcz13 g_prm z (projectiveCurvature04 g_prm z) (riemannOp g_prm z) ≠ 0 ∧
      deszcz04 g_prm z (projectiveCurvature04 g_prm z) (projectiveCurvature04 g_prm z) ≠ 0) ∧
    (∀ z : halfSpace4,
      riemannTensor04 g_pp z ≠ 0 ∧ ricciTensor02 g_pp z ≠ 0 ∧
      conformalCurvature04 g_pp z ≠ 0 ∧ projectiveCurvature04 g_pp z ≠ 0 ∧
      energyMomentumTensor g_pp 1 1 z ≠ 0 ∧
      deszcz13 g_pp z (projectiveCurvature04 g_pp z) (riemannOp g_pp z) ≠ 0 ∧
      deszcz04 g_pp z (projectiveCurvature04 g_pp z) (projectiveCurvature04 g_pp z) ≠ 0) ∧
    (divTensor04 g_prm (riemannTensor04 g_prm) ≠ 0 ∧
      divTensor04 g_prm (conformalCurvature04 g_prm) ≠ 0 ∧
      divTensor04 g_prm (projectiveCurvature04 g_prm) ≠ 0) ∧
    (IsVenziSpace g_prm (riemannTensor04 g_prm) ∧
      IsVenziSpace g_prm (conformalCurvature04 g_prm) ∧
      IsSemisymmetricManifold g_prm ∧ IsRicciSimple g_prm ∧
      AreOneFormsRecurrent g_prm (ricciTensor02 g_prm) ∧
      AreCurvatureTwoFormsRecurrent g_prm (conformalCurvature04 g_prm) ∧
      IsWeaklyZSymmetric g_prm (ricciTensor02 g_prm) ∧
      IsWeaklyCyclicRicciSymmetric g_prm ∧
      IsSemisymmetric02 g_prm (riemannTensor04 g_prm) (energyMomentumTensor g_prm 1 1) ∧
      IsRicciRecurrent g_pp ∧
      ¬ IsRicciRecurrent g_prm ∧
      ¬ IsLocallySymmetric g_prm ∧
      ¬ IsConformallySymmetric g_prm ∧
      ¬ IsCodazziBilin g_prm (ricciTensor02 g_prm) ∧
      ¬ IsCyclicParallelSumBilin g_prm (ricciTensor02 g_prm) ∧
      ¬ IsWeaklyDSymmetric g_prm (riemannTensor04 g_prm) ∧
      ¬ IsWeaklyDSymmetric g_prm (conformalCurvature04 g_prm) ∧
      ¬ IsWeaklyDSymmetric g_prm (projectiveCurvature04 g_prm) ∧
      ¬ IsCompatibleLiteral04 g_prm (projectiveCurvature04 g_prm) (ricciTensor02 g_prm)) := by
  dsimp only
  let z₀ : halfSpace4 := ⟨coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩
  have hsum : ∀ z : halfSpace4,
      pd [2, 2] nonVacuityPoly z.1 + pd [3, 3] nonVacuityPoly z.1 ≠ 0 := fun z ↦ by
    obtain ⟨h22, _, h33, _⟩ := nonVacuityPoly_pd_table z
    have hxpos : 0 < z.1 2 := mem_halfSpace4_iff.mp z.2
    linarith
  have hden : ∀ z : halfSpace4,
      4 * pd [2, 3] nonVacuityPoly z.1 ^ 2 +
        (pd [3, 3] nonVacuityPoly z.1 - pd [2, 2] nonVacuityPoly z.1) ^ 2 ≠ 0 := fun z ↦ by
    obtain ⟨_, h23, _, _⟩ := nonVacuityPoly_pd_table z
    have hpos : 0 < 4 * pd [2, 3] nonVacuityPoly z.1 ^ 2 +
        (pd [3, 3] nonVacuityPoly z.1 - pd [2, 2] nonVacuityPoly z.1) ^ 2 := by
      rw [h23]; positivity
    exact ne_of_gt hpos
  have hdiv_pt : pd [2, 2, 2] nonVacuityPoly z₀.1 + pd [2, 3, 3] nonVacuityPoly z₀.1 ≠ 0 := by
    obtain ⟨_, _, _, h222, h233, _⟩ := nonVacuityPoly_pd_table z₀
    rw [h222, h233]; norm_num
  have hS_prm : ∀ z : halfSpace4,
      ricciTensor02 (prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r 1 one_ne_zero) z ≠ 0 := fun z ↦
    (ricciTensor02_prmMetric_eq_zero_iff nonVacuityPoly nonVacuityPoly_contDiffOn
      nonVacuityPoly_indep_r 1 one_ne_zero z).not.mpr (hsum z)
  have hS_pp : ∀ z : halfSpace4,
      ricciTensor02 (ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r) z ≠ 0 := fun z ↦
    (ricciTensor02_ppWaveMetric_eq_zero_iff nonVacuityPoly nonVacuityPoly_contDiffOn
      nonVacuityPoly_indep_r z).not.mpr (hsum z)
  have hR_prm : ∀ z : halfSpace4,
      riemannTensor04 (prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r 1 one_ne_zero) z ≠ 0 := fun z hR ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hR)
        (coordField4 0 z))) (coordField4 3 z))) (coordField4 0 z))) (coordField4 3 z)
    obtain ⟨_, _, h33, _⟩ := nonVacuityPoly_pd_table z
    rw [riemannTensor04_prmMetric_eq] at h0
    simp only [prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, LinearMap.zero_apply, h33] at h0
    have hx : 0 < z.1 2 := mem_halfSpace4_iff.mp z.2
    linarith
  have hC_prm : ∀ z : halfSpace4,
      conformalCurvature04 (prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r 1 one_ne_zero) z ≠ 0 := fun z hC ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hC)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 3 z)
    obtain ⟨_, h23, _⟩ := nonVacuityPoly_pd_table z
    rw [conformalCurvature04_prmMetric_eq] at h0
    simp only [prmWeylEntry_def, prmWeylBasic_def, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, LinearMap.zero_apply, h23] at h0
    have hx : 0 < z.1 2 := mem_halfSpace4_iff.mp z.2
    linarith
  have hP_prm : ∀ z : halfSpace4,
      projectiveCurvature04 (prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r 1 one_ne_zero) z ≠ 0 := fun z hP ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hP)
        (coordField4 0 z))) (coordField4 1 z))) (coordField4 0 z))) (coordField4 0 z)
    rw [projectiveCurvature04_prmMetric_eq] at h0
    simp only [prmProjectiveEntry_def, prmProjectiveBasic_def, Fin.reduceEq,
      ↓reduceIte, one_pow, one_mul, LinearMap.zero_apply] at h0
    have hz : pd [2, 2] nonVacuityPoly z.1 + pd [3, 3] nonVacuityPoly z.1 = 0 := by
      have hm : z.1 2 * (pd [2, 2] nonVacuityPoly z.1 + pd [3, 3] nonVacuityPoly z.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hm).resolve_left (halfSpace4_x_ne_zero z)
    exact hsum z hz
  have hT_prm : ∀ z : halfSpace4,
      energyMomentumTensor (prmMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r 1 one_ne_zero) 1 1 z ≠ 0 := fun z hT ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hT)
      (coordField4 0 z))) (coordField4 0 z)
    rw [energyMomentumTensor_prmMetric_eq] at h0
    simp only [and_self, ↓reduceIte, one_pow, one_mul, mul_one, LinearMap.zero_apply] at h0
    have hmul : z.1 2 * (pd [2, 2] nonVacuityPoly z.1 + pd [3, 3] nonVacuityPoly z.1) = 0 := by
      rw [div_eq_zero_iff] at h0
      rcases h0 with h | h
      · linarith
      · exact absurd h (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    exact hsum z ((mul_eq_zero.mp hmul).resolve_left (halfSpace4_x_ne_zero z))
  have hR_pp : ∀ z : halfSpace4,
      riemannTensor04 (ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r) z ≠ 0 := fun z hR ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hR)
        (coordField4 0 z))) (coordField4 3 z))) (coordField4 0 z))) (coordField4 3 z)
    obtain ⟨_, _, h33, _⟩ := nonVacuityPoly_pd_table z
    rw [riemannTensor04_ppWaveMetric_eq] at h0
    simp [ppWaveRiemannEntry_def, ppWaveRiemannBasic_def, h33] at h0
  have hC_pp : ∀ z : halfSpace4,
      conformalCurvature04 (ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r) z ≠ 0 := fun z hC ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hC)
        (coordField4 0 z))) (coordField4 2 z))) (coordField4 0 z))) (coordField4 3 z)
    obtain ⟨_, h23, _⟩ := nonVacuityPoly_pd_table z
    rw [conformalCurvature04_ppWaveMetric_eq] at h0
    simp [ppWaveWeylEntry_def, ppWaveWeylBasic_def, h23] at h0
  have hP_pp : ∀ z : halfSpace4,
      projectiveCurvature04 (ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r) z ≠ 0 := fun z hP ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hP)
        (coordField4 0 z))) (coordField4 1 z))) (coordField4 0 z))) (coordField4 0 z)
    rw [projectiveCurvature04_ppWaveMetric_eq] at h0
    simp only [ppWaveProjectiveEntry_def, ppWaveProjectiveBasic_def, Fin.reduceEq,
      ↓reduceIte, sub_zero, LinearMap.zero_apply] at h0
    exact hsum z (by linarith)
  have hT_pp : ∀ z : halfSpace4,
      energyMomentumTensor (ppWaveMetric nonVacuityPoly nonVacuityPoly_contDiffOn
        nonVacuityPoly_indep_r) 1 1 z ≠ 0 := fun z hT ↦ by
    have h0 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hT)
      (coordField4 0 z))) (coordField4 0 z)
    rw [energyMomentumTensor_ppWaveMetric_eq] at h0
    simp only [and_self, ↓reduceIte, one_pow, one_mul, mul_one, LinearMap.zero_apply] at h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h | h
    · exact hsum z h
    · exact absurd h (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  refine ⟨⟨isLorentzianMetric_neg_prmMetric _ _ _ _ _, isLorentzianMetric_ppWaveMetric _ _ _⟩,
    fun z ↦ ⟨hR_prm z, hS_prm z, hC_prm z, hP_prm z, hT_prm z,
      (deszcz13_prm_projective_riemannOp_ne_zero_iff _ _ _ _ _ z).mpr (hS_prm z),
      (deszcz04_prm_projective_projective_ne_zero_iff _ _ _ _ _ z).mpr (hS_prm z)⟩,
    fun z ↦ ⟨hR_pp z, hS_pp z, hC_pp z, hP_pp z, hT_pp z,
      (deszcz13_ppWave_projective_riemannOp_ne_zero_iff _ _ _ z).mpr (hS_pp z),
      (deszcz04_ppWave_projective_projective_ne_zero_iff _ _ _ z).mpr (hS_pp z)⟩,
    ⟨divTensor04_prmMetric_riemann_ne_zero _ _ _ _ _ ⟨z₀, Or.inl hdiv_pt⟩,
      divTensor04_prmMetric_conformal_ne_zero _ _ _ _ _ ⟨z₀, Or.inl hdiv_pt⟩,
      divTensor04_prmMetric_projective_ne_zero _ _ _ _ _ ⟨z₀, Or.inl hdiv_pt⟩⟩,
    ⟨isVenziSpace_prmMetric_riemann _ _ _ _ _,
      isVenziSpace_prmMetric_conformal _ _ _ _ _,
      isSemisymmetricManifold_prmMetric _ _ _ _ _,
      isRicciSimple_prmMetric _ _ _ _ _,
      areOneFormsRecurrent_prmMetric_ricci _ _ _ _ _ hsum,
      areCurvatureTwoFormsRecurrent_prmMetric_conformal _ _ _ _ _ hden,
      isWeaklyZSymmetric_prmMetric_ricci _ _ _ _ _ hsum,
      isWeaklyCyclicRicciSymmetric_prmMetric _ _ _ _ _ hsum,
      isSemisymmetric02_prm_riemann_energyMomentum _ _ _ _ _ 1 1,
      isRicciRecurrent_ppWaveMetric _ _ _,
      not_isRicciRecurrent_prmMetric _ _ _ _ _ ⟨z₀, hS_prm z₀⟩,
      not_isLocallySymmetric_prmMetric _ _ _ _ _ ⟨z₀, hR_prm z₀⟩,
      not_isConformallySymmetric_prmMetric _ _ _ _ _ ⟨z₀, hC_prm z₀⟩,
      not_isCodazziBilin_prmMetric _ _ _ _ _ ⟨z₀, Or.inl hdiv_pt⟩,
      not_isCyclicParallelSumBilin_prmMetric _ _ _ _ _ ⟨z₀, hsum z₀⟩,
      not_isWeaklyDSymmetric_prmMetric_riemann _ _ _ _ _ ⟨z₀, hR_prm z₀⟩,
      not_isWeaklyDSymmetric_prmMetric_conformal _ _ _ _ _ ⟨z₀, hC_prm z₀⟩,
      not_isWeaklyDSymmetric_prmMetric_projective _ _ _ _ _ ⟨z₀, hR_prm z₀⟩,
      not_isCompatibleLiteral04_prmMetric_ricci_projective _ _ _ _ _ ⟨z₀, hsum z₀⟩⟩⟩

end JointNonVacuity

end Papers.arxiv_1703_10734
