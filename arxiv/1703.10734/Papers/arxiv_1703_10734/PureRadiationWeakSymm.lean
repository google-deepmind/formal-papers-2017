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

public import Papers.arxiv_1703_10734.PureRadiationCompatibility

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 4): Weak Symmetry, Divergences, and Energy-Momentum Tensor

Formalizes the remaining curvature properties of the pure radiation metric `\eqref{prm}`
(`prmMetric`) from Section 3 of `arXiv:1703.10734v1`:
* **Theorem 3.1(xiv) (`main.tex` line 377)**: whenever `R ≠ 0` (resp. `C ≠ 0`), `prmMetric` is
  neither weakly `D`-symmetric nor Chaki `D`-pseudosymmetric for `D ∈ {R, W, P}` (resp.
  `D ∈ {C, K}`).
* **Theorem 3.1(xv) (`main.tex` line 379)**: closed-form coordinate formulas for `div R`, `div C`,
  and `div P`, proving all three vanish identically iff `∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`
  (i.e. `S` is Codazzi type) and are otherwise non-zero.
* **Theorem 3.2(i)–(iv) (`main.tex` lines 399–405)**: for the energy-momentum tensor `T` (with zero
  cosmological constant):
  (i) `R · T = 0` unconditionally;
  (ii) `T` is Codazzi type iff `∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0` (when `c, G ≠ 0`), in
       particular whenever `w₃₃ + w₄₄` is independent of `x` and `y`;
  (iii) `T` is cyclic parallel iff `w₃₃ + w₄₄ = 0` everywhere (when `c, G ≠ 0`), correcting the
        paper's claim that `(u, x, y)`-independence suffices;
  (iv) `T` is covariantly constant (`∇T = 0`) iff `w₃₃ + w₄₄ = 0` everywhere (when `c, G ≠ 0`).

## Main declarations

* **Theorem 3.1(xiv)**:
  `Papers.«arxiv-1703.10734».not_isWeaklyDSymmetric_prmMetric_riemann`,
  `Papers.«arxiv-1703.10734».not_isWeaklyDSymmetric_prmMetric_concircular`,
  `Papers.«arxiv-1703.10734».not_isWeaklyDSymmetric_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».not_isWeaklyDSymmetric_prmMetric_conharmonic`,
  `Papers.«arxiv-1703.10734».not_isWeaklyDSymmetric_prmMetric_projective`,
  `Papers.«arxiv-1703.10734».not_isChakiDPseudosymmetric_prmMetric_riemann`,
  `Papers.«arxiv-1703.10734».not_isChakiDPseudosymmetric_prmMetric_conformal`,
  `Papers.«arxiv-1703.10734».not_isChakiDPseudosymmetric_prmMetric_projective`
* **Theorem 3.1(xv)**:
  `Papers.«arxiv-1703.10734».prmDivREntry`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_riemann_eq`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_conformal_eq`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_projective_eq`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_riemann_eq_zero_iff`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_conformal_eq_zero_iff`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_projective_eq_zero_iff`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_riemann_ne_zero`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_conformal_ne_zero`,
  `Papers.«arxiv-1703.10734».divTensor04_prmMetric_projective_ne_zero`
* **Theorem 3.2(i)–(iv)**:
  `Papers.«arxiv-1703.10734».isSemisymmetric02_prm_riemann_energyMomentum`,
  `Papers.«arxiv-1703.10734».isCodazziBilin_prmMetric_energyMomentum_of`,
  `Papers.«arxiv-1703.10734».isCodazziBilin_prmMetric_energyMomentum_iff`,
  `Papers.«arxiv-1703.10734».isCodazziBilin_prmMetric_energyMomentum_of_indep_xy`,
  `Papers.«arxiv-1703.10734».isSymmetric02_prmMetric_energyMomentum_of_zero`,
  `Papers.«arxiv-1703.10734».isCyclicParallelSumBilin_prmMetric_energyMomentum_iff`,
  `Papers.«arxiv-1703.10734».isSymmetric02_prmMetric_energyMomentum_iff`,
  `Papers.«arxiv-1703.10734».isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 3 (lines 377–405).

## Formalization Notes

* **Theorem 3.1(xiv) (`main.tex` L377)**: implicit non-flatness (`R ≠ 0`, for `R, W, P`) and
  non-conformal-flatness (`C ≠ 0`, for `C, K`) are required; e.g. `w = x² + y²` is conformally
  flat (`C = K = 0` with `R ≠ 0`) and trivially weakly/Chaki `C`-symmetric.
* **Theorem 3.1(xv) (`main.tex` L379)**: `div R = div C = div P = 0` holds iff `S` is Codazzi type
  (`∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`), so non-vanishing requires non-Codazzi Ricci tensor.
* **Theorem 3.2(iii) (`main.tex` L403)**: when `w₃₃ + w₄₄` is a non-zero constant (e.g. `w = x²`),
  `T₁₁,₁` still contains the non-vanishing term `2 p² r (w₃₃ + w₄₄)`, so `T` is cyclic parallel
  iff `w₃₃ + w₄₄ = 0` (hence iff `T` is parallel, not merely when `w₃₃ + w₄₄` is constant).

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PrmWeakSymmAndDiv

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-! ### 1. Theorem 3.1(xiv): Non-Weak Symmetry & Non-Chaki Pseudosymmetry -/

private theorem riemannTensor04_prmMetric_eq_zero_iff (z : halfSpace4) :
    riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 ↔
      pd [2, 2] w z.1 = 0 ∧ pd [2, 3] w z.1 = 0 ∧ pd [3, 3] w z.1 = 0 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  constructor
  · intro h
    have h02 : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 0 z) (coordField4 2 z) (coordField4 0 z) (coordField4 2 z) = 0 := by
      rw [h]; simp
    have h03 : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 0 z) (coordField4 2 z) (coordField4 0 z) (coordField4 3 z) = 0 := by
      rw [h]; simp
    have h33 : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 0 z) (coordField4 3 z) (coordField4 0 z) (coordField4 3 z) = 0 := by
      rw [h]; simp
    rw [riemannTensor04_prmMetric_eq] at h02 h03 h33
    simp [prmRiemannEntry_def, prmRiemannBasic_def] at h02 h03 h33
    simp only [pd_cons, pd_nil]
    exact ⟨h02.resolve_left hx0, h03.resolve_left hx0, h33.resolve_left hx0⟩
  · rintro ⟨h22, h23, h33⟩
    apply tensor04_eq_of_coordField4
    intro i j l m
    have hb : ∀ a b c d : Fin 4, prmRiemannBasic w z.1 a b c d = 0 := fun a b c d ↦ by
      by_cases h0 : a = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl⟩
        fin_cases b <;> fin_cases d <;>
          simp [prmRiemannBasic_def, h22, h23, h33]
      · simp [prmRiemannBasic_def, h0]
    simp only [LinearMap.zero_apply, riemannTensor04_prmMetric_eq, prmRiemannEntry_def,
      hb i j l m, hb j i l m, hb i j m l, hb j i m l, sub_zero, add_zero]

private theorem conformalCurvature04_prmMetric_eq_zero_iff (z : halfSpace4) :
    conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z = 0 ↔
      pd [2, 2] w z.1 - pd [3, 3] w z.1 = 0 ∧ pd [2, 3] w z.1 = 0 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  constructor
  · intro h
    have h02 : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 0 z) (coordField4 2 z) (coordField4 0 z) (coordField4 2 z) = 0 := by
      rw [h]; simp
    have h03 : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 0 z) (coordField4 2 z) (coordField4 0 z) (coordField4 3 z) = 0 := by
      rw [h]; simp
    rw [conformalCurvature04_prmMetric_eq] at h02 h03
    simp [prmWeylEntry_def, prmWeylBasic_def] at h02 h03
    simp only [pd_cons, pd_nil]
    exact ⟨h02.resolve_left hx0, h03.resolve_left hx0⟩
  · rintro ⟨hdiff, h23⟩
    apply tensor04_eq_of_coordField4
    intro i j l m
    have hb : ∀ a b c d : Fin 4, prmWeylBasic w z.1 a b c d = 0 := fun a b c d ↦ by
      by_cases h0 : a = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl⟩
        fin_cases b <;> fin_cases d <;>
          simp [prmWeylBasic_def, sub_eq_zero.mp hdiff, h23]
      · simp [prmWeylBasic_def, h0]
    simp only [LinearMap.zero_apply, conformalCurvature04_prmMetric_eq, prmWeylEntry_def,
      hb i j l m, hb j i l m, hb i j m l, hb j i m l, sub_zero, add_zero]

private theorem conformalCurvature04_prmMetric_ne_zero_imp_riemann {z : halfSpace4}
    (hC : conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0 := by
  intro hR
  have hr := (riemannTensor04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mp hR
  exact hC ((conformalCurvature04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr
    ⟨by linarith [hr.1, hr.2.2], hr.2.1⟩)

include hp in
private theorem pd_233_eq_zero_of_weaklyDSymm_riemann {z : halfSpace4}
    (hz_ne : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0)
    (h23 : pd [2, 3] w z.1 = 0) (hw33 : pd [3, 3] w z.1 ≠ 0)
    {π₀ Ω Ωbar Θ Θbar :
      (y : halfSpace4) → TangentSpace 𝓘(ℝ, Coord4) y →ₗ[ℝ] ℝ}
    (hW : IsWeaklyDSymmetricWith (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) π₀ Ω Ωbar Θ Θbar) :
    pd [2, 3, 3] w z.1 = 0 := by
  have _ := h23
  have _ := hz_ne
  let P := prmBaseFun w hw_smooth hw_indep_r p hp
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
  have hcont : ContinuousAt (pd [3, 3] w) z.1 := by
    have hd := P.differentiableAt_pd_w [3, 3] z.2
    rw [hwP] at hd
    exact hd.continuousAt
  have hnhds1 : ∀ᶠ y in nhds z.1, pd [3, 3] w y ≠ 0 :=
    hcont.eventually_ne hw33
  have hnhds2 : ∀ᶠ y in nhds z.1, y ∈ halfSpace4 :=
    halfSpace4.isOpen.mem_nhds z.2
  have hzero : (pd [2, 3] w) =ᶠ[nhds z.1] (fun _ ↦ (0 : ℝ)) := by
    refine (hnhds1.and hnhds2).mono fun y ⟨hy33, hy_mem⟩ ↦ ?_
    let y' : halfSpace4 := ⟨y, hy_mem⟩
    have hy_ne : riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) y' ≠ 0 := by
      intro h0
      exact hy33 ((riemannTensor04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp y').mp h0).2.2
    have h0103 := (isWeaklyDSymmetricWith_iff _ _ _ _ _ _ _).mp hW y' hy_ne
      (coordField4 0 y') (coordField4 0 y') (coordField4 1 y')
      (coordField4 0 y') (coordField4 3 y')
    rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
      (by decide), prmNablaROrdered_def] at h0103
    simp only [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, prmRiemannBasic_def,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero,
      sub_zero] at h0103
    have hmul : p ^ 2 * pd [2, 3] w y = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp)
  have hfd : fderiv ℝ (pd [2, 3] w) z.1 = 0 := by
    rw [hzero.fderiv_eq]; simp
  have hpd : partialDeriv 3 (pd [2, 3] w) z.1 = 0 := by
    simp [partialDeriv_def, hfd]
  rw [show ([2, 3, 3] : List (Fin 4)) = [2, 3] ++ [3] from rfl, pd_append,
    ← partialDeriv_eq_pd]
  exact hpd

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, Riemann curvature `R`): whenever `prmMetric` is
non-flat (`∃ z, R_z ≠ 0`), it is not weakly `R`-symmetric. -/
theorem not_isWeaklyDSymmetric_prmMetric_riemann
    (hz_ne : ∃ z : halfSpace4,
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsWeaklyDSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  obtain ⟨z, hz⟩ := hz_ne
  rw [isWeaklyDSymmetric_def]
  rintro ⟨π₀, Ω, Ωbar, Θ, Θbar, hW⟩
  have hev := (isWeaklyDSymmetricWith_iff _ _ _ _ _ _ _).mp hW z hz
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h0102 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 0 z) (coordField4 2 z)
  have h0103 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 0 z) (coordField4 3 z)
  rw [covDeriv04_prm_riemann_eq, prmNablaREntry_of_ord _ _ _ _ (by decide) (by decide)
    (by decide), prmNablaROrdered_def] at h0102 h0103
  simp only [riemannTensor04_prmMetric_eq, prmRiemannEntry_def, prmRiemannBasic_def,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero,
    sub_zero] at h0102 h0103
  have hw22 : pd [2, 2] w z.1 = 0 :=
    (mul_eq_zero.mp (show p ^ 2 * pd [2, 2] w z.1 = 0 by linarith)).resolve_left hp2
  have hw23 : pd [2, 3] w z.1 = 0 :=
    (mul_eq_zero.mp (show p ^ 2 * pd [2, 3] w z.1 = 0 by linarith)).resolve_left hp2
  have hw33 : pd [3, 3] w z.1 ≠ 0 := by
    intro h33
    exact hz ((riemannTensor04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr
      ⟨hw22, hw23, h33⟩)
  have h233 := pd_233_eq_zero_of_weaklyDSymm_riemann w hw_smooth hw_indep_r p hp hz hw23 hw33 hW
  have h02303 := hev (coordField4 0 z) (coordField4 2 z) (coordField4 3 z)
    (coordField4 0 z) (coordField4 3 z)
  have h32003 := hev (coordField4 3 z) (coordField4 2 z) (coordField4 0 z)
    (coordField4 0 z) (coordField4 3 z)
  rw [covDeriv04_prm_riemann_eq] at h02303 h32003
  simp only [riemannTensor04_prmMetric_eq, prmNablaREntry_def, prmNablaROrdered_def, min_def,
    max_def, prmRiemannEntry_def, prmRiemannBasic_def, Fin.reduceEq, Fin.reduceLE, Fin.reduceLT,
    and_self, and_true, and_false, or_self, or_false, ↓reduceIte, hw23, h233, mul_zero, add_zero,
    sub_zero, one_mul, neg_one_mul] at h02303 h32003
  have hOm : Ω z (coordField4 2 z) * z.1 2 + 1 = 0 := by
    have hmul : pd [3, 3] w z.1 * (Ω z (coordField4 2 z) * z.1 2 + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hw33
  have hmul2 : pd [3, 3] w z.1 * (Ω z (coordField4 2 z) * z.1 2) = 0 := by linarith
  have hOm0 : Ω z (coordField4 2 z) * z.1 2 = 0 := (mul_eq_zero.mp hmul2).resolve_left hw33
  linarith

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, concircular curvature `W`): whenever `R ≠ 0`, `prmMetric`
is not weakly `W`-symmetric (since `W = R`). -/
theorem not_isWeaklyDSymmetric_prmMetric_concircular
    (hz_ne : ∃ z : halfSpace4,
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsWeaklyDSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (concircularCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  have hW : concircularCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) =
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) :=
    funext (concircularCurvature04_prmMetric w hw_smooth hw_indep_r p hp)
  rw [hW]
  exact not_isWeaklyDSymmetric_prmMetric_riemann w hw_smooth hw_indep_r p hp hz_ne

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, Weyl conformal curvature `C`): whenever `prmMetric` is
not conformally flat (`∃ z, C_z ≠ 0`), it is not weakly `C`-symmetric. -/
theorem not_isWeaklyDSymmetric_prmMetric_conformal
    (hz_ne : ∃ z : halfSpace4,
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsWeaklyDSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  obtain ⟨z, hzC⟩ := hz_ne
  have hzR := conformalCurvature04_prmMetric_ne_zero_imp_riemann w hw_smooth hw_indep_r p hp hzC
  rw [isWeaklyDSymmetric_def]
  rintro ⟨π₀, Ω, Ωbar, Θ, Θbar, hW⟩
  have hev := (isWeaklyDSymmetricWith_iff _ _ _ _ _ _ _).mp hW z hzR
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h0102 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 0 z) (coordField4 2 z)
  have h0103 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 0 z) (coordField4 3 z)
  rw [covDeriv04_prm_conformal_eq, prmNablaCEntry_of_ord _ _ _ _ (by decide) (by decide)
    (by decide), prmNablaCOrdered_def] at h0102 h0103
  simp only [conformalCurvature04_prmMetric_eq, prmWeylEntry_def, prmWeylBasic_def,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero,
    sub_zero] at h0102 h0103
  have hdiff : pd [2, 2] w z.1 - pd [3, 3] w z.1 = 0 :=
    (mul_eq_zero.mp (show p ^ 2 * (pd [2, 2] w z.1 - pd [3, 3] w z.1) = 0 by
      linarith)).resolve_left hp2
  have hw23 : pd [2, 3] w z.1 = 0 :=
    (mul_eq_zero.mp (show p ^ 2 * pd [2, 3] w z.1 = 0 by linarith)).resolve_left hp2
  exact hzC ((conformalCurvature04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr
    ⟨hdiff, hw23⟩)

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, conharmonic curvature `K`): whenever `C ≠ 0`, `prmMetric`
is not weakly `K`-symmetric (since `K = C`). -/
theorem not_isWeaklyDSymmetric_prmMetric_conharmonic
    (hz_ne : ∃ z : halfSpace4,
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsWeaklyDSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (conharmonicCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  have hK : conharmonicCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) =
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) :=
    funext (conharmonicCurvature04_prmMetric w hw_smooth hw_indep_r p hp)
  rw [hK]
  exact not_isWeaklyDSymmetric_prmMetric_conformal w hw_smooth hw_indep_r p hp hz_ne

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, projective curvature `P`): whenever `prmMetric` is
non-flat (`∃ z, R_z ≠ 0`), it is not weakly `P`-symmetric. -/
theorem not_isWeaklyDSymmetric_prmMetric_projective
    (hz_ne : ∃ z : halfSpace4,
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsWeaklyDSymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) := by
  obtain ⟨z, hz⟩ := hz_ne
  rw [isWeaklyDSymmetric_def]
  rintro ⟨π₀, Ω, Ωbar, Θ, Θbar, hW⟩
  have hev := (isWeaklyDSymmetricWith_iff _ _ _ _ _ _ _).mp hW z hz
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h0301 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 3 z)
    (coordField4 0 z) (coordField4 1 z)
  rw [covDeriv04_prm_projective_eq] at h0301
  simp only [projectiveCurvature04_prmMetric_eq, prmNablaPEntry_def, prmNablaREntry_def,
    prmNablaROrdered_def, min_def, max_def, prmMetricEntry_def, prmNablaSEntry_def,
    prmProjectiveEntry_def, prmProjectiveBasic_def, Fin.reduceEq, Fin.reduceLE, Fin.reduceLT,
    and_self, or_self, or_true, ↓reduceIte, mul_zero, add_zero, sub_zero, one_mul] at h0301
  have hw23 : pd [2, 3] w z.1 = 0 :=
    (mul_eq_zero.mp (show p ^ 2 * pd [2, 3] w z.1 = 0 by linarith)).resolve_left hp2
  have h0102 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 0 z) (coordField4 2 z)
  have h0120 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 1 z)
    (coordField4 2 z) (coordField4 0 z)
  have h0323 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 3 z)
    (coordField4 2 z) (coordField4 3 z)
  have h0332 := hev (coordField4 0 z) (coordField4 0 z) (coordField4 3 z)
    (coordField4 3 z) (coordField4 2 z)
  rw [covDeriv04_prm_projective_eq] at h0102 h0120 h0323 h0332
  simp only [projectiveCurvature04_prmMetric_eq, prmNablaPEntry_def, prmNablaREntry_def,
    prmNablaROrdered_def, min_def, max_def, prmMetricEntry_def, prmNablaSEntry_def,
    prmProjectiveEntry_def, prmProjectiveBasic_def, Fin.reduceEq, Fin.reduceLE, Fin.reduceLT,
    and_self, and_false, or_self, ↓reduceIte, hw23, mul_zero, add_zero, sub_zero, one_mul,
    neg_one_mul] at h0102 h0120 h0323 h0332
  field_simp [hp] at h0323
  by_cases hw33 : pd [3, 3] w z.1 = 0
  · have hw22 : pd [2, 2] w z.1 ≠ 0 := fun h22 ↦
      hz ((riemannTensor04_prmMetric_eq_zero_iff w hw_smooth hw_indep_r p hp z).mpr
        ⟨h22, hw23, hw33⟩)
    rw [hw33] at h0120 h0323
    have hTh1 : p ^ 2 * pd [2, 2] w z.1 * (Θ z (coordField4 2 z) * z.1 2 - 2) = 0 := by
      linarith
    have hTh2 : pd [2, 2] w z.1 * (Θ z (coordField4 2 z) * z.1 2 + 1) = 0 := by
      linarith
    have hc1 := (mul_eq_zero.mp hTh1).resolve_left (mul_ne_zero hp2 hw22)
    have hc2 := (mul_eq_zero.mp hTh2).resolve_left hw22
    linarith
  · have hThb : pd [3, 3] w z.1 * (Θbar z (coordField4 2 z) * z.1 2 + 1) = 0 := by
      linarith
    have hThb_eq : Θbar z (coordField4 2 z) * z.1 2 = -1 := by
      linarith [(mul_eq_zero.mp hThb).resolve_left hw33]
    have h0102' : p ^ 2 * pd [2, 2] w z.1 / 2 =
        -(p ^ 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1) * (Θbar z (coordField4 2 z) * z.1 2) /
          6) := by
      linarith
    rw [hThb_eq] at h0102'
    have h2_eq : p ^ 2 * (pd [3, 3] w z.1 - 2 * pd [2, 2] w z.1) = 0 := by linarith
    have hw44_eq : pd [3, 3] w z.1 = 2 * pd [2, 2] w z.1 := by
      linarith [(mul_eq_zero.mp h2_eq).resolve_left hp2]
    have hw22 : pd [2, 2] w z.1 ≠ 0 := fun h22 ↦ hw33 (by linarith)
    rw [hw44_eq] at h0323 h0120
    have hTh : pd [2, 2] w z.1 * (Θ z (coordField4 2 z) * z.1 2 + 1) = 0 := by linarith
    have hTh_eq : Θ z (coordField4 2 z) * z.1 2 = -1 := by
      linarith [(mul_eq_zero.mp hTh).resolve_left hw22]
    have h0120' : -(p ^ 2 * pd [2, 2] w z.1 * (Θ z (coordField4 2 z) * z.1 2) / 2) = 0 := by
      linarith
    rw [hTh_eq] at h0120'
    have hw22' : p ^ 2 * pd [2, 2] w z.1 = 0 := by linarith
    exact hw22 ((mul_eq_zero.mp hw22').resolve_left hp2)

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, Chaki `R`-pseudosymmetry): whenever `R ≠ 0`, `prmMetric`
is not Chaki `R`-pseudosymmetric. -/
theorem not_isChakiDPseudosymmetric_prmMetric_riemann
    (hz_ne : ∃ z : halfSpace4,
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsChakiDPseudosymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  fun h ↦ not_isWeaklyDSymmetric_prmMetric_riemann w hw_smooth hw_indep_r p hp hz_ne
    h.isWeaklyDSymmetric

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, Chaki `C`-pseudosymmetry): whenever `C ≠ 0`, `prmMetric`
is not Chaki `C`-pseudosymmetric. -/
theorem not_isChakiDPseudosymmetric_prmMetric_conformal
    (hz_ne : ∃ z : halfSpace4,
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsChakiDPseudosymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  fun h ↦ not_isWeaklyDSymmetric_prmMetric_conformal w hw_smooth hw_indep_r p hp hz_ne
    h.isWeaklyDSymmetric

include hp in
/-- Theorem 3.1(xiv) (`main.tex` line 377, Chaki `P`-pseudosymmetry): whenever `R ≠ 0`, `prmMetric`
is not Chaki `P`-pseudosymmetric. -/
theorem not_isChakiDPseudosymmetric_prmMetric_projective
    (hz_ne : ∃ z : halfSpace4,
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z ≠ 0) :
    ¬ IsChakiDPseudosymmetric (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) :=
  fun h ↦ not_isWeaklyDSymmetric_prmMetric_projective w hw_smooth hw_indep_r p hp hz_ne
    h.isWeaklyDSymmetric

/-! ### 2. Theorem 3.1(xv): Divergence of `R`, `C`, and `P` -/

private theorem divTensor04_coord_expand
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x))
    (z : halfSpace4) (x₁ x₂ x₃ : TangentSpace 𝓘(ℝ, Coord4) z) :
    divTensor04 g D z x₁ x₂ x₃ =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (coordOneForm4 a z x₁ * coordOneForm4 b z x₂ * coordOneForm4 c z x₃) *
          divTensor04 g D z (coordField4 a z) (coordField4 b z) (coordField4 c z) := by
  simp only [divTensor04_eq_sum_dualBasis g D z (coordBasis z), coordBasis_apply]
  conv_lhs =>
    arg 2; ext i
    rw [tangent_eq_sum_coordField4 z x₁, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hb : ∀ u : TangentSpace 𝓘(ℝ, Coord4) z,
      ∑ i : Fin 4, coordOneForm4 a z x₁ *
        covDeriv04 g D z ((g z).toBilinForm.dualBasis (g.nondegenerate z) (coordBasis z) i)
          (coordField4 a z) u x₃ (coordField4 i z) =
      ∑ b : Fin 4, ∑ i : Fin 4, (coordOneForm4 a z x₁ * coordOneForm4 b z u) *
        covDeriv04 g D z ((g z).toBilinForm.dualBasis (g.nondegenerate z) (coordBasis z) i)
          (coordField4 a z) (coordField4 b z) x₃ (coordField4 i z) := fun u ↦ by
    conv_lhs => arg 2; ext i; arg 2; rw [tangent_eq_sum_coordField4 z u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hb x₂]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  conv_lhs =>
    arg 2; ext i; arg 2; rw [tangent_eq_sum_coordField4 z x₃]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sum_prmInv_mul_v0_one (z : Coord4) (F : Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ i, F 1 i = 0) :
    (∑ i : Fin 4, ∑ k : Fin 4, prmInvEntry w p z i k * F k i) =
      F 0 1 + (-2 * p ^ 2 * z 1 / z 2) * F 2 1 + (-p ^ 2) * (F 2 2 + F 3 3) := by
  simp only [Fin.sum_univ_four, prmInvEntry_def, h1 0, h1 1, h1 2]
  ring

private theorem prmNablaROrdered_v0_one (z : Coord4) (a b c d : Fin 4) :
    prmNablaROrdered w p 1 z a b c d = 0 := by
  by_cases ha : a = 0 <;> simp [prmNablaROrdered_def, ha]

private theorem prmNablaCOrdered_v0_one (z : Coord4) (a b c d : Fin 4) :
    prmNablaCOrdered w p 1 z a b c d = 0 := by
  by_cases ha : a = 0 <;> simp [prmNablaCOrdered_def, ha]

private theorem prmNablaREntry_v0_one (z : Coord4) (i j l m : Fin 4) :
    prmNablaREntry w p 1 z i j l m = 0 := by
  simp [prmNablaREntry_def, prmNablaROrdered_v0_one]

private theorem prmNablaCEntry_v0_one (z : Coord4) (i j l m : Fin 4) :
    prmNablaCEntry w p 1 z i j l m = 0 := by
  simp [prmNablaCEntry_def, prmNablaCOrdered_v0_one]

private theorem prmNablaPEntry_v0_one (z : Coord4) (i j l m : Fin 4) :
    prmNablaPEntry w p 1 z i j l m = 0 := by
  have hS : ∀ a b : Fin 4, prmNablaSEntry w p 1 z a b = 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [prmNablaSEntry_def]
  simp [prmNablaPEntry_def, prmNablaREntry_v0_one, hS]

/-- Coordinate table for `(div R)(e_a, e_b, e_c)` of `\eqref{prm}` (`main.tex` line 379). -/
def prmDivREntry (z : Coord4) (a b c : Fin 4) : ℝ :=
  match a, b, c with
  | 0, 2, 0 => p ^ 2 * z 2 * (pd [2, 2, 2] w z + pd [2, 3, 3] w z) / 2
  | 2, 0, 0 => -(p ^ 2 * z 2 * (pd [2, 2, 2] w z + pd [2, 3, 3] w z) / 2)
  | 0, 3, 0 => p ^ 2 * z 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) / 2
  | 3, 0, 0 => -(p ^ 2 * z 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) / 2)
  | _, _, _ => 0

theorem prmDivREntry_def (z : Coord4) (a b c : Fin 4) :
    prmDivREntry w p z a b c =
      match a, b, c with
      | 0, 2, 0 => p ^ 2 * z 2 * (pd [2, 2, 2] w z + pd [2, 3, 3] w z) / 2
      | 2, 0, 0 => -(p ^ 2 * z 2 * (pd [2, 2, 2] w z + pd [2, 3, 3] w z) / 2)
      | 0, 3, 0 => p ^ 2 * z 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) / 2
      | 3, 0, 0 => -(p ^ 2 * z 2 * (pd [2, 2, 3] w z + pd [3, 3, 3] w z) / 2)
      | _, _, _ => 0 := by rfl

/-- Closed-form coordinate table for `div R` on `prmMetric` (`main.tex` line 379). -/
theorem divTensor04_prmMetric_riemann_eq (z : halfSpace4) (a b c : Fin 4) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 a z) (coordField4 b z) (coordField4 c z) =
      prmDivREntry w p z.1 a b c := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric_def, divTensor04_eq_sum_gprm]
  simp_rw [← prmMetric_def, covDeriv04_prm_riemann_eq,
    gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
  rw [sum_prmInv_mul_v0_one w p z.1 (fun k i ↦ prmNablaREntry w p k z.1 a b c i)
    (fun i ↦ prmNablaREntry_v0_one w p z.1 a b c i)]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaREntry_def,
      prmNablaROrdered_def, prmDivREntry_def, min_def, max_def, Fin.reduceEq, Fin.reduceLE,
      Fin.reduceLT, and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
      mul_zero, add_zero, one_mul, neg_one_mul] <;>
    ring1

/-- Closed-form coordinate table for `div C = (1 / 2) div R` on `prmMetric` (`main.tex` L379). -/
theorem divTensor04_prmMetric_conformal_eq (z : halfSpace4) (a b c : Fin 4) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 a z) (coordField4 b z) (coordField4 c z) =
      (1 / 2 : ℝ) * prmDivREntry w p z.1 a b c := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric_def, divTensor04_eq_sum_gprm]
  simp_rw [← prmMetric_def, covDeriv04_prm_conformal_eq,
    gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
  rw [sum_prmInv_mul_v0_one w p z.1 (fun k i ↦ prmNablaCEntry w p k z.1 a b c i)
    (fun i ↦ prmNablaCEntry_v0_one w p z.1 a b c i)]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaCEntry_def,
      prmNablaCOrdered_def, prmDivREntry_def, min_def, max_def, Fin.reduceEq, Fin.reduceLE,
      Fin.reduceLT, and_self, and_true, and_false, or_self, or_true, or_false, ↓reduceIte,
      mul_zero, add_zero, one_mul, neg_one_mul] <;>
    ring1

/-- Closed-form coordinate table for `div P = (2 / 3) div R` on `prmMetric` (`main.tex` L379). -/
theorem divTensor04_prmMetric_projective_eq (z : halfSpace4) (a b c : Fin 4) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) z
        (coordField4 a z) (coordField4 b z) (coordField4 c z) =
      (2 / 3 : ℝ) * prmDivREntry w p z.1 a b c := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric_def, divTensor04_eq_sum_gprm]
  simp_rw [← prmMetric_def, covDeriv04_prm_projective_eq,
    gprmInv_prm_eq w hw_smooth hw_indep_r p hp z.2]
  rw [sum_prmInv_mul_v0_one w p z.1 (fun k i ↦ prmNablaPEntry w p k z.1 a b c i)
    (fun i ↦ prmNablaPEntry_v0_one w p z.1 a b c i)]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaPEntry_def,
      prmNablaREntry_def, prmNablaROrdered_def, prmMetricEntry_def, prmNablaSEntry_def,
      prmDivREntry_def, min_def, max_def, Fin.reduceEq, Fin.reduceLE, Fin.reduceLT, and_self,
      and_true, and_false, or_self, or_true, or_false, ↓reduceIte, mul_zero, add_zero,
      sub_zero, one_mul, neg_one_mul] <;>
    first | ring1 | (field_simp [hx0, hp]; ring)

include hp in
private theorem prmDivREntry_eq_zero_iff_codazzi :
    (∀ z : halfSpace4, ∀ a b c : Fin 4, prmDivREntry w p z.1 a b c = 0) ↔
      (∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0) := by
  constructor
  · intro h z
    have h020 := h z 0 2 0
    have h030 := h z 0 3 0
    simp only [prmDivREntry_def] at h020 h030
    have hc : p ^ 2 * z.1 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (halfSpace4_x_ne_zero z)
    constructor
    · exact (mul_eq_zero.mp (show p ^ 2 * z.1 2 * (pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1) = 0
        by linarith)).resolve_left hc
    · exact (mul_eq_zero.mp (show p ^ 2 * z.1 2 * (pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1) = 0
        by linarith)).resolve_left hc
  · intro h z a b c
    obtain ⟨h2, h3⟩ := h z
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmDivREntry_def] <;>
      first | linear_combination (p ^ 2 * z.1 2 / 2) * h2 |
        linear_combination -(p ^ 2 * z.1 2 / 2) * h2 |
        linear_combination (p ^ 2 * z.1 2 / 2) * h3 |
        linear_combination -(p ^ 2 * z.1 2 / 2) * h3

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, characterization for `div R`): `div R` vanishes
identically iff `S` is Codazzi type (`∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`). -/
theorem divTensor04_prmMetric_riemann_eq_zero_iff :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) = 0 ↔
      ∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
  rw [← prmDivREntry_eq_zero_iff_codazzi w p hp]
  constructor
  · intro h z a b c
    have hz := congrFun (congrFun (congrFun (congrFun h z) (coordField4 a z))
      (coordField4 b z)) (coordField4 c z)
    simp only [Pi.zero_apply] at hz
    rwa [divTensor04_prmMetric_riemann_eq] at hz
  · intro h; funext z x₁ x₂ x₃
    rw [divTensor04_coord_expand]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ ?_
    rw [divTensor04_prmMetric_riemann_eq, h z a b c, mul_zero]

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, characterization for `div C`): `div C` vanishes
identically iff `S` is Codazzi type (`∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`). -/
theorem divTensor04_prmMetric_conformal_eq_zero_iff :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) = 0 ↔
      ∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
  rw [← prmDivREntry_eq_zero_iff_codazzi w p hp]
  constructor
  · intro h z a b c
    have hz := congrFun (congrFun (congrFun (congrFun h z) (coordField4 a z))
      (coordField4 b z)) (coordField4 c z)
    simp only [Pi.zero_apply] at hz
    rw [divTensor04_prmMetric_conformal_eq] at hz
    linarith
  · intro h; funext z x₁ x₂ x₃
    rw [divTensor04_coord_expand]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ ?_
    rw [divTensor04_prmMetric_conformal_eq, h z a b c, mul_zero, mul_zero]

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, characterization for `div P`): `div P` vanishes
identically iff `S` is Codazzi type (`∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`). -/
theorem divTensor04_prmMetric_projective_eq_zero_iff :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
        (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) = 0 ↔
      ∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
  rw [← prmDivREntry_eq_zero_iff_codazzi w p hp]
  constructor
  · intro h z a b c
    have hz := congrFun (congrFun (congrFun (congrFun h z) (coordField4 a z))
      (coordField4 b z)) (coordField4 c z)
    simp only [Pi.zero_apply] at hz
    rw [divTensor04_prmMetric_projective_eq] at hz
    linarith
  · intro h; funext z x₁ x₂ x₃
    rw [divTensor04_coord_expand]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ ?_
    rw [divTensor04_prmMetric_projective_eq, h z a b c, mul_zero, mul_zero]

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, non-vanishing `div R`): whenever `S` is not Codazzi
(`w₃₃₃ + w₃₄₄ ≠ 0` or `w₃₃₄ + w₄₄₄ ≠ 0` somewhere), `div R ≠ 0`. -/
theorem divTensor04_prmMetric_riemann_ne_zero
    (h : ∃ z : halfSpace4,
      pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 ≠ 0 ∨
      pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 ≠ 0) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp)) ≠ 0 := by
  rw [ne_eq, divTensor04_prmMetric_riemann_eq_zero_iff w hw_smooth hw_indep_r p hp]
  simp only [not_forall, not_and_or]; exact h

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, non-vanishing `div C`): whenever `S` is not Codazzi,
`div C ≠ 0`. -/
theorem divTensor04_prmMetric_conformal_ne_zero
    (h : ∃ z : halfSpace4,
      pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 ≠ 0 ∨
      pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 ≠ 0) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
      (conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) ≠ 0 := by
  rw [ne_eq, divTensor04_prmMetric_conformal_eq_zero_iff w hw_smooth hw_indep_r p hp]
  simp only [not_forall, not_and_or]; exact h

include hp in
/-- Theorem 3.1(xv) (`main.tex` line 379, non-vanishing `div P`): whenever `S` is not Codazzi,
`div P ≠ 0`. -/
theorem divTensor04_prmMetric_projective_ne_zero
    (h : ∃ z : halfSpace4,
      pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 ≠ 0 ∨
      pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 ≠ 0) :
    divTensor04 (prmMetric w hw_smooth hw_indep_r p hp)
      (projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp)) ≠ 0 := by
  rw [ne_eq, divTensor04_prmMetric_projective_eq_zero_iff w hw_smooth hw_indep_r p hp]
  simp only [not_forall, not_and_or]; exact h

/-! ### 3. Theorem 3.2(i)–(iv): Energy-Momentum Tensor `T` of `prmMetric` -/

private theorem covDeriv02_prm_energyMomentum_eq_smul_ricci (c G_grav : ℝ) (z : halfSpace4)
    (v x₁ x₂ : TangentSpace 𝓘(ℝ, Coord4) z) :
    covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) z v x₁ x₂ =
      (c ^ 4 / (8 * Real.pi * G_grav)) *
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z v x₁ x₂ := by
  rw [covDeriv02_coord_expand, covDeriv02_coord_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covDeriv02_prm_energyMomentum_eq, prmNablaTEntry_def, covDeriv02_prm_ricci_eq]; ring

/-- Theorem 3.2(i) (`main.tex` line 401): the energy-momentum tensor `T` of `prmMetric` (for zero
cosmological constant) is semisymmetric (`R · T = 0`). -/
theorem isSemisymmetric02_prm_riemann_energyMomentum (c G_grav : ℝ) :
    IsSemisymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp))
      (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) := by
  rw [isSemisymmetric02_iff]
  intro z
  ext x₁ x₂ u v
  have hS : deszcz02 (prmMetric w hw_smooth hw_indep_r p hp) z
      (riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z)
      (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z) x₁ x₂ u v = 0 := by
    rw [(isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_prm_riemann_ricci w hw_smooth hw_indep_r p hp) z]
    simp
  simp only [deszcz02_apply, LinearMap.zero_apply] at hS ⊢
  simp only [energyMomentumTensor_apply, scalarCurv_prmMetric_eq_zero, zero_div, zero_mul,
    sub_zero]
  linear_combination (c ^ 4 / (8 * Real.pi * G_grav)) * hS

/-- Theorem 3.2(ii) (`main.tex` line 402, sufficiency): if `∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0`,
then the energy-momentum tensor `T` is of Codazzi type for every `(c, G_grav)`. -/
theorem isCodazziBilin_prmMetric_energyMomentum_of (c G_grav : ℝ)
    (h : ∀ z : halfSpace4,
      pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
      pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0) :
    IsCodazziBilin (prmMetric w hw_smooth hw_indep_r p hp)
      (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) := by
  have hS := (isCodazziBilin_prmMetric_iff w hw_smooth hw_indep_r p hp).mpr h
  rw [isCodazziBilin_iff] at hS ⊢
  intro z x₁ x₂ x₃
  simp_rw [covDeriv02_prm_energyMomentum_eq_smul_ricci, hS z x₁ x₂ x₃]

include hp in
/-- Theorem 3.2(ii) (`main.tex` line 402, literal hypothesis): if `w₃₃ + w₄₄` is independent of
`x` and `y` on `halfSpace4`, then the energy-momentum tensor `T` is of Codazzi type. -/
theorem isCodazziBilin_prmMetric_energyMomentum_of_indep_xy (c G_grav : ℝ)
    (hindep : ∀ z₁ z₂ : Coord4, z₁ ∈ halfSpace4 → z₂ ∈ halfSpace4 →
      z₁ 0 = z₂ 0 → z₁ 1 = z₂ 1 →
      pd [2, 2] w z₁ + pd [3, 3] w z₁ = pd [2, 2] w z₂ + pd [3, 3] w z₂) :
    IsCodazziBilin (prmMetric w hw_smooth hw_indep_r p hp)
      (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) := by
  apply isCodazziBilin_prmMetric_energyMomentum_of w hw_smooth hw_indep_r p hp
  intro z
  let P := prmBaseFun w hw_smooth hw_indep_r p hp
  have hwP : P.w = w := prmBaseFun_w w hw_smooth hw_indep_r p hp
  have hd22 := P.differentiableAt_pd_w [2, 2] z.2
  have hd33 := P.differentiableAt_pd_w [3, 3] z.2
  rw [hwP] at hd22 hd33
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ pd [2, 2] w y + pd [3, 3] w y) z.1 :=
    hd22.add hd33
  have hderiv_zero : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      partialDeriv k (fun y ↦ pd [2, 2] w y + pd [3, 3] w y) z.1 = 0 := by
    intro k hk
    let γ : ℝ → Coord4 := fun t ↦ z.1 + t • coordVec k
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ halfSpace4 := by
      have hcont : ContinuousAt γ 0 :=
        continuousAt_const.add ((continuousAt_id).smul continuousAt_const)
      exact hcont.preimage_mem_nhds (by simpa [γ] using halfSpace4.isOpen.mem_nhds z.2)
    have hconst : (fun t ↦ pd [2, 2] w (γ t) + pd [3, 3] w (γ t)) =ᶠ[nhds (0 : ℝ)]
        (fun _ ↦ pd [2, 2] w z.1 + pd [3, 3] w z.1) := by
      refine hnhds.mono fun t ht ↦ hindep (γ t) z.1 ht z.2 ?_ ?_
      · rcases hk with rfl | rfl <;> simp [γ, coordVec_apply]
      · rcases hk with rfl | rfl <;> simp [γ, coordVec_apply]
    have hline : HasDerivAt γ (coordVec k) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec k)).const_add z.1
    have hγ0 : γ 0 = z.1 := by simp [γ]
    have hfd : HasFDerivAt (fun y ↦ pd [2, 2] w y + pd [3, 3] w y)
        (fderiv ℝ (fun y ↦ pd [2, 2] w y + pd [3, 3] w y) z.1) (γ 0) := by
      rw [hγ0]; exact hsum_diff.hasFDerivAt
    rw [partialDeriv_def]
    exact (hfd.comp_hasDerivAt 0 hline).unique
      ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq hconst)
  have hpd2 : pd [2, 2, 2] w z.1 + pd [3, 3, 2] w z.1 = 0 := by
    have h2 := hderiv_zero 2 (Or.inl rfl)
    rwa [partialDeriv_add hd22 hd33 2, partialDeriv_pd, partialDeriv_pd] at h2
  have hpd3 : pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
    have h3 := hderiv_zero 3 (Or.inr rfl)
    rwa [partialDeriv_add hd22 hd33 3, partialDeriv_pd, partialDeriv_pd] at h3
  have hc332 : pd [3, 3, 2] w z.1 = pd [2, 3, 3] w z.1 := by
    have h0 : pd [] w = w := funext (pd_nil w)
    have hpd3' : pd [3] w = partialDeriv 3 w := funext fun y ↦ (partialDeriv_eq_pd 3 w y).symm
    have h1 : pd [3, 2, 3] w z.1 = pd [3, 3, 2] w z.1 := by
      have hc := P.pd_w_comm 3 2 [3] z.2
      rw [hwP] at hc
      simpa only [pd_cons, pd_nil, ← hpd3'] using hc
    have h2 : ∀ y ∈ halfSpace4, pd [3, 2] w y = pd [2, 3] w y := fun y hy ↦ by
      have hc := P.pd_w_comm 2 3 [] hy
      rw [hwP, h0] at hc
      simpa only [pd_cons, pd_nil] using hc
    have hd32 : DifferentiableAt ℝ (pd [3, 2] w) z.1 := by
      have h := P.differentiableAt_pd_w [3, 2] z.2; rwa [hwP] at h
    have h2' := partialDeriv_congr_on z.2 hd32 h2 3
    have h323 : pd [3, 2, 3] w z.1 = pd [2, 3, 3] w z.1 := by
      simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using h2'
    exact h1.symm.trans h323
  exact ⟨by linarith, hpd3⟩

include hp in
/-- Theorem 3.2(ii) (`main.tex` line 402, characterization): when `c ≠ 0` and `G_grav ≠ 0`, `T` is
Codazzi type iff `∂_x(w₃₃ + w₄₄) = ∂_y(w₃₃ + w₄₄) = 0` everywhere. -/
theorem isCodazziBilin_prmMetric_energyMomentum_iff (c G_grav : ℝ) (hc : c ≠ 0)
    (hG : G_grav ≠ 0) :
    IsCodazziBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      ∀ z : halfSpace4,
        pd [2, 2, 2] w z.1 + pd [2, 3, 3] w z.1 = 0 ∧
        pd [2, 2, 3] w z.1 + pd [3, 3, 3] w z.1 = 0 := by
  have hk : c ^ 4 / (8 * Real.pi * G_grav) ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hc) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG)
  constructor
  · intro h
    rw [← isCodazziBilin_prmMetric_iff w hw_smooth hw_indep_r p hp, isCodazziBilin_iff]
    rw [isCodazziBilin_iff] at h
    intro z x₁ x₂ x₃
    have hz := h z x₁ x₂ x₃
    rw [covDeriv02_prm_energyMomentum_eq_smul_ricci,
      covDeriv02_prm_energyMomentum_eq_smul_ricci] at hz
    have hdiff := (mul_eq_zero.mp (show (c ^ 4 / (8 * Real.pi * G_grav)) *
      (covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z x₁ x₂ x₃ -
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z x₂ x₁ x₃) = 0 by
      linarith)).resolve_left hk
    exact sub_eq_zero.mp hdiff
  · exact isCodazziBilin_prmMetric_energyMomentum_of w hw_smooth hw_indep_r p hp c G_grav

/-- Theorem 3.2(iii)–(iv) (sufficiency): if `w₃₃ + w₄₄ = 0` everywhere (`S = 0`), then `T` is
covariantly constant (`∇T = 0`) and hence cyclic parallel. -/
theorem isSymmetric02_prmMetric_energyMomentum_of_zero (c G_grav : ℝ)
    (h : ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0) :
    IsSymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
      (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) := by
  rw [isSymmetric02_iff]
  intro z v x₁ x₂
  rw [covDeriv02_prm_energyMomentum_eq_smul_ricci]
  have hS : ∀ (z' : halfSpace4) (v' x₁' x₂' : TangentSpace 𝓘(ℝ, Coord4) z'),
      covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
        (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z' v' x₁' x₂' = 0 := by
    intro z' v' x₁' x₂'
    have hcyc := (isCyclicParallelSumBilin_prmMetric_iff w hw_smooth hw_indep_r p hp).mpr h
    have hx0 := halfSpace4_x_ne_zero z'
    have h000 := (isCyclicParallelSumBilin_iff _ _).mp hcyc z' (coordField4 0 z')
      (coordField4 0 z') (coordField4 0 z')
    have h002 := (isCyclicParallelSumBilin_iff _ _).mp hcyc z' (coordField4 0 z')
      (coordField4 0 z') (coordField4 2 z')
    have h003 := (isCyclicParallelSumBilin_iff _ _).mp hcyc z' (coordField4 0 z')
      (coordField4 0 z') (coordField4 3 z')
    simp only [covDeriv02_prm_ricci_eq, prmNablaSEntry_def] at h000 h002 h003
    have hz' := h z'
    have h22 : pd [2, 2] w z'.1 = -pd [3, 3] w z'.1 := eq_neg_of_add_eq_zero_left hz'
    rw [h22] at h000 h002
    have hc0 : pd [0, 2, 2] w z'.1 + pd [0, 3, 3] w z'.1 = 0 := by
      have hp2 : p ^ 2 * z'.1 2 ^ 2 * (pd [0, 3, 3] w z'.1 + pd [0, 2, 2] w z'.1) = 0 := by
        field_simp [hx0] at h000
        linarith
      have hmul : p ^ 2 * (pd [0, 2, 2] w z'.1 + pd [0, 3, 3] w z'.1) = 0 := by
        have hnz : z'.1 2 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
        exact (mul_eq_zero.mp (show z'.1 2 ^ 2 *
          (p ^ 2 * (pd [0, 2, 2] w z'.1 + pd [0, 3, 3] w z'.1)) = 0 by
          linarith)).resolve_left hnz
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp)
    have hc2 : pd [2, 2, 2] w z'.1 + pd [2, 3, 3] w z'.1 = 0 := by
      have hmul : p ^ 2 * z'.1 2 * (pd [2, 2, 2] w z'.1 + pd [2, 3, 3] w z'.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hx0)
    have hc3 : pd [2, 2, 3] w z'.1 + pd [3, 3, 3] w z'.1 = 0 := by
      have hmul : p ^ 2 * z'.1 2 * (pd [2, 2, 3] w z'.1 + pd [3, 3, 3] w z'.1) = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 hp) hx0)
    have hNS : ∀ v₀ i j : Fin 4, prmNablaSEntry w p v₀ z'.1 i j = 0 := fun v₀ i j ↦ by
      fin_cases v₀ <;> fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmNablaSEntry_def] <;>
        first
        | (field_simp [hx0]; linear_combination -(p ^ 2 * z'.1 2 ^ 2) * hc0 +
            (2 * p ^ 4 * z'.1 1) * hz')
        | linear_combination -(p ^ 2 * z'.1 2 / 2) * hc2 + (p ^ 2 / 2) * hz'
        | linear_combination -(p ^ 2 * z'.1 2 / 2) * hc3
        | linear_combination (p ^ 2 / 2) * hz'
    rw [covDeriv02_coord_expand]
    refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covDeriv02_prm_ricci_eq, hNS, mul_zero]
  rw [hS z v x₁ x₂, mul_zero]

include hp in
/-- Theorem 3.2(iii) (`main.tex` line 403, characterization): when `c ≠ 0` and `G_grav ≠ 0`, `T` is
cyclic parallel iff `w₃₃ + w₄₄ = 0` everywhere (`T = 0`). -/
theorem isCyclicParallelSumBilin_prmMetric_energyMomentum_iff (c G_grav : ℝ) (hc : c ≠ 0)
    (hG : G_grav ≠ 0) :
    IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 := by
  have hk : c ^ 4 / (8 * Real.pi * G_grav) ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hc) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG)
  constructor
  · intro h
    rw [← isCyclicParallelSumBilin_prmMetric_iff w hw_smooth hw_indep_r p hp,
      isCyclicParallelSumBilin_iff]
    rw [isCyclicParallelSumBilin_iff] at h
    intro z x₁ x₂ x₃
    have hz := h z x₁ x₂ x₃
    simp_rw [covDeriv02_prm_energyMomentum_eq_smul_ricci] at hz
    exact (mul_eq_zero.mp (show (c ^ 4 / (8 * Real.pi * G_grav)) *
      (covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z x₁ x₂ x₃ +
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z x₂ x₃ x₁ +
        covDeriv02 (prmMetric w hw_smooth hw_indep_r p hp)
          (ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp)) z x₃ x₁ x₂) = 0 by
      linarith)).resolve_left hk
  · intro h
    exact (isSymmetric02_prmMetric_energyMomentum_of_zero w hw_smooth hw_indep_r p hp c G_grav
      h).isCyclicParallelSumBilin

include hp in
/-- Theorem 3.2(iv) (`main.tex` line 404, characterization): when `c ≠ 0` and `G_grav ≠ 0`, `T` is
covariantly constant (`IsSymmetric02`) iff `w₃₃ + w₄₄ = 0` everywhere. -/
theorem isSymmetric02_prmMetric_energyMomentum_iff (c G_grav : ℝ) (hc : c ≠ 0)
    (hG : G_grav ≠ 0) :
    IsSymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      ∀ z : halfSpace4, pd [2, 2] w z.1 + pd [3, 3] w z.1 = 0 := by
  refine ⟨fun h ↦ ?_,
    isSymmetric02_prmMetric_energyMomentum_of_zero w hw_smooth hw_indep_r p hp c G_grav⟩
  exact (isCyclicParallelSumBilin_prmMetric_energyMomentum_iff w hw_smooth hw_indep_r p hp c G_grav
    hc hG).mp h.isCyclicParallelSumBilin

include hp in
/-- For `prmMetric` (when `c ≠ 0` and `G_grav ≠ 0`), `T` is cyclic parallel iff it is covariantly
constant (`∇T = 0`), clarifying the discrepancy in Theorem 3.2(iii) and Section 4
Dissimilarity 3. -/
theorem isCyclicParallelSumBilin_prmMetric_energyMomentum_iff_isSymmetric02 (c G_grav : ℝ)
    (hc : c ≠ 0) (hG : G_grav ≠ 0) :
    IsCyclicParallelSumBilin (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) ↔
      IsSymmetric02 (prmMetric w hw_smooth hw_indep_r p hp)
        (energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav) :=
  (isCyclicParallelSumBilin_prmMetric_energyMomentum_iff w hw_smooth hw_indep_r p hp c G_grav
    hc hG).trans
    (isSymmetric02_prmMetric_energyMomentum_iff w hw_smooth hw_indep_r p hp c G_grav hc hG).symm

end PrmWeakSymmAndDiv

end Papers.arxiv_1703_10734
