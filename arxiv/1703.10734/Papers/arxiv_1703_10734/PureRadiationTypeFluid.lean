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

public import Papers.arxiv_1703_10734.PureRadiationType

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: Perfect Fluid and Pure Radiation Characterizations (Theorems 4.4, 4.5 & Example 4.2)

Formalizes Theorems 4.4(i)–(v), Example 4.2, and Theorem 4.5 of `arXiv:1703.10734v1`
(`main.tex` lines 527–554) for the pure radiation type metric `gprmMetric P a b`.

## Main declarations

* **Theorem 4.4(i)–(v)**:
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond1`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond2_literal`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond2_plus`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond3`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond4`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_gprmMetric_cond5`
* **Example 4.2**:
  `Papers.«arxiv-1703.10734».ex4_7_baseFun`,
  `Papers.«arxiv-1703.10734».ex4_7_energyMomentumTensor`,
  `Papers.«arxiv-1703.10734».representsPerfectFluid_ex4_7`,
  `Papers.«arxiv-1703.10734».isQuasiEinstein_ex4_7`,
  `Papers.«arxiv-1703.10734».isEin2_ex4_7`
* **Theorem 4.5**:
  `Papers.«arxiv-1703.10734».isNullOneForm_gprm_du`,
  `Papers.«arxiv-1703.10734».representsPureRadiation_gprmMetric_of_inv`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 527–554).

## Formalization Notes

* **Theorem 4.4(ii) (`main.tex` L536)**: the condition
  `2 a f³ - x² f₃² + x f(x f₃₃ - 2 f₃) - 2 f² = 0` eliminates `β₃` (yielding perfect fluid form
  with `η = dy` in `cond2_literal`), whereas the sibling `+ 2 f₃` sign (`cond2_plus`) eliminates
  `β₄` (yielding `η = dx`); both require `b = -2`.

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Rank-One Perfect Fluid Bridge and Coefficient Helpers -/

section Theorem4_4

private theorem gprm_D02_eq_zero (P : PrmBaseFun) {a b : ℝ} (hab : a = 0 ∨ b = -2)
    (z : halfSpace4) :
    gprmS02 P a b z.1 - gprmS01 P a b z.1 * (b * z.1 1 / z.1 2) = 0 := by
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
  simp only [gprmS02_def, gprmS01_def]
  rcases hab with rfl | rfl <;> (field_simp [hx0, hf0]; ring)

private theorem gprm_D00_eq_zero_of_b_neg2 (P : PrmBaseFun) (a : ℝ)
    (hw : ∀ z ∈ halfSpace4,
      partialDeriv 2 (partialDeriv 2 P.w) z + partialDeriv 3 (partialDeriv 3 P.w) z = 0)
    (z : halfSpace4) :
    gprmS00 P a (-2) z.1 -
      gprmS01 P a (-2) z.1 * (z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2) = 0 := by
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
  have h0 := hw z.1 z.2
  simp only [gprmS00_def, gprmS01_def]; field_simp [hx0, hf0]
  linear_combination (z.1 2 ^ 5) * h0

private theorem gprm_D22_eq_zero_of_df3 (P : PrmBaseFun) {a b : ℝ}
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hf : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 3 - z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 +
        z 2 * P.f z * (z 2 * partialDeriv 2 (partialDeriv 2 P.f) z +
          b * partialDeriv 2 P.f z) + b * P.f z ^ 2 = 0)
    (z : halfSpace4) :
    gprmS22 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0 := by
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
  have h4 := hf4 z.1 z.2
  have h44 := partialDeriv_df_eq_zero_of_eq P 3 3 hf4 z.2
  have h0 := hf z.1 z.2
  simp only [gprmS22_def, gprmS01_def, h4, h44]; field_simp [hx0, hf0]; linarith

private theorem gprm_D33_eq_zero_of_df3 (P : PrmBaseFun) {a b : ℝ}
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hf : ∀ z ∈ halfSpace4,
      -2 * a * P.f z ^ 3 + z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 +
        z 2 * P.f z * (b * partialDeriv 2 P.f z -
          z 2 * partialDeriv 2 (partialDeriv 2 P.f) z) + b * (b + 1) * P.f z ^ 2 = 0)
    (z : halfSpace4) :
    gprmS33 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0 := by
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
  have h4 := hf4 z.1 z.2
  have h44 := partialDeriv_df_eq_zero_of_eq P 3 3 hf4 z.2
  have h0 := hf z.1 z.2
  simp only [gprmS33_def, gprmS01_def, h4, h44]; field_simp [hx0, hf0]; linarith

/-- Helper: if `T - T_{01} g = β • (e_k ⊗ e_k)` on `halfSpace4`, then `gprmMetric` represents a
perfect fluid with pressure `p = T_{01}` and 1-form `η = coordOneForm4 k`. -/
private theorem representsPerfectFluid_gprm_of_rank1 {P : PrmBaseFun} {a b c G_grav : ℝ}
    (k : Fin 4) (h00 : k ≠ 0 → ∀ z : halfSpace4,
      gprmS00 P a b z.1 - gprmS01 P a b z.1 * (z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2) = 0)
    (h02 : ∀ z : halfSpace4, gprmS02 P a b z.1 - gprmS01 P a b z.1 * (b * z.1 1 / z.1 2) = 0)
    (h22 : k ≠ 2 → ∀ z : halfSpace4, gprmS22 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0)
    (h23 : ∀ z : halfSpace4, gprmS23 P b z.1 = 0)
    (h33 : k ≠ 3 → ∀ z : halfSpace4, gprmS33 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0) :
    RepresentsPerfectFluid (gprmMetric P a b) c G_grav := by
  rw [representsPerfectFluid_def]
  let p_iso : halfSpace4 → ℝ := fun z ↦ gprmT01 P b c G_grav z.1
  let β : halfSpace4 → ℝ := fun z ↦
    (c ^ 4 / (8 * Real.pi * G_grav)) *
      (ricciTensor02 (gprmMetric P a b) z (coordField4 k z) (coordField4 k z) -
        gprmS01 P a b z.1 * gprmMetric P a b z (coordField4 k z) (coordField4 k z))
  refine ⟨fun z ↦ β z - p_iso z, p_iso, coordOneForm4 k, coordOneForm4_ne_zero k, fun z ↦ ?_⟩
  have hsub : β z - p_iso z + p_iso z = β z := sub_add_cancel _ _
  rw [hsub]
  apply bilinForm_eq_of_coordField4
  intro i j
  have hT01 : p_iso z =
      (c ^ 4 / (8 * Real.pi * G_grav)) * (gprmS01 P a b z.1 - gprmKappa P a b z.1 / 2) := by
    have h := energyMomentumTensor_gprmMetric_eq P a b c G_grav z 0 1
    rw [energyMomentumTensor_apply, ricciTensor02_gprmMetric_eq, scalarCurv_gprmMetric,
      gprmMetric_coordField4, gprmBilin_apply] at h
    simpa [p_iso, gprmEnergyMomentumCoord_def, gprmRicciCoord_def, coordVec_apply] using h.symm
  simp only [energyMomentumTensor_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    oneFormTensorProduct_apply, coordOneForm4_basis, ContinuousLinearMap.toBilinForm_apply,
    scalarCurv_gprmMetric, hT01]
  have hkey : ∀ m n : Fin 4,
      ricciTensor02 (gprmMetric P a b) z (coordField4 m z) (coordField4 n z) -
        gprmS01 P a b z.1 * gprmMetric P a b z (coordField4 m z) (coordField4 n z) =
      (if m = k then (1 : ℝ) else 0) * (if n = k then (1 : ℝ) else 0) *
        (ricciTensor02 (gprmMetric P a b) z (coordField4 k z) (coordField4 k z) -
          gprmS01 P a b z.1 * gprmMetric P a b z (coordField4 k z) (coordField4 k z)) := by
    intro m n
    by_cases hne : m = k ∧ n = k
    · obtain ⟨rfl, rfl⟩ := hne; simp
    · simp only [not_and_or] at hne
      have hmk' : ∀ idx : Fin 4, m = idx → n = idx → k ≠ idx := fun idx hm hn hk ↦
        hne.elim (fun h ↦ h (hm.trans hk.symm)) (fun h ↦ h (hn.trans hk.symm))
      have hm := ricciSub_gprm_coordField4 P a b z m n
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply] at hm
      have hiff : ((if m = k then (1 : ℝ) else 0) * if n = k then 1 else 0) = 0 := by
        rcases hne with h | h <;> simp [h]
      rw [hiff, zero_mul, hm]
      fin_cases m <;> fin_cases n <;>
        first
        | rfl
        | exact h02 z
        | exact h23 z
        | exact h00 (hmk' 0 rfl rfl) z
        | exact h22 (hmk' 2 rfl rfl) z
        | exact h33 (hmk' 3 rfl rfl) z
  have hij := hkey i j
  dsimp only [β]
  linear_combination (c ^ 4 / (8 * Real.pi * G_grav)) * hij

/-- Theorem 4.4(i) (`main.tex` line 535). -/
theorem representsPerfectFluid_gprmMetric_cond1 (P : PrmBaseFun) (c G_grav : ℝ)
    (hw : ∀ z ∈ halfSpace4,
      2 * partialDeriv 2 P.w z + z 2 * partialDeriv 2 (partialDeriv 2 P.w) z +
        z 2 * partialDeriv 3 (partialDeriv 3 P.w) z = 0)
    (hf : ∀ z ∈ halfSpace4,
      partialDeriv 2 P.f z ^ 2 + partialDeriv 3 P.f z ^ 2 -
        P.f z * (partialDeriv 2 (partialDeriv 2 P.f) z +
          partialDeriv 3 (partialDeriv 3 P.f) z) = 0) :
    RepresentsPerfectFluid (gprmMetric P 0 0) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 3
    (fun _ z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := hw z.1 z.2
      simp only [gprmS00_def, gprmS01_def]; field_simp [hx0, hf0]
      linear_combination (z.1 2 ^ 4) * h0)
    (gprm_D02_eq_zero P (Or.inl rfl))
    (fun _ z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := hf z.1 z.2
      simp only [gprmS22_def, gprmS01_def]; field_simp [hx0, hf0]; nlinarith [sq_nonneg (z.1 2)])
    (fun z ↦ by simp [gprmS23_def])
    (fun h ↦ absurd rfl h)

/-- Theorem 4.4(ii) (literal printed `- 2 f₃` sign in `main.tex` line 536, with `η = dy`). -/
theorem representsPerfectFluid_gprmMetric_cond2_literal (P : PrmBaseFun) (a c G_grav : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hw : ∀ z ∈ halfSpace4,
      partialDeriv 2 (partialDeriv 2 P.w) z + partialDeriv 3 (partialDeriv 3 P.w) z = 0)
    (hf : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 3 - z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 +
        z 2 * P.f z * (z 2 * partialDeriv 2 (partialDeriv 2 P.f) z - 2 * partialDeriv 2 P.f z) -
        2 * P.f z ^ 2 = 0) :
    RepresentsPerfectFluid (gprmMetric P a (-2)) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 3
    (fun _ z ↦ gprm_D00_eq_zero_of_b_neg2 P a hw z)
    (gprm_D02_eq_zero P (Or.inr rfl))
    (fun _ z ↦ gprm_D22_eq_zero_of_df3 P hf4 (fun y hy ↦ by have := hf y hy; linarith) z)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])
    (fun h ↦ absurd rfl h)

/-- Theorem 4.4(ii) (`+ 2 f₃` sign variant, killing `β₄` with `η = dx`). -/
theorem representsPerfectFluid_gprmMetric_cond2_plus (P : PrmBaseFun) (a c G_grav : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hw : ∀ z ∈ halfSpace4,
      partialDeriv 2 (partialDeriv 2 P.w) z + partialDeriv 3 (partialDeriv 3 P.w) z = 0)
    (hf : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 3 - z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 +
        z 2 * P.f z * (z 2 * partialDeriv 2 (partialDeriv 2 P.f) z + 2 * partialDeriv 2 P.f z) -
        2 * P.f z ^ 2 = 0) :
    RepresentsPerfectFluid (gprmMetric P a (-2)) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 2
    (fun _ z ↦ gprm_D00_eq_zero_of_b_neg2 P a hw z)
    (gprm_D02_eq_zero P (Or.inr rfl))
    (fun h ↦ absurd rfl h)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])
    (fun _ z ↦ gprm_D33_eq_zero_of_df3 P hf4 (fun y hy ↦ by have := hf y hy; linarith) z)

/-- Theorem 4.4(iii) (`main.tex` line 537). -/
theorem representsPerfectFluid_gprmMetric_cond3 (P : PrmBaseFun) (b c G_grav : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hw : ∀ z ∈ halfSpace4,
      (b + 2) * partialDeriv 2 P.w z + partialDeriv 2 (partialDeriv 2 P.w) z * z 2 +
        partialDeriv 3 (partialDeriv 3 P.w) z * z 2 = 0)
    (hf : ∀ z ∈ halfSpace4,
      z 2 * P.f z * (b * partialDeriv 2 P.f z + z 2 * partialDeriv 2 (partialDeriv 2 P.f) z) +
        b * P.f z ^ 2 - z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 = 0) :
    RepresentsPerfectFluid (gprmMetric P 0 b) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 3
    (fun _ z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := hw z.1 z.2
      simp only [gprmS00_def, gprmS01_def]; field_simp [hx0, hf0]
      linear_combination (z.1 2 ^ 4) * h0)
    (gprm_D02_eq_zero P (Or.inl rfl))
    (fun _ z ↦ gprm_D22_eq_zero_of_df3 P hf4 (fun y hy ↦ by have := hf y hy; linarith) z)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])
    (fun h ↦ absurd rfl h)

/-- Theorem 4.4(iv) (`main.tex` line 538). -/
theorem representsPerfectFluid_gprmMetric_cond4 (P : PrmBaseFun) (b c G_grav : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (hf1 : ∀ z ∈ halfSpace4,
      z 2 * P.f z * (b * partialDeriv 2 P.f z + z 2 * partialDeriv 2 (partialDeriv 2 P.f) z) +
        b * P.f z ^ 2 - z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 = 0)
    (hf2 : ∀ z ∈ halfSpace4,
      z 2 * P.f z * (b * partialDeriv 2 P.f z - z 2 * partialDeriv 2 (partialDeriv 2 P.f) z) +
        b * (b + 1) * P.f z ^ 2 + z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 = 0) :
    RepresentsPerfectFluid (gprmMetric P 0 b) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 0
    (fun h ↦ absurd rfl h)
    (gprm_D02_eq_zero P (Or.inl rfl))
    (fun _ z ↦ gprm_D22_eq_zero_of_df3 P hf4 (fun y hy ↦ by have := hf1 y hy; linarith) z)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])
    (fun _ z ↦ gprm_D33_eq_zero_of_df3 P hf4 (fun y hy ↦ by have := hf2 y hy; linarith) z)

/-- Theorem 4.4(v) (`main.tex` line 539): when `b = -2` and `f ≡ 1/a` (`a ≠ 0`), `gprmMetric`
represents a perfect fluid (with vanishing isotropic pressure, i.e. pure radiation). -/
theorem representsPerfectFluid_gprmMetric_cond5 (P : PrmBaseFun) {a : ℝ} (ha : a ≠ 0)
    (c G_grav : ℝ) (hf : ∀ z ∈ halfSpace4, P.f z = 1 / a) :
    RepresentsPerfectFluid (gprmMetric P a (-2)) c G_grav :=
  representsPerfectFluid_gprm_of_rank1 0
    (fun h ↦ absurd rfl h)
    (gprm_D02_eq_zero P (Or.inr rfl))
    (fun _ z ↦ by
      have hx0 := halfSpace4_x_ne_zero z
      simp only [gprmS22_def, gprmS01_def, hf z.1 z.2,
        partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
      field_simp [hx0, ha]; ring)
    (fun z ↦ by simp [gprmS23_def, partialDeriv_f_eq_zero_of_const P (1 / a) hf 3 z.2])
    (fun _ z ↦ by
      have hx0 := halfSpace4_x_ne_zero z
      simp only [gprmS33_def, gprmS01_def, hf z.1 z.2,
        partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
      field_simp [hx0, ha]; ring)

end Theorem4_4

/-! ### 2. Example 4.2 and Theorem 4.5: Explicit Perfect Fluid & Pure Radiation Witness -/

section Example4_2_and_Theorem4_5

/-- `PrmBaseFun` package for Example 4.2 (`w(u, x, y) = u x y`,
`f(x, y) = exp(x³ / 3) * x ^ (-2/3)`). -/
def ex4_7_baseFun : PrmBaseFun :=
  ex4_5_baseFun (fun z ↦ z 0 * z 2 * z 3)
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff).contDiffOn)
    (fun _ _ h0 h2 h3 ↦ by simp [h0, h2, h3])

private theorem ex4_7_w_eq : ex4_7_baseFun.w = fun z : Coord4 ↦ z 0 * z 2 * z 3 :=
  ex4_5_baseFun_w _ _ _

private theorem ex4_7_f_eq : ex4_7_baseFun.f = ex4_5_f :=
  ex4_5_baseFun_f _ _ _

theorem ex4_7_baseFun_w : ex4_7_baseFun.w = fun z : Coord4 ↦ z 0 * z 2 * z 3 :=
  ex4_7_w_eq

theorem ex4_7_baseFun_f : ex4_7_baseFun.f = ex4_5_f :=
  ex4_7_f_eq

private theorem partialDeriv_ex4_7_prod (z : Coord4) (k : Fin 4) :
    partialDeriv k (fun y : Coord4 ↦ y 0 * y 2 * y 3) z =
      (if k = 0 then 1 else 0) * z 2 * z 3 + z 0 * (if k = 2 then 1 else 0) * z 3 +
        z 0 * z 2 * (if k = 3 then 1 else 0) := by
  have h02 : DifferentiableAt ℝ (fun y : Coord4 ↦ y 0 * y 2) z :=
    (differentiableAt_proj 0 z).mul (differentiableAt_proj 2 z)
  rw [partialDeriv_mul h02 (differentiableAt_proj 3 z) k,
    partialDeriv_mul (differentiableAt_proj 0 z) (differentiableAt_proj 2 z) k,
    partialDeriv_proj k 0 z, partialDeriv_proj k 2 z, partialDeriv_proj k 3 z]
  ring

private theorem ex4_7_pd_w_2 : partialDeriv 2 ex4_7_baseFun.w = fun z : Coord4 ↦ z 0 * z 3 :=
  funext fun z ↦ by
    rw [ex4_7_w_eq, partialDeriv_ex4_7_prod]; simp

private theorem ex4_7_pd_w_3 : partialDeriv 3 ex4_7_baseFun.w = fun z : Coord4 ↦ z 0 * z 2 :=
  funext fun z ↦ by
    rw [ex4_7_w_eq, partialDeriv_ex4_7_prod]; simp

private theorem ex4_7_pdd_w_22 (z : Coord4) :
    partialDeriv 2 (partialDeriv 2 ex4_7_baseFun.w) z = 0 := by
  rw [ex4_7_pd_w_2, partialDeriv_mul (differentiableAt_proj 0 z) (differentiableAt_proj 3 z) 2,
    partialDeriv_proj 2 0 z, partialDeriv_proj 2 3 z]
  simp

private theorem ex4_7_pdd_w_33 (z : Coord4) :
    partialDeriv 3 (partialDeriv 3 ex4_7_baseFun.w) z = 0 := by
  rw [ex4_7_pd_w_3, partialDeriv_mul (differentiableAt_proj 0 z) (differentiableAt_proj 2 z) 3,
    partialDeriv_proj 3 0 z, partialDeriv_proj 3 2 z]
  simp

private theorem ex4_7_ricci_rank1 (z : halfSpace4) :
    ricciTensor02 (gprmMetric ex4_7_baseFun 0 (-2)) z -
      gprmS01 ex4_7_baseFun 0 (-2) z.1 • (gprmMetric ex4_7_baseFun 0 (-2) z).toBilinForm =
    (gprmS33 ex4_7_baseFun (-2) z.1 -
        gprmS01 ex4_7_baseFun 0 (-2) z.1 * ex4_5_f z.1) •
      oneFormTensorProduct (coordOneForm4 3 z) (coordOneForm4 3 z) := by
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := ne_of_gt (ex4_5_f_pos z.2)
  have h4 : partialDeriv 3 ex4_5_f z.1 = 0 := partialDeriv_ex4_5_f_3 z.2
  have h44 : partialDeriv 3 (partialDeriv 3 ex4_5_f) z.1 = 0 := by
    have h := partialDeriv_df_eq_zero_of_eq ex4_7_baseFun 3 3
      (fun _ hy ↦ by rw [ex4_7_f_eq]; exact partialDeriv_ex4_5_f_3 hy) z.2
    rwa [ex4_7_f_eq] at h
  apply bilinForm_eq_of_coordField4; intro i j
  rw [ricciSub_gprm_coordField4]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp only [gprmS00_def, gprmS01_def, ex4_7_pdd_w_22, ex4_7_pdd_w_33, ex4_7_f_eq,
      Fin.reduceEq, ↓reduceIte, mul_zero]
    field_simp [hx0, hf0]; ring
  · simp
  · simp only [gprmS02_def, gprmS01_def, ex4_7_f_eq, Fin.reduceEq, ↓reduceIte, mul_zero]
    field_simp [hx0, hf0]; ring
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [gprmS02_def, gprmS01_def, ex4_7_f_eq, Fin.reduceEq, ↓reduceIte, mul_zero]
    field_simp [hx0, hf0]; ring
  · simp
  · simp only [gprmS22_def, gprmS01_def, ex4_7_f_eq, h4, h44,
      Fin.reduceEq, ↓reduceIte, mul_zero]
    rw [partialDeriv_ex4_5_f_2 z.2, partialDeriv_ex4_5_f_22 z.2]
    field_simp [hx0, hf0]; ring
  · have h4' : partialDeriv 3 ex4_7_baseFun.f z.1 = 0 := by rwa [ex4_7_f_eq]
    simp [gprmS23_def, h4']
  · simp
  · simp
  · have h4' : partialDeriv 3 ex4_7_baseFun.f z.1 = 0 := by rwa [ex4_7_f_eq]
    simp [gprmS23_def, h4']
  · simp [ex4_7_f_eq]

/-- Example 4.2 (`main.tex` line 545): closed-form energy-momentum tensor
`T = -(c⁴ exp(-x³/3) (3 x³ + 1)) / (24 π G x^(4/3)) g + (c⁴ (3 x³ - 2)) / (12 π G x²) (dy ⊗ dy)`.
-/
theorem ex4_7_energyMomentumTensor (c G_grav : ℝ) (z : halfSpace4) :
    let x := z.1 2
    energyMomentumTensor (gprmMetric ex4_7_baseFun 0 (-2)) c G_grav z =
      (-(c ^ 4 * Real.exp (-(x ^ 3 / 3)) * (3 * x ^ 3 + 1)) /
          (24 * Real.pi * G_grav * x ^ (4 / 3 : ℝ))) •
        (gprmMetric ex4_7_baseFun 0 (-2) z).toBilinForm +
      (c ^ 4 * (3 * x ^ 3 - 2) / (12 * Real.pi * G_grav * x ^ 2)) •
        oneFormTensorProduct (coordOneForm4 3 z) (coordOneForm4 3 z) := by
  have hxpos : 0 < z.1 2 := mem_halfSpace4_iff.mp z.2
  have hx0 : z.1 2 ≠ 0 := ne_of_gt hxpos
  have hf0 : ex4_5_f z.1 ≠ 0 := ne_of_gt (ex4_5_f_pos z.2)
  have hexp0 : Real.exp (z.1 2 ^ 3 / 3) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hrpow0 : z.1 2 ^ (-(2 / 3 : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxpos _)
  have h43 : z.1 2 ^ (4 / 3 : ℝ) = z.1 2 ^ (-(2 / 3 : ℝ)) * z.1 2 ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hxpos]; norm_num
  have h4 : partialDeriv 3 ex4_5_f z.1 = 0 := partialDeriv_ex4_5_f_3 z.2
  have h44 : partialDeriv 3 (partialDeriv 3 ex4_5_f) z.1 = 0 := by
    have h := partialDeriv_df_eq_zero_of_eq ex4_7_baseFun 3 3
      (fun _ hy ↦ by rw [ex4_7_f_eq]; exact partialDeriv_ex4_5_f_3 hy) z.2
    rwa [ex4_7_f_eq] at h
  have hS := ex4_7_ricci_rank1 z
  have hT : energyMomentumTensor (gprmMetric ex4_7_baseFun 0 (-2)) c G_grav z =
      gprmT01 ex4_7_baseFun (-2) c G_grav z.1 • (gprmMetric ex4_7_baseFun 0 (-2) z).toBilinForm +
      ((c ^ 4 / (8 * Real.pi * G_grav)) *
          (gprmS33 ex4_7_baseFun (-2) z.1 - gprmS01 ex4_7_baseFun 0 (-2) z.1 * ex4_5_f z.1)) •
        oneFormTensorProduct (coordOneForm4 3 z) (coordOneForm4 3 z) := by
    apply bilinForm_eq_of_coordField4; intro i j
    have hT01 : gprmT01 ex4_7_baseFun (-2) c G_grav z.1 =
        (c ^ 4 / (8 * Real.pi * G_grav)) *
          (gprmS01 ex4_7_baseFun 0 (-2) z.1 - gprmKappa ex4_7_baseFun 0 (-2) z.1 / 2) := by
      have h := energyMomentumTensor_gprmMetric_eq ex4_7_baseFun 0 (-2) c G_grav z 0 1
      rw [energyMomentumTensor_apply, ricciTensor02_gprmMetric_eq, scalarCurv_gprmMetric,
        gprmMetric_coordField4, gprmBilin_apply] at h
      simpa [gprmEnergyMomentumCoord_def, gprmRicciCoord_def, coordVec_apply] using h.symm
    have hSij := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hS)
      (coordField4 i z))) (coordField4 j z)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply] at hSij
    simp only [energyMomentumTensor_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, scalarCurv_gprmMetric, hT01]
    linear_combination (c ^ 4 / (8 * Real.pi * G_grav)) * hSij
  rw [hT]; dsimp only
  have hα : gprmT01 ex4_7_baseFun (-2) c G_grav z.1 =
      -(c ^ 4 * Real.exp (-(z.1 2 ^ 3 / 3)) * (3 * z.1 2 ^ 3 + 1)) /
        (24 * Real.pi * G_grav * z.1 2 ^ (4 / 3 : ℝ)) := by
    by_cases hG : G_grav = 0
    · simp [gprmT01_def, hG]
    · simp only [gprmT01_def, h43, Real.exp_neg, ex4_7_f_eq, h4, h44]
      rw [partialDeriv_ex4_5_f_2 z.2, partialDeriv_ex4_5_f_22 z.2, ex4_5_f_def]
      field_simp [hx0, hexp0, hrpow0, Real.pi_ne_zero, hG]; ring
  have hβ : (c ^ 4 / (8 * Real.pi * G_grav)) *
      (gprmS33 ex4_7_baseFun (-2) z.1 - gprmS01 ex4_7_baseFun 0 (-2) z.1 * ex4_5_f z.1) =
      c ^ 4 * (3 * z.1 2 ^ 3 - 2) / (12 * Real.pi * G_grav * z.1 2 ^ 2) := by
    by_cases hG : G_grav = 0
    · simp [hG]
    · simp only [gprmS33_def, gprmS01_def, ex4_7_f_eq, h4, h44]
      rw [partialDeriv_ex4_5_f_2 z.2, partialDeriv_ex4_5_f_22 z.2]
      field_simp [hx0, hf0, Real.pi_ne_zero, hG]; ring
  rw [hα, hβ]

/-- Example 4.2 (`main.tex` line 544): `gprmMetric ex4_7_baseFun 0 (-2)` represents a perfect fluid
spacetime. -/
theorem representsPerfectFluid_ex4_7 (c G_grav : ℝ) :
    RepresentsPerfectFluid (gprmMetric ex4_7_baseFun 0 (-2)) c G_grav := by
  refine representsPerfectFluid_gprmMetric_cond2_literal ex4_7_baseFun 0 c G_grav
    (fun _ hz ↦ by rw [ex4_7_f_eq]; exact partialDeriv_ex4_5_f_3 hz)
    (fun z _ ↦ by rw [ex4_7_pdd_w_22, ex4_7_pdd_w_33, add_zero])
    (fun z hz ↦ ?_)
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : ex4_5_f z ≠ 0 := ne_of_gt (ex4_5_f_pos hz)
  rw [ex4_7_f_eq, partialDeriv_ex4_5_f_2 hz, partialDeriv_ex4_5_f_22 hz]
  field_simp [hx0, hf0]; ring

/-- Example 4.2 (`main.tex` line 546): `gprmMetric ex4_7_baseFun 0 (-2)` is quasi-Einstein. -/
theorem isQuasiEinstein_ex4_7 : IsQuasiEinstein (gprmMetric ex4_7_baseFun 0 (-2)) := by
  rw [isQuasiEinstein_iff]
  intro z
  refine ⟨gprmS01 ex4_7_baseFun 0 (-2) z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric ex4_7_baseFun 0 (-2)) z -
      gprmS01 ex4_7_baseFun 0 (-2) z.1 • (gprmMetric ex4_7_baseFun 0 (-2) z).toBilinForm)
    ({3} : Finset (Fin 4)) (fun i j hj ↦ by
      rw [ex4_7_ricci_rank1 z]
      simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
      have hj3 : j ≠ 3 := by simpa using hj
      simp [hj3])
  simpa using hle

/-- Example 4.2 (`main.tex` line 546): `gprmMetric ex4_7_baseFun 0 (-2)` is an `Ein(2)` manifold. -/
theorem isEin2_ex4_7 : IsEin2 (gprmMetric ex4_7_baseFun 0 (-2)) := by
  rw [isEin2_iff]
  let lam₁ : halfSpace4 → ℝ := fun z ↦ gprmS01 ex4_7_baseFun 0 (-2) z.1
  let lam₂ : halfSpace4 → ℝ := fun z ↦ gprmS33 ex4_7_baseFun (-2) z.1 / ex4_5_f z.1
  refine ⟨fun z ↦ -(lam₁ z + lam₂ z), fun z ↦ lam₁ z * lam₂ z, fun z ↦ ?_⟩
  have hf0 : ex4_5_f z.1 ≠ 0 := ne_of_gt (ex4_5_f_pos z.2)
  have hS_endo : ∀ i : Fin 4,
      ricciEndo (gprmMetric ex4_7_baseFun 0 (-2)) z (coordField4 i z) =
        (if i = 3 then lam₂ z else lam₁ z) • coordField4 i z := by
    intro i
    refine sub_eq_zero.mp
      (((gprmMetric ex4_7_baseFun 0 (-2)).nondegenerate z).1 (_ - _) fun v ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, tangent_eq_sum_coordField4 z v]
    simp only [ContinuousLinearMap.toBilinForm_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [apply_ricciEndo_apply]
    have h1 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe
      (ex4_7_ricci_rank1 z)) (coordField4 i z))) (coordField4 j z)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, oneFormTensorProduct_apply, coordOneForm4_basis] at h1
    simp only [LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.toBilinForm_apply]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, Fin.reduceEq,
        gprmMetric_coordField4, gprmBilin_apply, coordVec_apply, ex4_7_f_eq,
        lam₁, lam₂] at h1 ⊢ <;>
      field_simp [hf0] at h1 ⊢ <;>
      first | linear_combination h1 | linear_combination (ex4_5_f z.1) * h1
  apply bilinForm_eq_of_coordField4; intro i j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, tensorLevel_two_apply, metricEndo_ricciTensor02]
  rw [← apply_ricciEndo_apply, ← apply_ricciEndo_apply, hS_endo i, map_smul, hS_endo i]
  simp only [map_smul, smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The 1-form `du = coordOneForm4 0` is null for every `gprmMetric P a b`. -/
theorem isNullOneForm_gprm_du (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    IsNullOneForm (gprmMetric P a b) z (coordOneForm4 0 z) :=
  gprm_du_isNullOneForm P a b z

/-- Theorem 4.5 (`main.tex` line 551): for `a ≠ 0`, `b = -2`, and `f ≡ 1/a`, `gprmMetric`
represents a pure radiation spacetime with null 1-form `du = coordOneForm4 0`. -/
theorem representsPureRadiation_gprmMetric_of_inv (P : PrmBaseFun) {a : ℝ} (ha : a ≠ 0)
    (c G_grav : ℝ) (hf : ∀ z ∈ halfSpace4, P.f z = 1 / a) :
    RepresentsPureRadiation (gprmMetric P a (-2)) c G_grav := by
  rw [representsPureRadiation_def]
  refine ⟨fun z ↦ gprmT00 P a (-2) c G_grav z.1, coordOneForm4 0,
    isNullOneForm_gprm_du P a (-2), fun z ↦ ?_⟩
  have hx0 := halfSpace4_x_ne_zero z
  apply bilinForm_eq_of_coordField4; intro i j
  rw [energyMomentumTensor_gprmMetric_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  by_cases hG : G_grav = 0
  · fin_cases i <;> fin_cases j <;>
      simp [gprmEnergyMomentumCoord_def, gprmT00_def, gprmT01_def, gprmT02_def, gprmT22_def,
        gprmT23_def, gprmT33_def, hG]
  · have h01 : gprmT01 P (-2) c G_grav z.1 = 0 := by
      simp only [gprmT01_def, hf z.1 z.2, partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
      field_simp [hx0, ha, Real.pi_ne_zero, hG]; ring
    have h02 : gprmT02 P a (-2) c G_grav z.1 = 0 := by
      simp only [gprmT02_def, hf z.1 z.2, partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2,
        partialDeriv_ddf_eq_zero_of_const P (1 / a) hf _ _ z.2]
      field_simp [hx0, ha, Real.pi_ne_zero, hG]; ring
    have h22 : gprmT22 P a (-2) c G_grav z.1 = 0 := by
      simp only [gprmT22_def, hf z.1 z.2, partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2]
      field_simp [hx0, ha, Real.pi_ne_zero, hG]; ring
    have h23 : gprmT23 P (-2) c G_grav z.1 = 0 := by
      simp [gprmT23_def, partialDeriv_f_eq_zero_of_const P (1 / a) hf 3 z.2]
    have h33 : gprmT33 P a (-2) c G_grav z.1 = 0 := by
      simp only [gprmT33_def, hf z.1 z.2, partialDeriv_f_eq_zero_of_const P (1 / a) hf _ z.2]
      field_simp [hx0, ha, Real.pi_ne_zero, hG]; ring
    fin_cases i <;> fin_cases j <;>
      simp [gprmEnergyMomentumCoord_def, h01, h02, h22, h23, h33]

end Example4_2_and_Theorem4_5

end Papers.arxiv_1703_10734
