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

public import Papers.arxiv_1703_10734.PureRadiationTypeEnergyMomentum

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: Quasi-Einstein Rank, `Ein(4)`, Generalized pp-Waves, and Example 4.1

Formalizes Theorems 4.1(i), 4.1(iii), 4.2, 4.3(i)–(vii), and Example 4.1 of `arXiv:1703.10734v1`
(`main.tex` lines 452–526) for the pure radiation type metric `gprmMetric P a b`.

## Main declarations

* `Papers.«arxiv-1703.10734».bilinRank_le_card_of_zero_off`,
  `Papers.«arxiv-1703.10734».three_le_bilinRank_of_linIndep`,
  `Papers.«arxiv-1703.10734».ricciSub_gprm_coordField4`
* **Theorem 4.1(i)**: `Papers.«arxiv-1703.10734».isThreeQuasiEinstein_gprmMetric`,
  `Papers.«arxiv-1703.10734».three_le_bilinRank_gprm_witness`,
  `Papers.«arxiv-1703.10734».not_isTwoQuasiEinstein_gprmMetric_witness`
* **Theorem 4.1(iii)**: `Papers.«arxiv-1703.10734».ricciEndo_gprm_coordField4`,
  `Papers.«arxiv-1703.10734».ricciEndo_gprm_ein4`,
  `Papers.«arxiv-1703.10734».isEin4_gprmMetric`
* **Theorem 4.2**: `Papers.«arxiv-1703.10734».isLightlikeVector_gprm_coordField4_one`,
  `Papers.«arxiv-1703.10734».covDeriv01_gprm_du_eq_zero_of_zero`,
  `Papers.«arxiv-1703.10734».representsGeneralizedPpWave_gprmMetric_of_zero`
* **Theorem 4.3(i)–(vii) & Example 4.1**:
  `Papers.«arxiv-1703.10734».isTwoQuasiEinstein_gprmMetric_cond1` through `_cond7`,
  `Papers.«arxiv-1703.10734».isTwoQuasiEinstein_gprmMetric_of_zero`,
  `Papers.«arxiv-1703.10734».isRicciSimple_gprmMetric_cond3`,
  `Papers.«arxiv-1703.10734».ex4_5_f`, `Papers.«arxiv-1703.10734».ex4_5_baseFun`,
  `Papers.«arxiv-1703.10734».isTwoQuasiEinstein_ex4_5`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 452–526).

## Formalization Notes

* **Theorem 4.1(iii) (`main.tex` L468–483)**: the printed `S⁴ = ...` expansion carries sign
  inversions relative to the exact characteristic factor `(𝒮 - S₀₁ I)² (𝒮² - tr₂ 𝒮 + det₂ I) = 0`;
  `ricciEndo_gprm_ein4` and `isEin4_gprmMetric` prove the exact coefficients `c₆ = -2 S₀₁ - tr₂`,
  `c₇ = S₀₁² + 2 S₀₁ tr₂ + det₂`, `c₈ = -(S₀₁² tr₂ + 2 S₀₁ det₂)`, `c₉ = S₀₁² det₂`.
* **Theorem 4.3(iii) (`main.tex` L514)**: prints `-f₃² + f₄² + f(f₃₃ + f₄₄) = 0` instead of
  `-f₃² - f₄² + f(f₃₃ + f₄₄) = 0`; we prove both `isRicciSimple_gprmMetric_cond3` (repaired PDE)
  and `isTwoQuasiEinstein_gprmMetric_of_zero` (unconditional for `a = b = 0`, `α = S₃₃ / f`).
* **Theorem 4.3(v), (vii) (`main.tex` L516, L518)**: print `b - 2 = 0` instead of `b + 2 = 0`
  (i.e. `b = -2`); formalized here for `b = -2`.

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Shared Bilinear Rank and Ricci Decomposition Helpers -/

section RankAndRicciHelpers

/-- If a bilinear form `B` on `T_z halfSpace4` vanishes whenever its second argument is a
coordinate basis vector outside `I : Finset (Fin 4)`, then `bilinRank B ≤ I.card`. -/
theorem bilinRank_le_card_of_zero_off (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (I : Finset (Fin 4))
    (hB : ∀ i j : Fin 4, j ∉ I → B (coordField4 i z) (coordField4 j z) = 0) :
    bilinRank B ≤ I.card := by
  let S : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ) :=
    Submodule.span ℝ (Set.range fun j : I ↦ coordOneForm4 j.1 z)
  have hle : LinearMap.range B ≤ S := by
    rintro _ ⟨u, rfl⟩
    have hzero : ∀ j : Fin 4, j ∉ I → B u (coordField4 j z) = 0 := by
      intro j hj
      rw [tangent_eq_sum_coordField4 z u]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hB i j hj, mul_zero]
    rw [linFunc_eq_sum_coordOneForm4 z (B u)]
    have hsum : ∑ j : Fin 4, B u (coordField4 j z) • coordOneForm4 j z =
        ∑ j ∈ I, B u (coordField4 j z) • coordOneForm4 j z := by
      symm
      exact Finset.sum_subset (Finset.subset_univ I) fun j _ hj ↦ by rw [hzero j hj, zero_smul]
    rw [hsum]
    exact Submodule.sum_mem S fun j hj ↦
      Submodule.smul_mem S _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  calc bilinRank B ≤ Module.finrank ℝ S := bilinRank_le_of_range_le hle
    _ ≤ Fintype.card I := by
        classical
        exact (finrank_span_le_card _).trans
          (by convert Fintype.card_range_le _; rw [Set.toFinset_card])
    _ = I.card := Fintype.card_coe I

/-- Lower bound `3 ≤ bilinRank B` from three vectors whose images under `B` are linearly
independent. -/
theorem three_le_bilinRank_of_linIndep {z : halfSpace4}
    {B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)}
    (v : Fin 3 → TangentSpace 𝓘(ℝ, Coord4) z)
    (hli : ∀ c : Fin 3 → ℝ,
      (∀ w : TangentSpace 𝓘(ℝ, Coord4) z, ∑ k : Fin 3, c k * B (v k) w = 0) → ∀ k, c k = 0) :
    3 ≤ bilinRank B := by
  let f : Fin 3 → LinearMap.range B := fun k ↦ ⟨B (v k), ⟨v k, rfl⟩⟩
  have hind : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply hli c
    intro w
    have h0 : (∑ k : Fin 3, c k • f k).1 w = 0 := by rw [hc]; rfl
    simpa [f, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h0
  rw [bilinRank_def]
  simpa using hind.fintype_card_le_finrank

/-- Coordinate evaluation of `S - S_{01} g` for `gprmMetric`. -/
theorem ricciSub_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i j : Fin 4) :
    (ricciTensor02 (gprmMetric P a b) z -
      gprmS01 P a b z.1 • (gprmMetric P a b z).toBilinForm)
      (coordField4 i z) (coordField4 j z) =
    match i, j with
    | 0, 0 => gprmS00 P a b z.1 - gprmS01 P a b z.1 *
        (z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2)
    | 0, 2 | 2, 0 => gprmS02 P a b z.1 - gprmS01 P a b z.1 * (b * z.1 1 / z.1 2)
    | 2, 2 => gprmS22 P b z.1 - gprmS01 P a b z.1 * P.f z.1
    | 2, 3 | 3, 2 => gprmS23 P b z.1
    | 3, 3 => gprmS33 P b z.1 - gprmS01 P a b z.1 * P.f z.1
    | _, _ => 0 := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, ricciTensor02_gprmMetric_eq, gprmMetric_coordField4,
    gprmBilin_apply, coordVec_apply]
  fin_cases i <;> fin_cases j <;> simp [gprmRicciCoord_def]

end RankAndRicciHelpers

/-! ### 2. Theorem 4.1(i) and (iii): 3-Quasi-Einstein and `Ein(4)` -/

section Theorem4_1

/-- Theorem 4.1(i) (`main.tex` line 455): every pure radiation type metric `gprmMetric P a b` is
3-quasi-Einstein, with `rank(S - S_{01} g) ≤ 3`. -/
theorem isThreeQuasiEinstein_gprmMetric (P : PrmBaseFun) (a b : ℝ) :
    IsThreeQuasiEinstein (gprmMetric P a b) := by
  rw [isThreeQuasiEinstein_iff]
  intro z
  refine ⟨gprmS01 P a b z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric P a b) z - gprmS01 P a b z.1 • (gprmMetric P a b z).toBilinForm)
    ({0, 2, 3} : Finset (Fin 4)) (fun i j hj ↦ by
      fin_cases j <;> simp at hj
      rw [ricciSub_gprm_coordField4]; fin_cases i <;> rfl)
  simpa using hle

/-- Constant witness base function `w ≡ 0`, `f ≡ 1` on `halfSpace4`. -/
def constOneZeroBaseFun : PrmBaseFun where
  w := fun _ ↦ 0
  f := fun _ ↦ 1
  hw_smooth := contDiffOn_const
  hf_smooth := contDiffOn_const
  hw_indep_r := fun _ _ _ _ _ ↦ rfl
  hf_indep_ur := fun _ _ _ _ ↦ rfl
  hf_ne_zero := fun _ _ ↦ one_ne_zero

/-- Concrete witness point `z₀ = (0, 1, 1, 0) ∈ halfSpace4` (with `r = 1`, `x = 1`). -/
def gprmWitnessPt : halfSpace4 :=
  ⟨coordVec 1 + coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩

theorem constOneZeroBaseFun_w : constOneZeroBaseFun.w = fun _ ↦ 0 := by rfl

theorem constOneZeroBaseFun_f : constOneZeroBaseFun.f = fun _ ↦ 1 := by rfl

theorem gprmWitnessPt_def :
    gprmWitnessPt = ⟨coordVec 1 + coordVec 2, by simp [mem_halfSpace4_iff, coordVec_apply]⟩ := by
  rfl

private theorem constOneZero_pd_f (i : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i constOneZeroBaseFun.f z = 0 :=
  partialDeriv_f_eq_zero_of_const constOneZeroBaseFun 1 (fun _ _ ↦ rfl) i hz

private theorem constOneZero_pdd_f (i j : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv i (partialDeriv j constOneZeroBaseFun.f) z = 0 :=
  partialDeriv_ddf_eq_zero_of_const constOneZeroBaseFun 1 (fun _ _ ↦ rfl) i j hz

private theorem constOneZero_pd_w (i : Fin 4) (z : Coord4) :
    partialDeriv i constOneZeroBaseFun.w z = 0 :=
  partialDeriv_const i 0 z

private theorem constOneZero_pdd_w (i j : Fin 4) (z : Coord4) :
    partialDeriv i (partialDeriv j constOneZeroBaseFun.w) z = 0 := by
  have h : partialDeriv j constOneZeroBaseFun.w = fun _ ↦ 0 :=
    funext (constOneZero_pd_w j)
  rw [h]; exact partialDeriv_const i 0 z

/-- Sharpness of Theorem 4.1(i): at `z₀ = (0, 1, 1, 0)` with `a = 1, b = 2, w ≡ 0, f ≡ 1`,
`rank(S - α g) ≥ 3` for every `α ∈ ℝ`, and `rank(S - S_{01} g) = 3`. -/
theorem three_le_bilinRank_gprm_witness (α : ℝ) :
    3 ≤ bilinRank (ricciTensor02 (gprmMetric constOneZeroBaseFun 1 2) gprmWitnessPt -
      α • (gprmMetric constOneZeroBaseFun 1 2 gprmWitnessPt).toBilinForm) := by
  set z := gprmWitnessPt
  set B := ricciTensor02 (gprmMetric constOneZeroBaseFun 1 2) z -
    α • (gprmMetric constOneZeroBaseFun 1 2 z).toBilinForm
  have hz1 : z.1 1 = 1 := by simp [z, gprmWitnessPt, coordVec_apply]
  have hz2 : z.1 2 = 1 := by simp [z, gprmWitnessPt, coordVec_apply]
  have hf0 : constOneZeroBaseFun.f z.1 = 1 := rfl
  have hff0 : ∀ k, partialDeriv k constOneZeroBaseFun.f z.1 = 0 :=
    fun k ↦ constOneZero_pd_f k z.2
  have hff2 : ∀ k l, partialDeriv k (partialDeriv l constOneZeroBaseFun.f) z.1 = 0 :=
    fun k l ↦ constOneZero_pdd_f k l z.2
  have hw0 : ∀ k, partialDeriv k constOneZeroBaseFun.w z.1 = 0 :=
    fun k ↦ constOneZero_pd_w k z.1
  have hww0 : ∀ k l, partialDeriv k (partialDeriv l constOneZeroBaseFun.w) z.1 = 0 :=
    fun k l ↦ constOneZero_pdd_w k l z.1
  have hw_val : constOneZeroBaseFun.w z.1 = 0 := rfl
  have hB : ∀ i j : Fin 4, B (coordField4 i z) (coordField4 j z) =
      match i, j with
      | 0, 0 => 16 - α
      | 0, 1 | 1, 0 => 2 - α
      | 0, 2 | 2, 0 => 8 - 2 * α
      | 2, 2 => 4 - α
      | 3, 3 => -α
      | _, _ => 0 := by
    intro i j
    simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, ricciTensor02_gprmMetric_eq, gprmMetric_coordField4,
      gprmBilin_coordVec_eq]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmRicciCoord_def, gprmS00_def,
        gprmS01_def, gprmS02_def, gprmS22_def, gprmS23_def, gprmS33_def, hf0, hw_val, hff0,
        hff2, hw0, hww0, hz1, hz2] <;>
      ring
  by_cases hα2 : α = 2
  · refine three_le_bilinRank_of_linIndep
      (fun k : Fin 3 ↦ match k with
        | 0 => coordField4 0 z
        | 1 => coordField4 2 z
        | 2 => coordField4 3 z) ?_
    intro c hc
    have h0 := hc (coordField4 0 z)
    have h2 := hc (coordField4 2 z)
    have h3 := hc (coordField4 3 z)
    simp only [Fin.sum_univ_three] at h0 h2 h3
    simp only [hB, hα2] at h0 h2 h3
    intro k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  · by_cases hα0 : α = 0
    · refine three_le_bilinRank_of_linIndep
        (fun k : Fin 3 ↦ match k with
          | 0 => coordField4 0 z
          | 1 => coordField4 1 z
          | 2 => coordField4 2 z) ?_
      intro c hc
      have h0 := hc (coordField4 0 z)
      have h1 := hc (coordField4 1 z)
      have h2 := hc (coordField4 2 z)
      simp only [Fin.sum_univ_three] at h0 h1 h2
      simp only [hB, hα0] at h0 h1 h2
      intro k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · refine three_le_bilinRank_of_linIndep
        (fun k : Fin 3 ↦ match k with
          | 0 => coordField4 0 z
          | 1 => coordField4 1 z
          | 2 => coordField4 3 z) ?_
      intro c hc
      have h0 := hc (coordField4 0 z)
      have h1 := hc (coordField4 1 z)
      have h3 := hc (coordField4 3 z)
      simp only [Fin.sum_univ_three] at h0 h1 h3
      simp only [hB] at h0 h1 h3
      have hc0 : c 0 = 0 := by
        have : (2 - α) * c 0 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hα2))
      have hc1 : c 1 = 0 := by
        have : (2 - α) * c 1 = 0 := by rw [hc0] at h0; linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hα2))
      have hc2 : c 2 = 0 := by
        have : (-α) * c 2 = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hα0)
      intro k; fin_cases k <;> assumption

/-- `gprmMetric constOneZeroBaseFun 1 2` is strictly 3-quasi-Einstein: it is not 2-quasi-Einstein.
-/
theorem not_isTwoQuasiEinstein_gprmMetric_witness :
    ¬ IsTwoQuasiEinstein (gprmMetric constOneZeroBaseFun 1 2) := by
  rw [isTwoQuasiEinstein_iff]
  intro h
  obtain ⟨α, hα⟩ := h gprmWitnessPt
  exact absurd (le_trans (three_le_bilinRank_gprm_witness α) hα) (by decide)

/-- Explicit action of the `(1, 1)` Ricci endomorphism `ricciEndo (gprmMetric P a b) z` on the
coordinate basis `coordField4 i z`. -/
theorem ricciEndo_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i : Fin 4) :
    let f := P.f z.1
    let g00 := z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2
    let g02 := b * z.1 1 / z.1 2
    let s00 := gprmS00 P a b z.1
    let s01 := gprmS01 P a b z.1
    let s02 := gprmS02 P a b z.1
    let s22 := gprmS22 P b z.1
    let s23 := gprmS23 P b z.1
    let s33 := gprmS33 P b z.1
    ricciEndo (gprmMetric P a b) z (coordField4 i z) =
      match i with
      | 0 => s01 • coordField4 0 z +
          (s00 - s01 * g00 - g02 * (s02 - s01 * g02) / f) • coordField4 1 z +
          ((s02 - s01 * g02) / f) • coordField4 2 z
      | 1 => s01 • coordField4 1 z
      | 2 => ((s02 - g02 * s22 / f) • coordField4 1 z) +
          (s22 / f) • coordField4 2 z + (s23 / f) • coordField4 3 z
      | 3 => (-(g02 * s23 / f)) • coordField4 1 z +
          (s23 / f) • coordField4 2 z + (s33 / f) • coordField4 3 z := by
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  dsimp only
  refine sub_eq_zero.mp ((gprmMetric P a b).nondegenerate z |>.1 (_ - _) fun v ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, tangent_eq_sum_coordField4 z v]
  simp only [ContinuousLinearMap.toBilinForm_apply, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
  rw [apply_ricciEndo_apply, ricciTensor02_gprmMetric_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul,
      gprmMetric_coordField4, gprmBilin_coordVec_eq, gprmRicciCoord_def] <;>
    (field_simp [hf0]; first | done | ring)

/-- Exact degree-4 annihilating polynomial `(𝒮 - S₀₁ I)² (𝒮² - tr₂ 𝒮 + det₂ I) = 0` for
`ricciEndo (gprmMetric P a b) z` (`main.tex` Theorem 4.1(iii), with exact signs). -/
theorem ricciEndo_gprm_ein4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    let f := P.f z.1
    let s01 := gprmS01 P a b z.1
    let tr2 := (gprmS22 P b z.1 + gprmS33 P b z.1) / f
    let det2 := (gprmS22 P b z.1 * gprmS33 P b z.1 - gprmS23 P b z.1 ^ 2) / f ^ 2
    let S := ricciEndo (gprmMetric P a b) z
    S ^ 4 + (-2 * s01 - tr2) • S ^ 3 + (s01 ^ 2 + 2 * s01 * tr2 + det2) • S ^ 2 +
      (-(s01 ^ 2 * tr2 + 2 * s01 * det2)) • S + (s01 ^ 2 * det2) • (1 : _ →ₗ[ℝ] _) = 0 := by
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  dsimp only
  set S := ricciEndo (gprmMetric P a b) z
  set f := P.f z.1
  set g02 := b * z.1 1 / z.1 2
  set s01 := gprmS01 P a b z.1
  set s02 := gprmS02 P a b z.1
  set s22 := gprmS22 P b z.1
  set s23 := gprmS23 P b z.1
  set s33 := gprmS33 P b z.1
  set tr2 := (s22 + s33) / f
  set det2 := (s22 * s33 - s23 ^ 2) / f ^ 2
  set A : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord4) z :=
    S - s01 • (1 : _ →ₗ[ℝ] _)
  set Q : TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, Coord4) z :=
    S ^ 2 - tr2 • S + det2 • (1 : _ →ₗ[ℝ] _)
  have hfact : S ^ 4 + (-2 * s01 - tr2) • S ^ 3 + (s01 ^ 2 + 2 * s01 * tr2 + det2) • S ^ 2 +
      (-(s01 ^ 2 * tr2 + 2 * s01 * det2)) • S + (s01 ^ 2 * det2) • (1 : _ →ₗ[ℝ] _) =
      A * (Q * A) := by
    ext v
    simp only [A, Q, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, pow_succ, pow_zero, mul_apply_eq_comp,
      map_add, map_sub, map_smul]
    module
  rw [hfact]
  have hA1 : A (coordField4 1 z) = 0 := by
    dsimp only [A]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      show S = ricciEndo (gprmMetric P a b) z from rfl, ricciEndo_gprm_coordField4]
    dsimp only; module
  have hcomm : A * Q = Q * A := by
    ext v
    simp only [A, Q, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, pow_succ, pow_zero, mul_apply_eq_comp,
      map_add, map_sub, map_smul]
    module
  have hQ2 : ∃ c₁ : ℝ, Q (coordField4 2 z) = c₁ • coordField4 1 z := by
    refine ⟨s01 * (s02 - g02 * s22 / f) + s22 / f * (s02 - g02 * s22 / f) +
      s23 / f * -(g02 * s23 / f) - tr2 * (s02 - g02 * s22 / f), ?_⟩
    dsimp only [Q]
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, sq, mul_apply_eq_comp,
      show S = ricciEndo (gprmMetric P a b) z from rfl,
      ricciEndo_gprm_coordField4, map_add, map_add, map_smul, map_smul, map_smul,
      ricciEndo_gprm_coordField4, ricciEndo_gprm_coordField4, ricciEndo_gprm_coordField4]
    dsimp only
    have hc2 : s22 / f * (s22 / f) + s23 / f * (s23 / f) - tr2 * (s22 / f) + det2 = 0 := by
      simp only [tr2, det2]; field_simp [hf0]; ring
    have hc3 : s22 / f * (s23 / f) + s23 / f * (s33 / f) - tr2 * (s23 / f) = 0 := by
      simp only [tr2]; field_simp [hf0]; ring
    calc _ = (s01 * (s02 - g02 * s22 / f) + s22 / f * (s02 - g02 * s22 / f) +
          s23 / f * -(g02 * s23 / f) - tr2 * (s02 - g02 * s22 / f)) • coordField4 1 z +
        (s22 / f * (s22 / f) + s23 / f * (s23 / f) - tr2 * (s22 / f) + det2) •
          coordField4 2 z +
        (s22 / f * (s23 / f) + s23 / f * (s33 / f) - tr2 * (s23 / f)) • coordField4 3 z := by
          dsimp only [s01, s02, s22, s23, s33, g02, f]
          module
      _ = _ := by rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero]
  have hQ3 : ∃ c₁ : ℝ, Q (coordField4 3 z) = c₁ • coordField4 1 z := by
    refine ⟨s01 * -(g02 * s23 / f) + s23 / f * (s02 - g02 * s22 / f) +
      s33 / f * -(g02 * s23 / f) - tr2 * -(g02 * s23 / f), ?_⟩
    dsimp only [Q]
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, sq, mul_apply_eq_comp,
      show S = ricciEndo (gprmMetric P a b) z from rfl,
      ricciEndo_gprm_coordField4, map_add, map_add, map_smul, map_smul, map_smul,
      ricciEndo_gprm_coordField4, ricciEndo_gprm_coordField4, ricciEndo_gprm_coordField4]
    dsimp only
    have hc2 : s23 / f * (s22 / f) + s33 / f * (s23 / f) - tr2 * (s23 / f) = 0 := by
      simp only [tr2]; field_simp [hf0]; ring
    have hc3 : s23 / f * (s23 / f) + s33 / f * (s33 / f) - tr2 * (s33 / f) + det2 = 0 := by
      simp only [tr2, det2]; field_simp [hf0]; ring
    calc _ = (s01 * -(g02 * s23 / f) + s23 / f * (s02 - g02 * s22 / f) +
          s33 / f * -(g02 * s23 / f) - tr2 * -(g02 * s23 / f)) • coordField4 1 z +
        (s23 / f * (s22 / f) + s33 / f * (s23 / f) - tr2 * (s23 / f)) • coordField4 2 z +
        (s23 / f * (s23 / f) + s33 / f * (s33 / f) - tr2 * (s33 / f) + det2) •
          coordField4 3 z := by
          dsimp only [s01, s02, s22, s23, s33, g02, f]
          module
      _ = _ := by rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero]
  have hAQ2 : (A * Q) (coordField4 2 z) = 0 := by
    obtain ⟨c₁, hc₁⟩ := hQ2; rw [mul_apply_eq_comp, hc₁, map_smul, hA1, smul_zero]
  have hAQ3 : (A * Q) (coordField4 3 z) = 0 := by
    obtain ⟨c₁, hc₁⟩ := hQ3; rw [mul_apply_eq_comp, hc₁, map_smul, hA1, smul_zero]
  have hA0 : ∃ c₁ c₂ : ℝ, A (coordField4 0 z) = c₁ • coordField4 1 z + c₂ • coordField4 2 z := by
    refine ⟨gprmS00 P a b z.1 - s01 * (z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2) -
      g02 * (s02 - s01 * g02) / f, (s02 - s01 * g02) / f, ?_⟩
    dsimp only [A]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      show S = ricciEndo (gprmMetric P a b) z from rfl, ricciEndo_gprm_coordField4]
    dsimp only [s01, s02, g02, f]; module
  have hAQ1 : (A * Q) (coordField4 1 z) = 0 := by
    rw [hcomm, mul_apply_eq_comp, hA1, map_zero]
  ext v
  rw [tangent_eq_sum_coordField4 z v, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, ← mul_assoc, mul_apply_eq_comp]
  fin_cases i
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · obtain ⟨c₁, c₂, hc⟩ := hA0
    rw [hc, map_add, map_smul, map_smul, hAQ1, hAQ2]; simp
  · rw [hA1, map_zero, smul_zero]
  · rw [← mul_apply_eq_comp, mul_assoc,
      show A * (Q * A) = (A * Q) * A from (mul_assoc _ _ _).symm,
      show (A * Q) * A = A * (A * Q) from by rw [mul_assoc, hcomm, ← mul_assoc]]
    rw [mul_apply_eq_comp, hAQ2, map_zero, smul_zero]
  · rw [← mul_apply_eq_comp, mul_assoc,
      show A * (Q * A) = A * (A * Q) from by rw [hcomm]]
    rw [mul_apply_eq_comp, hAQ3, map_zero, smul_zero]

/-- Theorem 4.1(iii) (`main.tex` lines 466–484): every pure radiation type metric
`gprmMetric P a b` is an `Ein(4)` manifold. -/
theorem isEin4_gprmMetric (P : PrmBaseFun) (a b : ℝ) : IsEin4 (gprmMetric P a b) := by
  rw [isEin4_iff]
  let tr2 : halfSpace4 → ℝ := fun z ↦ (gprmS22 P b z.1 + gprmS33 P b z.1) / P.f z.1
  let det2 : halfSpace4 → ℝ := fun z ↦
    (gprmS22 P b z.1 * gprmS33 P b z.1 - gprmS23 P b z.1 ^ 2) / P.f z.1 ^ 2
  let s01 : halfSpace4 → ℝ := fun z ↦ gprmS01 P a b z.1
  refine ⟨fun z ↦ -2 * s01 z - tr2 z,
    fun z ↦ s01 z ^ 2 + 2 * s01 z * tr2 z + det2 z,
    fun z ↦ -(s01 z ^ 2 * tr2 z + 2 * s01 z * det2 z),
    fun z ↦ s01 z ^ 2 * det2 z, fun z ↦ ?_⟩
  ext u v
  have hpoly := congrFun (congrArg DFunLike.coe (ricciEndo_gprm_ein4 P a b z)) u
  have hg := congrArg (fun w ↦ gprmMetric P a b z w v) hpoly
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
    map_add, map_smul, map_zero, add_apply, smul_apply, zero_apply, smul_eq_mul] at hg
  have hpow : ∀ k : ℕ,
      gprmMetric P a b z ((ricciEndo (gprmMetric P a b) z ^ k) u) v =
        tensorLevel (gprmMetric P a b) z (ricciTensor02 (gprmMetric P a b) z) k u v := by
    intro k
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ', mul_apply_eq_comp, apply_ricciEndo_apply, tensorLevel_succ,
        LinearMap.BilinForm.compLeft_apply, metricEndo_ricciTensor02]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply]
  rw [← hpow 4, ← hpow 3, ← hpow 2, ← apply_ricciEndo_apply (gprmMetric P a b) z u v]
  simpa [s01, tr2, det2] using hg

end Theorem4_1

/-! ### 3. Theorem 4.2: Generalized pp-Wave Specialization (`a = b = 0`) -/

section Theorem4_2

/-- The coordinate vector field `∂_r = coordField4 1` is lightlike for every `gprmMetric P a b`.
-/
theorem isLightlikeVector_gprm_coordField4_one (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    IsLightlikeVector (gprmMetric P a b) z (coordField4 1 z) := by
  rw [isLightlikeVector_iff]
  refine ⟨by simp [gprmBilin_apply, coordVec_apply], ?_⟩
  intro h
  have h1 := congrArg (coordOneForm4 1 z) h
  simp at h1

/-- When `a = b = 0`, the null 1-form `du = coordOneForm4 0` is covariantly constant. -/
theorem covDeriv01_gprm_du_eq_zero_of_zero (P : PrmBaseFun) (z : halfSpace4)
    (v u : TangentSpace 𝓘(ℝ, Coord4) z) :
    covDeriv01 (gprmMetric P 0 0) (coordOneForm4 0) z v u = 0 := by
  let u₀ : Coord4 := tangentSpaceCastModel 𝓘(ℝ, Coord4) z u
  let U : (y : halfSpace4) → TangentSpace 𝓘(ℝ, Coord4) y := halfSpace4.constantField u₀
  have hdu_eq : ∀ y : halfSpace4, ∀ w : TangentSpace 𝓘(ℝ, Coord4) y,
      coordOneForm4 0 y w = gprmMetric P 0 0 y (coordField4 1 y) w := fun y w ↦ by
    rw [gprmMetric_apply, coordField4_apply, tangentSpaceCastModel_constantField,
      gprmBilin_apply, coordOneForm4_apply]; simp [coordVec_apply]
  have hη : ∀ ⦃σ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y⦄,
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z →
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ coordOneForm4 0 y (σ y)) z := by
    intro σ hσ
    have hfun : (fun y ↦ coordOneForm4 0 y (σ y)) =
        fun y ↦ gprmMetric P 0 0 y (coordField4 1 y) (σ y) := funext fun y ↦ hdu_eq y (σ y)
    rw [hfun]
    exact (gprmMetric P 0 0).mdifferentiableAt_apply
      ((contMDiff_coordField4 1 z).mdifferentiableAt (by simp)) hσ
  have hU : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% U) z :=
    halfSpace4.mdifferentiableAt_constantField u₀ z
  have h1 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% (coordField4 1)) z :=
    (contMDiff_coordField4 1 z).mdifferentiableAt (by simp)
  have hUz : U z = u := halfSpace4.constantField_tangentSpaceCastModel z u
  have hcompat :=
    (gprmMetric P 0 0).isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      h1 hU v
  have hcongr : (fun y ↦ coordOneForm4 0 y (U y)) =
      fun y ↦ gprmMetric P 0 0 y (coordField4 1 y) (U y) := funext fun y ↦ hdu_eq y (U y)
  rw [← hUz, covDeriv01_apply (gprmMetric P 0 0) (coordOneForm4 0) hη hU v, hcongr, hcompat,
    covDeriv_gprm_coordField4_one_eq_zero P z v, map_zero, zero_apply, zero_add,
    ← hdu_eq z _]
  ring

/-- Theorem 4.2 (`main.tex` line 499): for `a = b = 0`, `gprmMetric P 0 0` represents a generalized
pp-wave (witnessed by the covariantly constant null vector field `∂_r = coordField4 1`). -/
theorem representsGeneralizedPpWave_gprmMetric_of_zero (P : PrmBaseFun) :
    RepresentsGeneralizedPpWave (gprmMetric P 0 0) := by
  rw [representsGeneralizedPpWave_def]
  exact ⟨coordField4 1, contMDiff_coordField4 1,
    isLightlikeVector_gprm_coordField4_one P 0 0, covDeriv_gprm_coordField4_one_eq_zero P⟩

end Theorem4_2

/-! ### 4. Theorem 4.3 (All 7 Parts) and Example 4.1: 2-Quasi-Einstein Conditions -/

section Theorem4_3

private theorem isTwoQuasiEinstein_gprm_of_D23_D33 {P : PrmBaseFun} {a b : ℝ}
    (h23 : ∀ z : halfSpace4, gprmS23 P b z.1 = 0)
    (h33 : ∀ z : halfSpace4, gprmS33 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0) :
    IsTwoQuasiEinstein (gprmMetric P a b) := by
  rw [isTwoQuasiEinstein_iff]
  intro z
  refine ⟨gprmS01 P a b z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric P a b) z - gprmS01 P a b z.1 • (gprmMetric P a b z).toBilinForm)
    ({0, 2} : Finset (Fin 4)) (fun i j hj ↦ by
      rw [ricciSub_gprm_coordField4]
      fin_cases j <;> simp at hj <;> fin_cases i <;> simp [h23 z, h33 z])
  simpa using hle

private theorem isTwoQuasiEinstein_gprm_of_D02_D22_D23 {P : PrmBaseFun} {a b : ℝ}
    (h02 : ∀ z : halfSpace4, gprmS02 P a b z.1 - gprmS01 P a b z.1 * (b * z.1 1 / z.1 2) = 0)
    (h22 : ∀ z : halfSpace4, gprmS22 P b z.1 - gprmS01 P a b z.1 * P.f z.1 = 0)
    (h23 : ∀ z : halfSpace4, gprmS23 P b z.1 = 0) :
    IsTwoQuasiEinstein (gprmMetric P a b) := by
  rw [isTwoQuasiEinstein_iff]
  intro z
  refine ⟨gprmS01 P a b z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric P a b) z - gprmS01 P a b z.1 • (gprmMetric P a b z).toBilinForm)
    ({0, 3} : Finset (Fin 4)) (fun i j hj ↦ by
      rw [ricciSub_gprm_coordField4]
      fin_cases j <;> simp at hj <;> fin_cases i <;> simp [h02 z, h22 z, h23 z])
  simpa using hle

private theorem isTwoQuasiEinstein_gprm_of_D00_D02 {P : PrmBaseFun} {a b : ℝ}
    (h00 : ∀ z : halfSpace4, gprmS00 P a b z.1 -
      gprmS01 P a b z.1 * (z.1 2 * P.w z.1 + a * z.1 1 ^ 2 / z.1 2 ^ 2) = 0)
    (h02 : ∀ z : halfSpace4, gprmS02 P a b z.1 - gprmS01 P a b z.1 * (b * z.1 1 / z.1 2) = 0) :
    IsTwoQuasiEinstein (gprmMetric P a b) := by
  rw [isTwoQuasiEinstein_iff]
  intro z
  refine ⟨gprmS01 P a b z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric P a b) z - gprmS01 P a b z.1 • (gprmMetric P a b z).toBilinForm)
    ({2, 3} : Finset (Fin 4)) (fun i j hj ↦ by
      rw [ricciSub_gprm_coordField4]
      fin_cases j <;> simp at hj <;> fin_cases i <;> simp [h00 z, h02 z])
  simpa using hle

/-- Theorem 4.3(i) (`main.tex` line 512). -/
theorem isTwoQuasiEinstein_gprmMetric_cond1 (P : PrmBaseFun) (a : ℝ)
    (h : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 3 - (partialDeriv 2 P.f z ^ 2 + partialDeriv 3 P.f z ^ 2 -
        P.f z * (partialDeriv 2 (partialDeriv 2 P.f) z +
          partialDeriv 3 (partialDeriv 3 P.f) z)) * z 2 ^ 2 = 0) :
    IsTwoQuasiEinstein (gprmMetric P a 0) :=
  isTwoQuasiEinstein_gprm_of_D23_D33
    (fun z ↦ by simp [gprmS23_def])
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := h z.1 z.2
      simp only [gprmS33_def, gprmS01_def]; field_simp [hx0, hf0]; linarith)

/-- Theorem 4.3(ii) (`main.tex` line 513). -/
theorem isTwoQuasiEinstein_gprmMetric_cond2 (P : PrmBaseFun) (a b : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (h : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 3 + z 2 * P.f z * (z 2 * partialDeriv 2 (partialDeriv 2 P.f) z -
        b * partialDeriv 2 P.f z) - b * (b + 1) * P.f z ^ 2 -
        z 2 ^ 2 * partialDeriv 2 P.f z ^ 2 = 0) :
    IsTwoQuasiEinstein (gprmMetric P a b) :=
  isTwoQuasiEinstein_gprm_of_D23_D33
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h4 := hf4 z.1 z.2
      have h44 := partialDeriv_df_eq_zero_of_eq P 3 3 hf4 z.2
      have h0 := h z.1 z.2
      simp only [gprmS33_def, gprmS01_def, h4, h44]; field_simp [hx0, hf0]; linarith)

/-- Theorem 4.3(iii) (unconditional form for `a = b = 0`): taking `α = S_{33} / f` yields
`rank(S - α g) ≤ 2` unconditionally for any base functions `P`. -/
theorem isTwoQuasiEinstein_gprmMetric_of_zero (P : PrmBaseFun) :
    IsTwoQuasiEinstein (gprmMetric P 0 0) := by
  rw [isTwoQuasiEinstein_iff]
  intro z
  have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
  refine ⟨gprmS33 P 0 z.1 / P.f z.1, ?_⟩
  have hle := bilinRank_le_card_of_zero_off z
    (ricciTensor02 (gprmMetric P 0 0) z -
      (gprmS33 P 0 z.1 / P.f z.1) • (gprmMetric P 0 0 z).toBilinForm)
    ({0, 1} : Finset (Fin 4)) (fun i j hj ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.toBilinForm_apply, ricciTensor02_gprmMetric_eq, gprmMetric_coordField4,
        gprmBilin_apply, coordVec_apply]
      fin_cases j <;> simp at hj <;> fin_cases i <;>
        simp [gprmRicciCoord_def, gprmS02_def, gprmS22_def, gprmS23_def, gprmS33_def] <;>
        field_simp [hx0, hf0] <;> ring)
  simpa using hle

/-- Theorem 4.3(iii) (repaired PDE form, `main.tex` line 514 with `-f₃² - f₄² + f(f₃₃ + f₄₄) = 0`):
under `a = b = 0` and `-f₃² - f₄² + f(f₃₃ + f₄₄) = 0`, `gprmMetric P 0 0` is Ricci-simple
(`rank(S) ≤ 1`). -/
theorem isRicciSimple_gprmMetric_cond3 (P : PrmBaseFun)
    (h : ∀ z ∈ halfSpace4,
      -(partialDeriv 2 P.f z ^ 2) - partialDeriv 3 P.f z ^ 2 +
        P.f z * (partialDeriv 2 (partialDeriv 2 P.f) z +
          partialDeriv 3 (partialDeriv 3 P.f) z) = 0) :
    IsRicciSimple (gprmMetric P 0 0) := by
  rw [isRicciSimple_iff]
  intro z
  have h0 := h z.1 z.2
  have hx0 := halfSpace4_x_ne_zero z
  have hf0 := P.hf_ne_zero z.1 z.2
  have h22 : gprmS22 P 0 z.1 = 0 := by
    simp only [gprmS22_def]
    rw [div_eq_zero_iff]; left
    linear_combination (z.1 2 ^ 2) * h0
  have h33 : gprmS33 P 0 z.1 = 0 := by
    simp only [gprmS33_def]
    rw [div_eq_zero_iff]; left
    linear_combination (z.1 2) * h0
  have hle := bilinRank_le_card_of_zero_off z (ricciTensor02 (gprmMetric P 0 0) z)
    ({0} : Finset (Fin 4)) (fun i j hj ↦ by
      rw [ricciTensor02_gprmMetric_eq]
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      all_goals
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmRicciCoord_def, gprmS01_def,
            gprmS02_def, h22, gprmS23_def, h33] <;>
          ring)
  simpa using hle

/-- Theorem 4.3(iii) (2-quasi-Einstein conclusion under the repaired PDE
`-f₃² - f₄² + f(f₃₃ + f₄₄) = 0`). -/
theorem isTwoQuasiEinstein_gprmMetric_cond3 (P : PrmBaseFun)
    (h : ∀ z ∈ halfSpace4,
      -(partialDeriv 2 P.f z ^ 2) - partialDeriv 3 P.f z ^ 2 +
        P.f z * (partialDeriv 2 (partialDeriv 2 P.f) z +
          partialDeriv 3 (partialDeriv 3 P.f) z) = 0) :
    IsTwoQuasiEinstein (gprmMetric P 0 0) :=
  isTwoQuasiEinstein_gprmMetric_cond1 P 0 fun z hz ↦ by
    have h0 := h z hz; nlinarith

/-- Theorem 4.3(iv) (`main.tex` line 515). -/
theorem isTwoQuasiEinstein_gprmMetric_cond4 (P : PrmBaseFun) (b : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (h : ∀ z ∈ halfSpace4,
      b * partialDeriv 2 P.f z + b * P.f z / z 2 +
        z 2 * partialDeriv 2 (partialDeriv 2 P.f) z -
        z 2 * partialDeriv 2 P.f z ^ 2 / P.f z = 0) :
    IsTwoQuasiEinstein (gprmMetric P 0 b) :=
  isTwoQuasiEinstein_gprm_of_D02_D22_D23
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      simp only [gprmS02_def, gprmS01_def]; field_simp [hx0, hf0]; ring)
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h4 := hf4 z.1 z.2
      have h44 := partialDeriv_df_eq_zero_of_eq P 3 3 hf4 z.2
      have h0 : b * partialDeriv 2 P.f z.1 * (P.f z.1 * z.1 2) + b * P.f z.1 ^ 2 +
          z.1 2 ^ 2 * partialDeriv 2 (partialDeriv 2 P.f) z.1 * P.f z.1 -
          z.1 2 ^ 2 * partialDeriv 2 P.f z.1 ^ 2 = 0 := by
        have h' := h z.1 z.2; field_simp [hx0, hf0] at h'; linarith
      simp only [gprmS22_def, gprmS01_def, h4, h44]; field_simp [hx0, hf0]; linarith)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])

/-- Theorem 4.3(v) (`main.tex` line 516, repaired from `b - 2 = 0` to `b = -2`). -/
theorem isTwoQuasiEinstein_gprmMetric_cond5 (P : PrmBaseFun) (a : ℝ)
    (hf4 : ∀ z ∈ halfSpace4, partialDeriv 3 P.f z = 0)
    (h : ∀ z ∈ halfSpace4,
      2 * a * P.f z ^ 2 / z 2 + z 2 * partialDeriv 2 (partialDeriv 2 P.f) z -
        2 * partialDeriv 2 P.f z - z 2 * partialDeriv 2 P.f z ^ 2 / P.f z -
        2 * P.f z / z 2 = 0) :
    IsTwoQuasiEinstein (gprmMetric P a (-2)) :=
  isTwoQuasiEinstein_gprm_of_D02_D22_D23
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      simp only [gprmS02_def, gprmS01_def]; field_simp [hx0, hf0]; ring)
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h4 := hf4 z.1 z.2
      have h44 := partialDeriv_df_eq_zero_of_eq P 3 3 hf4 z.2
      have h0 : 2 * a * P.f z.1 ^ 3 +
          z.1 2 ^ 2 * partialDeriv 2 (partialDeriv 2 P.f) z.1 * P.f z.1 -
          2 * partialDeriv 2 P.f z.1 * P.f z.1 * z.1 2 -
          z.1 2 ^ 2 * partialDeriv 2 P.f z.1 ^ 2 - 2 * P.f z.1 ^ 2 = 0 := by
        have h' := h z.1 z.2; field_simp [hx0, hf0] at h'; linarith
      simp only [gprmS22_def, gprmS01_def, h4, h44]; field_simp [hx0, hf0]; linarith)
    (fun z ↦ by simp [gprmS23_def, hf4 z.1 z.2])

/-- Theorem 4.3(vi) (`main.tex` line 517). -/
theorem isTwoQuasiEinstein_gprmMetric_cond6 (P : PrmBaseFun) (b : ℝ)
    (h : ∀ z ∈ halfSpace4,
      (b + 2) * partialDeriv 2 P.w z +
        partialDeriv 2 (partialDeriv 2 P.w) z * z 2 +
        partialDeriv 3 (partialDeriv 3 P.w) z * z 2 = 0) :
    IsTwoQuasiEinstein (gprmMetric P 0 b) :=
  isTwoQuasiEinstein_gprm_of_D00_D02
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := h z.1 z.2
      simp only [gprmS00_def, gprmS01_def]; field_simp [hx0, hf0]
      linear_combination (z.1 2 ^ 4) * h0)
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      simp only [gprmS02_def, gprmS01_def]; field_simp [hx0, hf0]; ring)

/-- Theorem 4.3(vii) (`main.tex` line 518, repaired from `b - 2 = 0` to `b = -2`). -/
theorem isTwoQuasiEinstein_gprmMetric_cond7 (P : PrmBaseFun) (a : ℝ)
    (h : ∀ z ∈ halfSpace4,
      partialDeriv 2 (partialDeriv 2 P.w) z + partialDeriv 3 (partialDeriv 3 P.w) z = 0) :
    IsTwoQuasiEinstein (gprmMetric P a (-2)) :=
  isTwoQuasiEinstein_gprm_of_D00_D02
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      have h0 := h z.1 z.2
      simp only [gprmS00_def, gprmS01_def]; field_simp [hx0, hf0]
      linear_combination (z.1 2 ^ 5) * h0)
    (fun z ↦ by
      have hx0 := halfSpace4_x_ne_zero z; have hf0 := P.hf_ne_zero z.1 z.2
      simp only [gprmS02_def, gprmS01_def]; field_simp [hx0, hf0]; ring)

/-- Base function `f(x, y) = exp(x³ / 3) * x ^ (-2/3)` of Examples 4.1 and 4.2. -/
def ex4_5_f (z : Coord4) : ℝ :=
  Real.exp (z 2 ^ 3 / 3) * z 2 ^ (-(2 / 3 : ℝ))

theorem ex4_5_f_def (z : Coord4) :
    ex4_5_f z = Real.exp (z 2 ^ 3 / 3) * z 2 ^ (-(2 / 3 : ℝ)) := by rfl

theorem ex4_5_f_pos {z : Coord4} (hz : z ∈ halfSpace4) : 0 < ex4_5_f z :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mem_halfSpace4_iff.mp hz) _)

theorem ex4_5_f_contDiffOn : ContDiffOn ℝ ∞ ex4_5_f halfSpace4 := by
  have hx : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2) halfSpace4 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffOn
  have hexp : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ Real.exp (z 2 ^ 3 / 3)) halfSpace4 :=
    ((hx.pow 3).div_const 3).exp
  have hrpow : ContDiffOn ℝ ∞ (fun z : Coord4 ↦ z 2 ^ (-(2 / 3 : ℝ))) halfSpace4 :=
    hx.rpow_const_of_ne (fun _ hz ↦ ne_of_gt (mem_halfSpace4_iff.mp hz))
  exact hexp.mul hrpow

theorem partialDeriv_ex4_5_f_3 {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 3 ex4_5_f z = 0 := by
  have h1d : HasDerivAt (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 3)) 0 0 := by
    have hconst : (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 3)) = fun _ ↦ ex4_5_f z :=
      funext fun t ↦ by simp [ex4_5_f, coordVec_apply]
    rw [hconst]; exact hasDerivAt_const 0 _
  have hdiff : DifferentiableAt ℝ ex4_5_f z :=
    (ex4_5_f_contDiffOn.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • coordVec 3) (coordVec 3) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec 3)).const_add z
  have hcomp := (by simpa using hdiff : DifferentiableAt ℝ ex4_5_f (z + (0 : ℝ) • coordVec 3))
    |>.hasFDerivAt.comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hcomp
  rw [partialDeriv_eq_fderiv hdiff 3]
  exact hcomp.unique h1d

theorem partialDeriv_ex4_5_f_2 {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 2 ex4_5_f z = ex4_5_f z * (z 2 ^ 2 - 2 / (3 * z 2)) := by
  have hxpos : 0 < z 2 := mem_halfSpace4_iff.mp hz
  have hx0 : z 2 ≠ 0 := ne_of_gt hxpos
  have hdiff : DifferentiableAt ℝ ex4_5_f z :=
    (ex4_5_f_contDiffOn.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  let g1 : ℝ → ℝ := fun t ↦ Real.exp (t ^ 3 / 3) * t ^ (-(2 / 3 : ℝ))
  have hg1 : HasDerivAt g1
      (Real.exp (z 2 ^ 3 / 3) * (3 * z 2 ^ 2 / 3) * z 2 ^ (-(2 / 3 : ℝ)) +
        Real.exp (z 2 ^ 3 / 3) * (-(2 / 3 : ℝ) * z 2 ^ (-(2 / 3 : ℝ) - 1))) (z 2) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (3 * z 2 ^ 2 / 3) (z 2) := by
      simpa using (hasDerivAt_pow 3 (z 2)).div_const (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 3 / 3))
        (Real.exp (z 2 ^ 3 / 3) * (3 * z 2 ^ 2 / 3)) (z 2) := h1.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ)))
        (-(2 / 3 : ℝ) * z 2 ^ (-(2 / 3 : ℝ) - 1)) (z 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hx0)
    exact h2.mul h3
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • coordVec 2) (coordVec 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec 2)).const_add z
  have hcomp := (by simpa using hdiff : DifferentiableAt ℝ ex4_5_f (z + (0 : ℝ) • coordVec 2))
    |>.hasFDerivAt.comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hcomp
  have hcoord : (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 2)) = fun t ↦ g1 (z 2 + t) :=
    funext fun t ↦ by simp [ex4_5_f, g1, coordVec_apply]
  have hshift : HasDerivAt (fun t : ℝ ↦ g1 (z 2 + t))
      (Real.exp (z 2 ^ 3 / 3) * (3 * z 2 ^ 2 / 3) * z 2 ^ (-(2 / 3 : ℝ)) +
        Real.exp (z 2 ^ 3 / 3) * (-(2 / 3 : ℝ) * z 2 ^ (-(2 / 3 : ℝ) - 1))) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ z 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
    have hg1' : HasDerivAt g1
        (Real.exp (z 2 ^ 3 / 3) * (3 * z 2 ^ 2 / 3) * z 2 ^ (-(2 / 3 : ℝ)) +
          Real.exp (z 2 ^ 3 / 3) * (-(2 / 3 : ℝ) * z 2 ^ (-(2 / 3 : ℝ) - 1))) (z 2 + 0) := by
      rwa [add_zero]
    simpa only [Function.comp_def, mul_one] using hg1'.comp (0 : ℝ) hadd
  change HasDerivAt (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 2))
    (fderiv ℝ ex4_5_f z (coordVec 2)) 0 at hcomp
  rw [hcoord] at hcomp
  rw [partialDeriv_eq_fderiv hdiff 2, hcomp.unique hshift, ex4_5_f]
  have hrpow : z 2 ^ (-(2 / 3 : ℝ) - 1) = z 2 ^ (-(2 / 3 : ℝ)) / z 2 := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
  rw [hrpow]; field_simp [hx0]; ring

theorem partialDeriv_ex4_5_f_22 {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 2 (partialDeriv 2 ex4_5_f) z =
      ex4_5_f z * (2 * z 2 + 2 / (3 * z 2 ^ 2) + (z 2 ^ 2 - 2 / (3 * z 2)) ^ 2) := by
  have hxpos : 0 < z 2 := mem_halfSpace4_iff.mp hz
  have hx0 : z 2 ≠ 0 := ne_of_gt hxpos
  have hdiff_f : DifferentiableAt ℝ ex4_5_f z :=
    (ex4_5_f_contDiffOn.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hsm_df : ContDiffOn ℝ ∞ (partialDeriv 2 ex4_5_f) halfSpace4 := by
    have hfd := ex4_5_f_contDiffOn.fderivWithin halfSpace4.isOpen.uniqueDiffOn (m := ∞) (by simp)
    refine (hfd.clm_apply (contDiffOn_const (c := coordVec 2))).congr fun y hy ↦ ?_
    have hy_d : DifferentiableAt ℝ ex4_5_f y :=
      (ex4_5_f_contDiffOn.contDiffAt (halfSpace4.isOpen.mem_nhds hy)).differentiableAt (by simp)
    rw [partialDeriv_eq_fderiv hy_d 2, fderivWithin_of_isOpen halfSpace4.isOpen hy]
  have hdiff_df : DifferentiableAt ℝ (partialDeriv 2 ex4_5_f) z :=
    (hsm_df.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  rw [partialDeriv_congr_on hz hdiff_df (fun y hy ↦ partialDeriv_ex4_5_f_2 hy) 2]
  have hdx : DifferentiableAt ℝ (fun y : Coord4 ↦ y 2) z := differentiableAt_proj 2 z
  have hterm : HasDerivAt (fun t : ℝ ↦ (z 2 + t) ^ 2 - 2 / (3 * (z 2 + t)))
      (2 * z 2 + 2 / (3 * z 2 ^ 2)) 0 := by
    have hadd : HasDerivAt (fun t : ℝ ↦ z 2 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 2)
    have hp2 : HasDerivAt (fun t : ℝ ↦ (z 2 + t) ^ 2) (2 * z 2) 0 := by
      simpa using (hadd.fun_pow 2)
    have hden : HasDerivAt (fun t : ℝ ↦ 3 * (z 2 + t)) 3 0 := by
      simpa using hadd.const_mul 3
    have hdiv := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hden (by simp [hx0])
    convert hp2.sub hdiv using 1
    field_simp [hx0]; ring
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • coordVec 2) (coordVec 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec 2)).const_add z
  have hf_line : HasDerivAt (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 2))
      (ex4_5_f z * (z 2 ^ 2 - 2 / (3 * z 2))) 0 := by
    have hc := (by simpa using hdiff_f : DifferentiableAt ℝ ex4_5_f (z + (0 : ℝ) • coordVec 2))
      |>.hasFDerivAt.comp_hasDerivAt 0 hline
    simp only [zero_smul, add_zero] at hc
    rwa [← partialDeriv_eq_fderiv hdiff_f 2, partialDeriv_ex4_5_f_2 hz] at hc
  have hprod := hf_line.mul hterm
  have h3inv : DifferentiableAt ℝ (fun y : Coord4 ↦ (2 : ℝ) * (3 * y 2)⁻¹) z :=
    ((hdx.const_mul 3).inv (mul_ne_zero (by norm_num) hx0)).const_mul 2
  have hdiv2 : DifferentiableAt ℝ (fun y : Coord4 ↦ (2 : ℝ) / (3 * y 2)) z := by
    simpa only [div_eq_mul_inv] using h3inv
  have hdiff_rhs : DifferentiableAt ℝ (fun y : Coord4 ↦ ex4_5_f y * (y 2 ^ 2 - 2 / (3 * y 2))) z :=
    hdiff_f.mul ((hdx.fun_pow 2).sub hdiv2)
  have hcomp := (by simpa using hdiff_rhs : DifferentiableAt ℝ
      (fun y : Coord4 ↦ ex4_5_f y * (y 2 ^ 2 - 2 / (3 * y 2))) (z + (0 : ℝ) • coordVec 2))
    |>.hasFDerivAt.comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hcomp
  dsimp only [Function.comp_def] at hcomp
  have heq : (fun t : ℝ ↦ ex4_5_f (z + t • coordVec 2) *
      ((z + t • coordVec 2) 2 ^ 2 - 2 / (3 * (z + t • coordVec 2) 2))) =
      fun t : ℝ ↦ ex4_5_f (z + t • coordVec 2) * ((z 2 + t) ^ 2 - 2 / (3 * (z 2 + t))) :=
    funext fun t ↦ by simp [coordVec_apply]
  rw [heq] at hcomp
  rw [partialDeriv_eq_fderiv hdiff_rhs 2, hcomp.unique hprod]
  simp only [zero_smul, add_zero]; ring

/-- `PrmBaseFun` package for Example 4.1 (`f(x, y) = exp(x³ / 3) * x ^ (-2/3)`, arbitrary smooth
`r`-independent `w`). -/
def ex4_5_baseFun (w : Coord4 → ℝ) (hw_sm : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂) :
    PrmBaseFun where
  w := w
  f := ex4_5_f
  hw_smooth := hw_sm
  hf_smooth := ex4_5_f_contDiffOn
  hw_indep_r := hw_r
  hf_indep_ur := fun _ _ h2 _ ↦ by simp [ex4_5_f, h2]
  hf_ne_zero := fun _ hz ↦ ne_of_gt (ex4_5_f_pos hz)

theorem ex4_5_baseFun_w (w : Coord4 → ℝ) (hw_sm : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂) :
    (ex4_5_baseFun w hw_sm hw_r).w = w := by rfl

theorem ex4_5_baseFun_f (w : Coord4 → ℝ) (hw_sm : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂) :
    (ex4_5_baseFun w hw_sm hw_r).f = ex4_5_f := by rfl

/-- Example 4.1 (`main.tex` lines 522–524): with `f(x, y) = exp(x³ / 3) * x ^ (-2/3)`, `b = -2`,
and `a = 0`, `gprmMetric` is 2-quasi-Einstein. -/
theorem isTwoQuasiEinstein_ex4_5 (w : Coord4 → ℝ) (hw_sm : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂) :
    IsTwoQuasiEinstein (gprmMetric (ex4_5_baseFun w hw_sm hw_r) 0 (-2)) := by
  refine isTwoQuasiEinstein_gprmMetric_cond4 (ex4_5_baseFun w hw_sm hw_r) (-2)
    (fun z hz ↦ partialDeriv_ex4_5_f_3 hz) (fun z hz ↦ ?_)
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : ex4_5_f z ≠ 0 := ne_of_gt (ex4_5_f_pos hz)
  change (-2 : ℝ) * partialDeriv 2 ex4_5_f z + (-2 : ℝ) * ex4_5_f z / z 2 +
    z 2 * partialDeriv 2 (partialDeriv 2 ex4_5_f) z -
    z 2 * partialDeriv 2 ex4_5_f z ^ 2 / ex4_5_f z = 0
  rw [partialDeriv_ex4_5_f_2 hz, partialDeriv_ex4_5_f_22 hz]
  field_simp [hx0, hf0]; ring

end Theorem4_3

end Papers.arxiv_1703_10734
