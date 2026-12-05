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

public import Papers.arxiv_1703_10734.PureRadiationTypeChristoffel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Full `(0, 4)` Riemann–Christoffel Curvature Components of `gprmMetric`

Computes the second-order coordinate partial derivatives of `gprmChristoffelCoeff`, the 12
independent nonzero Riemann curvature components `gprmR0101`..`gprmR2323`, the full
symmetry-normalized coordinate curvature table `gprmRiemannCoord`, and the complete `(0, 4)`
Riemann theorem `riemannTensor04_gprmMetric_eq` for the pure radiation type metric `gprmMetric`.

## Main declarations

* `Papers.«arxiv-1703.10734».gprmR0101`, `Papers.«arxiv-1703.10734».gprmR0102`,
  `Papers.«arxiv-1703.10734».gprmR0202`, `Papers.«arxiv-1703.10734».gprmR0203`,
  `Papers.«arxiv-1703.10734».gprmR0212`, `Papers.«arxiv-1703.10734».gprmR0213`,
  `Papers.«arxiv-1703.10734».gprmR0223`, `Papers.«arxiv-1703.10734».gprmR0303`,
  `Papers.«arxiv-1703.10734».gprmR0313`, `Papers.«arxiv-1703.10734».gprmR0323`,
  `Papers.«arxiv-1703.10734».gprmR2323`
* `Papers.«arxiv-1703.10734».gprmRiemannOrdered`, `Papers.«arxiv-1703.10734».gprmRiemannCoord`,
  `Papers.«arxiv-1703.10734».gprmRiemannCoord_eq_ordered`,
  `Papers.«arxiv-1703.10734».riemannTensor04_gprmMetric_eq`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 4 (`\label{gen}`, lines 423–431): all nonzero independent `(0, 4)` Riemann–Christoffel
  components of `\eqref{gprm}` in 1-based indices `(1, 2, 3, 4)` corresponding to `(0, 1, 2, 3)`.
All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Second-Order Christoffel Derivatives and Coordinate Curvature Formula -/

section RiemannComponents

private theorem diff_add {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    DifferentiableAt ℝ (fun y ↦ φ y + ψ y) z := hφ.add hψ

private theorem diff_mul {φ ψ : Coord4 → ℝ} {z : Coord4}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    DifferentiableAt ℝ (fun y ↦ φ y * ψ y) z := hφ.mul hψ

private theorem diff_gprmChristoffelCoeff (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (k i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ gprmChristoffelCoeff P a b y k i j) z := by
  have hsm : ContDiffOn ℝ ∞
      (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) halfSpace4 :=
    ((gprmChristoffel_contDiffOn P a b).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) z :=
    (hsm.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k).differentiableAt.comp z hdiff
  have heq : ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k) ∘
      fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) =
      fun y ↦ gprmChristoffelCoeff P a b y k i j := funext fun y ↦ by
    simp [gprmChristoffel_coordVec, WithLp.ofLp_sum, Finset.sum_apply, coordVec_apply]
  rwa [heq] at hcomp

private theorem partialDeriv_gprmChristoffelCoeff_0 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (s i j : Fin 4) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 0 i j) z =
      match s, i, j with
      | 1, 0, 0 => -(a / z 2 ^ 2)
      | 2, 0, 0 => 2 * a * z 1 / z 2 ^ 3
      | 2, 0, 2 | 2, 2, 0 => b / (2 * z 2 ^ 2)
      | _, _, _ => 0 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hx2 : z 2 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have h2x : 2 * z 2 ≠ 0 := mul_ne_zero two_ne_zero hx0
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz 0 i j)
    (fun y hy ↦ gprmChristoffelCoeff_eq_entry P a b hy 0 i j) s]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmChristoffelEntry_def]
  · rw [partialDeriv_neg (differentiableAt_div ((differentiableAt_proj 1 z).const_mul a)
        (differentiableAt_pow_proj 2 2 z) hx2) s,
      partialDeriv_div ((differentiableAt_proj 1 z).const_mul a)
        (differentiableAt_pow_proj 2 2 z) hx2 s,
      partialDeriv_const_mul (differentiableAt_proj 1 z) a s,
      partialDeriv_pow_two (differentiableAt_proj 2 z) s,
      partialDeriv_proj s 1 z, partialDeriv_proj s 2 z]
    fin_cases s <;> simp <;> field_simp [hx0]
  all_goals try (
    rw [partialDeriv_neg (differentiableAt_div (differentiableAt_const b)
        ((differentiableAt_proj 2 z).const_mul 2) h2x) s,
      partialDeriv_div (differentiableAt_const b) ((differentiableAt_proj 2 z).const_mul 2) h2x s,
      partialDeriv_const, partialDeriv_const_mul (differentiableAt_proj 2 z) 2 s,
      partialDeriv_proj s 2 z]
    fin_cases s <;> simp; field_simp [hx0])
  all_goals (fin_cases s <;> simp [partialDeriv_const])

private theorem partialDeriv_df_div_2f (P : PrmBaseFun) (m : Fin 4) {z : Coord4}
    (hz : z ∈ halfSpace4) (s : Fin 4) :
    partialDeriv s (fun y ↦ partialDeriv m P.f y / (2 * P.f y)) z =
      (partialDeriv s (partialDeriv m P.f) z * P.f z -
        partialDeriv m P.f z * partialDeriv s P.f z) / (2 * P.f z ^ 2) := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  rw [partialDeriv_div (differentiableAt_df P m hz)
      ((differentiableAt_f P hz).const_mul 2) (mul_ne_zero two_ne_zero hf0) s,
    partialDeriv_const_mul (differentiableAt_f P hz) 2 s]
  field_simp [hf0]

private theorem partialDeriv_gprmChristoffelCoeff_2_00 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (s : Fin 4) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 2 0 0) z =
      let r := z 1; let x := z 2; let w := P.w z; let w2 := partialDeriv 2 P.w z
      let f := P.f z; let f2 := partialDeriv 2 P.f z; let f3 := partialDeriv 3 P.f z
      match s with
      | 0 => -(partialDeriv 0 P.w z + x * partialDeriv 0 (partialDeriv 2 P.w) z) / (2 * f)
      | 1 => 2 * a * (b + 1) * r / (f * x ^ 3)
      | 2 => -(a * (b + 1) * r ^ 2 * (f2 * x + 3 * f)) / (f ^ 2 * x ^ 4) -
          ((2 * w2 + x * partialDeriv 2 (partialDeriv 2 P.w) z) * f -
            (w + x * w2) * f2) / (2 * f ^ 2)
      | 3 => -(a * (b + 1) * r ^ 2 * f3) / (f ^ 2 * x ^ 3) -
          ((partialDeriv 3 P.w z + x * partialDeriv 3 (partialDeriv 2 P.w) z) * f -
            (w + x * w2) * f3) / (2 * f ^ 2) := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have hfx3 : P.f z * z 2 ^ 3 ≠ 0 := mul_ne_zero hf0 (pow_ne_zero 3 hx0)
  have h2f : 2 * P.f z ≠ 0 := mul_ne_zero two_ne_zero hf0
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz 2 0 0)
    (fun y hy ↦ gprmChristoffelCoeff_eq_entry P a b hy 2 0 0) s]
  simp only [gprmChristoffelEntry_def]
  have hd1 := differentiableAt_div ((differentiableAt_pow_proj 1 2 z).const_mul (a * (b + 1)))
    (diff_mul (differentiableAt_f P hz) (differentiableAt_pow_proj 2 3 z)) hfx3
  have hd2 := differentiableAt_div
    (diff_add (differentiableAt_w P hz)
      (diff_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 2 hz)))
    ((differentiableAt_f P hz).const_mul 2) h2f
  rw [partialDeriv_sub hd1 hd2 s,
    partialDeriv_div ((differentiableAt_pow_proj 1 2 z).const_mul (a * (b + 1)))
      (diff_mul (differentiableAt_f P hz) (differentiableAt_pow_proj 2 3 z)) hfx3 s,
    partialDeriv_const_mul (differentiableAt_pow_proj 1 2 z) (a * (b + 1)) s,
    partialDeriv_pow_two (differentiableAt_proj 1 z) s,
    partialDeriv_mul (differentiableAt_f P hz) (differentiableAt_pow_proj 2 3 z) s,
    partialDeriv_pow_three (differentiableAt_proj 2 z) s,
    partialDeriv_div (diff_add (differentiableAt_w P hz)
      (diff_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 2 hz)))
      ((differentiableAt_f P hz).const_mul 2) h2f s,
    partialDeriv_add (differentiableAt_w P hz)
      (diff_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 2 hz)) s,
    partialDeriv_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 2 hz) s,
    partialDeriv_const_mul (differentiableAt_f P hz) 2 s,
    partialDeriv_proj s 1 z, partialDeriv_proj s 2 z]
  fin_cases s <;>
    simp [partialDeriv_w_1, partialDeriv_dw_1, partialDeriv_f_0, partialDeriv_f_1] <;>
    field_simp [hx0, hf0] <;> ring

private theorem partialDeriv_gprmChristoffelCoeff_2_01 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (s : Fin 4) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 2 0 1) z =
      match s with
      | 2 => -(b * (partialDeriv 2 P.f z * z 2 + P.f z)) / (2 * P.f z ^ 2 * z 2 ^ 2)
      | 3 => -(b * partialDeriv 3 P.f z) / (2 * P.f z ^ 2 * z 2)
      | _ => 0 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have hden : 2 * P.f z * z 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hf0) hx0
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz 2 0 1)
    (fun y hy ↦ gprmChristoffelCoeff_eq_entry P a b hy 2 0 1) s]
  simp only [gprmChristoffelEntry_def]
  rw [partialDeriv_div (differentiableAt_const b)
      (diff_mul ((differentiableAt_f P hz).const_mul 2) (differentiableAt_proj 2 z)) hden s,
    partialDeriv_const,
    partialDeriv_mul ((differentiableAt_f P hz).const_mul 2) (differentiableAt_proj 2 z) s,
    partialDeriv_const_mul (differentiableAt_f P hz) 2 s, partialDeriv_proj s 2 z]
  fin_cases s <;> simp [partialDeriv_f_0, partialDeriv_f_1] <;> field_simp [hx0, hf0]

private theorem partialDeriv_gprmChristoffelCoeff_2_02 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (s : Fin 4) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 2 0 2) z =
      match s with
      | 1 => b ^ 2 / (2 * P.f z * z 2 ^ 2)
      | 2 => -(b ^ 2 * z 1 * (partialDeriv 2 P.f z * z 2 + 2 * P.f z)) /
          (2 * P.f z ^ 2 * z 2 ^ 3)
      | 3 => -(b ^ 2 * z 1 * partialDeriv 3 P.f z) / (2 * P.f z ^ 2 * z 2 ^ 2)
      | _ => 0 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have hden : 2 * P.f z * z 2 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hf0) (pow_ne_zero 2 hx0)
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz 2 0 2)
    (fun y hy ↦ gprmChristoffelCoeff_eq_entry P a b hy 2 0 2) s]
  simp only [gprmChristoffelEntry_def]
  rw [partialDeriv_div ((differentiableAt_proj 1 z).const_mul (b ^ 2))
      (diff_mul ((differentiableAt_f P hz).const_mul 2) (differentiableAt_pow_proj 2 2 z)) hden s,
    partialDeriv_const_mul (differentiableAt_proj 1 z) (b ^ 2) s,
    partialDeriv_mul ((differentiableAt_f P hz).const_mul 2) (differentiableAt_pow_proj 2 2 z) s,
    partialDeriv_const_mul (differentiableAt_f P hz) 2 s,
    partialDeriv_pow_two (differentiableAt_proj 2 z) s,
    partialDeriv_proj s 1 z, partialDeriv_proj s 2 z]
  fin_cases s <;> simp [partialDeriv_f_0, partialDeriv_f_1] <;> field_simp [hx0, hf0]

private theorem partialDeriv_gprmChristoffelCoeff_3 (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (s i j : Fin 4) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 3 i j) z =
      match i, j with
      | 0, 0 => -(((if s = 2 then (1 : ℝ) else 0) * partialDeriv 3 P.w z +
          z 2 * partialDeriv s (partialDeriv 3 P.w) z) * P.f z -
          z 2 * partialDeriv 3 P.w z * partialDeriv s P.f z) / (2 * P.f z ^ 2)
      | 2, 2 => -((partialDeriv s (partialDeriv 3 P.f) z * P.f z -
          partialDeriv 3 P.f z * partialDeriv s P.f z) / (2 * P.f z ^ 2))
      | 2, 3 | 3, 2 => (partialDeriv s (partialDeriv 2 P.f) z * P.f z -
          partialDeriv 2 P.f z * partialDeriv s P.f z) / (2 * P.f z ^ 2)
      | 3, 3 => (partialDeriv s (partialDeriv 3 P.f) z * P.f z -
          partialDeriv 3 P.f z * partialDeriv s P.f z) / (2 * P.f z ^ 2)
      | _, _ => 0 := by
  have hf0 : P.f z ≠ 0 := P.hf_ne_zero z hz
  have h2f : 2 * P.f z ≠ 0 := mul_ne_zero two_ne_zero hf0
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz 3 i j)
    (fun y hy ↦ gprmChristoffelCoeff_eq_entry P a b hy 3 i j) s]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gprmChristoffelEntry_def]
  · rw [partialDeriv_neg (differentiableAt_div
        (diff_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 3 hz))
        ((differentiableAt_f P hz).const_mul 2) h2f) s,
      partialDeriv_div (diff_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 3 hz))
        ((differentiableAt_f P hz).const_mul 2) h2f s,
      partialDeriv_mul (differentiableAt_proj 2 z) (differentiableAt_dw P 3 hz) s,
      partialDeriv_const_mul (differentiableAt_f P hz) 2 s, partialDeriv_proj s 2 z]
    field_simp [hf0]
  all_goals try (
    rw [partialDeriv_neg (differentiableAt_div (differentiableAt_df P 3 hz)
        ((differentiableAt_f P hz).const_mul 2) h2f) s,
      partialDeriv_df_div_2f P 3 hz s])
  all_goals try exact partialDeriv_df_div_2f P 2 hz s
  all_goals try exact partialDeriv_df_div_2f P 3 hz s
  all_goals exact partialDeriv_const s 0 z

private theorem partialDeriv_gprmChristoffelCoeff_zero_case (P : PrmBaseFun) (a b : ℝ)
    {z : Coord4} (hz : z ∈ halfSpace4) (s k i j : Fin 4)
    (h0 : ∀ y ∈ halfSpace4, gprmChristoffelEntry P a b y k i j = 0) :
    partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y k i j) z = 0 := by
  rw [partialDeriv_congr_on hz (diff_gprmChristoffelCoeff P a b hz k i j)
    (fun y hy ↦ (gprmChristoffelCoeff_eq_entry P a b hy k i j).trans (h0 y hy)) s,
    partialDeriv_const]

private theorem fderiv_gprmChristoffel_coordVec (P : PrmBaseFun) (a b : ℝ) {z : Coord4}
    (hz : z ∈ halfSpace4) (i j s : Fin 4) :
    fderiv ℝ (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) z (coordVec s) =
      ∑ k : Fin 4,
        partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y k i j) z • coordVec k := by
  have hsm : ContDiffOn ℝ ∞
      (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) halfSpace4 :=
    ((gprmChristoffel_contDiffOn P a b).clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) z :=
    (hsm.contDiffAt (halfSpace4.isOpen.mem_nhds hz)).differentiableAt (by simp)
  ext k
  have hproj : HasFDerivAt (fun y ↦ gprmChristoffelCoeff P a b y k i j)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k) ∘L
        fderiv ℝ (fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) z) z := by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k).hasFDerivAt.comp z
      hdiff.hasFDerivAt
    have heq : ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) k) ∘
        fun y ↦ gprmChristoffel P a b y (coordVec i) (coordVec j)) =
        fun y ↦ gprmChristoffelCoeff P a b y k i j := funext fun y ↦ by
      simp [gprmChristoffel_coordVec, WithLp.ofLp_sum, Finset.sum_apply, coordVec_apply]
    rwa [heq] at hcomp
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coordVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [partialDeriv_eq_fderiv (diff_gprmChristoffelCoeff P a b hz k i j) s, hproj.fderiv]
  rfl

private theorem riemannTensor04_gprm_coord_formula (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (i j l m : Fin 4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
    ∑ k : Fin 4, gprmBilin P a b z.1 (coordVec k) (coordVec m) * (
      partialDeriv j (fun y ↦ gprmChristoffelCoeff P a b y k i l) z.1 -
      partialDeriv i (fun y ↦ gprmChristoffelCoeff P a b y k j l) z.1 +
      ∑ s : Fin 4,
        gprmChristoffelEntry P a b z.1 k j s * gprmChristoffelEntry P a b z.1 s i l -
      ∑ s : Fin 4,
        gprmChristoffelEntry P a b z.1 k i s * gprmChristoffelEntry P a b z.1 s j l) := by
  rw [riemannTensor04_apply, riemannOp_apply, coordField4_apply, coordField4_apply,
    coordField4_apply, coordField4_apply, gprmMetric_eq_nondegenerateMetric,
    halfSpace4.curvatureTensor_constantField_of_contDiffOn (gprmBilin_contDiffOn P a b)
      (gprmBilin_isSymm P a b) (gprmBilin_nondegenerate P a b)
      (isChristoffelOn_gprmMetric P a b) (gprmChristoffel_contDiffOn P a b)
      z (coordVec i) (coordVec j) (coordVec l)]
  rw [fderiv_gprmChristoffel_coordVec P a b z.2 j l i,
    fderiv_gprmChristoffel_coordVec P a b z.2 i l j]
  simp only [map_neg, neg_apply, nondegenerateMetric_constantField,
    gprmChristoffel_coordVec, map_sub, map_add,
    map_sum, map_smul, sub_apply, add_apply, sum_apply, smul_apply, smul_eq_mul,
    gprmChristoffelCoeff_eq_entry P a b z.2]
  have h1 : ∀ u v : Fin 4,
      ∑ s : Fin 4, gprmChristoffelEntry P a b z.1 s u l *
        ∑ k : Fin 4,
          gprmChristoffelEntry P a b z.1 k v s * gprmBilin P a b z.1 (coordVec k) (coordVec m) =
      ∑ k : Fin 4, gprmBilin P a b z.1 (coordVec k) (coordVec m) *
        ∑ s : Fin 4,
          gprmChristoffelEntry P a b z.1 k v s * gprmChristoffelEntry P a b z.1 s u l := by
    intro u v; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∀ f : Fin 4 → ℝ,
      ∑ k : Fin 4, f k * gprmBilin P a b z.1 (coordVec k) (coordVec m) =
      ∑ k : Fin 4, gprmBilin P a b z.1 (coordVec k) (coordVec m) * f k :=
    fun f ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h1 j i, h1 i j, h2, h2]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ### 2. Independent Nonzero Riemann Components and Full Curvature Table -/

/-- Component `R_{0101}` (`R₁₂₁₂` in `main.tex` line 423) of `gprmMetric`. -/
def gprmR0101 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  -(4 * a * P.f z - b ^ 2) / (4 * P.f z * z 2 ^ 2)

theorem gprmR0101_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmR0101 P a b z = -(4 * a * P.f z - b ^ 2) / (4 * P.f z * z 2 ^ 2) := by rfl

/-- Component `R_{0102}` (`R₁₂₁₃` in `main.tex` line 423) of `gprmMetric`. -/
def gprmR0102 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  z 1 * (8 * a * P.f z + b ^ 3) / (4 * P.f z * z 2 ^ 3)

theorem gprmR0102_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmR0102 P a b z = z 1 * (8 * a * P.f z + b ^ 3) / (4 * P.f z * z 2 ^ 3) := by rfl

/-- Component `R_{0223}` (`R₁₃₃₄` in `main.tex` line 423) of `gprmMetric`. -/
def gprmR0223 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  -(b ^ 2 * partialDeriv 3 P.f z * z 1) / (4 * P.f z * z 2 ^ 2)

theorem gprmR0223_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmR0223 P b z = -(b ^ 2 * partialDeriv 3 P.f z * z 1) / (4 * P.f z * z 2 ^ 2) := by rfl

/-- Component `R_{0202}` (`R₁₃₁₃` in `main.tex` lines 425–426) of `gprmMetric`. -/
def gprmR0202 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
  let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
  let w33 := partialDeriv 2 (partialDeriv 2 P.w) z;
  -(1 / (4 * f * x ^ 4)) * (a * b ^ 2 * f * r ^ 2 + 2 * a * b * f3 * r ^ 2 * x +
    2 * a * f3 * r ^ 2 * x + 12 * a * f * r ^ 2 - b ^ 4 * r ^ 2 + b ^ 2 * f * w * x ^ 3 +
    2 * b * f * w3 * x ^ 4 + 2 * b * f * w * x ^ 3 - f3 * w3 * x ^ 5 + f4 * w4 * x ^ 5 +
    2 * f * w33 * x ^ 5 - f3 * w * x ^ 4 + 4 * f * w3 * x ^ 4)

theorem gprmR0202_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmR0202 P a b z =
      let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
      let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
      let w33 := partialDeriv 2 (partialDeriv 2 P.w) z;
      -(1 / (4 * f * x ^ 4)) * (a * b ^ 2 * f * r ^ 2 + 2 * a * b * f3 * r ^ 2 * x +
        2 * a * f3 * r ^ 2 * x + 12 * a * f * r ^ 2 - b ^ 4 * r ^ 2 + b ^ 2 * f * w * x ^ 3 +
        2 * b * f * w3 * x ^ 4 + 2 * b * f * w * x ^ 3 - f3 * w3 * x ^ 5 + f4 * w4 * x ^ 5 +
        2 * f * w33 * x ^ 5 - f3 * w * x ^ 4 + 4 * f * w3 * x ^ 4) := by rfl

/-- Component `R_{0203}` (`R₁₃₁₄` in `main.tex` line 428) of `gprmMetric`. -/
def gprmR0203 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
  let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
  let w34 := partialDeriv 3 (partialDeriv 2 P.w) z;
  -(2 * a * b * f4 * r ^ 2 + 2 * a * f4 * r ^ 2 + b * f * w4 * x ^ 3 - f4 * w3 * x ^ 4 -
    f3 * w4 * x ^ 4 + 2 * f * w34 * x ^ 4 - f4 * w * x ^ 3 + 2 * f * w4 * x ^ 3) /
    (4 * f * x ^ 3)

theorem gprmR0203_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmR0203 P a b z =
      let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
      let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
      let w34 := partialDeriv 3 (partialDeriv 2 P.w) z;
      -(2 * a * b * f4 * r ^ 2 + 2 * a * f4 * r ^ 2 + b * f * w4 * x ^ 3 - f4 * w3 * x ^ 4 -
        f3 * w4 * x ^ 4 + 2 * f * w34 * x ^ 4 - f4 * w * x ^ 3 + 2 * f * w4 * x ^ 3) /
        (4 * f * x ^ 3) := by rfl

/-- Component `R_{0212}` (`R₁₃₂₃` in `main.tex` line 429) of `gprmMetric`. -/
def gprmR0212 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  -(b * (b * P.f z + partialDeriv 2 P.f z * z 2 + 2 * P.f z)) / (4 * P.f z * z 2 ^ 2)

theorem gprmR0212_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmR0212 P b z =
      -(b * (b * P.f z + partialDeriv 2 P.f z * z 2 + 2 * P.f z)) / (4 * P.f z * z 2 ^ 2) := by rfl

/-- Component `R_{0213} = R_{0312}` (`R₁₃₂₄ = R₁₄₂₃` in `main.tex` line 429) of `gprmMetric`. -/
def gprmR0213 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  -(b * partialDeriv 3 P.f z) / (4 * P.f z * z 2)

theorem gprmR0213_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmR0213 P b z = -(b * partialDeriv 3 P.f z) / (4 * P.f z * z 2) := by rfl

/-- Component `R_{0303}` (`R₁₄₁₄` in `main.tex` line 430) of `gprmMetric`. -/
def gprmR0303 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
  let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
  let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
  -(-2 * a * b * f3 * r ^ 2 - 2 * a * f3 * r ^ 2 + f3 * w3 * x ^ 4 - f4 * w4 * x ^ 4 +
    2 * f * w44 * x ^ 4 + f3 * w * x ^ 3) / (4 * f * x ^ 3)

theorem gprmR0303_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmR0303 P a b z =
      let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
      let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let w3 := partialDeriv 2 P.w z; let w4 := partialDeriv 3 P.w z
      let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
      -(-2 * a * b * f3 * r ^ 2 - 2 * a * f3 * r ^ 2 + f3 * w3 * x ^ 4 - f4 * w4 * x ^ 4 +
        2 * f * w44 * x ^ 4 + f3 * w * x ^ 3) / (4 * f * x ^ 3) := by rfl

/-- Component `R_{0313}` (`R₁₄₂₄` in `main.tex` line 431) of `gprmMetric`. -/
def gprmR0313 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  b * partialDeriv 2 P.f z / (4 * P.f z * z 2)

theorem gprmR0313_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmR0313 P b z = b * partialDeriv 2 P.f z / (4 * P.f z * z 2) := by rfl

/-- Component `R_{0323}` (`R₁₄₃₄` in `main.tex` line 431) of `gprmMetric`. -/
def gprmR0323 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  b ^ 2 * partialDeriv 2 P.f z * z 1 / (4 * P.f z * z 2 ^ 2)

theorem gprmR0323_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmR0323 P b z = b ^ 2 * partialDeriv 2 P.f z * z 1 / (4 * P.f z * z 2 ^ 2) := by rfl

/-- Component `R_{2323}` (`R₃₄₃₄` in `main.tex` line 431) of `gprmMetric`. -/
def gprmR2323 (P : PrmBaseFun) (z : Coord4) : ℝ :=
  -(-(partialDeriv 2 P.f z) ^ 2 - (partialDeriv 3 P.f z) ^ 2 +
    P.f z * partialDeriv 2 (partialDeriv 2 P.f) z +
    P.f z * partialDeriv 3 (partialDeriv 3 P.f) z) / (2 * P.f z)

theorem gprmR2323_def (P : PrmBaseFun) (z : Coord4) :
    gprmR2323 P z =
      -(-(partialDeriv 2 P.f z) ^ 2 - (partialDeriv 3 P.f z) ^ 2 +
        P.f z * partialDeriv 2 (partialDeriv 2 P.f) z +
        P.f z * partialDeriv 3 (partialDeriv 3 P.f) z) / (2 * P.f z) := by rfl

/-- Ordered independent `(0, 4)` Riemann curvature components `R_{ijlm}` (`i < j`, `l < m`,
`(i, j) ≤ (l, m)`) of `gprmMetric`. -/
def gprmRiemannOrdered (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  match i, j, l, m with
  | 0, 1, 0, 1 => gprmR0101 P a b z
  | 0, 1, 0, 2 => gprmR0102 P a b z
  | 0, 2, 0, 2 => gprmR0202 P a b z
  | 0, 2, 0, 3 => gprmR0203 P a b z
  | 0, 2, 1, 2 => gprmR0212 P b z
  | 0, 2, 1, 3 => gprmR0213 P b z
  | 0, 2, 2, 3 => gprmR0223 P b z
  | 0, 3, 0, 3 => gprmR0303 P a b z
  | 0, 3, 1, 2 => gprmR0213 P b z
  | 0, 3, 1, 3 => gprmR0313 P b z
  | 0, 3, 2, 3 => gprmR0323 P b z
  | 2, 3, 2, 3 => gprmR2323 P z
  | _, _, _, _ => 0

theorem gprmRiemannOrdered_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j l m : Fin 4) :
    gprmRiemannOrdered P a b z i j l m =
      match i, j, l, m with
      | 0, 1, 0, 1 => gprmR0101 P a b z
      | 0, 1, 0, 2 => gprmR0102 P a b z
      | 0, 2, 0, 2 => gprmR0202 P a b z
      | 0, 2, 0, 3 => gprmR0203 P a b z
      | 0, 2, 1, 2 => gprmR0212 P b z
      | 0, 2, 1, 3 => gprmR0213 P b z
      | 0, 2, 2, 3 => gprmR0223 P b z
      | 0, 3, 0, 3 => gprmR0303 P a b z
      | 0, 3, 1, 2 => gprmR0213 P b z
      | 0, 3, 1, 3 => gprmR0313 P b z
      | 0, 3, 2, 3 => gprmR0323 P b z
      | 2, 3, 2, 3 => gprmR2323 P z
      | _, _, _, _ => 0 := by rfl

/-- Full `(0, 4)` Riemann–Christoffel coordinate table `R_{ijlm}` for `gprmMetric`, normalized via
algebraic curvature symmetries from the 12 nonzero independent components (`main.tex` L423–431). -/
def gprmRiemannCoord (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = j ∨ l = m then 0
  else
    let s1 : ℝ := if i < j then 1 else -1
    let a1 := min i j; let b1 := max i j
    let s2 : ℝ := if l < m then 1 else -1
    let c1 := min l m; let d1 := max l m
    let sw := c1 < a1 ∨ (c1 = a1 ∧ d1 < b1)
    s1 * s2 * if sw then gprmRiemannOrdered P a b z c1 d1 a1 b1
              else gprmRiemannOrdered P a b z a1 b1 c1 d1

theorem gprmRiemannCoord_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j l m : Fin 4) :
    gprmRiemannCoord P a b z i j l m =
      if i = j ∨ l = m then 0
      else
        let s1 : ℝ := if i < j then 1 else -1
        let a1 := min i j; let b1 := max i j
        let s2 : ℝ := if l < m then 1 else -1
        let c1 := min l m; let d1 := max l m
        let sw := c1 < a1 ∨ (c1 = a1 ∧ d1 < b1)
        s1 * s2 * if sw then gprmRiemannOrdered P a b z c1 d1 a1 b1
                  else gprmRiemannOrdered P a b z a1 b1 c1 d1 := by rfl

theorem gprmRiemannCoord_eq_ordered (P : PrmBaseFun) (a b : ℝ) (z : Coord4)
    {i j l m : Fin 4} (hij : i < j) (hlm : l < m) (hord : i < l ∨ (i = l ∧ j ≤ m)) :
    gprmRiemannCoord P a b z i j l m = gprmRiemannOrdered P a b z i j l m := by
  have hne : ¬(i = j ∨ l = m) := by simp [ne_of_lt hij, ne_of_lt hlm]
  have hsw : ¬(l < i ∨ (l = i ∧ m < j)) := by
    rintro (h1 | ⟨rfl, h2⟩)
    · rcases hord with h | ⟨rfl, _⟩
      · exact lt_asymm h1 h
      · exact lt_irrefl _ h1
    · rcases hord with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact not_lt.mpr h h2
  simp [gprmRiemannCoord, hne, hij, hlm, min_eq_left (le_of_lt hij),
    max_eq_right (le_of_lt hij), min_eq_left (le_of_lt hlm), max_eq_right (le_of_lt hlm), hsw]

theorem gprmRiemannCoord_antisymm_first (P : PrmBaseFun) (a b : ℝ) (z : Coord4)
    (i j l m : Fin 4) :
    gprmRiemannCoord P a b z i j l m = -gprmRiemannCoord P a b z j i l m := by
  by_cases h : i = j ∨ l = m
  · simp [gprmRiemannCoord, h, h.imp Eq.symm id]
  · push Not at h
    simp only [gprmRiemannCoord, h.1, h.2, h.1.symm, or_self, ↓reduceIte,
      min_comm j i, max_comm j i]
    rcases lt_or_gt_of_ne h.1 with hij | hji
    · simp only [hij, not_lt.mpr (le_of_lt hij), ↓reduceIte]; split_ifs <;> ring
    · simp only [hji, not_lt.mpr (le_of_lt hji), ↓reduceIte]; split_ifs <;> ring

theorem gprmRiemannCoord_antisymm_last (P : PrmBaseFun) (a b : ℝ) (z : Coord4)
    (i j l m : Fin 4) :
    gprmRiemannCoord P a b z i j l m = -gprmRiemannCoord P a b z i j m l := by
  by_cases h : i = j ∨ l = m
  · simp [gprmRiemannCoord, h, h.imp id Eq.symm]
  · push Not at h
    simp only [gprmRiemannCoord, h.1, h.2, h.2.symm, or_self, ↓reduceIte,
      min_comm m l, max_comm m l]
    rcases lt_or_gt_of_ne h.2 with hlm | hml
    · simp only [hlm, not_lt.mpr (le_of_lt hlm), ↓reduceIte]; split_ifs <;> ring
    · simp only [hml, not_lt.mpr (le_of_lt hml), ↓reduceIte]; split_ifs <;> ring

theorem gprmRiemannCoord_swap_pairs (P : PrmBaseFun) (a b : ℝ) (z : Coord4)
    (i j l m : Fin 4) :
    gprmRiemannCoord P a b z i j l m = gprmRiemannCoord P a b z l m i j := by
  by_cases h : i = j ∨ l = m
  · simp [gprmRiemannCoord, h, h.symm]
  · push Not at h
    simp only [gprmRiemannCoord, h.1, h.2, or_self, ↓reduceIte]
    by_cases heq : min i j = min l m ∧ max i j = max l m
    · simp [heq.1, heq.2, mul_comm]
    · have htrich : (min l m < min i j ∨ (min l m = min i j ∧ max l m < max i j)) ↔
          ¬(min i j < min l m ∨ (min i j = min l m ∧ max i j < max l m)) := by
        constructor
        · rintro (h1 | ⟨h1, h2⟩) (h3 | ⟨h3, h4⟩)
          · exact lt_asymm h1 h3
          · exact ne_of_lt h1 h3.symm
          · exact ne_of_lt h3 h1.symm
          · exact lt_asymm h2 h4
        · intro hnot; push Not at hnot
          rcases lt_or_eq_of_le hnot.1 with hlt | hmin
          · exact Or.inl hlt
          · refine Or.inr ⟨hmin, ?_⟩
            rcases lt_or_eq_of_le (hnot.2 hmin.symm) with hlt2 | hmax
            · exact hlt2
            · exact False.elim (heq ⟨hmin.symm, hmax.symm⟩)
      by_cases hsw : min l m < min i j ∨ (min l m = min i j ∧ max l m < max i j)
      · simp only [hsw, htrich.mp hsw, ↓reduceIte]; ring
      · simp only [hsw, not_not.mp (mt htrich.mpr hsw), ↓reduceIte]; ring

private theorem eq_of_riemann_symm {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hF1 : ∀ i j l m, F i j l m = -F j i l m) (hF2 : ∀ i j l m, F i j l m = -F i j m l)
    (hF3 : ∀ i j l m, F i j l m = F l m i j)
    (hG1 : ∀ i j l m, G i j l m = -G j i l m) (hG2 : ∀ i j l m, G i j l m = -G i j m l)
    (hG3 : ∀ i j l m, G i j l m = G l m i j)
    (hord : ∀ i j l m, i < j → l < m → (i < l ∨ (i = l ∧ j ≤ m)) → F i j l m = G i j l m) :
    ∀ i j l m, F i j l m = G i j l m := by
  have hlt : ∀ i j l m, i < j → l < m → F i j l m = G i j l m := fun i j l m hij hlm ↦ by
    rcases lt_trichotomy i l with hil | rfl | hli
    · exact hord i j l m hij hlm (Or.inl hil)
    · rcases le_or_gt j m with hjm | hmj
      · exact hord i j i m hij hlm (Or.inr ⟨rfl, hjm⟩)
      · rw [hF3, hG3]; exact hord i m i j hlm hij (Or.inr ⟨rfl, le_of_lt hmj⟩)
    · rw [hF3, hG3]; exact hord l m i j hlm hij (Or.inl hli)
  intro i j l m
  by_cases h1 : i = j
  · subst h1; have : F i i l m = 0 := by linarith [hF1 i i l m]
    have : G i i l m = 0 := by linarith [hG1 i i l m]
    linarith
  by_cases h2 : l = m
  · subst h2; have : F i j l l = 0 := by linarith [hF2 i j l l]
    have : G i j l l = 0 := by linarith [hG2 i j l l]
    linarith
  rcases lt_or_gt_of_ne h1 with hij | hji <;> rcases lt_or_gt_of_ne h2 with hlm | hml
  · exact hlt i j l m hij hlm
  · rw [hF2, hG2, hlt i j m l hij hml]
  · rw [hF1, hG1, hlt j i l m hji hlm]
  · rw [hF1, hG1, hF2, hG2, hlt j i m l hji hml]

private theorem riemann_gprm_m3_i0_j1 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (l : Fin 4) (hl : l < 3) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 1 z) (coordField4 l z) (coordField4 3 z) =
    gprmRiemannOrdered P a b z.1 0 1 l 3 := by
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, zero_add]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl ⊢
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, partialDeriv_dw_1, partialDeriv_f_1]
  · simp [partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered]
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered]
  · exact absurd hl (by decide)

private theorem riemann_gprm_m3_i0_j2 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (l : Fin 4) (hl : l < 3) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 2 z) (coordField4 l z) (coordField4 3 z) =
    gprmRiemannOrdered P a b z.1 0 2 l 3 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, zero_add]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl ⊢
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0203, partialDeriv_dw_comm P 2 3 z.2]
    field_simp [hx0, hf0]; ring
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0213]
    field_simp [hx0, hf0]; ring
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0223, partialDeriv_f_0, partialDeriv_df_0]
    field_simp [hx0, hf0]; ring
  · exact absurd hl (by decide)

private theorem riemann_gprm_m3_i0_j3 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (l : Fin 4) (hl : l < 3) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 3 z) (coordField4 l z) (coordField4 3 z) =
    gprmRiemannOrdered P a b z.1 0 3 l 3 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, zero_add]
  fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hl ⊢
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0303]
    field_simp [hx0, hf0]; ring
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0313]
    field_simp [hx0, hf0]; ring
  · simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0323, partialDeriv_f_0, partialDeriv_df_0]
    field_simp [hx0, hf0]; ring
  · exact absurd hl (by decide)

private theorem riemann_gprm_2323 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 2 z) (coordField4 3 z) (coordField4 2 z) (coordField4 3 z) =
    gprmR2323 P z.1 := by
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, zero_add]
  simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
    gprmChristoffelEntry_def, gprmR2323]
  field_simp [hf0]; ring

private theorem riemann_gprm_m3_pos (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (i j l : Fin 4) (hi : 0 < i) (hij : i < j) (hl : l < 3)
    (hord : i < l ∨ (i = l ∧ j ≤ 3)) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 3 z) =
    gprmRiemannOrdered P a b z.1 i j l 3 := by
  by_cases h23 : i = 2 ∧ j = 3 ∧ l = 2
  · rcases h23 with ⟨rfl, rfl, rfl⟩
    simpa [gprmRiemannOrdered] using riemann_gprm_2323 P a b z
  · rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
    simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, zero_add]
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hij hl hord h23 ⊢
    all_goals try exact absurd hi (by decide)
    all_goals try exact absurd hij (by decide)
    all_goals try exact absurd hl (by decide)
    all_goals try exact absurd hord (by decide)
    all_goals try exact absurd (by decide) h23
    all_goals simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_3 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, partialDeriv_f_1, partialDeriv_df_1]

private theorem riemann_gprm_0102 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 1 z) (coordField4 0 z) (coordField4 2 z) =
    gprmR0102 P a b z.1 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  have h210 : partialDeriv 0 (fun y ↦ gprmChristoffelCoeff P a b y 2 1 0) z.1 = 0 := by
    have heq : (fun y ↦ gprmChristoffelCoeff P a b y 2 1 0) =
        fun y ↦ gprmChristoffelCoeff P a b y 2 0 1 := funext fun y ↦ gprmChristoffelCoeff_symm ..
    rw [heq, partialDeriv_gprmChristoffelCoeff_2_01 P a b z.2]; rfl
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
  simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
    partialDeriv_gprmChristoffelCoeff_2_00 P a b z.2, h210, gprmChristoffelEntry_def, gprmR0102]
  field_simp [hx0, hf0]; ring

private theorem riemann_gprm_0202 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 2 z) (coordField4 0 z) (coordField4 2 z) =
    gprmR0202 P a b z.1 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  have h220 : partialDeriv 0 (fun y ↦ gprmChristoffelCoeff P a b y 2 2 0) z.1 = 0 := by
    have heq : (fun y ↦ gprmChristoffelCoeff P a b y 2 2 0) =
        fun y ↦ gprmChristoffelCoeff P a b y 2 0 2 := funext fun y ↦ gprmChristoffelCoeff_symm ..
    rw [heq, partialDeriv_gprmChristoffelCoeff_2_02 P a b z.2]; rfl
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
  simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
    partialDeriv_gprmChristoffelCoeff_2_00 P a b z.2, h220, gprmChristoffelEntry_def, gprmR0202]
  field_simp [hx0, hf0]; ring

private theorem riemann_gprm_0212 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 2 z) (coordField4 1 z) (coordField4 2 z) =
    gprmR0212 P b z.1 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  have h221 : partialDeriv 0 (fun y ↦ gprmChristoffelCoeff P a b y 2 2 1) z.1 = 0 :=
    partialDeriv_gprmChristoffelCoeff_zero_case P a b z.2 0 2 2 1
      (fun _ _ ↦ by rw [gprmChristoffelEntry_def]; rfl)
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
  simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
    partialDeriv_gprmChristoffelCoeff_2_01 P a b z.2, h221, gprmChristoffelEntry_def, gprmR0212]
  field_simp [hx0, hf0]; ring

private theorem riemann_gprm_0312 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 0 z) (coordField4 3 z) (coordField4 1 z) (coordField4 2 z) =
    gprmR0213 P b z.1 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  have h231 : partialDeriv 0 (fun y ↦ gprmChristoffelCoeff P a b y 2 3 1) z.1 = 0 :=
    partialDeriv_gprmChristoffelCoeff_zero_case P a b z.2 0 2 3 1
      (fun _ _ ↦ by rw [gprmChristoffelEntry_def]; rfl)
  rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
  simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
  simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
    partialDeriv_gprmChristoffelCoeff_2_01 P a b z.2, h231, gprmChristoffelEntry_def, gprmR0213]
  field_simp [hx0, hf0]; ring

private theorem riemann_gprm_m2 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (i j l : Fin 4) (hij : i < j) (hl : l < 2) (hord : i < l ∨ (i = l ∧ j ≤ 2)) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 2 z) =
    gprmRiemannOrdered P a b z.1 i j l 2 := by
  have h211 : ∀ s : Fin 4,
      partialDeriv s (fun y ↦ gprmChristoffelCoeff P a b y 2 1 1) z.1 = 0 := fun s ↦
    partialDeriv_gprmChristoffelCoeff_zero_case P a b z.2 s 2 1 1
      (fun _ _ ↦ by rw [gprmChristoffelEntry_def]; rfl)
  have h221 : partialDeriv 1 (fun y ↦ gprmChristoffelCoeff P a b y 2 2 1) z.1 = 0 :=
    partialDeriv_gprmChristoffelCoeff_zero_case P a b z.2 1 2 2 1
      (fun _ _ ↦ by rw [gprmChristoffelEntry_def]; rfl)
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hl hord ⊢
  all_goals try exact absurd hij (by decide)
  all_goals try exact absurd hl (by decide)
  all_goals try exact absurd hord (by decide)
  · simpa [gprmRiemannOrdered] using riemann_gprm_0102 P a b z
  · rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
    simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
    simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
      partialDeriv_gprmChristoffelCoeff_2_01 P a b z.2, h211,
      gprmChristoffelEntry_def, gprmRiemannOrdered]
  · simpa [gprmRiemannOrdered] using riemann_gprm_0202 P a b z
  · simpa [gprmRiemannOrdered] using riemann_gprm_0212 P a b z
  · simpa [gprmRiemannOrdered] using riemann_gprm_0312 P a b z
  · rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
    simp only [gprmBilin_coordVec_eq, zero_mul, add_zero]
    simp [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
      h211, h221, gprmChristoffelEntry_def, gprmRiemannOrdered]

/-- Full `(0, 4)` Riemann–Christoffel curvature component identity for `gprmMetric` across all
coordinate indices `i j l m : Fin 4` (`main.tex` lines 423–431). -/
theorem riemannTensor04_gprmMetric_eq (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (i j l m : Fin 4) :
    riemannTensor04 (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
    gprmRiemannCoord P a b z.1 i j l m := by
  refine eq_of_riemann_symm
    (fun i j l m ↦ riemannTensor04_antisymm_first (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z))
    (fun i j l m ↦ riemannTensor04_antisymm_last (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z))
    (fun i j l m ↦ riemannTensor04_swap_pairs (gprmMetric P a b) z
      (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z))
    (gprmRiemannCoord_antisymm_first P a b z.1)
    (gprmRiemannCoord_antisymm_last P a b z.1)
    (gprmRiemannCoord_swap_pairs P a b z.1)
    ?_ i j l m
  intro i j l m hij hlm hord
  rw [gprmRiemannCoord_eq_ordered P a b z.1 hij hlm hord]
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlm hord ⊢
  · exact absurd hlm (Fin.not_lt_zero l)
  · have hl0 : l = 0 := by fin_cases l <;> first | rfl | exact absurd hlm (by decide)
    subst hl0
    have hi0 : i = 0 := by
      rcases hord with h | ⟨h, _⟩
      · exact absurd h (Fin.not_lt_zero i)
      · exact h
    subst hi0
    have hj1 : j = 1 := by
      rcases hord with h | ⟨_, h⟩
      · exact absurd h (Fin.not_lt_zero 0)
      · fin_cases j <;> first | rfl | exact absurd hij (by decide) | exact absurd h (by decide)
    subst hj1
    have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
    have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
    rw [riemannTensor04_gprm_coord_formula, Fin.sum_univ_four]
    simp only [gprmBilin_coordVec_eq, zero_mul, add_zero, one_mul]
    simp only [Fin.sum_univ_four, partialDeriv_gprmChristoffelCoeff_0 P a b z.2,
      gprmChristoffelEntry_def, gprmRiemannOrdered, gprmR0101]
    field_simp [hx0, hf0]; ring
  · exact riemann_gprm_m2 P a b z i j l hij hlm hord
  · by_cases hi0 : i = 0
    · subst hi0
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
      · exact absurd hij (by decide)
      · exact riemann_gprm_m3_i0_j1 P a b z l hlm
      · exact riemann_gprm_m3_i0_j2 P a b z l hlm
      · exact riemann_gprm_m3_i0_j3 P a b z l hlm
    · exact riemann_gprm_m3_pos P a b z i j l (Fin.pos_iff_ne_zero.mpr hi0) hij hlm hord

theorem riemannTensor04_gprm_0101 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 1 z)
      (coordField4 0 z) (coordField4 1 z) = gprmR0101 P a b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0102 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 1 z)
      (coordField4 0 z) (coordField4 2 z) = gprmR0102 P a b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0223 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 2 z)
      (coordField4 2 z) (coordField4 3 z) = gprmR0223 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0202 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 2 z)
      (coordField4 0 z) (coordField4 2 z) = gprmR0202 P a b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0203 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 2 z)
      (coordField4 0 z) (coordField4 3 z) = gprmR0203 P a b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0212 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 2 z)
      (coordField4 1 z) (coordField4 2 z) = gprmR0212 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0213 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 2 z)
      (coordField4 1 z) (coordField4 3 z) = gprmR0213 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0312 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 3 z)
      (coordField4 1 z) (coordField4 2 z) = gprmR0213 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0303 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 3 z)
      (coordField4 0 z) (coordField4 3 z) = gprmR0303 P a b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0313 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 3 z)
      (coordField4 1 z) (coordField4 3 z) = gprmR0313 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_0323 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 0 z) (coordField4 3 z)
      (coordField4 2 z) (coordField4 3 z) = gprmR0323 P b z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

theorem riemannTensor04_gprm_2323 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    riemannTensor04 (gprmMetric P a b) z (coordField4 2 z) (coordField4 3 z)
      (coordField4 2 z) (coordField4 3 z) = gprmR2323 P z.1 := by
  rw [riemannTensor04_gprmMetric_eq]; simp [gprmRiemannCoord, gprmRiemannOrdered]

end RiemannComponents

end Papers.arxiv_1703_10734
