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

public import Papers.arxiv_1703_10734.PureRadiationTypeComponents

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Ricci Tensor, Energy-Momentum Tensor, and Coordinate Covariant Derivatives of `gprmMetric`

Computes all closed-form components of the `(0, 2)` Ricci tensor `S_{ij}`, scalar curvature `κ`,
and zero-cosmological-constant energy-momentum tensor `T_{ij}` for the pure radiation type metric
`gprmMetric`, together with the algebraic decompositions of Theorem 4.1(ii) and Remark 4.1, and
reusable coordinate covariant derivative and endomorphism formulas (`covDeriv01_gprm_coordField4`,
`covDeriv02_gprm_coordField4`, `covDeriv04_gprm_coordField4`,
`covDeriv02_energyMomentumTensor_of_scalarCurv_zero`, `covDeriv04_of_R_sub_gS`,
`curvatureEndo04_gprm_coordField4`, `metricEndo_gprm_coordField4`).

## Main declarations

* `Papers.«arxiv-1703.10734».gprmS00`, `Papers.«arxiv-1703.10734».gprmS01`,
  `Papers.«arxiv-1703.10734».gprmS02`, `Papers.«arxiv-1703.10734».gprmS22`,
  `Papers.«arxiv-1703.10734».gprmS23`, `Papers.«arxiv-1703.10734».gprmS33`,
  `Papers.«arxiv-1703.10734».gprmRicciCoord`,
  `Papers.«arxiv-1703.10734».ricciTensor02_gprmMetric_eq`
* `Papers.«arxiv-1703.10734».gprmKappa`, `Papers.«arxiv-1703.10734».scalarCurv_gprmMetric`
* `Papers.«arxiv-1703.10734».gprmT00`, `Papers.«arxiv-1703.10734».gprmT01`,
  `Papers.«arxiv-1703.10734».gprmT02`, `Papers.«arxiv-1703.10734».gprmT22`,
  `Papers.«arxiv-1703.10734».gprmT23`, `Papers.«arxiv-1703.10734».gprmT33`,
  `Papers.«arxiv-1703.10734».gprmEnergyMomentumCoord`,
  `Papers.«arxiv-1703.10734».energyMomentumTensor_gprmMetric_eq`,
  `Papers.«arxiv-1703.10734».energyMomentumTensor_gprm_decomp`,
  `Papers.«arxiv-1703.10734».ricciTensor02_gprm_decomp`
* `Papers.«arxiv-1703.10734».covDeriv01_gprm_coordField4`,
  `Papers.«arxiv-1703.10734».covDeriv02_gprm_coordField4`,
  `Papers.«arxiv-1703.10734».covDeriv04_gprm_coordField4`,
  `Papers.«arxiv-1703.10734».covDeriv02_energyMomentumTensor_of_scalarCurv_zero`,
  `Papers.«arxiv-1703.10734».covDeriv04_of_R_sub_gS`,
  `Papers.«arxiv-1703.10734».curvatureEndo04_gprm_coordField4`,
  `Papers.«arxiv-1703.10734».metricEndo_gprm_coordField4`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 4 (`\label{gen}`, lines 433–450, 457–465, 487–492): components of `S`, `κ`, `T`, and the
  tensor decompositions of Theorem 4.1(ii) and Remark 4.1. All declarations hold under standard Lean
  axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Ricci Tensor `S_{ij}` and Scalar Curvature `κ` -/

section RicciAndScalar

/-- Ricci component `S_{00}` (`S₁₁` in `main.tex` line 433) of `gprmMetric`. -/
def gprmS00 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z; let w := P.w z; let w3 := partialDeriv 2 P.w z
  let w33 := partialDeriv 2 (partialDeriv 2 P.w) z
  let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
  (2 * a ^ 2 * f * r ^ 2 - 3 * a * b ^ 2 * r ^ 2 - 8 * a * b * r ^ 2 +
    2 * a * f * w * x ^ 3 - 6 * a * r ^ 2 - b * (b * w + w3 * x + w) * x ^ 3 -
    (w33 + w44) * x ^ 5 - 2 * w3 * x ^ 4) / (-2 * f * x ^ 4)

theorem gprmS00_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmS00 P a b z =
      let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
      let w3 := partialDeriv 2 P.w z; let w33 := partialDeriv 2 (partialDeriv 2 P.w) z
      let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
      (2 * a ^ 2 * f * r ^ 2 - 3 * a * b ^ 2 * r ^ 2 - 8 * a * b * r ^ 2 +
        2 * a * f * w * x ^ 3 - 6 * a * r ^ 2 - b * (b * w + w3 * x + w) * x ^ 3 -
        (w33 + w44) * x ^ 5 - 2 * w3 * x ^ 4) / (-2 * f * x ^ 4) := by rfl

/-- Ricci component `S_{01}` (`S₁₂` in `main.tex` line 434) of `gprmMetric`. -/
def gprmS01 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  -(2 * a * P.f z - b ^ 2 - b) / (2 * P.f z * z 2 ^ 2)

theorem gprmS01_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmS01 P a b z = -(2 * a * P.f z - b ^ 2 - b) / (2 * P.f z * z 2 ^ 2) := by rfl

/-- Ricci component `S_{02}` (`S₁₃` in `main.tex` line 435) of `gprmMetric`. -/
def gprmS02 (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  z 1 * (4 * a * P.f z + b ^ 3 + b ^ 2) / (2 * P.f z * z 2 ^ 3)

theorem gprmS02_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmS02 P a b z = z 1 * (4 * a * P.f z + b ^ 3 + b ^ 2) / (2 * P.f z * z 2 ^ 3) := by rfl

/-- Ricci component `S_{22}` (`S₃₃` in `main.tex` line 435) of `gprmMetric`. -/
def gprmS22 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
  (b ^ 2 * f ^ 2 + 2 * b * f ^ 2 + b * f3 * f * x + f33 * f * x ^ 2 +
    f44 * f * x ^ 2 - f3 ^ 2 * x ^ 2 - f4 ^ 2 * x ^ 2) / (2 * f ^ 2 * x ^ 2)

theorem gprmS22_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmS22 P b z =
      let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
      (b ^ 2 * f ^ 2 + 2 * b * f ^ 2 + b * f3 * f * x + f33 * f * x ^ 2 +
        f44 * f * x ^ 2 - f3 ^ 2 * x ^ 2 - f4 ^ 2 * x ^ 2) / (2 * f ^ 2 * x ^ 2) := by rfl

/-- Ricci component `S_{23}` (`S₃₄` in `main.tex` line 434) of `gprmMetric`. -/
def gprmS23 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  b * partialDeriv 3 P.f z / (2 * P.f z * z 2)

theorem gprmS23_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmS23 P b z = b * partialDeriv 3 P.f z / (2 * P.f z * z 2) := by rfl

/-- Ricci component `S_{33}` (`S₄₄` in `main.tex` line 434) of `gprmMetric`. -/
def gprmS33 (P : PrmBaseFun) (b : ℝ) (z : Coord4) : ℝ :=
  let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
  -(b * f * f3 + f3 ^ 2 * x + f4 ^ 2 * x - f * f33 * x - f * f44 * x) / (2 * f ^ 2 * x)

theorem gprmS33_def (P : PrmBaseFun) (b : ℝ) (z : Coord4) :
    gprmS33 P b z =
      let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
      -(b * f * f3 + f3 ^ 2 * x + f4 ^ 2 * x - f * f33 * x - f * f44 * x) /
        (2 * f ^ 2 * x) := by rfl

/-- Full `(0, 2)` Ricci tensor coordinate table `S_{ij}` for `gprmMetric` (`main.tex` L433–435). -/
def gprmRicciCoord (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => gprmS00 P a b z
  | 0, 1 | 1, 0 => gprmS01 P a b z
  | 0, 2 | 2, 0 => gprmS02 P a b z
  | 2, 2 => gprmS22 P b z
  | 2, 3 | 3, 2 => gprmS23 P b z
  | 3, 3 => gprmS33 P b z
  | _, _ => 0

theorem gprmRicciCoord_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) (i j : Fin 4) :
    gprmRicciCoord P a b z i j =
      match i, j with
      | 0, 0 => gprmS00 P a b z
      | 0, 1 | 1, 0 => gprmS01 P a b z
      | 0, 2 | 2, 0 => gprmS02 P a b z
      | 2, 2 => gprmS22 P b z
      | 2, 3 | 3, 2 => gprmS23 P b z
      | 3, 3 => gprmS33 P b z
      | _, _ => 0 := by rfl

/-- Full `(0, 2)` Ricci tensor component formula for `gprmMetric` across all `i j : Fin 4`
(`main.tex` lines 433–435). -/
theorem ricciTensor02_gprmMetric_eq (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) (i j : Fin 4) :
    ricciTensor02 (gprmMetric P a b) z (coordField4 i z) (coordField4 j z) =
      gprmRicciCoord P a b z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [ricciTensor02_eq_sum_gprm]
  simp_rw [riemannTensor04_gprmMetric_eq, gprmInv_eq P a b z.2]
  simp only [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [gprmRicciCoord, gprmRiemannCoord_def, gprmRiemannOrdered_def,
      gprmR0101_def, gprmR0102_def, gprmR0202_def, gprmR0203_def, gprmR0212_def,
      gprmR0213_def, gprmR0223_def, gprmR0303_def, gprmR0313_def, gprmR0323_def,
      gprmR2323_def, gprmS00, gprmS01, gprmS02, gprmS22, gprmS23, gprmS33] <;>
    field_simp [hx0, hf0] <;> ring

/-- Scalar curvature `κ` (`main.tex` line 437) of `gprmMetric`. -/
def gprmKappa (P : PrmBaseFun) (a b : ℝ) (z : Coord4) : ℝ :=
  let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
  (-4 * a * f ^ 3 + b * (3 * b + 4) * f ^ 2 + 2 * (f33 + f44) * f * x ^ 2 -
    2 * (f3 ^ 2 + f4 ^ 2) * x ^ 2) / (2 * f ^ 3 * x ^ 2)

theorem gprmKappa_def (P : PrmBaseFun) (a b : ℝ) (z : Coord4) :
    gprmKappa P a b z =
      let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
      (-4 * a * f ^ 3 + b * (3 * b + 4) * f ^ 2 + 2 * (f33 + f44) * f * x ^ 2 -
        2 * (f3 ^ 2 + f4 ^ 2) * x ^ 2) / (2 * f ^ 3 * x ^ 2) := by rfl

/-- Explicit scalar curvature formula for `gprmMetric` (`main.tex` line 437). -/
theorem scalarCurv_gprmMetric (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    scalarCurv (gprmMetric P a b) z = gprmKappa P a b z.1 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [scalarCurv_eq_sum_gprm]
  simp_rw [ricciTensor02_gprmMetric_eq, gprmInv_eq P a b z.2]
  simp only [Fin.sum_univ_four, gprmRicciCoord,
    gprmS00, gprmS01, gprmS02, gprmS22, gprmS23, gprmS33, gprmKappa]
  field_simp [hx0, hf0]; ring

end RicciAndScalar

/-! ### 2. Energy-Momentum Tensor `T_{ij}`, Theorem 4.1(ii), and Remark 4.1 -/

section EnergyMomentumAndDecomp

/-- Energy-momentum component `T_{00}` (`T₁₁` in `main.tex` lines 443–445) of `gprmMetric`. -/
def gprmT00 (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
  let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z; let w3 := partialDeriv 2 P.w z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z; let f44 := partialDeriv 3 (partialDeriv 3 P.f) z
  let w33 := partialDeriv 2 (partialDeriv 2 P.w) z
  let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
  c ^ 4 / (32 * Real.pi * f ^ 3 * G_grav * x ^ 4) *
    (3 * a * b ^ 2 * f ^ 2 * r ^ 2 + 12 * a * b * f ^ 2 * r ^ 2 + 12 * a * f ^ 2 * r ^ 2 +
      2 * a * f3 ^ 2 * r ^ 2 * x ^ 2 + 2 * a * f4 ^ 2 * r ^ 2 * x ^ 2 -
      2 * a * f * f33 * r ^ 2 * x ^ 2 - 2 * a * f * f44 * r ^ 2 * x ^ 2 -
      b ^ 2 * f ^ 2 * w * x ^ 3 + 2 * b * f ^ 2 * w3 * x ^ 4 - 2 * b * f ^ 2 * w * x ^ 3 +
      2 * f ^ 2 * w33 * x ^ 5 + 2 * f ^ 2 * w44 * x ^ 5 + 4 * f ^ 2 * w3 * x ^ 4 +
      2 * f3 ^ 2 * w * x ^ 5 + 2 * f4 ^ 2 * w * x ^ 5 - 2 * f * f33 * w * x ^ 5 -
      2 * f * f44 * w * x ^ 5)

theorem gprmT00_def (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) :
    gprmT00 P a b c G_grav z =
      let r := z 1; let x := z 2; let f := P.f z; let w := P.w z
      let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let w3 := partialDeriv 2 P.w z; let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z
      let w33 := partialDeriv 2 (partialDeriv 2 P.w) z
      let w44 := partialDeriv 3 (partialDeriv 3 P.w) z;
      c ^ 4 / (32 * Real.pi * f ^ 3 * G_grav * x ^ 4) *
        (3 * a * b ^ 2 * f ^ 2 * r ^ 2 + 12 * a * b * f ^ 2 * r ^ 2 + 12 * a * f ^ 2 * r ^ 2 +
          2 * a * f3 ^ 2 * r ^ 2 * x ^ 2 + 2 * a * f4 ^ 2 * r ^ 2 * x ^ 2 -
          2 * a * f * f33 * r ^ 2 * x ^ 2 - 2 * a * f * f44 * r ^ 2 * x ^ 2 -
          b ^ 2 * f ^ 2 * w * x ^ 3 + 2 * b * f ^ 2 * w3 * x ^ 4 - 2 * b * f ^ 2 * w * x ^ 3 +
          2 * f ^ 2 * w33 * x ^ 5 + 2 * f ^ 2 * w44 * x ^ 5 + 4 * f ^ 2 * w3 * x ^ 4 +
          2 * f3 ^ 2 * w * x ^ 5 + 2 * f4 ^ 2 * w * x ^ 5 - 2 * f * f33 * w * x ^ 5 -
          2 * f * f44 * w * x ^ 5) := by rfl

/-- Energy-momentum component `T_{01}` (`T₁₂` in `main.tex` line 447) of `gprmMetric`. -/
def gprmT01 (P : PrmBaseFun) (b c G_grav : ℝ) (z : Coord4) : ℝ :=
  let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
  -(c ^ 4 * (b ^ 2 * f ^ 2 + 2 * b * f ^ 2 + 2 * f33 * f * x ^ 2 + 2 * f44 * f * x ^ 2 -
    2 * f3 ^ 2 * x ^ 2 - 2 * f4 ^ 2 * x ^ 2)) / (32 * Real.pi * f ^ 3 * G_grav * x ^ 2)

theorem gprmT01_def (P : PrmBaseFun) (b c G_grav : ℝ) (z : Coord4) :
    gprmT01 P b c G_grav z =
      let x := z 2; let f := P.f z; let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
      -(c ^ 4 * (b ^ 2 * f ^ 2 + 2 * b * f ^ 2 + 2 * f33 * f * x ^ 2 + 2 * f44 * f * x ^ 2 -
        2 * f3 ^ 2 * x ^ 2 - 2 * f4 ^ 2 * x ^ 2)) /
        (32 * Real.pi * f ^ 3 * G_grav * x ^ 2) := by rfl

/-- Energy-momentum component `T_{02}` (`T₁₃` in `main.tex` line 448) of `gprmMetric`. -/
def gprmT02 (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) : ℝ :=
  let r := z 1; let x := z 2; let f := P.f z
  let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
  let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
  let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
  c ^ 4 * r * (4 * a * b * f ^ 3 + 8 * a * f ^ 3 + b ^ 3 * (-f ^ 2) - 2 * b ^ 2 * f ^ 2 +
    2 * b * f3 ^ 2 * x ^ 2 + 2 * b * f4 ^ 2 * x ^ 2 - 2 * b * f * f33 * x ^ 2 -
    2 * b * f * f44 * x ^ 2) / (32 * Real.pi * f ^ 3 * G_grav * x ^ 3)

theorem gprmT02_def (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) :
    gprmT02 P a b c G_grav z =
      let r := z 1; let x := z 2; let f := P.f z
      let f3 := partialDeriv 2 P.f z; let f4 := partialDeriv 3 P.f z
      let f33 := partialDeriv 2 (partialDeriv 2 P.f) z
      let f44 := partialDeriv 3 (partialDeriv 3 P.f) z;
      c ^ 4 * r * (4 * a * b * f ^ 3 + 8 * a * f ^ 3 + b ^ 3 * (-f ^ 2) - 2 * b ^ 2 * f ^ 2 +
        2 * b * f3 ^ 2 * x ^ 2 + 2 * b * f4 ^ 2 * x ^ 2 - 2 * b * f * f33 * x ^ 2 -
        2 * b * f * f44 * x ^ 2) / (32 * Real.pi * f ^ 3 * G_grav * x ^ 3) := by rfl

/-- Energy-momentum component `T_{22}` (`T₃₃` in `main.tex` line 449) of `gprmMetric`. -/
def gprmT22 (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) : ℝ :=
  c ^ 4 * (4 * a * P.f z ^ 2 + b ^ 2 * (-P.f z) + 2 * b * partialDeriv 2 P.f z * z 2) /
    (32 * Real.pi * P.f z * G_grav * z 2 ^ 2)

theorem gprmT22_def (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) :
    gprmT22 P a b c G_grav z =
      c ^ 4 * (4 * a * P.f z ^ 2 + b ^ 2 * (-P.f z) + 2 * b * partialDeriv 2 P.f z * z 2) /
        (32 * Real.pi * P.f z * G_grav * z 2 ^ 2) := by rfl

/-- Energy-momentum component `T_{23}` (`T₃₄` in `main.tex` line 449) of `gprmMetric`. -/
def gprmT23 (P : PrmBaseFun) (b c G_grav : ℝ) (z : Coord4) : ℝ :=
  b * c ^ 4 * partialDeriv 3 P.f z / (16 * Real.pi * P.f z * G_grav * z 2)

theorem gprmT23_def (P : PrmBaseFun) (b c G_grav : ℝ) (z : Coord4) :
    gprmT23 P b c G_grav z =
      b * c ^ 4 * partialDeriv 3 P.f z / (16 * Real.pi * P.f z * G_grav * z 2) := by rfl

/-- Energy-momentum component `T_{33}` (`T₄₄` in `main.tex` line 449) of `gprmMetric`. -/
def gprmT33 (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) : ℝ :=
  c ^ 4 * (4 * a * P.f z ^ 2 - 3 * b ^ 2 * P.f z - 2 * b * partialDeriv 2 P.f z * z 2 -
    4 * b * P.f z) / (32 * Real.pi * P.f z * G_grav * z 2 ^ 2)

theorem gprmT33_def (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4) :
    gprmT33 P a b c G_grav z =
      c ^ 4 * (4 * a * P.f z ^ 2 - 3 * b ^ 2 * P.f z - 2 * b * partialDeriv 2 P.f z * z 2 -
        4 * b * P.f z) / (32 * Real.pi * P.f z * G_grav * z 2 ^ 2) := by rfl

/-- Full `(0, 2)` energy-momentum coordinate table `T_{ij}` for `gprmMetric` (`main.tex`
lines 442–449). -/
def gprmEnergyMomentumCoord (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4)
    (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => gprmT00 P a b c G_grav z
  | 0, 1 | 1, 0 => gprmT01 P b c G_grav z
  | 0, 2 | 2, 0 => gprmT02 P a b c G_grav z
  | 2, 2 => gprmT22 P a b c G_grav z
  | 2, 3 | 3, 2 => gprmT23 P b c G_grav z
  | 3, 3 => gprmT33 P a b c G_grav z
  | _, _ => 0

theorem gprmEnergyMomentumCoord_def (P : PrmBaseFun) (a b c G_grav : ℝ) (z : Coord4)
    (i j : Fin 4) :
    gprmEnergyMomentumCoord P a b c G_grav z i j =
      match i, j with
      | 0, 0 => gprmT00 P a b c G_grav z
      | 0, 1 | 1, 0 => gprmT01 P b c G_grav z
      | 0, 2 | 2, 0 => gprmT02 P a b c G_grav z
      | 2, 2 => gprmT22 P a b c G_grav z
      | 2, 3 | 3, 2 => gprmT23 P b c G_grav z
      | 3, 3 => gprmT33 P a b c G_grav z
      | _, _ => 0 := by rfl

/-- Full `(0, 2)` energy-momentum tensor component formula for `gprmMetric` across all `i j : Fin 4`
(`main.tex` lines 442–449). -/
theorem energyMomentumTensor_gprmMetric_eq (P : PrmBaseFun) (a b c G_grav : ℝ) (z : halfSpace4)
    (i j : Fin 4) :
    energyMomentumTensor (gprmMetric P a b) c G_grav z (coordField4 i z) (coordField4 j z) =
      gprmEnergyMomentumCoord P a b c G_grav z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hf0 : P.f z.1 ≠ 0 := P.hf_ne_zero z.1 z.2
  rw [energyMomentumTensor_apply, ricciTensor02_gprmMetric_eq, scalarCurv_gprmMetric,
    gprmMetric_coordField4, gprmBilin_coordVec_eq]
  by_cases hG : G_grav = 0
  · subst hG
    fin_cases i <;> fin_cases j <;>
      simp [gprmEnergyMomentumCoord, gprmT00, gprmT01, gprmT02, gprmT22, gprmT23, gprmT33]
  · fin_cases i <;> fin_cases j <;>
      simp [gprmEnergyMomentumCoord, gprmRicciCoord, gprmKappa,
        gprmS00, gprmS01, gprmS02, gprmS22, gprmS23, gprmS33,
        gprmT00, gprmT01, gprmT02, gprmT22, gprmT23, gprmT33] <;>
      field_simp [hx0, hf0, Real.pi_ne_zero, hG] <;> ring

/-- Theorem 4.1(ii) (`main.tex` lines 457–465): for zero cosmological constant, the energy-momentum
tensor `T` of `gprmMetric` decomposes on `{g, e₀ = du, e₂ = dx, e₃ = dy}` with `α = T_{01}` and
`β₁, β₃, β₄, σ₁, σ₂` given by `T_{ij} - α g_{ij}`. -/
theorem energyMomentumTensor_gprm_decomp (P : PrmBaseFun) (a b c G_grav : ℝ) (z : halfSpace4) :
    let g := gprmMetric P a b
    let e0 := coordOneForm4 0 z
    let e2 := coordOneForm4 2 z
    let e3 := coordOneForm4 3 z
    let α := gprmT01 P b c G_grav z.1
    let β1 := gprmT00 P a b c G_grav z.1 - α * g z (coordField4 0 z) (coordField4 0 z)
    let β3 := gprmT22 P a b c G_grav z.1 - α * g z (coordField4 2 z) (coordField4 2 z)
    let β4 := gprmT33 P a b c G_grav z.1 - α * g z (coordField4 3 z) (coordField4 3 z)
    let σ1 := gprmT02 P a b c G_grav z.1 - α * g z (coordField4 0 z) (coordField4 2 z)
    let σ2 := gprmT23 P b c G_grav z.1 - α * g z (coordField4 2 z) (coordField4 3 z)
    energyMomentumTensor g c G_grav z =
      α • (g z).toBilinForm +
      β1 • oneFormTensorProduct e0 e0 +
      β3 • oneFormTensorProduct e2 e2 +
      β4 • oneFormTensorProduct e3 e3 +
      σ1 • (oneFormTensorProduct e0 e2 + oneFormTensorProduct e2 e0) +
      σ2 • (oneFormTensorProduct e2 e3 + oneFormTensorProduct e3 e2) := by
  dsimp only; apply bilinForm_eq_of_coordField4; intro i j
  rw [energyMomentumTensor_gprmMetric_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, gprmMetric_coordField4, gprmBilin_coordVec_eq,
    oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp [gprmEnergyMomentumCoord]

/-- Remark 4.1 (`main.tex` lines 487–492): the Ricci tensor `S` of `gprmMetric` decomposes on
`{g, e₀ = du, e₂ = dx, e₃ = dy}` with leading coefficient `S_{01}` (`S₁₂` in 1-based indexing). -/
theorem ricciTensor02_gprm_decomp (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4) :
    let g := gprmMetric P a b
    let e0 := coordOneForm4 0 z
    let e2 := coordOneForm4 2 z
    let e3 := coordOneForm4 3 z
    let s01 := gprmS01 P a b z.1
    ricciTensor02 g z =
      s01 • (g z).toBilinForm +
      (gprmS00 P a b z.1 - s01 * g z (coordField4 0 z) (coordField4 0 z)) •
        oneFormTensorProduct e0 e0 +
      (gprmS22 P b z.1 - s01 * g z (coordField4 2 z) (coordField4 2 z)) •
        oneFormTensorProduct e2 e2 +
      (gprmS33 P b z.1 - s01 * g z (coordField4 3 z) (coordField4 3 z)) •
        oneFormTensorProduct e3 e3 +
      (gprmS02 P a b z.1 - s01 * g z (coordField4 0 z) (coordField4 2 z)) •
        (oneFormTensorProduct e0 e2 + oneFormTensorProduct e2 e0) +
      (gprmS23 P b z.1 - s01 * g z (coordField4 2 z) (coordField4 3 z)) •
        (oneFormTensorProduct e2 e3 + oneFormTensorProduct e3 e2) := by
  dsimp only; apply bilinForm_eq_of_coordField4; intro i j
  rw [ricciTensor02_gprmMetric_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.toBilinForm_apply, gprmMetric_coordField4, gprmBilin_coordVec_eq,
    oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp [gprmRicciCoord]

end EnergyMomentumAndDecomp

/-! ### 3. Coordinate Covariant Derivatives and Endomorphism Helpers on `halfSpace4` -/

section CovariantDerivAndEndoHelpers

private def euclidBilin : Coord4 → Coord4 →L[ℝ] Coord4 →L[ℝ] ℝ :=
  fun _ ↦ bilinFromCoords (fun i j ↦ if i = j then 1 else 0)

private theorem euclidBilin_apply (z u v : Coord4) :
    euclidBilin z u v = ∑ i : Fin 4, u i * v i := by
  simp [euclidBilin, bilinFromCoords_apply, Fin.sum_univ_four]

private theorem euclidBilin_isSymm (z : Coord4) (_ : z ∈ halfSpace4) :
    (euclidBilin z).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, euclidBilin_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩

private theorem euclidBilin_nondegenerate (z : Coord4) (_ : z ∈ halfSpace4) :
    (euclidBilin z).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : Coord4, (∀ v : Coord4, euclidBilin 0 u v = 0) → u = 0 := fun u hu ↦ by
    ext i
    simpa [euclidBilin_apply, coordVec_apply] using hu (coordVec i)
  refine ⟨fun u hu ↦ hsep u hu, fun v hv ↦ hsep v fun u ↦ ?_⟩
  simpa only [ContinuousLinearMap.toBilinForm_apply, euclidBilin_apply, mul_comm] using hv u

private def euclidMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4) :=
  halfSpace4.nondegenerateMetric euclidBilin contDiffOn_const euclidBilin_isSymm
    euclidBilin_nondegenerate

private theorem mdifferentiableAt_coord_cast
    {σ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y} {z : halfSpace4}
    (hσ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z) (i : Fin 4) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ)
      (fun y : halfSpace4 ↦ tangentSpaceCastModel 𝓘(ℝ, Coord4) y (σ y) i) z := by
  have h := euclidMetric.mdifferentiableAt_apply
    (halfSpace4.mdifferentiableAt_constantField (coordVec i) z) hσ
  have heq : (fun y : halfSpace4 ↦
      euclidMetric y (halfSpace4.constantField (coordVec i) y) (σ y)) =
      fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Coord4) y (σ y) i := funext fun y ↦ by
    rw [euclidMetric, halfSpace4.nondegenerateMetric_apply euclidBilin contDiffOn_const
      euclidBilin_isSymm euclidBilin_nondegenerate, tangentSpaceCastModel_constantField,
      euclidBilin_apply]
    simp [coordVec_apply]
  rwa [heq] at h

private theorem mdifferentiableAt_tensor01_of_coord
    (η : (x : halfSpace4) → TangentSpace 𝓘(ℝ, Coord4) x →ₗ[ℝ] ℝ)
    (C : Coord4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i : Fin 4), η y (coordField4 i y) = C y.1 i)
    (hdiff : ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i) z.1)
    {σ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y}
    (hσ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y : halfSpace4 ↦ η y (σ y)) z := by
  have heq : (fun y : halfSpace4 ↦ η y (σ y)) =
      ∑ i : Fin 4, fun y ↦ tangentSpaceCastModel 𝓘(ℝ, Coord4) y (σ y) i * C y.1 i :=
    funext fun y ↦ by
      conv_lhs => rw [tangent_eq_sum_coordField4 y (σ y)]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply, hC, coordOneForm4_apply]
  rw [heq]
  exact MDifferentiableAt.sum fun i _ ↦ (mdifferentiableAt_coord_cast hσ i).mul
    ((hdiff i).mdifferentiableAt.comp z (contMDiff_subtype_val.mdifferentiableAt one_ne_zero))

/-- Coordinate formula for `(∇_{∂_{v₀}} η)(∂_i)` of a 1-form field `η` with smooth components
`C` on `halfSpace4` with respect to `gprmMetric`. -/
theorem covDeriv01_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ)
    (η : (x : halfSpace4) → TangentSpace 𝓘(ℝ, Coord4) x →ₗ[ℝ] ℝ)
    (C : Coord4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i : Fin 4), η y (coordField4 i y) = C y.1 i)
    (hdiff : ∀ i : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i) z.1) (v₀ i : Fin 4) :
    covDeriv01 (gprmMetric P a b) η z (coordField4 v₀ z) (coordField4 i z) =
      partialDeriv v₀ (fun y ↦ C y i) z.1 -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ i * C z.1 k := by
  rw [covDeriv01_apply (gprmMetric P a b) η
    (fun _ hσ ↦ mdifferentiableAt_tensor01_of_coord η C hC hdiff hσ)
    ((contMDiff_coordField4 i z).mdifferentiableAt (by simp)) (coordField4 v₀ z)]
  have hfun : (fun y : halfSpace4 ↦ η y (coordField4 i y)) = (fun y ↦ C y i) ∘ Subtype.val :=
    funext fun y ↦ hC y i
  rw [hfun, coordField4_apply, halfSpace4.mvfderiv_comp_subtype (hdiff i) (coordVec v₀),
    ← partialDeriv_eq_fderiv (hdiff i) v₀, ← coordField4_apply, leviCivita_gprm_coordField4]
  simp only [map_sum, map_smul, smul_eq_mul, hC]

private theorem mdifferentiableAt_tensor02_of_coord
    (Z : (x : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) x))
    (C : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i j : Fin 4), Z y (coordField4 i y) (coordField4 j y) = C y.1 i j)
    (hdiff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i j) z.1)
    {σ τ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y}
    (hσ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z)
    (hτ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% τ) z) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y : halfSpace4 ↦ Z y (σ y) (τ y)) z := by
  have heq : (fun y : halfSpace4 ↦ Z y (σ y) (τ y)) =
      ∑ i : Fin 4, ∑ j : Fin 4, fun y ↦
        tangentSpaceCastModel 𝓘(ℝ, Coord4) y (σ y) i *
          (tangentSpaceCastModel 𝓘(ℝ, Coord4) y (τ y) j * C y.1 i j) := funext fun y ↦ by
    conv_lhs =>
      rw [tangent_eq_sum_coordField4 y (σ y), tangent_eq_sum_coordField4 y (τ y)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.sum_apply, hC, Finset.mul_sum, coordOneForm4_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact MDifferentiableAt.sum fun i _ ↦ MDifferentiableAt.sum fun j _ ↦
    (mdifferentiableAt_coord_cast hσ i).mul ((mdifferentiableAt_coord_cast hτ j).mul
      ((hdiff i j).mdifferentiableAt.comp z (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)))

/-- Coordinate formula for `(∇_{∂_{v₀}} Z)(∂_i, ∂_j)` of a `(0, 2)` tensor field `Z` with smooth
components `C` on `halfSpace4` with respect to `gprmMetric`. -/
theorem covDeriv02_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ)
    (Z : (x : halfSpace4) → LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) x))
    (C : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i j : Fin 4), Z y (coordField4 i y) (coordField4 j y) = C y.1 i j)
    (hdiff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i j) z.1) (v₀ i j : Fin 4) :
    covDeriv02 (gprmMetric P a b) Z z (coordField4 v₀ z) (coordField4 i z) (coordField4 j z) =
      partialDeriv v₀ (fun y ↦ C y i j) z.1 -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ i * C z.1 k j -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ j * C z.1 i k := by
  rw [covDeriv02_apply (gprmMetric P a b) Z
    (fun _ _ hσ hτ ↦ mdifferentiableAt_tensor02_of_coord Z C hC hdiff hσ hτ)
    ((contMDiff_coordField4 i z).mdifferentiableAt (by simp))
    ((contMDiff_coordField4 j z).mdifferentiableAt (by simp)) (coordField4 v₀ z)]
  have hfun : (fun y : halfSpace4 ↦ Z y (coordField4 i y) (coordField4 j y)) =
      (fun y ↦ C y i j) ∘ Subtype.val := funext fun y ↦ hC y i j
  rw [hfun, coordField4_apply, halfSpace4.mvfderiv_comp_subtype (hdiff i j) (coordVec v₀),
    ← partialDeriv_eq_fderiv (hdiff i j) v₀, ← coordField4_apply,
    leviCivita_gprm_coordField4, leviCivita_gprm_coordField4]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hC]

private theorem mdifferentiableAt_tensor04_of_coord
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x))
    (C : Coord4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i j l m : Fin 4),
      D y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) = C y.1 i j l m)
    (hdiff : ∀ i j l m : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i j l m) z.1)
    {Y₁ Y₂ Y₃ Y₄ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y}
    (h1 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₁))
    (h2 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₂))
    (h3 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₃))
    (h4 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₄)) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ)
      (fun y : halfSpace4 ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) z := by
  have heq : (fun y : halfSpace4 ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) =
      ∑ m : Fin 4, ∑ l : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, fun y ↦
        tangentSpaceCastModel 𝓘(ℝ, Coord4) y (Y₄ y) m *
          (tangentSpaceCastModel 𝓘(ℝ, Coord4) y (Y₃ y) l *
            (tangentSpaceCastModel 𝓘(ℝ, Coord4) y (Y₂ y) j *
              (tangentSpaceCastModel 𝓘(ℝ, Coord4) y (Y₁ y) i * C y.1 i j l m))) :=
    funext fun y ↦ by
      conv_lhs =>
        rw [tangent_eq_sum_coordField4 y (Y₁ y), tangent_eq_sum_coordField4 y (Y₂ y),
          tangent_eq_sum_coordField4 y (Y₃ y), tangent_eq_sum_coordField4 y (Y₄ y)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.sum_apply, hC, Finset.mul_sum, coordOneForm4_apply]
  rw [heq]
  refine MDifferentiableAt.sum fun m _ ↦ MDifferentiableAt.sum fun l _ ↦
    MDifferentiableAt.sum fun j _ ↦ MDifferentiableAt.sum fun i _ ↦ ?_
  exact (mdifferentiableAt_coord_cast ((h4 z).mdifferentiableAt (by simp)) m).mul
    ((mdifferentiableAt_coord_cast ((h3 z).mdifferentiableAt (by simp)) l).mul
      ((mdifferentiableAt_coord_cast ((h2 z).mdifferentiableAt (by simp)) j).mul
        ((mdifferentiableAt_coord_cast ((h1 z).mdifferentiableAt (by simp)) i).mul
          ((hdiff i j l m).mdifferentiableAt.comp z
            (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)))))

/-- Coordinate formula for `(∇_{∂_{v₀}} D)(∂_i, ∂_j, ∂_l, ∂_m)` of a `(0, 4)` tensor field `D`
with smooth components `C` on `halfSpace4` with respect to `gprmMetric`. -/
theorem covDeriv04_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ)
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x))
    (C : Coord4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hC : ∀ (y : halfSpace4) (i j l m : Fin 4),
      D y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) = C y.1 i j l m)
    (hdiff : ∀ i j l m : Fin 4, DifferentiableAt ℝ (fun y ↦ C y i j l m) z.1)
    (v₀ i j l m : Fin 4) :
    covDeriv04 (gprmMetric P a b) D z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      partialDeriv v₀ (fun y ↦ C y i j l m) z.1 -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ i * C z.1 k j l m -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ j * C z.1 i k l m -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ l * C z.1 i j k m -
        ∑ k : Fin 4, gprmChristoffelCoeff P a b z.1 k v₀ m * C z.1 i j l k := by
  rw [covDeriv04_apply (gprmMetric P a b) D
    (fun _ _ _ _ h1 h2 h3 h4 ↦ mdifferentiableAt_tensor04_of_coord D C hC hdiff h1 h2 h3 h4)
    (contMDiff_coordField4 i) (contMDiff_coordField4 j)
    (contMDiff_coordField4 l) (contMDiff_coordField4 m) (coordField4 v₀ z)]
  have hfun : (fun y : halfSpace4 ↦
      D y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y)) =
      (fun y ↦ C y i j l m) ∘ Subtype.val := funext fun y ↦ hC y i j l m
  rw [hfun, coordField4_apply, halfSpace4.mvfderiv_comp_subtype (hdiff i j l m) (coordVec v₀),
    ← partialDeriv_eq_fderiv (hdiff i j l m) v₀, ← coordField4_apply,
    leviCivita_gprm_coordField4, leviCivita_gprm_coordField4,
    leviCivita_gprm_coordField4, leviCivita_gprm_coordField4]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hC]

private theorem mdifferentiableAt_ricciTensor02_of_coord
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (S_c : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    {σ τ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y}
    (hσ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z)
    (hτ : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% τ) z) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ ricciTensor02 g y (σ y) (τ y)) z :=
  mdifferentiableAt_tensor02_of_coord (ricciTensor02 g) S_c hS hS_diff hσ hτ

/-- Coordinate formula for `∇ T` whenever the scalar curvature `κ` vanishes identically. -/
theorem covDeriv02_energyMomentumTensor_of_scalarCurv_zero
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (c G_grav : ℝ) (hκ : ∀ y : halfSpace4, scalarCurv g y = 0)
    (S_c : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (v₀ i j : Fin 4) :
    covDeriv02 g (energyMomentumTensor g c G_grav) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) =
      (c ^ 4 / (8 * Real.pi * G_grav)) *
        covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z)
          (coordField4 i z) (coordField4 j z) := by
  have hT_eq : ∀ y : halfSpace4, energyMomentumTensor g c G_grav y =
      (c ^ 4 / (8 * Real.pi * G_grav)) • ricciTensor02 g y := fun y ↦ by
    ext u v; simp [energyMomentumTensor_apply, hκ y]
  have hT_mdiff : ∀ ⦃σ τ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y⦄,
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% σ) z →
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent (T% τ) z →
      MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ)
        (fun y ↦ energyMomentumTensor g c G_grav y (σ y) (τ y)) z := fun σ τ hσ hτ ↦ by
    have hfun : (fun y ↦ energyMomentumTensor g c G_grav y (σ y) (τ y)) =
        fun y ↦ (c ^ 4 / (8 * Real.pi * G_grav)) * ricciTensor02 g y (σ y) (τ y) :=
      funext fun y ↦ by simp [hT_eq y]
    rw [hfun]; exact mdifferentiableAt_const.mul
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff hσ hτ)
  rw [covDeriv02_apply g (energyMomentumTensor g c G_grav) hT_mdiff
      ((contMDiff_coordField4 i z).mdifferentiableAt (by simp))
      ((contMDiff_coordField4 j z).mdifferentiableAt (by simp)),
    covDeriv02_apply g (ricciTensor02 g)
      (fun _ _ hσ hτ ↦ mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff hσ hτ)
      ((contMDiff_coordField4 i z).mdifferentiableAt (by simp))
      ((contMDiff_coordField4 j z).mdifferentiableAt (by simp))]
  have hfun : (fun y : halfSpace4 ↦
      energyMomentumTensor g c G_grav y (coordField4 i y) (coordField4 j y)) =
      fun y ↦ (c ^ 4 / (8 * Real.pi * G_grav)) *
        ricciTensor02 g y (coordField4 i y) (coordField4 j y) := funext fun y ↦ by simp [hT_eq y]
  rw [hfun, mvfderiv_fun_mul mdifferentiableAt_const
    (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff
      ((contMDiff_coordField4 i z).mdifferentiableAt (by simp))
      ((contMDiff_coordField4 j z).mdifferentiableAt (by simp))),
    mvfderiv_const]
  simp only [add_apply, zero_apply, smul_apply, smul_eq_mul, hT_eq z, LinearMap.smul_apply]
  ring

private theorem covDeriv04_g_mul_S_term
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (S_c : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (v₀ a b c d : Fin 4) :
    mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
        g y (coordField4 a y) (coordField4 d y) *
          ricciTensor02 g y (coordField4 b y) (coordField4 c y)) z (coordField4 v₀ z) -
      g z (g.leviCivitaConnection (coordField4 a) z (coordField4 v₀ z)) (coordField4 d z) *
        ricciTensor02 g z (coordField4 b z) (coordField4 c z) -
      g z (coordField4 a z) (coordField4 d z) *
        ricciTensor02 g z (g.leviCivitaConnection (coordField4 b) z (coordField4 v₀ z))
          (coordField4 c z) -
      g z (coordField4 a z) (coordField4 d z) *
        ricciTensor02 g z (coordField4 b z)
          (g.leviCivitaConnection (coordField4 c) z (coordField4 v₀ z)) -
      g z (coordField4 a z) (g.leviCivitaConnection (coordField4 d) z (coordField4 v₀ z)) *
        ricciTensor02 g z (coordField4 b z) (coordField4 c z) =
      g z (coordField4 a z) (coordField4 d z) *
        covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z) (coordField4 b z) (coordField4 c z)
      := by
  have ha := (contMDiff_coordField4 a z).mdifferentiableAt (by simp)
  have hb := (contMDiff_coordField4 b z).mdifferentiableAt (by simp)
  have hc := (contMDiff_coordField4 c z).mdifferentiableAt (by simp)
  have hd := (contMDiff_coordField4 d z).mdifferentiableAt (by simp)
  rw [mvfderiv_fun_mul (g.mdifferentiableAt_apply ha hd)
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff hb hc),
    covDeriv02_apply g (ricciTensor02 g)
      (fun _ _ hσ hτ ↦ mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff hσ hτ) hb hc]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq ha hd
    (coordField4 v₀ z)]
  ring

private theorem mvfderiv_sub_four {f g₁ g₂ g₃ g₄ : halfSpace4 → ℝ} {z : halfSpace4}
    (hf : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) f z)
    (h1 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) g₁ z)
    (h2 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) g₂ z)
    (h3 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) g₃ z)
    (h4 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) g₄ z)
    (c₁ c₂ c₃ c₄ : ℝ) (v : TangentSpace 𝓘(ℝ, Coord4) z) :
    mvfderiv 𝓘(ℝ, Coord4) (fun y ↦ f y - (c₁ * g₁ y + c₂ * g₂ y + c₃ * g₃ y + c₄ * g₄ y)) z v =
      mvfderiv 𝓘(ℝ, Coord4) f z v - (c₁ * mvfderiv 𝓘(ℝ, Coord4) g₁ z v +
        c₂ * mvfderiv 𝓘(ℝ, Coord4) g₂ z v + c₃ * mvfderiv 𝓘(ℝ, Coord4) g₃ z v +
        c₄ * mvfderiv 𝓘(ℝ, Coord4) g₄ z v) := by
  have hc1 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ c₁ * g₁ y) z :=
    mdifferentiableAt_const.mul h1
  have hc2 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ c₂ * g₂ y) z :=
    mdifferentiableAt_const.mul h2
  have hc3 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ c₃ * g₃ y) z :=
    mdifferentiableAt_const.mul h3
  have hc4 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ c₄ * g₄ y) z :=
    mdifferentiableAt_const.mul h4
  have h12 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ c₁ * g₁ y + c₂ * g₂ y) z := hc1.add hc2
  have h123 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ)
      (fun y ↦ c₁ * g₁ y + c₂ * g₂ y + c₃ * g₃ y) z := h12.add hc3
  have h1234 : MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ)
      (fun y ↦ c₁ * g₁ y + c₂ * g₂ y + c₃ * g₃ y + c₄ * g₄ y) z := h123.add hc4
  rw [mvfderiv_fun_sub hf h1234, mvfderiv_fun_add h123 hc4, mvfderiv_fun_add h12 hc3,
    mvfderiv_fun_add hc1 hc2,
    mvfderiv_fun_mul mdifferentiableAt_const h1, mvfderiv_fun_mul mdifferentiableAt_const h2,
    mvfderiv_fun_mul mdifferentiableAt_const h3, mvfderiv_fun_mul mdifferentiableAt_const h4,
    mvfderiv_const, mvfderiv_const, mvfderiv_const, mvfderiv_const]
  simp only [sub_apply, add_apply, zero_apply, smul_apply, smul_eq_mul, mul_zero, add_zero]

private theorem mvfderiv_g_mul_S_eq
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (S_c : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (v₀ a b c d : Fin 4) :
    mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
        g y (coordField4 a y) (coordField4 d y) *
          ricciTensor02 g y (coordField4 b y) (coordField4 c y)) z (coordField4 v₀ z) =
      g z (coordField4 a z) (coordField4 d z) *
          covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z) (coordField4 b z) (coordField4 c z) +
        g z (coordField4 a z) (g.leviCivitaConnection (coordField4 d) z (coordField4 v₀ z)) *
          ricciTensor02 g z (coordField4 b z) (coordField4 c z) +
        g z (coordField4 a z) (coordField4 d z) *
          ricciTensor02 g z (coordField4 b z)
            (g.leviCivitaConnection (coordField4 c) z (coordField4 v₀ z)) +
        g z (coordField4 a z) (coordField4 d z) *
          ricciTensor02 g z (g.leviCivitaConnection (coordField4 b) z (coordField4 v₀ z))
            (coordField4 c z) +
        g z (g.leviCivitaConnection (coordField4 a) z (coordField4 v₀ z)) (coordField4 d z) *
          ricciTensor02 g z (coordField4 b z) (coordField4 c z) := by
  have h := covDeriv04_g_mul_S_term g S_c hS hS_diff v₀ a b c d
  linarith [h]

private theorem mdifferentiableAt_R_sub_gS
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x)) (c₁ c₂ c₃ c₄ : ℝ)
    (hD_eq : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      D y a b c d = riemannTensor04 g y a b c d -
        (c₁ * (g y a d * ricciTensor02 g y b c) + c₂ * (g y b c * ricciTensor02 g y a d) +
          c₃ * (g y a c * ricciTensor02 g y b d) + c₄ * (g y b d * ricciTensor02 g y a c)))
    (R_c : Coord4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (S_c : Coord4 → Fin 4 → Fin 4 → ℝ)
    {z : halfSpace4}
    (hR : ∀ (y : halfSpace4) (i j l m : Fin 4),
      riemannTensor04 g y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) =
        R_c y.1 i j l m)
    (hR_diff : ∀ i j l m : Fin 4, DifferentiableAt ℝ (fun y ↦ R_c y i j l m) z.1)
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    {Y₁ Y₂ Y₃ Y₄ : Π y : halfSpace4, TangentSpace 𝓘(ℝ, Coord4) y}
    (h1 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₁))
    (h2 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₂))
    (h3 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₃))
    (h4 : ContMDiff 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord4).tangent ∞ (T% Y₄)) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) z := by
  have h1d := (h1 z).mdifferentiableAt (by simp)
  have h2d := (h2 z).mdifferentiableAt (by simp)
  have h3d := (h3 z).mdifferentiableAt (by simp)
  have h4d := (h4 z).mdifferentiableAt (by simp)
  have heq : (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) = fun y ↦
      riemannTensor04 g y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y) -
        (c₁ * (g y (Y₁ y) (Y₄ y) * ricciTensor02 g y (Y₂ y) (Y₃ y)) +
          c₂ * (g y (Y₂ y) (Y₃ y) * ricciTensor02 g y (Y₁ y) (Y₄ y)) +
          c₃ * (g y (Y₁ y) (Y₃ y) * ricciTensor02 g y (Y₂ y) (Y₄ y)) +
          c₄ * (g y (Y₂ y) (Y₄ y) * ricciTensor02 g y (Y₁ y) (Y₃ y))) :=
    funext fun y ↦ hD_eq y _ _ _ _
  rw [heq]
  exact (mdifferentiableAt_tensor04_of_coord (riemannTensor04 g) R_c hR hR_diff h1 h2 h3 h4).sub
    ((((mdifferentiableAt_const.mul ((g.mdifferentiableAt_apply h1d h4d).mul
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff h2d h3d))).add
      (mdifferentiableAt_const.mul ((g.mdifferentiableAt_apply h2d h3d).mul
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff h1d h4d)))).add
      (mdifferentiableAt_const.mul ((g.mdifferentiableAt_apply h1d h3d).mul
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff h2d h4d)))).add
      (mdifferentiableAt_const.mul ((g.mdifferentiableAt_apply h2d h4d).mul
      (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff h1d h3d))))

private theorem mdifferentiableAt_g_mul_S
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (S_c : Coord4 → Fin 4 → Fin 4 → ℝ) {z : halfSpace4}
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (a b c d : Fin 4) :
    MDifferentiableAt 𝓘(ℝ, Coord4) 𝓘(ℝ) (fun y : halfSpace4 ↦
      g y (coordField4 a y) (coordField4 d y) *
        ricciTensor02 g y (coordField4 b y) (coordField4 c y)) z :=
  ((g.mdifferentiableAt_apply ((contMDiff_coordField4 a z).mdifferentiableAt (by simp))
    ((contMDiff_coordField4 d z).mdifferentiableAt (by simp))).mul
    (mdifferentiableAt_ricciTensor02_of_coord g S_c hS hS_diff
      ((contMDiff_coordField4 b z).mdifferentiableAt (by simp))
      ((contMDiff_coordField4 c z).mdifferentiableAt (by simp))))

private theorem mvfderiv_R_sub_gS_eq
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x)) (c₁ c₂ c₃ c₄ : ℝ)
    (hD_eq : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      D y a b c d = riemannTensor04 g y a b c d -
        (c₁ * (g y a d * ricciTensor02 g y b c) + c₂ * (g y b c * ricciTensor02 g y a d) +
          c₃ * (g y a c * ricciTensor02 g y b d) + c₄ * (g y b d * ricciTensor02 g y a c)))
    (R_c : Coord4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (S_c : Coord4 → Fin 4 → Fin 4 → ℝ)
    {z : halfSpace4}
    (hR : ∀ (y : halfSpace4) (i j l m : Fin 4),
      riemannTensor04 g y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) =
        R_c y.1 i j l m)
    (hR_diff : ∀ i j l m : Fin 4, DifferentiableAt ℝ (fun y ↦ R_c y i j l m) z.1)
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (v₀ i j l m : Fin 4) :
    mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
        D y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y))
        z (coordField4 v₀ z) =
      mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
        riemannTensor04 g y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y))
        z (coordField4 v₀ z) -
      (c₁ * mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
          g y (coordField4 i y) (coordField4 m y) *
            ricciTensor02 g y (coordField4 j y) (coordField4 l y)) z (coordField4 v₀ z) +
        c₂ * mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
          g y (coordField4 j y) (coordField4 l y) *
            ricciTensor02 g y (coordField4 i y) (coordField4 m y)) z (coordField4 v₀ z) +
        c₃ * mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
          g y (coordField4 i y) (coordField4 l y) *
            ricciTensor02 g y (coordField4 j y) (coordField4 m y)) z (coordField4 v₀ z) +
        c₄ * mvfderiv 𝓘(ℝ, Coord4) (fun y : halfSpace4 ↦
          g y (coordField4 j y) (coordField4 m y) *
            ricciTensor02 g y (coordField4 i y) (coordField4 l y)) z (coordField4 v₀ z)) := by
  have heq : (fun y : halfSpace4 ↦ D y (coordField4 i y) (coordField4 j y)
        (coordField4 l y) (coordField4 m y)) = fun y ↦
      riemannTensor04 g y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) -
        (c₁ * (g y (coordField4 i y) (coordField4 m y) *
            ricciTensor02 g y (coordField4 j y) (coordField4 l y)) +
          c₂ * (g y (coordField4 j y) (coordField4 l y) *
            ricciTensor02 g y (coordField4 i y) (coordField4 m y)) +
          c₃ * (g y (coordField4 i y) (coordField4 l y) *
            ricciTensor02 g y (coordField4 j y) (coordField4 m y)) +
          c₄ * (g y (coordField4 j y) (coordField4 m y) *
            ricciTensor02 g y (coordField4 i y) (coordField4 l y))) :=
    funext fun y ↦ hD_eq y _ _ _ _
  have hsub := mvfderiv_sub_four
    (mdifferentiableAt_tensor04_of_coord (riemannTensor04 g) R_c hR hR_diff
      (contMDiff_coordField4 i) (contMDiff_coordField4 j)
      (contMDiff_coordField4 l) (contMDiff_coordField4 m))
    (mdifferentiableAt_g_mul_S g S_c hS hS_diff i j l m)
    (mdifferentiableAt_g_mul_S g S_c hS hS_diff j i m l)
    (mdifferentiableAt_g_mul_S g S_c hS hS_diff i j m l)
    (mdifferentiableAt_g_mul_S g S_c hS hS_diff j i l m)
    c₁ c₂ c₃ c₄ (coordField4 v₀ z)
  exact (congrArg (fun φ ↦ mvfderiv 𝓘(ℝ, Coord4) φ z (coordField4 v₀ z)) heq).trans hsub

private theorem real_sub5_covDeriv04_cancel
    {lhs rhs a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℝ}
    {c₁ c₂ c₃ c₄ m₁ m₂ m₃ m₄ t₁ t₂ t₃ t₄ : ℝ}
    {g₁₁ g₁₂ g₁₃ g₁₄ g₂₁ g₂₂ g₂₃ g₂₄ g₃₁ g₃₂ g₃₃ g₃₄ g₄₁ g₄₂ g₄₃ g₄₄ : ℝ}
    {r₁₁ r₁₂ r₁₃ r₁₄ r₂₁ r₂₂ r₂₃ r₂₄ r₃₁ r₃₂ r₃₃ r₃₄ r₄₁ r₄₂ r₄₃ r₄₄ : ℝ}
    (hl : lhs = a₀ - a₁ - a₂ - a₃ - a₄)
    (hr : rhs = b₀ - b₁ - b₂ - b₃ - b₄)
    (h0 : a₀ = b₀ - (c₁ * m₁ + c₂ * m₂ + c₃ * m₃ + c₄ * m₄))
    (hm1 : m₁ = t₁ + g₁₁ + g₁₂ + g₁₃ + g₁₄)
    (hm2 : m₂ = t₂ + g₂₁ + g₂₂ + g₂₃ + g₂₄)
    (hm3 : m₃ = t₃ + g₃₁ + g₃₂ + g₃₃ + g₃₄)
    (hm4 : m₄ = t₄ + g₄₁ + g₄₂ + g₄₃ + g₄₄)
    (h1 : a₁ = b₁ - (c₁ * r₁₁ + c₂ * r₂₁ + c₃ * r₃₁ + c₄ * r₄₁))
    (h2 : a₂ = b₂ - (c₁ * r₁₂ + c₂ * r₂₂ + c₃ * r₃₂ + c₄ * r₄₂))
    (h3 : a₃ = b₃ - (c₁ * r₁₃ + c₂ * r₂₃ + c₃ * r₃₃ + c₄ * r₄₃))
    (h4 : a₄ = b₄ - (c₁ * r₁₄ + c₂ * r₂₄ + c₃ * r₃₄ + c₄ * r₄₄))
    (e11 : g₁₄ = r₁₁) (e12 : g₁₃ = r₁₂) (e13 : g₁₂ = r₁₃) (e14 : g₁₁ = r₁₄)
    (e21 : g₂₃ = r₂₁) (e22 : g₂₄ = r₂₂) (e23 : g₂₁ = r₂₃) (e24 : g₂₂ = r₂₄)
    (e31 : g₃₄ = r₃₁) (e32 : g₃₃ = r₃₂) (e33 : g₃₁ = r₃₃) (e34 : g₃₂ = r₃₄)
    (e41 : g₄₃ = r₄₁) (e42 : g₄₄ = r₄₂) (e43 : g₄₂ = r₄₃) (e44 : g₄₁ = r₄₄) :
    lhs = rhs - (c₁ * t₁ + c₂ * t₂ + c₃ * t₃ + c₄ * t₄) := by
  subst e11 e12 e13 e14 e21 e22 e23 e24 e31 e32 e33 e34 e41 e42 e43 e44
  rw [hl, hr, h0, hm1, hm2, hm3, hm4, h1, h2, h3, h4]
  ring

/-- Covariant derivative `∇ D` in coordinates for any `(0, 4)` tensor field of the form
`D = R - (c₁ g ⊗ S + ...)` (covers Weyl `C` and projective `P` when `κ = 0`). -/
theorem covDeriv04_of_R_sub_gS
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4))
    (D : (x : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) x)) (c₁ c₂ c₃ c₄ : ℝ)
    (hD_eq : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      D y a b c d = riemannTensor04 g y a b c d -
        (c₁ * (g y a d * ricciTensor02 g y b c) + c₂ * (g y b c * ricciTensor02 g y a d) +
          c₃ * (g y a c * ricciTensor02 g y b d) + c₄ * (g y b d * ricciTensor02 g y a c)))
    (R_c : Coord4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (S_c : Coord4 → Fin 4 → Fin 4 → ℝ)
    {z : halfSpace4}
    (hR : ∀ (y : halfSpace4) (i j l m : Fin 4),
      riemannTensor04 g y (coordField4 i y) (coordField4 j y) (coordField4 l y) (coordField4 m y) =
        R_c y.1 i j l m)
    (hR_diff : ∀ i j l m : Fin 4, DifferentiableAt ℝ (fun y ↦ R_c y i j l m) z.1)
    (hS : ∀ (y : halfSpace4) (i j : Fin 4),
      ricciTensor02 g y (coordField4 i y) (coordField4 j y) = S_c y.1 i j)
    (hS_diff : ∀ i j : Fin 4, DifferentiableAt ℝ (fun y ↦ S_c y i j) z.1)
    (v₀ i j l m : Fin 4) :
    covDeriv04 g D z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      covDeriv04 g (riemannTensor04 g) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) -
      (c₁ * (g z (coordField4 i z) (coordField4 m z) *
          covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z) (coordField4 j z) (coordField4 l z)) +
        c₂ * (g z (coordField4 j z) (coordField4 l z) *
          covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z) (coordField4 i z) (coordField4 m z)) +
        c₃ * (g z (coordField4 i z) (coordField4 l z) *
          covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z) (coordField4 j z) (coordField4 m z)) +
        c₄ * (g z (coordField4 j z) (coordField4 m z) *
          covDeriv02 g (ricciTensor02 g) z (coordField4 v₀ z)
            (coordField4 i z) (coordField4 l z))) :=
  real_sub5_covDeriv04_cancel
    (covDeriv04_apply g D
      (fun _ _ _ _ h1 h2 h3 h4 ↦ mdifferentiableAt_R_sub_gS g D c₁ c₂ c₃ c₄ hD_eq R_c S_c
        hR hR_diff hS hS_diff h1 h2 h3 h4)
      (contMDiff_coordField4 i) (contMDiff_coordField4 j)
      (contMDiff_coordField4 l) (contMDiff_coordField4 m) (coordField4 v₀ z))
    (covDeriv04_apply g (riemannTensor04 g)
      (fun _ _ _ _ h1 h2 h3 h4 ↦ mdifferentiableAt_tensor04_of_coord (riemannTensor04 g) R_c
        hR hR_diff h1 h2 h3 h4)
      (contMDiff_coordField4 i) (contMDiff_coordField4 j)
      (contMDiff_coordField4 l) (contMDiff_coordField4 m) (coordField4 v₀ z))
    (mvfderiv_R_sub_gS_eq g D c₁ c₂ c₃ c₄ hD_eq R_c S_c hR hR_diff hS hS_diff v₀ i j l m)
    (mvfderiv_g_mul_S_eq g S_c hS hS_diff v₀ i j l m)
    (mvfderiv_g_mul_S_eq g S_c hS hS_diff v₀ j i m l)
    (mvfderiv_g_mul_S_eq g S_c hS hS_diff v₀ i j m l)
    (mvfderiv_g_mul_S_eq g S_c hS hS_diff v₀ j i l m)
    (hD_eq z (g.leviCivitaConnection (coordField4 i) z (coordField4 v₀ z))
      (coordField4 j z) (coordField4 l z) (coordField4 m z))
    (hD_eq z (coordField4 i z)
      (g.leviCivitaConnection (coordField4 j) z (coordField4 v₀ z))
      (coordField4 l z) (coordField4 m z))
    (hD_eq z (coordField4 i z) (coordField4 j z)
      (g.leviCivitaConnection (coordField4 l) z (coordField4 v₀ z)) (coordField4 m z))
    (hD_eq z (coordField4 i z) (coordField4 j z) (coordField4 l z)
      (g.leviCivitaConnection (coordField4 m) z (coordField4 v₀ z)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private theorem gprm_eq_sum_inv_of_apply (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (v : TangentSpace 𝓘(ℝ, Coord4) z) (c : Fin 4 → ℝ)
    (hv : ∀ j : Fin 4, gprmMetric P a b z v (coordField4 j z) = c j) :
    v = ∑ k : Fin 4, (∑ m : Fin 4, gprmInv P a b z.1 k m * c m) • coordField4 k z := by
  refine sub_eq_zero.mp ((gprmMetric P a b).nondegenerate z |>.1 (_ - _) fun x ↦ ?_)
  have hbasis : ∀ j : Fin 4,
      gprmMetric P a b z v (coordField4 j z) =
        gprmMetric P a b z (∑ k : Fin 4, (∑ m : Fin 4, gprmInv P a b z.1 k m * c m) •
          coordField4 k z) (coordField4 j z) := by
    intro j
    rw [hv j]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, gprmMetric_coordField4]
    have hcomm : ∑ k : Fin 4, (∑ m : Fin 4, gprmInv P a b z.1 k m * c m) *
        gprmBilin P a b z.1 (coordVec k) (coordVec j) =
        ∑ m : Fin 4, c m * ∑ k : Fin 4, gprmInv P a b z.1 m k *
          gprmBilin P a b z.1 (coordVec k) (coordVec j) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : gprmInv P a b z.1 k m = gprmInv P a b z.1 m k := by
        rw [gprmInv_eq P a b z.2, gprmInv_eq P a b z.2]; fin_cases k <;> fin_cases m <;> rfl
      rw [hsym]; ring
    rw [hcomm]
    simp_rw [gprmInv_mul_gprmBilin P a b z.2]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hexp : ∀ w : TangentSpace 𝓘(ℝ, Coord4) z,
      gprmMetric P a b z w x =
        ∑ j : Fin 4, coordOneForm4 j z x * gprmMetric P a b z w (coordField4 j z) := fun w ↦ by
    conv_lhs => rw [tangent_eq_sum_coordField4 z x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ContinuousLinearMap.toBilinForm_apply,
    ContinuousLinearMap.toBilinForm_apply, hexp, hexp]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hbasis j)

/-- Coordinate formula for the `(1, 1)` curvature endomorphism `curvatureEndo04` of any `(0, 4)`
tensor `D` on `gprmMetric`. -/
theorem curvatureEndo04_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (D : Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z)) (u v w : Fin 4) :
    curvatureEndo04 (gprmMetric P a b) z D
        (coordField4 u z) (coordField4 v z) (coordField4 w z) =
      ∑ k : Fin 4, (∑ m : Fin 4, gprmInv P a b z.1 k m *
        D (coordField4 u z) (coordField4 v z) (coordField4 w z) (coordField4 m z)) •
        coordField4 k z :=
  gprm_eq_sum_inv_of_apply P a b z _ _ fun j ↦
    apply_curvatureEndo04_apply (gprmMetric P a b) z D _ _ _ (coordField4 j z)

/-- Coordinate formula for the `(1, 1)` metric endomorphism `metricEndo` of any bilinear form `B`
on `gprmMetric`. -/
theorem metricEndo_gprm_coordField4 (P : PrmBaseFun) (a b : ℝ) (z : halfSpace4)
    (B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, Coord4) z)) (u : Fin 4) :
    metricEndo (gprmMetric P a b) z B (coordField4 u z) =
      ∑ k : Fin 4, (∑ m : Fin 4, gprmInv P a b z.1 k m *
        B (coordField4 u z) (coordField4 m z)) • coordField4 k z :=
  gprm_eq_sum_inv_of_apply P a b z _ _ fun j ↦
    apply_metricEndo_apply (gprmMetric P a b) z B _ (coordField4 j z)

end CovariantDerivAndEndoHelpers

end Papers.arxiv_1703_10734
