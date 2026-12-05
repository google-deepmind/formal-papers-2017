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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Metric Specialization and Curvature Tables for Pure Radiation and pp-Wave Metrics

Specializes the pure radiation type metric `gprmMetric` to the pure radiation metric `\eqref{prm}`
(`prmMetric`, with `a = -p²`, `b = -2`, `f = -1 / p²`), the generalized pp-wave metric
`\eqref{gppwm}` (`gppWaveMetric`), and the pp-wave metric `\eqref{ppwm}` (`ppWaveMetric`, with
`a = b = 0`, `f = 1`, `w = h / x`). Derives complete coordinate component tables for the inverse
metric, Christoffel symbols, Riemann curvature `R`, Ricci tensor `S`, scalar curvature `κ = 0`,
Weyl conformal curvature `C`, concircular curvature `W`, conharmonic curvature `K`, projective
curvature `P`, and energy-momentum tensor `T` directly from the `gprmMetric` results.

## Main declarations

* `Papers.«arxiv-1703.10734».prmBaseFun`, `Papers.«arxiv-1703.10734».prmMetric`,
  `Papers.«arxiv-1703.10734».isLorentzianMetric_neg_prmMetric`
* `Papers.«arxiv-1703.10734».gppWaveBaseFun`, `Papers.«arxiv-1703.10734».gppWaveMetric`,
  `Papers.«arxiv-1703.10734».ppWaveBaseFun`, `Papers.«arxiv-1703.10734».ppWaveMetric`,
  `Papers.«arxiv-1703.10734».isLorentzianMetric_ppWaveMetric`
* `Papers.«arxiv-1703.10734».prmMetricEntry`, `Papers.«arxiv-1703.10734».prmMetric_coordField4`,
  `Papers.«arxiv-1703.10734».prmInvEntry`, `Papers.«arxiv-1703.10734».gprmInv_prm_eq`,
  `Papers.«arxiv-1703.10734».prmChristoffelEntry`,
  `Papers.«arxiv-1703.10734».gprmChristoffelCoeff_prm_eq`
* `Papers.«arxiv-1703.10734».prmRiemannEntry`,
  `Papers.«arxiv-1703.10734».riemannTensor04_prmMetric_eq`,
  `Papers.«arxiv-1703.10734».prmRicciEntry`,
  `Papers.«arxiv-1703.10734».ricciTensor02_prmMetric_eq`,
  `Papers.«arxiv-1703.10734».scalarCurv_prmMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».prmWeylEntry`,
  `Papers.«arxiv-1703.10734».conformalCurvature04_prmMetric_eq`,
  `Papers.«arxiv-1703.10734».concircularCurvature04_prmMetric`,
  `Papers.«arxiv-1703.10734».conharmonicCurvature04_prmMetric`,
  `Papers.«arxiv-1703.10734».prmProjectiveEntry`,
  `Papers.«arxiv-1703.10734».projectiveCurvature04_prmMetric_eq`,
  `Papers.«arxiv-1703.10734».energyMomentumTensor_prmMetric_eq`,
  `Papers.«arxiv-1703.10734».representsPureRadiation_prmMetric`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 1 (`\label{intro}`, lines 90–108): `\eqref{prm}`, `\eqref{gppwm}`, `\eqref{ppwm}`.
* Section 3 (`\label{com}`, lines 251–274, 291–297): Christoffel symbols, `R`, `S`, `κ`, `C`, `P`,
  and `T` of the pure radiation metric `\eqref{prm}`.

## Formalization Notes

In `main.tex` (`arXiv:1703.10734v1`, line 294), `T₁₁` is printed with an extraneous `x²` factor in
the denominator (`-c⁴ (p² w₃₃ x + p² w₄₄ x) / (16 π G x²)`); from `S₁₁ = -p² (w₃₃ + w₄₄) x / 2`
(line 265) and `κ = 0`, the exact value is `T₁₁ = -c⁴ p² x (w₃₃ + w₄₄) / (16 π G)`, which also
matches the printed `∇T` components on lines 298–299. All declarations hold under standard Lean
axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Pure Radiation, Generalized pp-Wave, and pp-Wave Metric Constructors -/

section MetricConstructors

/-- Base functions for the pure radiation metric `\eqref{prm}` with `f ≡ -1 / p²` (`p ≠ 0`). -/
def prmBaseFun (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) : PrmBaseFun where
  w := w
  f := fun _ ↦ -(p ^ 2)⁻¹
  hw_smooth := hw_smooth
  hf_smooth := contDiffOn_const
  hw_indep_r := hw_indep_r
  hf_indep_ur := fun _ _ _ _ ↦ rfl
  hf_ne_zero := fun _ _ ↦ neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hp))

theorem prmBaseFun_w (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) : (prmBaseFun w hw_smooth hw_indep_r p hp).w = w := by rfl

theorem prmBaseFun_f (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) :
    (prmBaseFun w hw_smooth hw_indep_r p hp).f = fun _ ↦ -(p ^ 2)⁻¹ := by rfl

/-- Pure radiation metric `\eqref{prm}` on `halfSpace4`:
`ds² = (x w - p² r² / x²) du² + 2 du dr - (4 r / x) du dx - (1 / p²) (dx² + dy²)`. -/
def prmMetric (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4) :=
  gprmMetric (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2)

theorem prmMetric_def (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) :
    prmMetric w hw_smooth hw_indep_r p hp =
      gprmMetric (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) := by rfl

/-- The negated pure radiation metric `-prmMetric` is `(3, 1)`-Lorentzian (`IsLorentzianMetric 3`).
-/
theorem isLorentzianMetric_neg_prmMetric (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) :
    IsLorentzianMetric 3 (negNondegenerateMetric (prmMetric w hw_smooth hw_indep_r p hp)) :=
  isLorentzianMetric_neg_gprmMetric_of_neg (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2)
    fun _ ↦ neg_lt_zero.mpr (inv_pos.mpr (sq_pos_of_ne_zero hp))

/-- Smoothness (`C^∞`) of the Levi-Civita connection of `prmMetric`. -/
instance instContMDiffCovariantDerivativePrmMetric (w : Coord4 → ℝ)
    (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
    (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
    (p : ℝ) (hp : p ≠ 0) :
    ContMDiffCovariantDerivative
      (prmMetric w hw_smooth hw_indep_r p hp).leviCivitaConnection ∞ :=
  instContMDiffCovariantDerivativeGprmMetric (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2))
    (-2)

/-- Base functions for the generalized pp-wave metric `\eqref{gppwm}` with
`w = -2 h / x` and `f = -(1 / 2) F`. -/
def gppWaveBaseFun (h F : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hF_smooth : ContDiffOn ℝ ∞ F halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (hF_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → F z₁ = F z₂)
    (hF_ne_zero : ∀ z ∈ halfSpace4, F z ≠ 0) : PrmBaseFun where
  w := fun z ↦ -2 * h z / z 2
  f := fun z ↦ -(1 / 2 : ℝ) * F z
  hw_smooth := (contDiffOn_const.mul hh_smooth).div
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffOn
    fun _ hz ↦ ne_of_gt (mem_halfSpace4_iff.mp hz)
  hf_smooth := contDiffOn_const.mul hF_smooth
  hw_indep_r := fun z₁ z₂ h0 h2 h3 ↦ by rw [hh_indep_r z₁ z₂ h0 h2 h3, h2]
  hf_indep_ur := fun z₁ z₂ h2 h3 ↦ by rw [hF_indep_ur z₁ z₂ h2 h3]
  hf_ne_zero := fun z hz ↦ mul_ne_zero (by norm_num) (hF_ne_zero z hz)

theorem gppWaveBaseFun_w (h F : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hF_smooth : ContDiffOn ℝ ∞ F halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (hF_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → F z₁ = F z₂)
    (hF_ne_zero : ∀ z ∈ halfSpace4, F z ≠ 0) :
    (gppWaveBaseFun h F hh_smooth hF_smooth hh_indep_r hF_indep_ur hF_ne_zero).w =
      fun z ↦ -2 * h z / z 2 := by rfl

theorem gppWaveBaseFun_f (h F : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hF_smooth : ContDiffOn ℝ ∞ F halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (hF_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → F z₁ = F z₂)
    (hF_ne_zero : ∀ z ∈ halfSpace4, F z ≠ 0) :
    (gppWaveBaseFun h F hh_smooth hF_smooth hh_indep_r hF_indep_ur hF_ne_zero).f =
      fun z ↦ -(1 / 2 : ℝ) * F z := by rfl

/-- Generalized pp-wave metric `\eqref{gppwm}` on `halfSpace4`:
`ds² = -2 h(u, x, y) du² + 2 du dr - (1 / 2) F(x, y) (dx² + dy²)`. -/
def gppWaveMetric (h F : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hF_smooth : ContDiffOn ℝ ∞ F halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (hF_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → F z₁ = F z₂)
    (hF_ne_zero : ∀ z ∈ halfSpace4, F z ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4) :=
  gprmMetric (gppWaveBaseFun h F hh_smooth hF_smooth hh_indep_r hF_indep_ur hF_ne_zero) 0 0

theorem gppWaveMetric_def (h F : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hF_smooth : ContDiffOn ℝ ∞ F halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (hF_indep_ur : ∀ z₁ z₂ : Coord4, z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → F z₁ = F z₂)
    (hF_ne_zero : ∀ z ∈ halfSpace4, F z ≠ 0) :
    gppWaveMetric h F hh_smooth hF_smooth hh_indep_r hF_indep_ur hF_ne_zero =
      gprmMetric (gppWaveBaseFun h F hh_smooth hF_smooth hh_indep_r hF_indep_ur hF_ne_zero) 0 0 :=
  by rfl

/-- Base functions for the pp-wave metric `\eqref{ppwm}` with `w = h / x` and `f ≡ 1`. -/
def ppWaveBaseFun (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    PrmBaseFun where
  w := fun z ↦ h z / z 2
  f := fun _ ↦ 1
  hw_smooth := hh_smooth.div
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffOn
    fun _ hz ↦ ne_of_gt (mem_halfSpace4_iff.mp hz)
  hf_smooth := contDiffOn_const
  hw_indep_r := fun z₁ z₂ h0 h2 h3 ↦ by rw [hh_indep_r z₁ z₂ h0 h2 h3, h2]
  hf_indep_ur := fun _ _ _ _ ↦ rfl
  hf_ne_zero := fun _ _ ↦ one_ne_zero

theorem ppWaveBaseFun_w (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    (ppWaveBaseFun h hh_smooth hh_indep_r).w = fun z ↦ h z / z 2 := by rfl

theorem ppWaveBaseFun_f (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    (ppWaveBaseFun h hh_smooth hh_indep_r).f = fun _ ↦ 1 := by rfl

/-- pp-wave metric `\eqref{ppwm}` on `halfSpace4`:
`ds² = h(u, x, y) du² + 2 du dr + (dx² + dy²)`. -/
def ppWaveMetric (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Coord4)) (M := halfSpace4) :=
  gprmMetric (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0

theorem ppWaveMetric_def (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    ppWaveMetric h hh_smooth hh_indep_r =
      gprmMetric (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0 := by rfl

/-- Smoothness (`C^∞`) of the Levi-Civita connection of `ppWaveMetric`. -/
instance instContMDiffCovariantDerivativePpWaveMetric (h : Coord4 → ℝ)
    (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    ContMDiffCovariantDerivative (ppWaveMetric h hh_smooth hh_indep_r).leviCivitaConnection ∞ :=
  instContMDiffCovariantDerivativeGprmMetric (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0

/-- The pp-wave metric `ppWaveMetric` is `(3, 1)`-Lorentzian (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_ppWaveMetric (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂) :
    IsLorentzianMetric 3 (ppWaveMetric h hh_smooth hh_indep_r) :=
  isLorentzianMetric_gprmMetric_of_pos (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0
    fun _ ↦ zero_lt_one

/-- Explicit metric entries `g_{ij}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveMetricEntry (h : Coord4 → ℝ) (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => h z
  | 0, 1 | 1, 0 => 1
  | 2, 2 | 3, 3 => 1
  | _, _ => 0

theorem ppWaveMetricEntry_def (h : Coord4 → ℝ) (z : Coord4) (i j : Fin 4) :
    ppWaveMetricEntry h z i j =
      match i, j with
      | 0, 0 => h z
      | 0, 1 | 1, 0 => 1
      | 2, 2 | 3, 3 => 1
      | _, _ => 0 := by rfl

/-- Coordinate matrix evaluation of `ppWaveMetric` on `coordField4`. -/
theorem ppWaveMetric_coordField4 (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
    (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)
    (z : halfSpace4) (i j : Fin 4) :
    ppWaveMetric h hh_smooth hh_indep_r z (coordField4 i z) (coordField4 j z) =
      ppWaveMetricEntry h z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [ppWaveMetric, gprmMetric_coordField4, gprmBilin_coordVec_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveBaseFun, ppWaveMetricEntry,
      zero_mul, zero_div, add_zero]
  exact mul_div_cancel₀ (h z.1) hx0

end MetricConstructors

/-! ### 2. Pure Radiation Metric Tables Derived from `gprmMetric` -/

section PrmComponents

variable (w : Coord4 → ℝ) (hw_smooth : ContDiffOn ℝ ∞ w halfSpace4)
  (hw_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → w z₁ = w z₂)
  (p : ℝ) (hp : p ≠ 0)

/-- Explicit metric entries `g_{ij}` for the pure radiation metric `\eqref{prm}`. -/
def prmMetricEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 0 => z 2 * w z - p ^ 2 * z 1 ^ 2 / z 2 ^ 2
  | 0, 1 | 1, 0 => 1
  | 0, 2 | 2, 0 => -(2 * z 1 / z 2)
  | 2, 2 | 3, 3 => -(p ^ 2)⁻¹
  | _, _ => 0

theorem prmMetricEntry_def (z : Coord4) (i j : Fin 4) :
    prmMetricEntry w p z i j =
      match i, j with
      | 0, 0 => z 2 * w z - p ^ 2 * z 1 ^ 2 / z 2 ^ 2
      | 0, 1 | 1, 0 => 1
      | 0, 2 | 2, 0 => -(2 * z 1 / z 2)
      | 2, 2 | 3, 3 => -(p ^ 2)⁻¹
      | _, _ => 0 := by rfl

private theorem prmBilin_coordVec (z : Coord4) (i j : Fin 4) :
    gprmBilin (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z
        (coordVec i) (coordVec j) = prmMetricEntry w p z i j := by
  rw [gprmBilin_coordVec_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmBaseFun, prmMetricEntry] <;> ring

/-- Coordinate matrix evaluation of `prmMetric` on `coordField4`. -/
theorem prmMetric_coordField4 (z : halfSpace4) (i j : Fin 4) :
    prmMetric w hw_smooth hw_indep_r p hp z (coordField4 i z) (coordField4 j z) =
      prmMetricEntry w p z.1 i j := by
  rw [prmMetric, gprmMetric_coordField4, prmBilin_coordVec]

/-- Explicit inverse metric entries `g^{ij}` for the pure radiation metric `\eqref{prm}`. -/
def prmInvEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 => 1
  | 1, 1 => -(z 2 * w z) - 3 * p ^ 2 * z 1 ^ 2 / z 2 ^ 2
  | 1, 2 | 2, 1 => -2 * p ^ 2 * z 1 / z 2
  | 2, 2 | 3, 3 => -(p ^ 2)
  | _, _ => 0

theorem prmInvEntry_def (z : Coord4) (i j : Fin 4) :
    prmInvEntry w p z i j =
      match i, j with
      | 0, 1 | 1, 0 => 1
      | 1, 1 => -(z 2 * w z) - 3 * p ^ 2 * z 1 ^ 2 / z 2 ^ 2
      | 1, 2 | 2, 1 => -2 * p ^ 2 * z 1 / z 2
      | 2, 2 | 3, 3 => -(p ^ 2)
      | _, _ => 0 := by rfl

/-- Closed-form inverse metric table `g^{ij}` for the pure radiation metric `\eqref{prm}`. -/
theorem gprmInv_prm_eq {z : Coord4} (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmInv (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z i j =
      prmInvEntry w p z i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  rw [gprmInv_eq _ _ _ hz]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmBaseFun, prmInvEntry] <;>
    (field_simp [hx0, hp]; first | done | ring)

/-- Explicit Christoffel symbol entries `Γ^k_{ij}` for the pure radiation metric `\eqref{prm}`. -/
def prmChristoffelEntry (z : Coord4) (k i j : Fin 4) : ℝ :=
  match k, i, j with
  | 0, 0, 0 => p ^ 2 * z 1 / z 2 ^ 2
  | 0, 0, 2 | 0, 2, 0 => 1 / z 2
  | 1, 0, 0 => z 2 * pd [0] w z / 2 + p ^ 2 * z 1 * pd [2] w z - p ^ 4 * z 1 ^ 3 / z 2 ^ 4
  | 1, 0, 1 | 1, 1, 0 => p ^ 2 * z 1 / z 2 ^ 2
  | 1, 0, 2 | 1, 2, 0 => (z 2 * pd [2] w z - w z) / 2 - 2 * p ^ 2 * z 1 ^ 2 / z 2 ^ 3
  | 1, 0, 3 | 1, 3, 0 => z 2 * pd [3] w z / 2
  | 1, 1, 2 | 1, 2, 1 => -(1 / z 2)
  | 1, 2, 2 => 2 * z 1 / z 2 ^ 2
  | 2, 0, 0 => p ^ 2 * (w z + z 2 * pd [2] w z) / 2 - p ^ 4 * z 1 ^ 2 / z 2 ^ 3
  | 2, 0, 1 | 2, 1, 0 => p ^ 2 / z 2
  | 2, 0, 2 | 2, 2, 0 => -2 * p ^ 2 * z 1 / z 2 ^ 2
  | 3, 0, 0 => p ^ 2 * z 2 * pd [3] w z / 2
  | _, _, _ => 0

theorem prmChristoffelEntry_def (z : Coord4) (k i j : Fin 4) :
    prmChristoffelEntry w p z k i j =
      match k, i, j with
      | 0, 0, 0 => p ^ 2 * z 1 / z 2 ^ 2
      | 0, 0, 2 | 0, 2, 0 => 1 / z 2
      | 1, 0, 0 => z 2 * pd [0] w z / 2 + p ^ 2 * z 1 * pd [2] w z - p ^ 4 * z 1 ^ 3 / z 2 ^ 4
      | 1, 0, 1 | 1, 1, 0 => p ^ 2 * z 1 / z 2 ^ 2
      | 1, 0, 2 | 1, 2, 0 => (z 2 * pd [2] w z - w z) / 2 - 2 * p ^ 2 * z 1 ^ 2 / z 2 ^ 3
      | 1, 0, 3 | 1, 3, 0 => z 2 * pd [3] w z / 2
      | 1, 1, 2 | 1, 2, 1 => -(1 / z 2)
      | 1, 2, 2 => 2 * z 1 / z 2 ^ 2
      | 2, 0, 0 => p ^ 2 * (w z + z 2 * pd [2] w z) / 2 - p ^ 4 * z 1 ^ 2 / z 2 ^ 3
      | 2, 0, 1 | 2, 1, 0 => p ^ 2 / z 2
      | 2, 0, 2 | 2, 2, 0 => -2 * p ^ 2 * z 1 / z 2 ^ 2
      | 3, 0, 0 => p ^ 2 * z 2 * pd [3] w z / 2
      | _, _, _ => 0 := by rfl

private theorem prmChristoffelEntry_symm (z : Coord4) (k i j : Fin 4) :
    prmChristoffelEntry w p z k i j = prmChristoffelEntry w p z k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Complete Christoffel symbol table for the pure radiation metric `\eqref{prm}`. -/
theorem gprmChristoffelCoeff_prm_eq {z : Coord4} (hz : z ∈ halfSpace4) (k i j : Fin 4) :
    gprmChristoffelCoeff (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z k i j =
      prmChristoffelEntry w p z k i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  let P := prmBaseFun w hw_smooth hw_indep_r p hp
  have hf_pd : ∀ s : Fin 4, partialDeriv s P.f z = 0 :=
    fun s ↦ partialDeriv_f_eq_zero_of_const P (-(p ^ 2)⁻¹) (fun _ _ ↦ rfl) s hz
  have hw_pd : ∀ s : Fin 4, partialDeriv s P.w z = pd [s] w z :=
    fun s ↦ partialDeriv_eq_pd s w z
  have hle : ∀ a b : Fin 4, a ≤ b →
      gprmChristoffelCoeff P (-(p ^ 2)) (-2) z k a b = prmChristoffelEntry w p z k a b := by
    intro a b hab
    rw [gprmChristoffelCoeff_eq_entry P (-(p ^ 2)) (-2) hz k a b]
    simp only [gprmChristoffelEntry_def]
    simp_rw [hf_pd, hw_pd]
    simp only [P, prmBaseFun, prmChristoffelEntry_def]
    fin_cases k <;> fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals field_simp [hx0, hp]
    all_goals first | done | ring
  rcases le_total i j with hij | hji
  · exact hle i j hij
  · rw [gprmChristoffelCoeff_symm, hle j i hji, prmChristoffelEntry_symm]

/-- Helper summand for Riemann curvature `(0, 4)` components `R_{ijlm}` of `\eqref{prm}`. -/
def prmRiemannBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -(z 2 * pd [2, 2] w z / 2)
    | 2, 3 | 3, 2 => -(z 2 * pd [2, 3] w z / 2)
    | 3, 3 => -(z 2 * pd [3, 3] w z / 2)
    | _, _ => 0
  else 0

theorem prmRiemannBasic_def (z : Coord4) (i j l m : Fin 4) :
    prmRiemannBasic w z i j l m =
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => -(z 2 * pd [2, 2] w z / 2)
        | 2, 3 | 3, 2 => -(z 2 * pd [2, 3] w z / 2)
        | 3, 3 => -(z 2 * pd [3, 3] w z / 2)
        | _, _ => 0
      else 0 := by rfl

/-- Explicit Riemann curvature `(0, 4)` components `R_{ijlm}` of `\eqref{prm}`. -/
def prmRiemannEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  prmRiemannBasic w z i j l m - prmRiemannBasic w z j i l m -
    prmRiemannBasic w z i j m l + prmRiemannBasic w z j i m l

theorem prmRiemannEntry_def (z : Coord4) (i j l m : Fin 4) :
    prmRiemannEntry w z i j l m =
      prmRiemannBasic w z i j l m - prmRiemannBasic w z j i l m -
        prmRiemannBasic w z i j m l + prmRiemannBasic w z j i m l := by rfl

private theorem prmRiemannBasic_swap_pairs (z : Coord4) (a b c d : Fin 4) :
    prmRiemannBasic w z a b c d = prmRiemannBasic w z c d a b := by
  by_cases h : a = 0 ∧ c = 0
  · rcases h with ⟨rfl, rfl⟩
    simp only [prmRiemannBasic, and_self, ↓reduceIte]
    fin_cases b <;> fin_cases d <;> rfl
  · have h' : ¬(c = 0 ∧ a = 0) := fun ⟨hc, ha⟩ ↦ h ⟨ha, hc⟩
    simp [prmRiemannBasic, h, h']

private theorem prmRiemannEntry_antisymm_first (z : Coord4) (i j l m : Fin 4) :
    prmRiemannEntry w z i j l m = -prmRiemannEntry w z j i l m := by
  dsimp [prmRiemannEntry]; ring

private theorem prmRiemannEntry_antisymm_last (z : Coord4) (i j l m : Fin 4) :
    prmRiemannEntry w z i j l m = -prmRiemannEntry w z i j m l := by
  dsimp [prmRiemannEntry]; ring

private theorem prmRiemannEntry_swap_pairs (z : Coord4) (i j l m : Fin 4) :
    prmRiemannEntry w z i j l m = prmRiemannEntry w z l m i j := by
  dsimp [prmRiemannEntry]
  rw [prmRiemannBasic_swap_pairs w z i j l m, prmRiemannBasic_swap_pairs w z j i l m,
    prmRiemannBasic_swap_pairs w z i j m l, prmRiemannBasic_swap_pairs w z j i m l]
  ring

private theorem eq_of_riemann_symm_prm {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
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
  · subst h1
    have hF0 : F i i l m = 0 := by linarith [hF1 i i l m]
    have hG0 : G i i l m = 0 := by linarith [hG1 i i l m]
    linarith
  by_cases h2 : l = m
  · subst h2
    have hF0 : F i j l l = 0 := by linarith [hF2 i j l l]
    have hG0 : G i j l l = 0 := by linarith [hG2 i j l l]
    linarith
  rcases lt_or_gt_of_ne h1 with hij | hji <;> rcases lt_or_gt_of_ne h2 with hlm | hml
  · exact hlt i j l m hij hlm
  · rw [hF2, hG2, hlt i j m l hij hml]
  · rw [hF1, hG1, hlt j i l m hji hlm]
  · rw [hF1, hG1, hF2, hG2, hlt j i m l hji hml]

private theorem prmBaseFun_pd_f (z : halfSpace4) (s : Fin 4) :
    partialDeriv s (prmBaseFun w hw_smooth hw_indep_r p hp).f z.1 = 0 :=
  partialDeriv_f_eq_zero_of_const _ (-(p ^ 2)⁻¹) (fun _ _ ↦ rfl) s z.2

private theorem prmBaseFun_pdd_f (z : halfSpace4) (s t : Fin 4) :
    partialDeriv s (partialDeriv t (prmBaseFun w hw_smooth hw_indep_r p hp).f) z.1 = 0 :=
  partialDeriv_ddf_eq_zero_of_const _ (-(p ^ 2)⁻¹) (fun _ _ ↦ rfl) s t z.2

/-- Complete Riemann curvature `(0, 4)` table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, line 264). -/
theorem riemannTensor04_prmMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmRiemannEntry w z.1 i j l m := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  let P := prmBaseFun w hw_smooth hw_indep_r p hp
  have hf_pd : ∀ s : Fin 4, partialDeriv s P.f z.1 = 0 :=
    fun s ↦ prmBaseFun_pd_f w hw_smooth hw_indep_r p hp z s
  have hf_pdd : ∀ s t : Fin 4, partialDeriv s (partialDeriv t P.f) z.1 = 0 :=
    fun s t ↦ prmBaseFun_pdd_f w hw_smooth hw_indep_r p hp z s t
  rw [prmMetric, riemannTensor04_gprmMetric_eq]
  refine eq_of_riemann_symm_prm
    (gprmRiemannCoord_antisymm_first P (-(p ^ 2)) (-2) z.1)
    (gprmRiemannCoord_antisymm_last P (-(p ^ 2)) (-2) z.1)
    (gprmRiemannCoord_swap_pairs P (-(p ^ 2)) (-2) z.1)
    (prmRiemannEntry_antisymm_first w z.1)
    (prmRiemannEntry_antisymm_last w z.1)
    (prmRiemannEntry_swap_pairs w z.1) ?_ i j l m
  intro a b c d hab hcd hord
  rw [gprmRiemannCoord_eq_ordered P (-(p ^ 2)) (-2) z.1 hab hcd hord]
  simp only [gprmRiemannOrdered_def, gprmR0101_def, gprmR0102_def, gprmR0202_def, gprmR0203_def,
    gprmR0212_def, gprmR0213_def, gprmR0223_def, gprmR0303_def, gprmR0313_def, gprmR0323_def,
    gprmR2323_def]
  simp_rw [hf_pd, hf_pdd]
  simp only [P, prmBaseFun, prmRiemannEntry_def, prmRiemannBasic_def, pd_cons, pd_nil]
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  all_goals fin_cases c <;> fin_cases d <;> try exact absurd hcd (by decide)
  all_goals try exact absurd hord (by decide)
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte]
  all_goals field_simp [hx0, hp]
  all_goals ring

/-- Explicit Ricci `(0, 2)` components `S_{ij}` of `\eqref{prm}`. -/
def prmRicciEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then -(p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) * z 2 / 2) else 0

theorem prmRicciEntry_def (z : Coord4) (i j : Fin 4) :
    prmRicciEntry w p z i j =
      if i = 0 ∧ j = 0 then -(p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) * z 2 / 2) else 0 := by rfl

/-- Complete Ricci `(0, 2)` tensor table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, line 265). -/
theorem ricciTensor02_prmMetric_eq (z : halfSpace4) (i j : Fin 4) :
    ricciTensor02 (prmMetric w hw_smooth hw_indep_r p hp) z (coordField4 i z) (coordField4 j z) =
      prmRicciEntry w p z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric, ricciTensor02_gprmMetric_eq]
  simp only [gprmRicciCoord_def, gprmS00_def, gprmS01_def, gprmS02_def, gprmS22_def, gprmS23_def,
    gprmS33_def]
  simp_rw [prmBaseFun_pd_f w hw_smooth hw_indep_r p hp z,
    prmBaseFun_pdd_f w hw_smooth hw_indep_r p hp z]
  simp only [prmRicciEntry, prmBaseFun, pd_cons, pd_nil]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] <;>
    (field_simp [hx0, hp]; ring)

/-- The scalar curvature of the pure radiation metric `\eqref{prm}` vanishes identically
(`main.tex`, Section 3, line 265). -/
theorem scalarCurv_prmMetric_eq_zero (z : halfSpace4) :
    scalarCurv (prmMetric w hw_smooth hw_indep_r p hp) z = 0 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [prmMetric, scalarCurv_gprmMetric, gprmKappa_def]
  simp_rw [prmBaseFun_pd_f w hw_smooth hw_indep_r p hp z,
    prmBaseFun_pdd_f w hw_smooth hw_indep_r p hp z]
  simp only [prmBaseFun]
  field_simp [hx0, hp]; ring

/-- Helper summand for Weyl conformal curvature `(0, 4)` components `C_{ijlm}` of `\eqref{prm}`. -/
def prmWeylBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -(z 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4)
    | 2, 3 | 3, 2 => -(z 2 * pd [2, 3] w z / 2)
    | 3, 3 => z 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4
    | _, _ => 0
  else 0

theorem prmWeylBasic_def (z : Coord4) (i j l m : Fin 4) :
    prmWeylBasic w z i j l m =
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => -(z 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4)
        | 2, 3 | 3, 2 => -(z 2 * pd [2, 3] w z / 2)
        | 3, 3 => z 2 * (pd [2, 2] w z - pd [3, 3] w z) / 4
        | _, _ => 0
      else 0 := by rfl

/-- Explicit Weyl conformal curvature `(0, 4)` components `C_{ijlm}` of `\eqref{prm}`. -/
def prmWeylEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  prmWeylBasic w z i j l m - prmWeylBasic w z j i l m -
    prmWeylBasic w z i j m l + prmWeylBasic w z j i m l

theorem prmWeylEntry_def (z : Coord4) (i j l m : Fin 4) :
    prmWeylEntry w z i j l m =
      prmWeylBasic w z i j l m - prmWeylBasic w z j i l m -
        prmWeylBasic w z i j m l + prmWeylBasic w z j i m l := by rfl

/-- Complete Weyl conformal curvature `(0, 4)` table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, line 266). -/
theorem conformalCurvature04_prmMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmWeylEntry w z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hmain : ∀ a b c d : Fin 4, a < b → c < d →
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        prmWeylEntry w z.1 a b c d := by
    intro a b c d hab hcd
    simp only [conformalCurvature04_apply, scalarCurv_prmMetric_eq_zero, hdim, zero_div, zero_mul,
      add_zero, LinearMap.BilinForm.kulkarniNomizu_apply, ContinuousLinearMap.toBilinForm_apply,
      riemannTensor04_prmMetric_eq, ricciTensor02_prmMetric_eq, prmMetric_coordField4]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals fin_cases c <;> fin_cases d <;> try exact absurd hcd (by decide)
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmRiemannEntry, prmRiemannBasic,
        prmRicciEntry, prmWeylEntry, prmWeylBasic, prmMetricEntry, Fin.reduceEq, and_self,
        and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero, zero_sub]
    all_goals field_simp [hp]
    all_goals ring
  have hlt : ∀ a b c d : Fin 4, a < b →
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        prmWeylEntry w z.1 a b c d := by
    intro a b c d hab
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hmain a b c d hab hcd
    · have h1 := conformalCurvature04_antisymm_last (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 c z)
      dsimp [prmWeylEntry]; linarith
    · rw [conformalCurvature04_antisymm_last, hmain a b d c hab hdc]; dsimp [prmWeylEntry]; ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j l m hij
  · have h1 := conformalCurvature04_antisymm_first (prmMetric w hw_smooth hw_indep_r p hp) z
      (coordField4 i z) (coordField4 i z) (coordField4 l z) (coordField4 m z)
    dsimp [prmWeylEntry]; linarith
  · rw [conformalCurvature04_antisymm_first, hlt j i l m hji]; dsimp [prmWeylEntry]; ring

/-- The concircular curvature tensor of `\eqref{prm}` equals its Riemann curvature tensor. -/
theorem concircularCurvature04_prmMetric (z : halfSpace4) :
    concircularCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z =
      riemannTensor04 (prmMetric w hw_smooth hw_indep_r p hp) z :=
  concircularCurvature04_eq_riemann_of_scalarCurv_eq_zero _
    (scalarCurv_prmMetric_eq_zero w hw_smooth hw_indep_r p hp z)

/-- The conharmonic curvature tensor of `\eqref{prm}` equals its Weyl conformal curvature tensor.
-/
theorem conharmonicCurvature04_prmMetric (z : halfSpace4) :
    conharmonicCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z =
      conformalCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z :=
  (conformalCurvature04_eq_conharmonic_of_scalarCurv_eq_zero _
    (scalarCurv_prmMetric_eq_zero w hw_smooth hw_indep_r p hp z)).symm

/-- Helper summand for projective curvature `(0, 4)` components `P_{ijlm}` of `\eqref{prm}`. -/
def prmProjectiveBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 then
    match j, l, m with
    | 1, 0, 0 => -(p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) * z 2 / 6)
    | 2, 0, 0 => p ^ 2 * z 1 * (pd [2, 2] w z + pd [3, 3] w z) / 3
    | 2, 0, 2 => -(z 2 * (2 * pd [2, 2] w z - pd [3, 3] w z) / 6)
    | 2, 2, 0 => z 2 * pd [2, 2] w z / 2
    | 2, 0, 3 | 3, 0, 2 => -(z 2 * pd [2, 3] w z / 2)
    | 2, 3, 0 | 3, 2, 0 => z 2 * pd [2, 3] w z / 2
    | 3, 0, 3 => z 2 * (pd [2, 2] w z - 2 * pd [3, 3] w z) / 6
    | 3, 3, 0 => z 2 * pd [3, 3] w z / 2
    | _, _, _ => 0
  else 0

theorem prmProjectiveBasic_def (z : Coord4) (i j l m : Fin 4) :
    prmProjectiveBasic w p z i j l m =
      if i = 0 then
        match j, l, m with
        | 1, 0, 0 => -(p ^ 2 * (pd [2, 2] w z + pd [3, 3] w z) * z 2 / 6)
        | 2, 0, 0 => p ^ 2 * z 1 * (pd [2, 2] w z + pd [3, 3] w z) / 3
        | 2, 0, 2 => -(z 2 * (2 * pd [2, 2] w z - pd [3, 3] w z) / 6)
        | 2, 2, 0 => z 2 * pd [2, 2] w z / 2
        | 2, 0, 3 | 3, 0, 2 => -(z 2 * pd [2, 3] w z / 2)
        | 2, 3, 0 | 3, 2, 0 => z 2 * pd [2, 3] w z / 2
        | 3, 0, 3 => z 2 * (pd [2, 2] w z - 2 * pd [3, 3] w z) / 6
        | 3, 3, 0 => z 2 * pd [3, 3] w z / 2
        | _, _, _ => 0
      else 0 := by rfl

/-- Explicit projective curvature `(0, 4)` components `P_{ijlm}` of `\eqref{prm}`. -/
def prmProjectiveEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  prmProjectiveBasic w p z i j l m - prmProjectiveBasic w p z j i l m

theorem prmProjectiveEntry_def (z : Coord4) (i j l m : Fin 4) :
    prmProjectiveEntry w p z i j l m =
      prmProjectiveBasic w p z i j l m - prmProjectiveBasic w p z j i l m := by rfl

/-- Complete projective curvature `(0, 4)` table for the pure radiation metric `\eqref{prm}`
(`main.tex`, Section 3, lines 268–270). -/
theorem projectiveCurvature04_prmMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      prmProjectiveEntry w p z.1 i j l m := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hlt : ∀ a b c d : Fin 4, a < b →
      projectiveCurvature04 (prmMetric w hw_smooth hw_indep_r p hp) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        prmProjectiveEntry w p z.1 a b c d := by
    intro a b c d hab
    simp only [projectiveCurvature04_apply, hdim, riemannTensor04_prmMetric_eq,
      ricciTensor02_prmMetric_eq, prmMetric_coordField4]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals
      fin_cases c <;> fin_cases d <;> dsimp only <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, prmRiemannEntry, prmRiemannBasic,
          prmRicciEntry, prmProjectiveEntry, prmProjectiveBasic, prmMetricEntry, Fin.reduceEq,
          and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero,
          zero_sub] <;>
        (field_simp [hx0, hp]; first | done | ring)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j l m hij
  · have h1 := projectiveCurvature04_antisymm_first (prmMetric w hw_smooth hw_indep_r p hp) z
      (coordField4 i z) (coordField4 i z) (coordField4 l z) (coordField4 m z)
    dsimp [prmProjectiveEntry]; linarith
  · rw [projectiveCurvature04_antisymm_first, hlt j i l m hji]; dsimp [prmProjectiveEntry]; ring

/-- Complete energy-momentum tensor table for `\eqref{prm}` (`T₀₀ = -c⁴ p² x (w₃₃ + w₄₄) / (16 π G)`
and `0` elsewhere; corrects the extraneous `x²` denominator factor in `main.tex`, line 294). -/
theorem energyMomentumTensor_prmMetric_eq (c G_grav : ℝ) (z : halfSpace4) (i j : Fin 4) :
    energyMomentumTensor (prmMetric w hw_smooth hw_indep_r p hp) c G_grav z
        (coordField4 i z) (coordField4 j z) =
      if i = 0 ∧ j = 0 then
        -(c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1)) / (16 * Real.pi * G_grav)
      else 0 := by
  simp only [energyMomentumTensor_apply, scalarCurv_prmMetric_eq_zero, ricciTensor02_prmMetric_eq,
    zero_div, zero_mul, sub_zero]
  fin_cases i <;> fin_cases j <;> simp [prmRicciEntry]; ring

/-- The pure radiation metric `\eqref{prm}` represents a pure radiation field with null 1-form
`η = du = coordOneForm4 0` (`main.tex`, Section 3, line 295). -/
theorem representsPureRadiation_prmMetric (c G_grav : ℝ) :
    RepresentsPureRadiation (prmMetric w hw_smooth hw_indep_r p hp) c G_grav := by
  rw [representsPureRadiation_def]
  refine ⟨fun z ↦ -(c ^ 4 * p ^ 2 * z.1 2 * (pd [2, 2] w z.1 + pd [3, 3] w z.1)) /
      (16 * Real.pi * G_grav),
    fun z ↦ coordOneForm4 0 z,
    fun z ↦ gprm_du_isNullOneForm (prmBaseFun w hw_smooth hw_indep_r p hp) (-(p ^ 2)) (-2) z,
    fun z ↦ ?_⟩
  ext u v
  rw [tangent_eq_sum_coordField4 z u, tangent_eq_sum_coordField4 z v]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply,
    map_sum, map_smul, LinearMap.sum_apply, energyMomentumTensor_prmMetric_eq, coordOneForm4_basis]
  simp [Fin.sum_univ_four]

end PrmComponents

end Papers.arxiv_1703_10734
