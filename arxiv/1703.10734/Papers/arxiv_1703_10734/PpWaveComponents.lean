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

public import Papers.arxiv_1703_10734.PureRadiationCurvature

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1703_10734.PureRadiationType

/-!
# Metric, Curvature, and Covariant Derivative Tables for the pp-Wave Metric

Derives the complete closed-form coordinate component tables of the pp-wave metric `\eqref{ppwm}`
(`ppWaveMetric h hh_smooth hh_indep_r`, specialized from `gprmMetric` via `ppWaveBaseFun` with
`w = h / x`, `f = 1`, `a = b = 0`):
* inverse metric `g^{ij}` (`ppWaveInvEntry`) and Christoffel symbols `Γ^k_{ij}`
  (`ppWaveChristoffelEntry`);
* Riemann curvature `R` (`ppWaveRiemannEntry`), Ricci tensor `S` (`ppWaveRicciEntry`), vanishing
  scalar curvature `κ = 0`, Weyl conformal curvature `C` (`ppWaveWeylEntry`), concircular
  curvature `W = R`, conharmonic curvature `K = C`, projective curvature `P`
  (`ppWaveProjectiveEntry`), and zero-cosmological-constant energy-momentum tensor `T`;
* null and covariantly constant 1-form `du` (`covDeriv01_ppWave_du_eq_zero`, generalized pp-wave
  characterization `representsGeneralizedPpWave_ppWaveMetric`);
* covariant derivatives `∇R`, `∇S`, `∇C`, `∇P`, and `∇T` (`covDeriv04_ppWave_riemann_eq`,
  `covDeriv02_ppWave_ricci_eq`, `covDeriv04_ppWave_conformal_eq`,
  `covDeriv04_ppWave_projective_eq`, `covDeriv02_ppWave_energyMomentum_eq`).

## Main declarations

* `Papers.«arxiv-1703.10734».ppWave_contDiffOn_pd_h`,
  `Papers.«arxiv-1703.10734».ppWave_differentiableAt_pd_h`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_r`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_indep_r`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_comm`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_comm12`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_comm23`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_r_last`,
  `Papers.«arxiv-1703.10734».ppWave_pd_h_symm_table`
* `Papers.«arxiv-1703.10734».ppWaveInvEntry`,
  `Papers.«arxiv-1703.10734».gprmInv_ppWave_eq`,
  `Papers.«arxiv-1703.10734».ppWaveChristoffelEntry`,
  `Papers.«arxiv-1703.10734».gprmChristoffelCoeff_ppWave_eq`
* `Papers.«arxiv-1703.10734».ppWaveRiemannEntry`,
  `Papers.«arxiv-1703.10734».riemannTensor04_ppWaveMetric_eq`,
  `Papers.«arxiv-1703.10734».ppWaveRicciEntry`,
  `Papers.«arxiv-1703.10734».ricciTensor02_ppWaveMetric_eq`,
  `Papers.«arxiv-1703.10734».ricciTensor02_ppWaveMetric_eq_smul_du`,
  `Papers.«arxiv-1703.10734».ricciTensor02_ppWaveMetric_eq_zero_iff`,
  `Papers.«arxiv-1703.10734».scalarCurv_ppWaveMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».ppWaveWeylEntry`,
  `Papers.«arxiv-1703.10734».conformalCurvature04_ppWaveMetric_eq`,
  `Papers.«arxiv-1703.10734».concircularCurvature04_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».conharmonicCurvature04_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».ppWaveProjectiveEntry`,
  `Papers.«arxiv-1703.10734».projectiveCurvature04_ppWaveMetric_eq`
* `Papers.«arxiv-1703.10734».energyMomentumTensor_ppWaveMetric_eq`,
  `Papers.«arxiv-1703.10734».representsPureRadiation_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».isNullOneForm_ppWave_du`,
  `Papers.«arxiv-1703.10734».covDeriv01_ppWave_du_eq_zero`,
  `Papers.«arxiv-1703.10734».representsGeneralizedPpWave_ppWaveMetric`
* `Papers.«arxiv-1703.10734».ppWaveNablaREntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_ppWave_riemann_eq`,
  `Papers.«arxiv-1703.10734».ppWaveNablaSEntry`,
  `Papers.«arxiv-1703.10734».covDeriv02_ppWave_ricci_eq`,
  `Papers.«arxiv-1703.10734».ppWaveNablaCEntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_ppWave_conformal_eq`,
  `Papers.«arxiv-1703.10734».ppWaveNablaPEntry`,
  `Papers.«arxiv-1703.10734».covDeriv04_ppWave_projective_eq`,
  `Papers.«arxiv-1703.10734».ppWaveNablaTEntry`,
  `Papers.«arxiv-1703.10734».covDeriv02_ppWave_energyMomentum_eq`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 1 (`\label{intro}`, lines 105–108): `\eqref{ppwm}`.
* Section 4 (`\label{gen}`, lines 497–500 and lines 563–588): generalized pp-wave
  characterization and comparison between `prmMetric` and `ppWaveMetric`.

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

section PpWaveTables

variable (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
  (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)

/-! ### 1. Partial Derivative Calculus for `h` and `ppWaveBaseFun` -/

private def ppWaveHBaseFun : PrmBaseFun where
  w := h
  f := fun _ ↦ 1
  hw_smooth := hh_smooth
  hf_smooth := contDiffOn_const
  hw_indep_r := hh_indep_r
  hf_indep_ur := fun _ _ _ _ ↦ rfl
  hf_ne_zero := fun _ _ ↦ one_ne_zero

section
include hh_smooth hh_indep_r

theorem ppWave_contDiffOn_pd_h (is : List (Fin 4)) :
    ContDiffOn ℝ ∞ (pd is h) halfSpace4 :=
  (ppWaveHBaseFun h hh_smooth hh_indep_r).contDiffOn_pd_w is

theorem ppWave_differentiableAt_pd_h (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4) :
    DifferentiableAt ℝ (pd is h) z :=
  (ppWaveHBaseFun h hh_smooth hh_indep_r).differentiableAt_pd_w is hz

theorem ppWave_pd_h_r (is : List (Fin 4)) (z : Coord4) :
    partialDeriv 1 (pd is h) z = 0 :=
  (ppWaveHBaseFun h hh_smooth hh_indep_r).pd_w_r is z

theorem ppWave_pd_h_indep_r (is : List (Fin 4)) (z₁ z₂ : Coord4)
    (h0 : z₁ 0 = z₂ 0) (h2 : z₁ 2 = z₂ 2) (h3 : z₁ 3 = z₂ 3) :
    pd is h z₁ = pd is h z₂ :=
  (ppWaveHBaseFun h hh_smooth hh_indep_r).pd_w_indep_r is z₁ z₂ h0 h2 h3

theorem ppWave_pd_h_comm (a b : Fin 4) (is : List (Fin 4)) {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv a (partialDeriv b (pd is h)) z =
      partialDeriv b (partialDeriv a (pd is h)) z :=
  (ppWaveHBaseFun h hh_smooth hh_indep_r).pd_w_comm a b is hz

theorem ppWave_pd_h_comm23 (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] h z = pd [a, c, b] h z := by
  have hc := ppWave_pd_h_comm h hh_smooth hh_indep_r c b [a] hz
  have hs : pd [a] h = partialDeriv a h := funext fun y ↦ by simp [pd_cons, pd_nil]
  rw [hs] at hc
  simpa only [pd_cons, pd_nil] using hc

theorem ppWave_pd_h_comm12 (a b c : Fin 4) {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [a, b, c] h z = pd [b, a, c] h z := by
  have h0 : pd [] h = h := funext (pd_nil h)
  have heq : ∀ y ∈ halfSpace4, pd [a, b] h y = pd [b, a] h y := fun y hy ↦ by
    have hc := ppWave_pd_h_comm h hh_smooth hh_indep_r b a [] hy
    rw [h0] at hc
    simpa only [pd_cons, pd_nil] using hc
  have hd := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [a, b] hz
  have hc := partialDeriv_congr_on hz hd heq c
  rw [partialDeriv_pd, partialDeriv_pd] at hc
  simpa only [List.cons_append, List.nil_append] using hc

theorem ppWave_pd_h_r_last (a b : Fin 4) (z : Coord4) :
    pd [a, b, 1] h z = 0 := by
  simpa only [partialDeriv_pd, List.cons_append, List.nil_append] using
    ppWave_pd_h_r h hh_smooth hh_indep_r [a, b] z

end

include hh_smooth hh_indep_r in
theorem ppWave_pd_h_symm_table {z : Coord4} (hz : z ∈ halfSpace4) :
    pd [3, 2] h z = pd [2, 3] h z ∧
    pd [2, 2, 0] h z = pd [0, 2, 2] h z ∧
    pd [2, 3, 0] h z = pd [0, 2, 3] h z ∧
    pd [3, 2, 0] h z = pd [0, 2, 3] h z ∧
    pd [3, 3, 0] h z = pd [0, 3, 3] h z ∧
    pd [2, 3, 2] h z = pd [2, 2, 3] h z ∧
    pd [3, 2, 2] h z = pd [2, 2, 3] h z ∧
    pd [3, 2, 3] h z = pd [2, 3, 3] h z ∧
    pd [3, 3, 2] h z = pd [2, 3, 3] h z ∧
    pd [2, 2, 1] h z = 0 ∧ pd [2, 3, 1] h z = 0 ∧
    pd [3, 2, 1] h z = 0 ∧ pd [3, 3, 1] h z = 0 := by
  have h32 : pd [3, 2] h z = pd [2, 3] h z := by
    have hc := ppWave_pd_h_comm h hh_smooth hh_indep_r 2 3 [] hz
    have h0 : pd [] h = h := funext (pd_nil h)
    rw [h0] at hc
    simpa only [pd_cons, pd_nil] using hc
  refine ⟨h32, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ppWave_pd_h_comm23 h hh_smooth hh_indep_r 2 2 0 hz,
      ppWave_pd_h_comm12 h hh_smooth hh_indep_r 2 0 2 hz]
  · rw [ppWave_pd_h_comm23 h hh_smooth hh_indep_r 2 3 0 hz,
      ppWave_pd_h_comm12 h hh_smooth hh_indep_r 2 0 3 hz]
  · rw [ppWave_pd_h_comm12 h hh_smooth hh_indep_r 3 2 0 hz,
      ppWave_pd_h_comm23 h hh_smooth hh_indep_r 2 3 0 hz,
      ppWave_pd_h_comm12 h hh_smooth hh_indep_r 2 0 3 hz]
  · rw [ppWave_pd_h_comm23 h hh_smooth hh_indep_r 3 3 0 hz,
      ppWave_pd_h_comm12 h hh_smooth hh_indep_r 3 0 3 hz]
  · exact ppWave_pd_h_comm23 h hh_smooth hh_indep_r 2 3 2 hz
  · rw [ppWave_pd_h_comm12 h hh_smooth hh_indep_r 3 2 2 hz,
      ppWave_pd_h_comm23 h hh_smooth hh_indep_r 2 3 2 hz]
  · exact ppWave_pd_h_comm12 h hh_smooth hh_indep_r 3 2 3 hz
  · rw [ppWave_pd_h_comm23 h hh_smooth hh_indep_r 3 3 2 hz,
      ppWave_pd_h_comm12 h hh_smooth hh_indep_r 3 2 3 hz]
  · exact ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z
  · exact ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 3 z
  · exact ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 2 z
  · exact ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z

private theorem ppWave_pd_f (z : halfSpace4) (s : Fin 4) :
    partialDeriv s (ppWaveBaseFun h hh_smooth hh_indep_r).f z.1 = 0 :=
  partialDeriv_f_eq_zero_of_const _ 1
    (fun y _ ↦ congrFun (ppWaveBaseFun_f h hh_smooth hh_indep_r) y) s z.2

private theorem ppWave_pdd_f (z : halfSpace4) (s t : Fin 4) :
    partialDeriv s (partialDeriv t (ppWaveBaseFun h hh_smooth hh_indep_r).f) z.1 = 0 :=
  partialDeriv_ddf_eq_zero_of_const _ 1
    (fun y _ ↦ congrFun (ppWaveBaseFun_f h hh_smooth hh_indep_r) y) s t z.2

include hh_smooth hh_indep_r in
private theorem ppWave_pd_w_eq {z : Coord4} (hz : z ∈ halfSpace4) (s : Fin 4) :
    partialDeriv s (ppWaveBaseFun h hh_smooth hh_indep_r).w z =
      match s with
      | 0 => pd [0] h z / z 2
      | 1 => 0
      | 2 => (pd [2] h z * z 2 - h z) / z 2 ^ 2
      | 3 => pd [3] h z / z 2 := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have h0 : pd [] h = h := funext (pd_nil h)
  have hdh : DifferentiableAt ℝ h z := by
    have hd := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [] hz
    rwa [h0] at hd
  have h1 : partialDeriv 1 h z = 0 := by
    have hpd := ppWave_pd_h_r h hh_smooth hh_indep_r [] z
    rwa [h0] at hpd
  rw [ppWaveBaseFun_w, partialDeriv_div hdh (differentiableAt_proj 2 z) hx0 s,
    partialDeriv_proj s 2 z]
  fin_cases s
  · simp only [Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
    rw [partialDeriv_eq_pd]; field_simp [hx0]; ring
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, h1]
    field_simp [hx0]; ring
  · simp only [Fin.reduceFinMk, ↓reduceIte]
    rw [partialDeriv_eq_pd]; field_simp [hx0]
  · simp only [Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    rw [partialDeriv_eq_pd]; field_simp [hx0]; ring

include hh_smooth hh_indep_r in
private theorem ppWave_pdd_w_eq {z : Coord4} (hz : z ∈ halfSpace4) :
    partialDeriv 2 (partialDeriv 2 (ppWaveBaseFun h hh_smooth hh_indep_r).w) z =
      (z 2 ^ 2 * pd [2, 2] h z - 2 * z 2 * pd [2] h z + 2 * h z) / z 2 ^ 3 ∧
    partialDeriv 3 (partialDeriv 2 (ppWaveBaseFun h hh_smooth hh_indep_r).w) z =
      (z 2 * pd [2, 3] h z - pd [3] h z) / z 2 ^ 2 ∧
    partialDeriv 3 (partialDeriv 3 (ppWaveBaseFun h hh_smooth hh_indep_r).w) z =
      pd [3, 3] h z / z 2 := by
  let P := ppWaveBaseFun h hh_smooth hh_indep_r
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  have hx2 : z 2 ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have h0 : pd [] h = h := funext (pd_nil h)
  have hdh : DifferentiableAt ℝ h z := by
    have hd := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [] hz
    rwa [h0] at hd
  have hd2 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [2] hz
  have hd3 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [3] hz
  have hxp := differentiableAt_proj 2 z
  have hx2d := differentiableAt_pow_proj 2 2 z
  have heq2 : ∀ y ∈ halfSpace4,
      partialDeriv 2 P.w y = (pd [2] h y * y 2 - h y) / y 2 ^ 2 := fun y hy ↦ by
    simpa using ppWave_pd_w_eq h hh_smooth hh_indep_r hy 2
  have heq3 : ∀ y ∈ halfSpace4, partialDeriv 3 P.w y = pd [3] h y / y 2 := fun y hy ↦ by
    simpa using ppWave_pd_w_eq h hh_smooth hh_indep_r hy 3
  have hm2 : DifferentiableAt ℝ (fun y : Coord4 ↦ pd [2] h y * y 2) z := hd2.mul hxp
  have hd_num : DifferentiableAt ℝ (fun y : Coord4 ↦ pd [2] h y * y 2 - h y) z :=
    hm2.sub hdh
  have hd_sub2 : ∀ s : Fin 4,
      partialDeriv s (fun y : Coord4 ↦ (pd [2] h y * y 2 - h y) / y 2 ^ 2) z =
        ((pd [2, s] h z * z 2 + pd [2] h z * (if s = 2 then 1 else 0) - pd [s] h z) * z 2 ^ 2 -
          (pd [2] h z * z 2 - h z) * (2 * z 2 * (if s = 2 then 1 else 0))) /
          (z 2 ^ 2) ^ 2 := fun s ↦ by
    rw [partialDeriv_div hd_num hx2d hx2 s,
      partialDeriv_sub hm2 hdh s,
      partialDeriv_mul hd2 hxp s,
      partialDeriv_pow_two hxp s,
      partialDeriv_proj s 2 z,
      partialDeriv_pd, partialDeriv_eq_pd]
    simp only [List.cons_append, List.nil_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialDeriv_congr_on hz (differentiableAt_dw P 2 hz) heq2 2, hd_sub2 2]
    simp only [↓reduceIte, mul_one]; field_simp [hx0]; ring
  · rw [partialDeriv_congr_on hz (differentiableAt_dw P 2 hz) heq2 3, hd_sub2 3]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero]; field_simp [hx0]; ring
  · rw [partialDeriv_congr_on hz (differentiableAt_dw P 3 hz) heq3 3,
      partialDeriv_div hd3 hxp hx0 3, partialDeriv_proj 3 2 z, partialDeriv_pd]
    simp only [Fin.reduceEq, ↓reduceIte, List.cons_append, List.nil_append, mul_zero, sub_zero]
    field_simp [hx0]

/-! ### 2. Inverse Metric, Christoffel Symbols, Curvature, and Energy-Momentum Tables -/

/-- Explicit inverse metric entries `g^{ij}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveInvEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  match i, j with
  | 0, 1 | 1, 0 => 1
  | 1, 1 => -(h z)
  | 2, 2 | 3, 3 => 1
  | _, _ => 0

theorem ppWaveInvEntry_def (z : Coord4) (i j : Fin 4) :
    ppWaveInvEntry h z i j =
      match i, j with
      | 0, 1 | 1, 0 => 1
      | 1, 1 => -(h z)
      | 2, 2 | 3, 3 => 1
      | _, _ => 0 := by rfl

/-- Closed-form inverse metric table `g^{ij}` for the pp-wave metric `\eqref{ppwm}`. -/
theorem gprmInv_ppWave_eq {z : Coord4} (hz : z ∈ halfSpace4) (i j : Fin 4) :
    gprmInv (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0 z i j = ppWaveInvEntry h z i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  rw [gprmInv_eq _ _ _ hz, ppWaveBaseFun_w, ppWaveBaseFun_f]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveInvEntry] <;>
    (field_simp [hx0]; first | done | ring)

/-- Explicit Christoffel symbol entries `Γ^k_{ij}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveChristoffelEntry (z : Coord4) (k i j : Fin 4) : ℝ :=
  match k, i, j with
  | 1, 0, 0 => pd [0] h z / 2
  | 1, 0, 2 | 1, 2, 0 => pd [2] h z / 2
  | 1, 0, 3 | 1, 3, 0 => pd [3] h z / 2
  | 2, 0, 0 => -(pd [2] h z / 2)
  | 3, 0, 0 => -(pd [3] h z / 2)
  | _, _, _ => 0

theorem ppWaveChristoffelEntry_def (z : Coord4) (k i j : Fin 4) :
    ppWaveChristoffelEntry h z k i j =
      match k, i, j with
      | 1, 0, 0 => pd [0] h z / 2
      | 1, 0, 2 | 1, 2, 0 => pd [2] h z / 2
      | 1, 0, 3 | 1, 3, 0 => pd [3] h z / 2
      | 2, 0, 0 => -(pd [2] h z / 2)
      | 3, 0, 0 => -(pd [3] h z / 2)
      | _, _, _ => 0 := by rfl

private theorem ppWaveChristoffelEntry_symm (z : Coord4) (k i j : Fin 4) :
    ppWaveChristoffelEntry h z k i j = ppWaveChristoffelEntry h z k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- Complete Christoffel symbol table for the pp-wave metric `\eqref{ppwm}`. -/
theorem gprmChristoffelCoeff_ppWave_eq {z : Coord4} (hz : z ∈ halfSpace4) (k i j : Fin 4) :
    gprmChristoffelCoeff (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0 z k i j =
      ppWaveChristoffelEntry h z k i j := by
  have hx0 : z 2 ≠ 0 := ne_of_gt (mem_halfSpace4_iff.mp hz)
  let P := ppWaveBaseFun h hh_smooth hh_indep_r
  have hf_pd : ∀ s : Fin 4, partialDeriv s P.f z = 0 := fun s ↦
    partialDeriv_f_eq_zero_of_const P 1
      (fun y _ ↦ congrFun (ppWaveBaseFun_f h hh_smooth hh_indep_r) y) s hz
  have hw_pd : ∀ s : Fin 4, partialDeriv s P.w z =
      if s = 0 then pd [0] h z / z 2
      else if s = 1 then 0
      else if s = 2 then (pd [2] h z * z 2 - h z) / z 2 ^ 2
      else pd [3] h z / z 2 := fun s ↦ by
    have h1 := ppWave_pd_w_eq h hh_smooth hh_indep_r hz s
    fin_cases s <;> exact h1
  have hle : ∀ a b : Fin 4, a ≤ b →
      gprmChristoffelCoeff P 0 0 z k a b = ppWaveChristoffelEntry h z k a b := by
    intro a b hab
    rw [gprmChristoffelCoeff_eq_entry P 0 0 hz k a b]
    simp only [gprmChristoffelEntry_def]
    simp_rw [hf_pd, hw_pd]
    simp only [P, ppWaveBaseFun_w, ppWaveBaseFun_f, ppWaveChristoffelEntry_def]
    fin_cases k <;> fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
    all_goals field_simp [hx0]
    all_goals first | done | ring
  rcases le_total i j with hij | hji
  · exact hle i j hij
  · rw [gprmChristoffelCoeff_symm, hle j i hji, ppWaveChristoffelEntry_symm]

/-- Helper summand for Riemann curvature `(0, 4)` components `R_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveRiemannBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -(pd [2, 2] h z / 2)
    | 2, 3 | 3, 2 => -(pd [2, 3] h z / 2)
    | 3, 3 => -(pd [3, 3] h z / 2)
    | _, _ => 0
  else 0

theorem ppWaveRiemannBasic_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveRiemannBasic h z i j l m =
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => -(pd [2, 2] h z / 2)
        | 2, 3 | 3, 2 => -(pd [2, 3] h z / 2)
        | 3, 3 => -(pd [3, 3] h z / 2)
        | _, _ => 0
      else 0 := by rfl

/-- Explicit Riemann curvature `(0, 4)` components `R_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveRiemannEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveRiemannBasic h z i j l m - ppWaveRiemannBasic h z j i l m -
    ppWaveRiemannBasic h z i j m l + ppWaveRiemannBasic h z j i m l

theorem ppWaveRiemannEntry_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveRiemannEntry h z i j l m =
      ppWaveRiemannBasic h z i j l m - ppWaveRiemannBasic h z j i l m -
        ppWaveRiemannBasic h z i j m l + ppWaveRiemannBasic h z j i m l := by rfl

private theorem quadBasic_swap_pairs (f22 f23 f33 : Coord4 → ℝ) (z : Coord4) (a b c d : Fin 4) :
    (if a = 0 ∧ c = 0 then
      match b, d with
      | 2, 2 => f22 z
      | 2, 3 | 3, 2 => f23 z
      | 3, 3 => f33 z
      | _, _ => 0
    else 0) =
    (if c = 0 ∧ a = 0 then
      match d, b with
      | 2, 2 => f22 z
      | 2, 3 | 3, 2 => f23 z
      | 3, 3 => f33 z
      | _, _ => 0
    else 0) := by
  by_cases h0 : a = 0 ∧ c = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    fin_cases b <;> fin_cases d <;> rfl
  · have h0' : ¬(c = 0 ∧ a = 0) := fun ⟨hc, ha⟩ ↦ h0 ⟨ha, hc⟩
    simp [h0, h0']

private theorem quadEntry_zero_of (f22 f23 f33 : Coord4 → ℝ) (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) :
    let B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d ↦
      if a = 0 ∧ c = 0 then
        match b, d with
        | 2, 2 => f22 z
        | 2, 3 | 3, 2 => f23 z
        | 3, 3 => f33 z
        | _, _ => 0
      else 0
    B i j l m - B j i l m - B i j m l + B j i m l = 0 := by
  intro B
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) → B a b c d = 0 :=
    fun a b c d h' ↦ by
      have hn : ¬(a = 0 ∧ c = 0) := fun ⟨ha, hc⟩ ↦ h'.elim (fun h1 ↦ h1.1 ha) (fun h2 ↦ h2.1 hc)
      simp [B, hn]
  simp only [hb i j l m h0, hb j i l m (h0.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) Or.inr),
    hb i j m l (h0.elim Or.inl (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)),
    hb j i m l (h0.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩))]
  ring

private theorem quadEntry_zero_of_one (f22 f23 f33 : Coord4 → ℝ) (z : Coord4) {i j l m : Fin 4}
    (h1 : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) :
    let B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d ↦
      if a = 0 ∧ c = 0 then
        match b, d with
        | 2, 2 => f22 z
        | 2, 3 | 3, 2 => f23 z
        | 3, 3 => f33 z
        | _, _ => 0
      else 0
    B i j l m - B j i l m - B i j m l + B j i m l = 0 := by
  intro B
  have hb : ∀ a b c d : Fin 4, (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) → B a b c d = 0 :=
    fun a b c d h' ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first | exact absurd h' (by decide) | simp [B]
  rcases h1 with rfl | rfl | rfl | rfl <;>
    (rw [hb _ _ _ _ (by simp), hb _ _ _ _ (by simp), hb _ _ _ _ (by simp),
      hb _ _ _ _ (by simp)]; ring)

theorem ppWaveRiemannEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : ppWaveRiemannEntry h z i j l m = 0 :=
  quadEntry_zero_of (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
    (fun y ↦ -(pd [3, 3] h y / 2)) z h0

theorem ppWaveRiemannEntry_zero_of_one (z : Coord4) {i j l m : Fin 4}
    (h1 : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : ppWaveRiemannEntry h z i j l m = 0 :=
  quadEntry_zero_of_one (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
    (fun y ↦ -(pd [3, 3] h y / 2)) z h1

private theorem ppWaveRiemannEntry_antisymm_first (z : Coord4) (i j l m : Fin 4) :
    ppWaveRiemannEntry h z i j l m = -ppWaveRiemannEntry h z j i l m := by
  dsimp [ppWaveRiemannEntry]; ring

private theorem ppWaveRiemannEntry_antisymm_last (z : Coord4) (i j l m : Fin 4) :
    ppWaveRiemannEntry h z i j l m = -ppWaveRiemannEntry h z i j m l := by
  dsimp [ppWaveRiemannEntry]; ring

private theorem ppWaveRiemannEntry_swap_pairs (z : Coord4) (i j l m : Fin 4) :
    ppWaveRiemannEntry h z i j l m = ppWaveRiemannEntry h z l m i j := by
  dsimp [ppWaveRiemannEntry, ppWaveRiemannBasic]
  rw [quadBasic_swap_pairs (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
      (fun y ↦ -(pd [3, 3] h y / 2)) z i j l m,
    quadBasic_swap_pairs (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
      (fun y ↦ -(pd [3, 3] h y / 2)) z j i l m,
    quadBasic_swap_pairs (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
      (fun y ↦ -(pd [3, 3] h y / 2)) z i j m l,
    quadBasic_swap_pairs (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
      (fun y ↦ -(pd [3, 3] h y / 2)) z j i m l]
  ring

private theorem eq_of_riemann_symm_pp {F G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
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

/-- Complete Riemann curvature `(0, 4)` table for the pp-wave metric `\eqref{ppwm}`. -/
theorem riemannTensor04_ppWaveMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveRiemannEntry h z.1 i j l m := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  let P := ppWaveBaseFun h hh_smooth hh_indep_r
  have ⟨hw22, hw32, hw33⟩ := ppWave_pdd_w_eq h hh_smooth hh_indep_r z.2
  rw [ppWaveMetric_def, riemannTensor04_gprmMetric_eq]
  refine eq_of_riemann_symm_pp
    (gprmRiemannCoord_antisymm_first P 0 0 z.1)
    (gprmRiemannCoord_antisymm_last P 0 0 z.1)
    (gprmRiemannCoord_swap_pairs P 0 0 z.1)
    (ppWaveRiemannEntry_antisymm_first h z.1)
    (ppWaveRiemannEntry_antisymm_last h z.1)
    (ppWaveRiemannEntry_swap_pairs h z.1) ?_ i j l m
  intro a b c d hab hcd hord
  rw [gprmRiemannCoord_eq_ordered P 0 0 z.1 hab hcd hord]
  simp only [gprmRiemannOrdered_def, gprmR0101_def, gprmR0102_def, gprmR0202_def, gprmR0203_def,
    gprmR0212_def, gprmR0213_def, gprmR0223_def, gprmR0303_def, gprmR0313_def, gprmR0323_def,
    gprmR2323_def]
  dsimp only [P]
  simp_rw [ppWave_pd_f h hh_smooth hh_indep_r z, ppWave_pdd_f h hh_smooth hh_indep_r z,
    ppWave_pd_w_eq h hh_smooth hh_indep_r z.2, hw22, hw32, hw33, ppWaveBaseFun_w, ppWaveBaseFun_f]
  simp only [ppWaveRiemannEntry_def, ppWaveRiemannBasic_def]
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  all_goals fin_cases c <;> fin_cases d <;> try exact absurd hcd (by decide)
  all_goals try exact absurd hord (by decide)
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte]
  all_goals field_simp [hx0]
  all_goals ring

/-- Explicit Ricci `(0, 2)` components `S_{ij}` of the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveRicciEntry (z : Coord4) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then (pd [2, 2] h z + pd [3, 3] h z) / 2 else 0

theorem ppWaveRicciEntry_def (z : Coord4) (i j : Fin 4) :
    ppWaveRicciEntry h z i j =
      if i = 0 ∧ j = 0 then (pd [2, 2] h z + pd [3, 3] h z) / 2 else 0 := by rfl

/-- Complete Ricci `(0, 2)` tensor table for the pp-wave metric `\eqref{ppwm}`. -/
theorem ricciTensor02_ppWaveMetric_eq (z : halfSpace4) (i j : Fin 4) :
    ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z
        (coordField4 i z) (coordField4 j z) =
      ppWaveRicciEntry h z.1 i j := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  have ⟨hw22, _, hw33⟩ := ppWave_pdd_w_eq h hh_smooth hh_indep_r z.2
  rw [ppWaveMetric_def, ricciTensor02_gprmMetric_eq]
  simp only [gprmRicciCoord_def, gprmS00_def, gprmS01_def, gprmS02_def, gprmS22_def, gprmS23_def,
    gprmS33_def]
  simp_rw [ppWave_pd_f h hh_smooth hh_indep_r z, ppWave_pdd_f h hh_smooth hh_indep_r z,
    ppWave_pd_w_eq h hh_smooth hh_indep_r z.2, hw22, hw33, ppWaveBaseFun_w, ppWaveBaseFun_f]
  simp only [ppWaveRicciEntry_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte] <;>
    (field_simp [hx0]; ring)

/-- `S = ((h₃₃ + h₄₄) / 2) • (du ⊗ du)` on `ppWaveMetric`. -/
theorem ricciTensor02_ppWaveMetric_eq_smul_du (z : halfSpace4) :
    ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z =
      ((pd [2, 2] h z.1 + pd [3, 3] h z.1) / 2) •
        oneFormTensorProduct (coordOneForm4 0 z) (coordOneForm4 0 z) := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [ricciTensor02_ppWaveMetric_eq]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply, coordOneForm4_basis]
  fin_cases i <;> fin_cases j <;> simp [ppWaveRicciEntry_def]

/-- Vanishing of the Ricci tensor of `ppWaveMetric` at `z` in terms of `h₃₃ + h₄₄ = 0`. -/
theorem ricciTensor02_ppWaveMetric_eq_zero_iff (z : halfSpace4) :
    ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z = 0 ↔
      pd [2, 2] h z.1 + pd [3, 3] h z.1 = 0 := by
  constructor
  · intro hS
    have h00 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hS)
      (coordField4 0 z))) (coordField4 0 z)
    rw [ricciTensor02_ppWaveMetric_eq] at h00
    simp only [ppWaveRicciEntry_def, and_self, ↓reduceIte, LinearMap.zero_apply] at h00
    linarith
  · intro h0
    simp only [pd_cons, pd_nil] at h0
    apply bilinForm_eq_of_coordField4; intro i j
    rw [ricciTensor02_ppWaveMetric_eq, ppWaveRicciEntry_def]
    split_ifs with hs
    · simp [h0]
    · simp

/-- The scalar curvature of the pp-wave metric `\eqref{ppwm}` vanishes identically. -/
theorem scalarCurv_ppWaveMetric_eq_zero (z : halfSpace4) :
    scalarCurv (ppWaveMetric h hh_smooth hh_indep_r) z = 0 := by
  have hx0 : z.1 2 ≠ 0 := halfSpace4_x_ne_zero z
  rw [ppWaveMetric_def, scalarCurv_gprmMetric, gprmKappa_def]
  simp_rw [ppWave_pd_f h hh_smooth hh_indep_r z, ppWave_pdd_f h hh_smooth hh_indep_r z,
    ppWaveBaseFun_f]
  field_simp [hx0]; ring

/-- Helper summand for Weyl conformal curvature `(0, 4)` components `C_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveWeylBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -((pd [2, 2] h z - pd [3, 3] h z) / 4)
    | 2, 3 | 3, 2 => -(pd [2, 3] h z / 2)
    | 3, 3 => (pd [2, 2] h z - pd [3, 3] h z) / 4
    | _, _ => 0
  else 0

theorem ppWaveWeylBasic_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveWeylBasic h z i j l m =
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => -((pd [2, 2] h z - pd [3, 3] h z) / 4)
        | 2, 3 | 3, 2 => -(pd [2, 3] h z / 2)
        | 3, 3 => (pd [2, 2] h z - pd [3, 3] h z) / 4
        | _, _ => 0
      else 0 := by rfl

/-- Explicit Weyl conformal curvature `(0, 4)` components `C_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveWeylEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveWeylBasic h z i j l m - ppWaveWeylBasic h z j i l m -
    ppWaveWeylBasic h z i j m l + ppWaveWeylBasic h z j i m l

theorem ppWaveWeylEntry_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveWeylEntry h z i j l m =
      ppWaveWeylBasic h z i j l m - ppWaveWeylBasic h z j i l m -
        ppWaveWeylBasic h z i j m l + ppWaveWeylBasic h z j i m l := by rfl

theorem ppWaveWeylEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : ppWaveWeylEntry h z i j l m = 0 :=
  quadEntry_zero_of (fun y ↦ -((pd [2, 2] h y - pd [3, 3] h y) / 4))
    (fun y ↦ -(pd [2, 3] h y / 2)) (fun y ↦ (pd [2, 2] h y - pd [3, 3] h y) / 4) z h0

theorem ppWaveWeylEntry_zero_of_one (z : Coord4) {i j l m : Fin 4}
    (h1 : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : ppWaveWeylEntry h z i j l m = 0 :=
  quadEntry_zero_of_one (fun y ↦ -((pd [2, 2] h y - pd [3, 3] h y) / 4))
    (fun y ↦ -(pd [2, 3] h y / 2)) (fun y ↦ (pd [2, 2] h y - pd [3, 3] h y) / 4) z h1

/-- Complete Weyl conformal curvature `(0, 4)` table for the pp-wave metric `\eqref{ppwm}`. -/
theorem conformalCurvature04_ppWaveMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveWeylEntry h z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hmain : ∀ a b c d : Fin 4, a < b → c < d →
      conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        ppWaveWeylEntry h z.1 a b c d := by
    intro a b c d hab hcd
    simp only [conformalCurvature04_apply, scalarCurv_ppWaveMetric_eq_zero, hdim, zero_div,
      zero_mul, add_zero, LinearMap.BilinForm.kulkarniNomizu_apply,
      ContinuousLinearMap.toBilinForm_apply, riemannTensor04_ppWaveMetric_eq,
      ricciTensor02_ppWaveMetric_eq, ppWaveMetric_coordField4]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals fin_cases c <;> fin_cases d <;> try exact absurd hcd (by decide)
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveRiemannEntry,
        ppWaveRiemannBasic, ppWaveRicciEntry, ppWaveWeylEntry, ppWaveWeylBasic,
        ppWaveMetricEntry_def, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_zero,
        zero_mul, add_zero, sub_zero, zero_sub]
    all_goals first | done | ring
  have hlt : ∀ a b c d : Fin 4, a < b →
      conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        ppWaveWeylEntry h z.1 a b c d := by
    intro a b c d hab
    rcases lt_trichotomy c d with hcd | rfl | hdc
    · exact hmain a b c d hab hcd
    · have h1 := conformalCurvature04_antisymm_last (ppWaveMetric h hh_smooth hh_indep_r) z
        (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 c z)
      dsimp [ppWaveWeylEntry]; linarith
    · rw [conformalCurvature04_antisymm_last, hmain a b d c hab hdc]
      dsimp [ppWaveWeylEntry]; ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j l m hij
  · have h1 := conformalCurvature04_antisymm_first (ppWaveMetric h hh_smooth hh_indep_r) z
      (coordField4 i z) (coordField4 i z) (coordField4 l z) (coordField4 m z)
    dsimp [ppWaveWeylEntry]; linarith
  · rw [conformalCurvature04_antisymm_first, hlt j i l m hji]
    dsimp [ppWaveWeylEntry]; ring

/-- The concircular curvature tensor of `\eqref{ppwm}` equals its Riemann curvature tensor. -/
theorem concircularCurvature04_ppWaveMetric (z : halfSpace4) :
    concircularCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z =
      riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z :=
  concircularCurvature04_eq_riemann_of_scalarCurv_eq_zero _
    (scalarCurv_ppWaveMetric_eq_zero h hh_smooth hh_indep_r z)

/-- The conharmonic curvature tensor of `\eqref{ppwm}` equals its Weyl conformal curvature tensor.
-/
theorem conharmonicCurvature04_ppWaveMetric (z : halfSpace4) :
    conharmonicCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z =
      conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z :=
  (conformalCurvature04_eq_conharmonic_of_scalarCurv_eq_zero _
    (scalarCurv_ppWaveMetric_eq_zero h hh_smooth hh_indep_r z)).symm

/-- Helper summand for projective curvature `(0, 4)` components `P_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveProjectiveBasic (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 then
    match j, l, m with
    | 1, 0, 0 => (pd [2, 2] h z + pd [3, 3] h z) / 6
    | 2, 0, 2 => -((2 * pd [2, 2] h z - pd [3, 3] h z) / 6)
    | 2, 2, 0 => pd [2, 2] h z / 2
    | 2, 0, 3 | 3, 0, 2 => -(pd [2, 3] h z / 2)
    | 2, 3, 0 | 3, 2, 0 => pd [2, 3] h z / 2
    | 3, 0, 3 => (pd [2, 2] h z - 2 * pd [3, 3] h z) / 6
    | 3, 3, 0 => pd [3, 3] h z / 2
    | _, _, _ => 0
  else 0

theorem ppWaveProjectiveBasic_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveProjectiveBasic h z i j l m =
      if i = 0 then
        match j, l, m with
        | 1, 0, 0 => (pd [2, 2] h z + pd [3, 3] h z) / 6
        | 2, 0, 2 => -((2 * pd [2, 2] h z - pd [3, 3] h z) / 6)
        | 2, 2, 0 => pd [2, 2] h z / 2
        | 2, 0, 3 | 3, 0, 2 => -(pd [2, 3] h z / 2)
        | 2, 3, 0 | 3, 2, 0 => pd [2, 3] h z / 2
        | 3, 0, 3 => (pd [2, 2] h z - 2 * pd [3, 3] h z) / 6
        | 3, 3, 0 => pd [3, 3] h z / 2
        | _, _, _ => 0
      else 0 := by rfl

/-- Explicit projective curvature `(0, 4)` components `P_{ijlm}` of `\eqref{ppwm}`. -/
def ppWaveProjectiveEntry (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveProjectiveBasic h z i j l m - ppWaveProjectiveBasic h z j i l m

theorem ppWaveProjectiveEntry_def (z : Coord4) (i j l m : Fin 4) :
    ppWaveProjectiveEntry h z i j l m =
      ppWaveProjectiveBasic h z i j l m - ppWaveProjectiveBasic h z j i l m := by rfl

theorem ppWaveProjectiveEntry_zero_of (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : ppWaveProjectiveEntry h z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ((a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0)) →
      ppWaveProjectiveBasic h z a b c d = 0 := fun a b c d h' ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first | exact absurd h' (by decide) | simp [ppWaveProjectiveBasic_def]
  rcases h0 with ⟨hi, hj⟩ | ⟨hl, hm⟩
  · rw [ppWaveProjectiveEntry_def, hb i j l m (Or.inl ⟨hi, hj⟩), hb j i l m (Or.inl ⟨hj, hi⟩),
      sub_self]
  · rw [ppWaveProjectiveEntry_def, hb i j l m (Or.inr ⟨hl, hm⟩), hb j i l m (Or.inr ⟨hl, hm⟩),
      sub_self]

theorem ppWaveProjectiveEntry_zero_last_one (z : Coord4) {i j l m : Fin 4}
    (h1 : l = 1 ∨ m = 1) : ppWaveProjectiveEntry h z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, (c = 1 ∨ d = 1) → ppWaveProjectiveBasic h z a b c d = 0 :=
    fun a b c d h' ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first | exact absurd h' (by decide) | simp [ppWaveProjectiveBasic_def]
  rw [ppWaveProjectiveEntry_def, hb i j l m h1, hb j i l m h1, sub_zero]

/-- Complete projective curvature `(0, 4)` table for the pp-wave metric `\eqref{ppwm}`. -/
theorem projectiveCurvature04_ppWaveMetric_eq (z : halfSpace4) (i j l m : Fin 4) :
    projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveProjectiveEntry h z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hlt : ∀ a b c d : Fin 4, a < b →
      projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        ppWaveProjectiveEntry h z.1 a b c d := by
    intro a b c d hab
    simp only [projectiveCurvature04_apply, hdim, riemannTensor04_ppWaveMetric_eq,
      ricciTensor02_ppWaveMetric_eq, ppWaveMetric_coordField4]
    fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
    all_goals
      fin_cases c <;> fin_cases d <;> dsimp only
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveRiemannEntry,
        ppWaveRiemannBasic, ppWaveRicciEntry, ppWaveProjectiveEntry, ppWaveProjectiveBasic,
        ppWaveMetricEntry_def, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        mul_zero, zero_mul, add_zero, sub_zero, zero_sub]
    all_goals first | done | ring
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j l m hij
  · have h1 := projectiveCurvature04_antisymm_first (ppWaveMetric h hh_smooth hh_indep_r) z
      (coordField4 i z) (coordField4 i z) (coordField4 l z) (coordField4 m z)
    dsimp [ppWaveProjectiveEntry]; linarith
  · rw [projectiveCurvature04_antisymm_first, hlt j i l m hji]
    dsimp [ppWaveProjectiveEntry]; ring

/-- Complete energy-momentum tensor table for `\eqref{ppwm}` (`T₀₀ = c⁴ (h₃₃ + h₄₄) / (16 π G)`
and `0` elsewhere). -/
theorem energyMomentumTensor_ppWaveMetric_eq (c G_grav : ℝ) (z : halfSpace4) (i j : Fin 4) :
    energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav z
        (coordField4 i z) (coordField4 j z) =
      if i = 0 ∧ j = 0 then
        c ^ 4 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) / (16 * Real.pi * G_grav)
      else 0 := by
  simp only [energyMomentumTensor_apply, scalarCurv_ppWaveMetric_eq_zero,
    ricciTensor02_ppWaveMetric_eq, zero_div, zero_mul, sub_zero]
  fin_cases i <;> fin_cases j <;> simp [ppWaveRicciEntry]; ring

theorem isNullOneForm_ppWave_du (z : halfSpace4) :
    IsNullOneForm (ppWaveMetric h hh_smooth hh_indep_r) z (coordOneForm4 0 z) := by
  rw [ppWaveMetric_def]
  exact gprm_du_isNullOneForm (ppWaveBaseFun h hh_smooth hh_indep_r) 0 0 z

/-- The pp-wave metric `\eqref{ppwm}` represents a pure radiation field with null 1-form
`η = du = coordOneForm4 0`. -/
theorem representsPureRadiation_ppWaveMetric (c G_grav : ℝ) :
    RepresentsPureRadiation (ppWaveMetric h hh_smooth hh_indep_r) c G_grav := by
  rw [representsPureRadiation_def]
  refine ⟨fun z ↦ c ^ 4 * (pd [2, 2] h z.1 + pd [3, 3] h z.1) / (16 * Real.pi * G_grav),
    fun z ↦ coordOneForm4 0 z,
    fun z ↦ isNullOneForm_ppWave_du h hh_smooth hh_indep_r z,
    fun z ↦ ?_⟩
  ext u v
  rw [tangent_eq_sum_coordField4 z u, tangent_eq_sum_coordField4 z v]
  simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply,
    map_sum, map_smul, LinearMap.sum_apply, energyMomentumTensor_ppWaveMetric_eq,
    coordOneForm4_basis]
  simp [Fin.sum_univ_four]

/-- The null 1-form `η = du` of the pp-wave metric `\eqref{ppwm}` is covariantly constant
(`∇ du = 0`, Section 4 Dissimilarity 1). -/
theorem covDeriv01_ppWave_du_eq_zero (z : halfSpace4) :
    covDeriv01 (ppWaveMetric h hh_smooth hh_indep_r) (coordOneForm4 0) z = 0 := by
  ext v u
  rw [ppWaveMetric_def]
  exact covDeriv01_gprm_du_eq_zero_of_zero _ z v u

/-- The pp-wave metric `\eqref{ppwm}` represents a generalized pp-wave spacetime (admitting the
covariantly constant null vector field `∂_r = coordField4 1`). -/
theorem representsGeneralizedPpWave_ppWaveMetric :
    RepresentsGeneralizedPpWave (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [ppWaveMetric_def]
  exact representsGeneralizedPpWave_gprmMetric_of_zero (ppWaveBaseFun h hh_smooth hh_indep_r)

/-! ### 3. Covariant Derivative Tables `∇R`, `∇S`, `∇C`, `∇P`, and `∇T` -/

private theorem differentiableAt_quadBasic (f22 f23 f33 : Coord4 → ℝ) {z : Coord4}
    (hf22 : DifferentiableAt ℝ f22 z) (hf23 : DifferentiableAt ℝ f23 z)
    (hf33 : DifferentiableAt ℝ f33 z) (i j l m : Fin 4) :
    DifferentiableAt ℝ (fun y ↦
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => f22 y
        | 2, 3 | 3, 2 => f23 y
        | 3, 3 => f33 y
        | _, _ => 0
      else 0) z := by
  by_cases h0 : i = 0 ∧ l = 0
  · rcases h0 with ⟨rfl, rfl⟩
    fin_cases j <;> fin_cases m
    all_goals simp only [and_self, ↓reduceIte]
    all_goals first | exact differentiableAt_const 0 | exact hf22 | exact hf23 | exact hf33
  · simp [h0]

include hh_smooth hh_indep_r in
private theorem differentiableAt_ppWaveRiemannEntry {z : Coord4} (hz : z ∈ halfSpace4)
    (i j l m : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ ppWaveRiemannEntry h y i j l m) z := by
  have hd_half : ∀ a b : Fin 4, DifferentiableAt ℝ (fun y ↦ -(pd [a, b] h y / 2)) z :=
    fun a b ↦ (differentiableAt_div
      (ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [a, b] hz)
      (differentiableAt_const (2 : ℝ)) two_ne_zero).neg
  have hd22 := hd_half 2 2
  have hd23 := hd_half 2 3
  have hd33 := hd_half 3 3
  exact (((differentiableAt_quadBasic _ _ _ hd22 hd23 hd33 i j l m).sub
    (differentiableAt_quadBasic _ _ _ hd22 hd23 hd33 j i l m)).sub
    (differentiableAt_quadBasic _ _ _ hd22 hd23 hd33 i j m l)).add
    (differentiableAt_quadBasic _ _ _ hd22 hd23 hd33 j i m l)

include hh_smooth hh_indep_r in
private theorem differentiableAt_ppWaveRicciEntry {z : Coord4} (hz : z ∈ halfSpace4)
    (i j : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ ppWaveRicciEntry h y i j) z := by
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hfn : (fun y ↦ ppWaveRicciEntry h y 0 0) =
        fun y ↦ (pd [2, 2] h y + pd [3, 3] h y) / 2 :=
      funext fun y ↦ by simp [ppWaveRicciEntry_def]
    rw [hfn]
    exact differentiableAt_div
      ((ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [2, 2] hz).add
        (ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [3, 3] hz))
      (differentiableAt_const (2 : ℝ)) two_ne_zero
  · have hfn : (fun y ↦ ppWaveRicciEntry h y i j) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [ppWaveRicciEntry_def, h0]
    rw [hfn]; exact differentiableAt_const 0

private theorem sum_ppWaveChristoffel_pair_eq_zero (z : Coord4)
    (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hH_anti1 : ∀ a b c d, H a b c d = -H b a c d)
    (hH_zero : ∀ a b c d : Fin 4, (a ≠ 0 ∧ b ≠ 0) ∨ (c ≠ 0 ∧ d ≠ 0) → H a b c d = 0)
    (hH_one : ∀ a b c d : Fin 4, a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 → H a b c d = 0)
    (v₀ i j l m : Fin 4) :
    (∑ k : Fin 4, ppWaveChristoffelEntry h z k v₀ i * H k j l m) +
      (∑ k : Fin 4, ppWaveChristoffelEntry h z k v₀ j * H i k l m) = 0 := by
  have hk_zero : ∀ a b : Fin 4, b ≠ 0 →
      (∑ k : Fin 4, ppWaveChristoffelEntry h z k v₀ a * H k b l m) = 0 := fun a b hb ↦ by
    rw [Fin.sum_univ_four]
    have h0 : ppWaveChristoffelEntry h z 0 v₀ a = 0 := by
      fin_cases v₀ <;> fin_cases a <;> rfl
    have h1 := hH_one 1 b l m (Or.inl rfl)
    have h2 := hH_zero 2 b l m (Or.inl ⟨by decide, hb⟩)
    have h3 := hH_zero 3 b l m (Or.inl ⟨by decide, hb⟩)
    rw [h0, h1, h2, h3]; ring
  have hk_zero_a : ∀ a : Fin 4, a ≠ 0 →
      (∑ k : Fin 4, ppWaveChristoffelEntry h z k v₀ a * H 0 k l m) = 0 := fun a ha ↦ by
    rw [Fin.sum_univ_four]
    have h0 : ppWaveChristoffelEntry h z 0 v₀ a = 0 := by
      fin_cases v₀ <;> fin_cases a <;> rfl
    have h2 : ppWaveChristoffelEntry h z 2 v₀ a = 0 := by
      fin_cases v₀ <;> fin_cases a <;> first | exact absurd rfl ha | rfl
    have h3 : ppWaveChristoffelEntry h z 3 v₀ a = 0 := by
      fin_cases v₀ <;> fin_cases a <;> first | exact absurd rfl ha | rfl
    have h1 := hH_one 0 1 l m (Or.inr (Or.inl rfl))
    rw [h0, h1, h2, h3]; ring
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    simp_rw [hH_anti1 _ 0 l m, mul_neg, Finset.sum_neg_distrib]; ring
  · subst hi
    rw [hk_zero 0 j hj, hk_zero_a j hj, add_zero]
  · subst hj
    simp_rw [hH_anti1 _ 0 l m, hH_anti1 i _ l m, mul_neg, Finset.sum_neg_distrib,
      hk_zero_a i hi, hk_zero 0 i hi]; ring
  · simp_rw [hH_anti1 i _ l m, mul_neg, Finset.sum_neg_distrib, hk_zero i j hj, hk_zero j i hi]
    ring

/-- Helper summand for covariant derivative `∇R` components `R_{ijlm, v₀}` of `\eqref{ppwm}`. -/
def ppWaveNablaRBasic (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -(pd [2, 2, v₀] h z / 2)
    | 2, 3 | 3, 2 => -(pd [2, 3, v₀] h z / 2)
    | 3, 3 => -(pd [3, 3, v₀] h z / 2)
    | _, _ => 0
  else 0

/-- Explicit `∇R` component table `R_{ijlm, v₀}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveNablaREntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveNablaRBasic h v₀ z i j l m - ppWaveNablaRBasic h v₀ z j i l m -
    ppWaveNablaRBasic h v₀ z i j m l + ppWaveNablaRBasic h v₀ z j i m l

theorem ppWaveNablaREntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaREntry h v₀ z i j l m =
      ppWaveNablaRBasic h v₀ z i j l m - ppWaveNablaRBasic h v₀ z j i l m -
        ppWaveNablaRBasic h v₀ z i j m l + ppWaveNablaRBasic h v₀ z j i m l := by rfl

theorem ppWaveNablaREntry_zero_of (v₀ : Fin 4) (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : ppWaveNablaREntry h v₀ z i j l m = 0 :=
  quadEntry_zero_of (fun y ↦ -(pd [2, 2, v₀] h y / 2)) (fun y ↦ -(pd [2, 3, v₀] h y / 2))
    (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z h0

theorem ppWaveNablaREntry_zero_of_one (v₀ : Fin 4) (z : Coord4) {i j l m : Fin 4}
    (h1 : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : ppWaveNablaREntry h v₀ z i j l m = 0 :=
  quadEntry_zero_of_one (fun y ↦ -(pd [2, 2, v₀] h y / 2)) (fun y ↦ -(pd [2, 3, v₀] h y / 2))
    (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z h1

include hh_smooth hh_indep_r in
theorem ppWaveNablaREntry_v0_one (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaREntry h 1 z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ppWaveNablaRBasic h 1 z a b c d = 0 := fun a b c d ↦ by
    dsimp [ppWaveNablaRBasic]
    rw [ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z,
      ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 3 z,
      ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z]
    by_cases h0 : a = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl⟩
      fin_cases b <;> fin_cases d <;> simp
    · simp [h0]
  simp only [ppWaveNablaREntry_def, hb]
  ring

/-- Complete `∇R` covariant derivative table for the pp-wave metric `\eqref{ppwm}`. -/
theorem covDeriv04_ppWave_riemann_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (ppWaveMetric h hh_smooth hh_indep_r)
        (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveNablaREntry h v₀ z.1 i j l m := by
  rw [ppWaveMetric_def, covDeriv04_gprm_coordField4 _ _ _ _ (ppWaveRiemannEntry h)
    (fun y p₁ p₂ p₃ p₄ ↦ by
      rw [← ppWaveMetric_def]
      exact riemannTensor04_ppWaveMetric_eq h hh_smooth hh_indep_r y p₁ p₂ p₃ p₄)
    (fun p₁ p₂ p₃ p₄ ↦ differentiableAt_ppWaveRiemannEntry h hh_smooth hh_indep_r z.2
      p₁ p₂ p₃ p₄)]
  simp_rw [gprmChristoffelCoeff_ppWave_eq h hh_smooth hh_indep_r z.2]
  have h12 := sum_ppWaveChristoffel_pair_eq_zero h z.1 (ppWaveRiemannEntry h z.1)
    (ppWaveRiemannEntry_antisymm_first h z.1)
    (fun _ _ _ _ h0 ↦ ppWaveRiemannEntry_zero_of h z.1 h0)
    (fun _ _ _ _ h1 ↦ ppWaveRiemannEntry_zero_of_one h z.1 h1) v₀ i j l m
  have h34 := sum_ppWaveChristoffel_pair_eq_zero h z.1
    (fun a b c d ↦ ppWaveRiemannEntry h z.1 c d a b)
    (fun a b c d ↦ ppWaveRiemannEntry_antisymm_last h z.1 c d a b)
    (fun a b c d h0 ↦ ppWaveRiemannEntry_zero_of h z.1 h0.symm)
    (fun a b c d h1 ↦ ppWaveRiemannEntry_zero_of_one h z.1
      (by rcases h1 with rfl | rfl | rfl | rfl <;> simp)) v₀ l m i j
  have hd_half : ∀ a b : Fin 4,
      DifferentiableAt ℝ (fun y ↦ -(pd [a, b] h y / 2)) z.1 := fun a b ↦
    (differentiableAt_div (ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [a, b] z.2)
      (differentiableAt_const (2 : ℝ)) two_ne_zero).neg
  have hp_half : ∀ a b : Fin 4,
      partialDeriv v₀ (fun y ↦ -(pd [a, b] h y / 2)) z.1 = -(pd [a, b, v₀] h z.1 / 2) :=
    fun a b ↦ by
      have hm : (fun y ↦ -(pd [a, b] h y / 2)) = fun y ↦ (-(1 / 2 : ℝ)) * pd [a, b] h y :=
        funext fun y ↦ by ring
      rw [hm, partialDeriv_const_mul
        (ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [a, b] z.2), partialDeriv_pd]
      simp only [List.cons_append, List.nil_append]; ring
  have hpd_basic : ∀ a b c d : Fin 4,
      partialDeriv v₀ (fun y ↦ ppWaveRiemannBasic h y a b c d) z.1 =
        ppWaveNablaRBasic h v₀ z.1 a b c d := fun a b c d ↦ by
    by_cases h0 : a = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl⟩
      fin_cases b <;> fin_cases d <;>
        simp only [ppWaveRiemannBasic_def, ppWaveNablaRBasic, and_self, ↓reduceIte] <;>
        first
        | exact partialDeriv_const v₀ 0 z.1
        | exact hp_half 2 2
        | exact hp_half 2 3
        | exact hp_half 3 3
    · have hfn : (fun y ↦ ppWaveRiemannBasic h y a b c d) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [ppWaveRiemannBasic_def, h0]
      rw [hfn, partialDeriv_const]
      simp [ppWaveNablaRBasic, h0]
  have hpd_entry : partialDeriv v₀ (fun y ↦ ppWaveRiemannEntry h y i j l m) z.1 =
      ppWaveNablaREntry h v₀ z.1 i j l m := by
    have db : ∀ a b c d : Fin 4,
        DifferentiableAt ℝ (fun y ↦ ppWaveRiemannBasic h y a b c d) z.1 := fun a b c d ↦
      differentiableAt_quadBasic (fun y ↦ -(pd [2, 2] h y / 2)) (fun y ↦ -(pd [2, 3] h y / 2))
        (fun y ↦ -(pd [3, 3] h y / 2)) (hd_half 2 2) (hd_half 2 3) (hd_half 3 3) a b c d
    have db12 : DifferentiableAt ℝ
        (fun y ↦ ppWaveRiemannBasic h y i j l m - ppWaveRiemannBasic h y j i l m) z.1 :=
      (db i j l m).sub (db j i l m)
    have db123 : DifferentiableAt ℝ
        (fun y ↦ ppWaveRiemannBasic h y i j l m - ppWaveRiemannBasic h y j i l m -
          ppWaveRiemannBasic h y i j m l) z.1 :=
      db12.sub (db i j m l)
    have hfn : (fun y ↦ ppWaveRiemannEntry h y i j l m) = fun y ↦
        ppWaveRiemannBasic h y i j l m - ppWaveRiemannBasic h y j i l m -
          ppWaveRiemannBasic h y i j m l + ppWaveRiemannBasic h y j i m l :=
      funext fun y ↦ ppWaveRiemannEntry_def h y i j l m
    rw [hfn, partialDeriv_add db123 (db j i m l), partialDeriv_sub db12 (db i j m l),
      partialDeriv_sub (db i j l m) (db j i l m), hpd_basic, hpd_basic, hpd_basic, hpd_basic]
    rfl
  rw [hpd_entry]
  linarith

/-- Explicit `∇S` component table `S_{ij, v₀}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveNablaSEntry (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) : ℝ :=
  if i = 0 ∧ j = 0 then (pd [2, 2, v₀] h z + pd [3, 3, v₀] h z) / 2 else 0

theorem ppWaveNablaSEntry_def (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) :
    ppWaveNablaSEntry h v₀ z i j =
      if i = 0 ∧ j = 0 then (pd [2, 2, v₀] h z + pd [3, 3, v₀] h z) / 2 else 0 := by rfl

include hh_smooth hh_indep_r in
theorem ppWaveNablaSEntry_v0_one (z : Coord4) (i j : Fin 4) :
    ppWaveNablaSEntry h 1 z i j = 0 := by
  simp only [ppWaveNablaSEntry_def, ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z,
    ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z, add_zero, zero_div, ite_self]

/-- Complete `∇S` covariant derivative table for the pp-wave metric `\eqref{ppwm}`. -/
theorem covDeriv02_ppWave_ricci_eq (z : halfSpace4) (v₀ i j : Fin 4) :
    covDeriv02 (ppWaveMetric h hh_smooth hh_indep_r)
        (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) =
      ppWaveNablaSEntry h v₀ z.1 i j := by
  rw [ppWaveMetric_def, covDeriv02_gprm_coordField4 _ _ _ _ (ppWaveRicciEntry h)
    (fun y p₁ p₂ ↦ by
      rw [← ppWaveMetric_def]
      exact ricciTensor02_ppWaveMetric_eq h hh_smooth hh_indep_r y p₁ p₂)
    (fun p₁ p₂ ↦ differentiableAt_ppWaveRicciEntry h hh_smooth hh_indep_r z.2 p₁ p₂)]
  simp_rw [gprmChristoffelCoeff_ppWave_eq h hh_smooth hh_indep_r z.2]
  have hgam0 : ∀ a b : Fin 4, ppWaveChristoffelEntry h z.1 0 a b = 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> rfl
  have hsum_l : ∀ u b : Fin 4,
      ∑ k : Fin 4, ppWaveChristoffelEntry h z.1 k v₀ u * ppWaveRicciEntry h z.1 k b = 0 :=
    fun u b ↦ by
      rw [Fin.sum_univ_four]
      fin_cases b <;> simp [ppWaveRicciEntry_def, hgam0]
  have hsum_r : ∀ u a : Fin 4,
      ∑ k : Fin 4, ppWaveChristoffelEntry h z.1 k v₀ u * ppWaveRicciEntry h z.1 a k = 0 :=
    fun u a ↦ by
      rw [Fin.sum_univ_four]
      fin_cases a <;> simp [ppWaveRicciEntry_def, hgam0]
  rw [hsum_l, hsum_r, sub_zero, sub_zero]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hd22 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [2, 2] z.2
    have hd33 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [3, 3] z.2
    have hsum : DifferentiableAt ℝ (fun y : Coord4 ↦ pd [2, 2] h y + pd [3, 3] h y) z.1 :=
      hd22.add hd33
    have hfn : (fun y ↦ ppWaveRicciEntry h y 0 0) =
        fun y ↦ (1 / 2 : ℝ) * (pd [2, 2] h y + pd [3, 3] h y) :=
      funext fun y ↦ by simp [ppWaveRicciEntry_def]; ring
    rw [hfn, partialDeriv_const_mul hsum (1 / 2) v₀,
      partialDeriv_add hd22 hd33 v₀, partialDeriv_pd, partialDeriv_pd]
    simp only [ppWaveNablaSEntry_def, List.cons_append, List.nil_append, and_self, ↓reduceIte]
    ring
  · have hfn : (fun y ↦ ppWaveRicciEntry h y i j) = fun _ ↦ 0 :=
      funext fun y ↦ by simp [ppWaveRicciEntry_def, h0]
    rw [hfn, partialDeriv_const]; simp [ppWaveNablaSEntry_def, h0]

/-- Helper summand for covariant derivative `∇C` components `C_{ijlm, v₀}` of `\eqref{ppwm}`. -/
def ppWaveNablaCBasic (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  if i = 0 ∧ l = 0 then
    match j, m with
    | 2, 2 => -((pd [2, 2, v₀] h z - pd [3, 3, v₀] h z) / 4)
    | 2, 3 | 3, 2 => -(pd [2, 3, v₀] h z / 2)
    | 3, 3 => (pd [2, 2, v₀] h z - pd [3, 3, v₀] h z) / 4
    | _, _ => 0
  else 0

theorem ppWaveNablaCBasic_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaCBasic h v₀ z i j l m =
      if i = 0 ∧ l = 0 then
        match j, m with
        | 2, 2 => -((pd [2, 2, v₀] h z - pd [3, 3, v₀] h z) / 4)
        | 2, 3 | 3, 2 => -(pd [2, 3, v₀] h z / 2)
        | 3, 3 => (pd [2, 2, v₀] h z - pd [3, 3, v₀] h z) / 4
        | _, _ => 0
      else 0 := by rfl

/-- Explicit `∇C` component table `C_{ijlm, v₀}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveNablaCEntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveNablaCBasic h v₀ z i j l m - ppWaveNablaCBasic h v₀ z j i l m -
    ppWaveNablaCBasic h v₀ z i j m l + ppWaveNablaCBasic h v₀ z j i m l

theorem ppWaveNablaCEntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaCEntry h v₀ z i j l m =
      ppWaveNablaCBasic h v₀ z i j l m - ppWaveNablaCBasic h v₀ z j i l m -
        ppWaveNablaCBasic h v₀ z i j m l + ppWaveNablaCBasic h v₀ z j i m l := by rfl

theorem ppWaveNablaCEntry_zero_of (v₀ : Fin 4) (z : Coord4) {i j l m : Fin 4}
    (h0 : (i ≠ 0 ∧ j ≠ 0) ∨ (l ≠ 0 ∧ m ≠ 0)) : ppWaveNablaCEntry h v₀ z i j l m = 0 :=
  quadEntry_zero_of (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
    (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z h0

theorem ppWaveNablaCEntry_zero_of_one (v₀ : Fin 4) (z : Coord4) {i j l m : Fin 4}
    (h1 : i = 1 ∨ j = 1 ∨ l = 1 ∨ m = 1) : ppWaveNablaCEntry h v₀ z i j l m = 0 :=
  quadEntry_zero_of_one (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
    (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z h1

include hh_smooth hh_indep_r in
theorem ppWaveNablaCEntry_v0_one (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaCEntry h 1 z i j l m = 0 := by
  have hb : ∀ a b c d : Fin 4, ppWaveNablaCBasic h 1 z a b c d = 0 := fun a b c d ↦ by
    dsimp [ppWaveNablaCBasic]
    rw [ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z,
      ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 3 z,
      ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z]
    by_cases h0 : a = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl⟩
      fin_cases b <;> fin_cases d <;> simp
    · simp [h0]
  simp only [ppWaveNablaCEntry_def, hb]
  ring

/-- Complete `∇C` covariant derivative table for the pp-wave metric `\eqref{ppwm}`. -/
theorem covDeriv04_ppWave_conformal_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveNablaCEntry h v₀ z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hD : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) y a b c d =
        riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) y a b c d -
          ((1 / 2 : ℝ) * (ppWaveMetric h hh_smooth hh_indep_r y a d *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y b c) +
            (1 / 2 : ℝ) * (ppWaveMetric h hh_smooth hh_indep_r y b c *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y a d) +
            (-(1 / 2 : ℝ)) * (ppWaveMetric h hh_smooth hh_indep_r y a c *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y b d) +
            (-(1 / 2 : ℝ)) * (ppWaveMetric h hh_smooth hh_indep_r y b d *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y a c)) := by
    intro y a b c d
    simp only [conformalCurvature04_apply, scalarCurv_ppWaveMetric_eq_zero, hdim, zero_div,
      zero_mul, add_zero, LinearMap.BilinForm.kulkarniNomizu_apply,
      ContinuousLinearMap.toBilinForm_apply]
    ring
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d ↦
    ppWaveNablaREntry h v₀ z.1 a b c d -
      ((1 / 2 : ℝ) * (ppWaveMetricEntry h z.1 a d * ppWaveNablaSEntry h v₀ z.1 b c) +
        (1 / 2 : ℝ) * (ppWaveMetricEntry h z.1 b c * ppWaveNablaSEntry h v₀ z.1 a d) +
        (-(1 / 2 : ℝ)) * (ppWaveMetricEntry h z.1 a c * ppWaveNablaSEntry h v₀ z.1 b d) +
        (-(1 / 2 : ℝ)) * (ppWaveMetricEntry h z.1 b d * ppWaveNablaSEntry h v₀ z.1 a c))
  have hformula : ∀ a b c d : Fin 4,
      covDeriv04 (ppWaveMetric h hh_smooth hh_indep_r)
          (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) z (coordField4 v₀ z)
          (coordField4 a z) (coordField4 b z) (coordField4 c z) (coordField4 d z) =
        F a b c d := by
    intro a b c d
    rw [covDeriv04_of_R_sub_gS (ppWaveMetric h hh_smooth hh_indep_r)
        (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) (1 / 2) (1 / 2)
        (-(1 / 2)) (-(1 / 2)) hD (ppWaveRiemannEntry h) (ppWaveRicciEntry h)
        (riemannTensor04_ppWaveMetric_eq h hh_smooth hh_indep_r)
        (differentiableAt_ppWaveRiemannEntry h hh_smooth hh_indep_r z.2)
        (ricciTensor02_ppWaveMetric_eq h hh_smooth hh_indep_r)
        (differentiableAt_ppWaveRicciEntry h hh_smooth hh_indep_r z.2),
      covDeriv04_ppWave_riemann_eq]
    simp_rw [ppWaveMetric_coordField4, covDeriv02_ppWave_ricci_eq]
    rfl
  rw [hformula]
  have hg_symm : ∀ a b, ppWaveMetricEntry h z.1 a b = ppWaveMetricEntry h z.1 b a := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> simp [ppWaveMetricEntry_def]
  have hS_symm : ∀ a b, ppWaveNablaSEntry h v₀ z.1 a b = ppWaveNablaSEntry h v₀ z.1 b a := by
    intro a b; simp [ppWaveNablaSEntry_def, and_comm]
  refine eq_of_riemann_symm_pp (F := F) (G := ppWaveNablaCEntry h v₀ z.1)
    (fun a b c d ↦ by dsimp only [F]; rw [ppWaveNablaREntry_def, ppWaveNablaREntry_def]; ring)
    (fun a b c d ↦ by dsimp only [F]; rw [ppWaveNablaREntry_def, ppWaveNablaREntry_def]; ring)
    (fun a b c d ↦ by
      have hr : ppWaveNablaREntry h v₀ z.1 a b c d = ppWaveNablaREntry h v₀ z.1 c d a b := by
        dsimp [ppWaveNablaREntry, ppWaveNablaRBasic]
        rw [quadBasic_swap_pairs (fun y ↦ -(pd [2, 2, v₀] h y / 2))
            (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z.1 a b c d,
          quadBasic_swap_pairs (fun y ↦ -(pd [2, 2, v₀] h y / 2))
            (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z.1 b a c d,
          quadBasic_swap_pairs (fun y ↦ -(pd [2, 2, v₀] h y / 2))
            (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z.1 a b d c,
          quadBasic_swap_pairs (fun y ↦ -(pd [2, 2, v₀] h y / 2))
            (fun y ↦ -(pd [2, 3, v₀] h y / 2)) (fun y ↦ -(pd [3, 3, v₀] h y / 2)) z.1 b a d c]
        ring
      dsimp only [F]
      rw [hr, hg_symm a d, hS_symm b c, hg_symm b c, hS_symm a d, hg_symm a c, hS_symm b d,
        hg_symm b d, hS_symm a c]; ring)
    (fun a b c d ↦ by dsimp [ppWaveNablaCEntry]; ring)
    (fun a b c d ↦ by dsimp [ppWaveNablaCEntry]; ring)
    (fun a b c d ↦ by
      dsimp [ppWaveNablaCEntry, ppWaveNablaCBasic]
      rw [quadBasic_swap_pairs (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
          (fun y ↦ -(pd [2, 3, v₀] h y / 2))
          (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z.1 a b c d,
        quadBasic_swap_pairs (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
          (fun y ↦ -(pd [2, 3, v₀] h y / 2))
          (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z.1 b a c d,
        quadBasic_swap_pairs (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
          (fun y ↦ -(pd [2, 3, v₀] h y / 2))
          (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z.1 a b d c,
        quadBasic_swap_pairs (fun y ↦ -((pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4))
          (fun y ↦ -(pd [2, 3, v₀] h y / 2))
          (fun y ↦ (pd [2, 2, v₀] h y - pd [3, 3, v₀] h y) / 4) z.1 b a d c]
      ring)
    ?_ i j l m
  intro a b c d hab hcd hord
  fin_cases a <;> fin_cases b <;> try exact absurd hab (by decide)
  all_goals fin_cases c <;> fin_cases d <;> try exact absurd hcd (by decide)
  all_goals try exact absurd hord (by decide)
  all_goals
    simp only [F, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveNablaREntry, ppWaveNablaRBasic,
      ppWaveNablaSEntry, ppWaveNablaCEntry, ppWaveNablaCBasic, ppWaveMetricEntry_def, Fin.reduceEq,
      and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, sub_zero]
  all_goals first | done | ring

/-- Explicit `∇P` component table `P_{ijlm, v₀}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveNablaPEntry (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) : ℝ :=
  ppWaveNablaREntry h v₀ z i j l m -
    (1 / 3 : ℝ) * (ppWaveMetricEntry h z i m * ppWaveNablaSEntry h v₀ z j l -
      ppWaveMetricEntry h z j m * ppWaveNablaSEntry h v₀ z i l)

theorem ppWaveNablaPEntry_def (v₀ : Fin 4) (z : Coord4) (i j l m : Fin 4) :
    ppWaveNablaPEntry h v₀ z i j l m =
      ppWaveNablaREntry h v₀ z i j l m -
        (1 / 3 : ℝ) * (ppWaveMetricEntry h z i m * ppWaveNablaSEntry h v₀ z j l -
          ppWaveMetricEntry h z j m * ppWaveNablaSEntry h v₀ z i l) := by rfl

/-- Complete `∇P` covariant derivative table for the pp-wave metric `\eqref{ppwm}`. -/
theorem covDeriv04_ppWave_projective_eq (z : halfSpace4) (v₀ i j l m : Fin 4) :
    covDeriv04 (ppWaveMetric h hh_smooth hh_indep_r)
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) z (coordField4 v₀ z)
        (coordField4 i z) (coordField4 j z) (coordField4 l z) (coordField4 m z) =
      ppWaveNablaPEntry h v₀ z.1 i j l m := by
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hD : ∀ (y : halfSpace4) (a b c d : TangentSpace 𝓘(ℝ, Coord4) y),
      projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) y a b c d =
        riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) y a b c d -
          ((1 / 3 : ℝ) * (ppWaveMetric h hh_smooth hh_indep_r y a d *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y b c) +
            0 * (ppWaveMetric h hh_smooth hh_indep_r y b c *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y a d) +
            0 * (ppWaveMetric h hh_smooth hh_indep_r y a c *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y b d) +
            (-(1 / 3 : ℝ)) * (ppWaveMetric h hh_smooth hh_indep_r y b d *
              ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) y a c)) := by
    intro y a b c d
    simp only [projectiveCurvature04_apply, hdim]
    ring
  rw [covDeriv04_of_R_sub_gS (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) (1 / 3) 0 0 (-(1 / 3))
      hD (ppWaveRiemannEntry h) (ppWaveRicciEntry h)
      (riemannTensor04_ppWaveMetric_eq h hh_smooth hh_indep_r)
      (differentiableAt_ppWaveRiemannEntry h hh_smooth hh_indep_r z.2)
      (ricciTensor02_ppWaveMetric_eq h hh_smooth hh_indep_r)
      (differentiableAt_ppWaveRicciEntry h hh_smooth hh_indep_r z.2),
    covDeriv04_ppWave_riemann_eq]
  simp_rw [ppWaveMetric_coordField4, covDeriv02_ppWave_ricci_eq]
  rw [ppWaveNablaPEntry_def]
  ring

/-- Explicit `∇T` component table `T_{ij, v₀}` for the pp-wave metric `\eqref{ppwm}`. -/
def ppWaveNablaTEntry (c G_grav : ℝ) (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) : ℝ :=
  (c ^ 4 / (8 * Real.pi * G_grav)) * ppWaveNablaSEntry h v₀ z i j

theorem ppWaveNablaTEntry_def (c G_grav : ℝ) (v₀ : Fin 4) (z : Coord4) (i j : Fin 4) :
    ppWaveNablaTEntry h c G_grav v₀ z i j =
      (c ^ 4 / (8 * Real.pi * G_grav)) * ppWaveNablaSEntry h v₀ z i j := by rfl

/-- Complete `∇T` covariant derivative table for the pp-wave metric `\eqref{ppwm}`. -/
theorem covDeriv02_ppWave_energyMomentum_eq (c G_grav : ℝ) (z : halfSpace4) (v₀ i j : Fin 4) :
    covDeriv02 (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) z
        (coordField4 v₀ z) (coordField4 i z) (coordField4 j z) =
      ppWaveNablaTEntry h c G_grav v₀ z.1 i j := by
  rw [covDeriv02_energyMomentumTensor_of_scalarCurv_zero _ c G_grav
      (scalarCurv_ppWaveMetric_eq_zero h hh_smooth hh_indep_r) (ppWaveRicciEntry h)
      (ricciTensor02_ppWaveMetric_eq h hh_smooth hh_indep_r)
      (differentiableAt_ppWaveRicciEntry h hh_smooth hh_indep_r z.2),
    covDeriv02_ppWave_ricci_eq, ppWaveNablaTEntry_def]

end PpWaveTables

end Papers.arxiv_1703_10734
