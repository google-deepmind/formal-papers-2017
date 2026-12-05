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

public import Papers.arxiv_1703_10734.PpWaveCurvature

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_1703_10734.PureRadiationRecurrence

/-!
# Section 4: Ricci Simplicity, Form Recurrency, Compatibility, and `T` of `ppWaveMetric`

Proves the remaining Section 4 curvature properties of the pp-wave metric `\eqref{ppwm}`
(`ppWaveMetric`), covering Similarities 5–8 and 10–12 as well as Dissimilarities 2–3
(`main.tex` lines 563–588):
* Ricci simplicity (`S = ((h₃₃ + h₄₄) / 2) du ⊗ du`, `S ∧ S = 0`, `S² = 0`, Einstein iff `S = 0`);
* compatibility (`IsCompatible04`) of `S` for `R`, `C`, and `P`;
* Ricci 1-form recurrency with `ppWaveRicciOneForm` and conformal 2-form recurrency with
  `ppWaveConformalTwoForm`;
* unconditional Ricci recurrency (`IsRicciRecurrent`), unconditional weak Ricci symmetry
  (`IsWeaklyZSymmetric`), and weak cyclic Ricci symmetry when `h₃₃ + h₄₄` is nowhere zero;
* `P · P = -(1 / 3) Q(S, P)`;
* semisymmetry of the energy-momentum tensor `T` (`R · T = 0`) and equivalence between cyclic
  parallel and covariantly constant `T` (`∇T = 0`).

## Main declarations

* `Papers.«arxiv-1703.10734».ppWaveRicciOneForm`,
  `Papers.«arxiv-1703.10734».ppWaveConformalTwoForm`
* `Papers.«arxiv-1703.10734».kulkarniNomizu_ricci_ppWaveMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».isRicciSimple_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».isEinstein_ppWaveMetric_iff`,
  `Papers.«arxiv-1703.10734».not_isEinstein_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».tensorLevel_two_ricci_ppWaveMetric_eq_zero`,
  `Papers.«arxiv-1703.10734».isCompatible04_ppWaveMetric_ricci_riemann`,
  `Papers.«arxiv-1703.10734».isCompatible04_ppWaveMetric_ricci_conformal`,
  `Papers.«arxiv-1703.10734».isCompatible04_ppWaveMetric_ricci_projective`
* `Papers.«arxiv-1703.10734».areOneFormsRecurrentWith_ppWaveMetric_ricci`,
  `Papers.«arxiv-1703.10734».areOneFormsRecurrent_ppWaveMetric_ricci`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrentWith_ppWaveMetric_conformal`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrent_ppWaveMetric_conformal`
* `Papers.«arxiv-1703.10734».isRicciRecurrent_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».isWeaklyZSymmetric_ppWaveMetric_ricci`,
  `Papers.«arxiv-1703.10734».isWeaklyCyclicRicciSymmetric_ppWaveMetric`,
  `Papers.«arxiv-1703.10734».deszcz04_ppWave_projective_projective_eq`,
  `Papers.«arxiv-1703.10734».deszcz04_ppWave_projective_projective_ne_zero_iff`
* `Papers.«arxiv-1703.10734».isSemisymmetric02_ppWave_riemann_energyMomentum`,
  `Papers.«arxiv-1703.10734».isSymmetric02_ppWaveMetric_energyMomentum_iff`,
  `Papers.«arxiv-1703.10734».isSymmetric02_ppWaveMetric_energyMomentum_of_const`,
  `Papers.«arxiv-1703.10734».isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff`,
  `Papers.«arxiv-1703.10734».isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff_isSymmetric02`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 4 (lines 563–588).
All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TauCeti.Manifold
open TopologicalSpace (Opens)
open TopologicalSpace.Opens
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Associated 1-Forms for pp-Wave Form Recurrency and Ricci Recurrency -/

/-- Associated 1-form `∑_{v₀ ∈ {0,2,3}} ((h₃₃,v₀ + h₄₄,v₀) / (h₃₃ + h₄₄)) dx^{v₀}` for Ricci
recurrency and Ricci 1-form recurrency on `ppWaveMetric` (`main.tex` lines 574, 586). -/
def ppWaveRicciOneForm (h : Coord4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let den := pd [2, 2] h z.1 + pd [3, 3] h z.1
  ((pd [2, 2, 0] h z.1 + pd [3, 3, 0] h z.1) / den) • coordOneForm4 0 z +
    ((pd [2, 2, 2] h z.1 + pd [3, 3, 2] h z.1) / den) • coordOneForm4 2 z +
    ((pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1) / den) • coordOneForm4 3 z

theorem ppWaveRicciOneForm_def (h : Coord4 → ℝ) (z : halfSpace4) :
    ppWaveRicciOneForm h z =
      let den := pd [2, 2] h z.1 + pd [3, 3] h z.1
      ((pd [2, 2, 0] h z.1 + pd [3, 3, 0] h z.1) / den) • coordOneForm4 0 z +
        ((pd [2, 2, 2] h z.1 + pd [3, 3, 2] h z.1) / den) • coordOneForm4 2 z +
        ((pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1) / den) • coordOneForm4 3 z := by rfl

/-- Associated 1-form `Π` for conformal 2-form recurrency on `ppWaveMetric` (`main.tex` L575). -/
def ppWaveConformalTwoForm (h : Coord4 → ℝ) (z : halfSpace4) :
    TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ :=
  let a1 := pd [2, 2, 2] h z.1 + pd [2, 3, 3] h z.1
  let b1 := pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1
  let h23 := pd [2, 3] h z.1
  let d1 := pd [3, 3] h z.1 - pd [2, 2] h z.1
  let den := 4 * h23 ^ 2 + d1 ^ 2
  coordOneForm4 0 z +
    ((2 * h23 * b1 - d1 * a1) / den) • coordOneForm4 2 z +
    ((2 * h23 * a1 + d1 * b1) / den) • coordOneForm4 3 z

theorem ppWaveConformalTwoForm_def (h : Coord4 → ℝ) (z : halfSpace4) :
    ppWaveConformalTwoForm h z =
      let a1 := pd [2, 2, 2] h z.1 + pd [2, 3, 3] h z.1
      let b1 := pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1
      let h23 := pd [2, 3] h z.1
      let d1 := pd [3, 3] h z.1 - pd [2, 2] h z.1
      let den := 4 * h23 ^ 2 + d1 ^ 2
      coordOneForm4 0 z +
        ((2 * h23 * b1 - d1 * a1) / den) • coordOneForm4 2 z +
        ((2 * h23 * a1 + d1 * b1) / den) • coordOneForm4 3 z := by rfl

section PpWaveSymmetry

variable (h : Coord4 → ℝ) (hh_smooth : ContDiffOn ℝ ∞ h halfSpace4)
  (hh_indep_r : ∀ z₁ z₂ : Coord4, z₁ 0 = z₂ 0 → z₁ 2 = z₂ 2 → z₁ 3 = z₂ 3 → h z₁ = h z₂)

/-! ### 2. Ricci Simplicity, Compatibility, Form Recurrencies, and `P · P` -/

/-- `S ∧ S = 0` identically on `ppWaveMetric`. -/
theorem kulkarniNomizu_ricci_ppWaveMetric_eq_zero (z : halfSpace4) :
    LinearMap.BilinForm.kulkarniNomizu
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) = 0 := by
  apply tensor04_eq_of_coordField4; intro i j l m
  simp only [LinearMap.BilinForm.kulkarniNomizu_apply, ricciTensor02_ppWaveMetric_eq,
    LinearMap.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;> simp [ppWaveRicciEntry_def]

/-- Similarity 5 (`main.tex` line 572): `ppWaveMetric` is Ricci simple. -/
theorem isRicciSimple_ppWaveMetric :
    IsRicciSimple (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [isRicciSimple_iff]; intro z
  let S₀ : Submodule ℝ (TangentSpace 𝓘(ℝ, Coord4) z →ₗ[ℝ] ℝ) :=
    Submodule.span ℝ {coordOneForm4 0 z}
  have hle : LinearMap.range (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) ≤ S₀ := by
    rintro _ ⟨u, rfl⟩
    have hline : ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z u =
        (((pd [2, 2] h z.1 + pd [3, 3] h z.1) / 2) * coordOneForm4 0 z u) •
          coordOneForm4 0 z := by
      ext v
      rw [ricciTensor02_ppWaveMetric_eq_smul_du h hh_smooth hh_indep_r z]
      simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply]; ring
    rw [hline]
    exact Submodule.smul_mem S₀ _ (Submodule.subset_span rfl)
  exact (bilinRank_le_of_range_le hle).trans (finrank_span_singleton (coordOneForm4_ne_zero 0 z)).le

theorem isEinstein_ppWaveMetric_iff :
    IsEinstein (ppWaveMetric h hh_smooth hh_indep_r) ↔
      ∀ z : halfSpace4, ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z = 0 := by
  rw [isEinstein_iff]
  constructor
  · rintro ⟨α, hα⟩ z
    have h01 := congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe (hα z))
      (coordField4 0 z))) (coordField4 1 z)
    simp only [ricciTensor02_ppWaveMetric_eq, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, ppWaveMetric_coordField4, ppWaveRicciEntry_def,
      ppWaveMetricEntry_def, mul_one] at h01
    have hα0 : α z = 0 := by simpa using h01.symm
    rw [hα z, hα0, zero_smul]
  · intro h0; exact ⟨0, fun z ↦ by simp [h0 z]⟩

theorem not_isEinstein_ppWaveMetric
    (hz : ∃ z : halfSpace4, ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z ≠ 0) :
    ¬ IsEinstein (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [isEinstein_ppWaveMetric_iff]; push Not; exact hz

/-- `S² = 0` identically on `ppWaveMetric`. -/
theorem tensorLevel_two_ricci_ppWaveMetric_eq_zero (z : halfSpace4) :
    tensorLevel (ppWaveMetric h hh_smooth hh_indep_r) z
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) 2 = 0 := by
  apply bilinForm_eq_of_coordField4; intro i j
  rw [tensorLevel_two_apply]
  have hS : ∀ x : Fin 4, metricEndo (ppWaveMetric h hh_smooth hh_indep_r) z
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) (coordField4 x z) =
      (ppWaveRicciEntry h z.1 0 0 * (if x = 0 then (1 : ℝ) else 0)) • coordField4 1 z := fun x ↦ by
    rw [ppWaveMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← ppWaveMetric_def, ricciTensor02_ppWaveMetric_eq,
      gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
    fin_cases x <;> simp [Fin.sum_univ_four, ppWaveInvEntry_def, ppWaveRicciEntry_def]
  rw [hS i]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ricciTensor02_ppWaveMetric_eq,
    LinearMap.zero_apply]
  simp [ppWaveRicciEntry_def]

private theorem isCompatible04_ppWave_ricci_of
    (D : (z : halfSpace4) → Tensor04 (TangentSpace 𝓘(ℝ, Coord4) z))
    (hD1 : ∀ (z : halfSpace4) (a b c : TangentSpace 𝓘(ℝ, Coord4) z),
      D z a b c (coordField4 1 z) = 0) :
    IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r) D
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [isCompatible04_iff]; intro z x₁ u x₂ x₃
  have hS : ∀ v : TangentSpace 𝓘(ℝ, Coord4) z,
      metricEndo (ppWaveMetric h hh_smooth hh_indep_r) z
          (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) v =
        (ppWaveRicciEntry h z.1 0 0 * coordOneForm4 0 z v) • coordField4 1 z := by
    intro v
    conv_lhs => rw [tangent_eq_sum_coordField4 z v, map_sum]
    simp only [map_smul, ppWaveMetric_def, metricEndo_gprm_coordField4]
    simp_rw [← ppWaveMetric_def, ricciTensor02_ppWaveMetric_eq,
      gprmInv_ppWave_eq h hh_smooth hh_indep_r z.2]
    simp only [Fin.sum_univ_four, ppWaveInvEntry_def, ppWaveRicciEntry_def, Fin.reduceEq, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, zero_smul,
      smul_smul, one_mul]
    rw [mul_comm]
  rw [hS x₁, hS x₂, hS x₃, map_smul, map_smul, map_smul, hD1, hD1, hD1]; ring

/-- Similarity 6 (`main.tex` line 573): `S` is Riemann compatible on `ppWaveMetric`. -/
theorem isCompatible04_ppWaveMetric_ricci_riemann :
    IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isCompatible04_ppWave_ricci_of h hh_smooth hh_indep_r _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      riemannTensor04_ppWaveMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (ppWaveRiemannEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))))))

/-- Similarity 6 (`main.tex` line 573): `S` is conformal compatible on `ppWaveMetric`. -/
theorem isCompatible04_ppWaveMetric_ricci_conformal :
    IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isCompatible04_ppWave_ricci_of h hh_smooth hh_indep_r _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      conformalCurvature04_ppWaveMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (ppWaveWeylEntry_zero_of_one h z.1 (Or.inr (Or.inr (Or.inr rfl))))))

/-- `S` is projective compatible (`IsCompatible04`) on `ppWaveMetric`. -/
theorem isCompatible04_ppWaveMetric_ricci_projective :
    IsCompatible04 (ppWaveMetric h hh_smooth hh_indep_r)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  isCompatible04_ppWave_ricci_of h hh_smooth hh_indep_r _ fun z a b c ↦ by
    rw [tangent_eq_sum_coordField4 z a, tangent_eq_sum_coordField4 z b,
      tangent_eq_sum_coordField4 z c]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      projectiveCurvature04_ppWaveMetric_eq]
    refine Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (ppWaveProjectiveEntry_zero_last_one h z.1 (Or.inr rfl))))

private theorem ppWave_sum3_recurr_eq {ι : Type*} [Fintype ι]
    (u₀ u₁ u₂ P : ι → ℝ) (N : ι → ι → ι → ℝ) (S : ι → ι → ℝ)
    (hpt : ∀ v₀ i j, N v₀ i j - N i v₀ j = P v₀ * S i j - P i * S v₀ j) :
    (∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N v₀ i j) -
      (∑ i, ∑ v₀, ∑ j, (u₁ i * u₀ v₀ * u₂ j) * N i v₀ j) =
      (∑ v₀, u₀ v₀ * P v₀) * (∑ i, ∑ j, (u₁ i * u₂ j) * S i j) -
        (∑ i, u₁ i * P i) * (∑ v₀, ∑ j, (u₀ v₀ * u₂ j) * S v₀ j) := by
  have smul2 : ∀ (f : ι → ℝ) (g : ι → ι → ℝ),
      (∑ a, f a) * (∑ b, ∑ c, g b c) = ∑ a, ∑ b, ∑ c, f a * g b c := fun f g ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  have l2 : (∑ i, ∑ v₀, ∑ j, (u₁ i * u₀ v₀ * u₂ j) * N i v₀ j) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * N i v₀ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have r2 : (∑ i, ∑ v₀, ∑ j, (u₁ i * P i) * ((u₀ v₀ * u₂ j) * S v₀ j)) =
      ∑ v₀, ∑ i, ∑ j, (u₀ v₀ * u₁ i * u₂ j) * (P i * S v₀ j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [smul2, smul2, l2, r2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := hpt v₀ i j; linear_combination (u₀ v₀ * u₁ i * u₂ j) * h

/-- Similarity 7 (`main.tex` line 574): when `h₃₃ + h₄₄` is nowhere zero, the Ricci 1-forms
`Λ_{(S)l}` of `ppWaveMetric` are recurrent with `ppWaveRicciOneForm h`. -/
theorem areOneFormsRecurrentWith_ppWaveMetric_ricci
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    AreOneFormsRecurrentWith (ppWaveMetric h hh_smooth hh_indep_r)
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) (ppWaveRicciOneForm h) := by
  rw [areOneFormsRecurrentWith_iff]
  intro z x₁ x₂ u
  have hbasis : ∀ a b c : Fin 4,
      ppWaveNablaSEntry h a z.1 b c - ppWaveNablaSEntry h b z.1 a c =
        ppWaveRicciOneForm h z (coordField4 a z) * ppWaveRicciEntry h z.1 b c -
          ppWaveRicciOneForm h z (coordField4 b z) * ppWaveRicciEntry h z.1 a c := fun a b c ↦ by
    have hd := hh_nz z
    have hsymm := ppWave_pd_h_symm_table h hh_smooth hh_indep_r z.2
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveRicciOneForm_def,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
        ppWaveNablaSEntry_def, ppWaveRicciEntry_def,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z.1,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z.1,
        hsymm.2.1, hsymm.2.2.2.2.1, hsymm.2.2.2.2.2.2.2.2.1,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
      (field_simp [hd]; ring)
  rw [covDeriv02_coord_expand, covDeriv02_coord_expand, oneForm_coord_expand z _ x₁,
    oneForm_coord_expand z _ x₂, bilin_coord_expand z _ x₂ u, bilin_coord_expand z _ x₁ u]
  simp only [covDeriv02_ppWave_ricci_eq, ricciTensor02_ppWaveMetric_eq]
  exact ppWave_sum3_recurr_eq
    (fun a ↦ coordOneForm4 a z x₁) (fun b ↦ coordOneForm4 b z x₂) (fun c ↦ coordOneForm4 c z u)
    (fun a ↦ ppWaveRicciOneForm h z (coordField4 a z))
    (fun a b c ↦ ppWaveNablaSEntry h a z.1 b c) (ppWaveRicciEntry h z.1) hbasis

theorem areOneFormsRecurrent_ppWaveMetric_ricci
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    AreOneFormsRecurrent (ppWaveMetric h hh_smooth hh_indep_r)
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [areOneFormsRecurrent_def]
  exact ⟨ppWaveRicciOneForm h,
    areOneFormsRecurrentWith_ppWaveMetric_ricci h hh_smooth hh_indep_r hh_nz⟩

private theorem ppWave_alt3_eq_zero_of_lt {F : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hcyc : ∀ a b c, F a b c = F b c a) (hsw : ∀ a b c, F a b c = -F b a c)
    (hlt : ∀ a b c, a < b → b < c → F a b c = 0) (a b c : Fin 4) : F a b c = 0 := by
  have h12 : ∀ x y z, F x y z = 0 → F y x z = 0 := fun x y z h0 ↦ by rw [hsw y x z, h0, neg_zero]
  have hlt2 : ∀ x y z, x < y → y < z → F x z y = 0 := fun x y z h1 h2 ↦ by
    rw [hcyc x z y, hsw z y x, hcyc y z x, hcyc z x y, hlt x y z h1 h2, neg_zero]
  by_cases hab : a = b
  · subst hab; linarith [hsw a a c]
  by_cases hbc : b = c
  · subst hbc; rw [hcyc a b b]; linarith [hsw b b a]
  by_cases hac : a = c
  · subst hac; rw [hcyc a b a, hcyc b a a]; linarith [hsw a a b]
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_trichotomy b c with hbc' | rfl | hcb'
    · exact hlt a b c hab' hbc'
    · exact absurd rfl hbc
    · rcases lt_trichotomy a c with hac' | rfl | hca'
      · exact hlt2 a c b hac' hcb'
      · exact absurd rfl hac
      · rw [hcyc a b c, hcyc b c a]; exact hlt c a b hca' hab'
  · rcases lt_trichotomy a c with hac' | rfl | hca'
    · exact h12 b a c (hlt b a c hba' hac')
    · exact absurd rfl hac
    · rcases lt_trichotomy b c with hbc' | rfl | hcb'
      · exact h12 b a c (hlt2 b c a hbc' hca')
      · exact absurd rfl hbc
      · rw [hcyc a b c, hcyc b c a]; exact hlt2 c b a hcb' hba'

private theorem ppWave_sum5_add {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [Fintype ε] (f g : α → β → γ → δ → ε → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, f a b c s t) + (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, g a b c s t) =
      ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, (f a b c s t + g a b c s t) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Finset.sum_add_distrib]

private theorem ppWave_sum5_cyc_recurr_eq {ι : Type*} [Fintype ι]
    (u₁ u₂ u₃ u₄ u₅ P : ι → ℝ) (N : ι → ι → ι → ι → ι → ℝ) (D : ι → ι → ι → ι → ℝ)
    (hpt : ∀ a b c s t,
      N a b c s t + N b c a s t + N c a b s t =
        P a * D b c s t + P b * D c a s t + P c * D a b s t) :
    (∑ a, ∑ b, ∑ c, ∑ s, ∑ t, (u₁ a * u₂ b * u₃ c * u₄ s * u₅ t) * N a b c s t) +
    (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, (u₂ b * u₃ c * u₁ a * u₄ s * u₅ t) * N b c a s t) +
    (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, (u₃ c * u₁ a * u₂ b * u₄ s * u₅ t) * N c a b s t) =
    (∑ a, u₁ a * P a) * (∑ b, ∑ c, ∑ s, ∑ t, (u₂ b * u₃ c * u₄ s * u₅ t) * D b c s t) +
    (∑ b, u₂ b * P b) * (∑ c, ∑ a, ∑ s, ∑ t, (u₃ c * u₁ a * u₄ s * u₅ t) * D c a s t) +
    (∑ c, u₃ c * P c) * (∑ a, ∑ b, ∑ s, ∑ t, (u₁ a * u₂ b * u₄ s * u₅ t) * D a b s t) := by
  have smul4 : ∀ (f : ι → ℝ) (g : ι → ι → ι → ι → ℝ),
      (∑ a, f a) * (∑ b, ∑ c, ∑ s, ∑ t, g b c s t) =
        ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, f a * g b c s t := fun f g ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]
  have perm_bca : ∀ G : ι → ι → ι → ι → ι → ℝ,
      (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, G b c a s t) = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G b c a s t := fun G ↦ by
    calc (∑ b, ∑ c, ∑ a, ∑ s, ∑ t, G b c a s t)
        = ∑ b, ∑ a, ∑ c, ∑ s, ∑ t, G b c a s t := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G b c a s t := Finset.sum_comm
  have perm_cab : ∀ G : ι → ι → ι → ι → ι → ℝ,
      (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, G c a b s t) = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G c a b s t := fun G ↦ by
    calc (∑ c, ∑ a, ∑ b, ∑ s, ∑ t, G c a b s t)
        = ∑ a, ∑ c, ∑ b, ∑ s, ∑ t, G c a b s t := Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ s, ∑ t, G c a b s t := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [smul4, smul4, smul4]
  rw [perm_bca (fun b c a s t ↦ (u₂ b * u₃ c * u₁ a * u₄ s * u₅ t) * N b c a s t),
      perm_cab (fun c a b s t ↦ (u₃ c * u₁ a * u₂ b * u₄ s * u₅ t) * N c a b s t),
      perm_bca (fun b c a s t ↦ (u₂ b * P b) * ((u₃ c * u₁ a * u₄ s * u₅ t) * D c a s t)),
      perm_cab (fun c a b s t ↦ (u₃ c * P c) * ((u₁ a * u₂ b * u₄ s * u₅ t) * D a b s t)),
      ppWave_sum5_add, ppWave_sum5_add, ppWave_sum5_add, ppWave_sum5_add]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  have hpt' := hpt a b c s t
  linear_combination (u₁ a * u₂ b * u₃ c * u₄ s * u₅ t) * hpt'

/-- Similarity 8 (`main.tex` line 575): when `4 h₃₄² + (h₄₄ - h₃₃)²` is nowhere zero, the
conformal curvature 2-forms `Ω_{(C)l}^m` of `ppWaveMetric` are recurrent with
`ppWaveConformalTwoForm h`. -/
theorem areCurvatureTwoFormsRecurrentWith_ppWaveMetric_conformal
    (hden : ∀ z : halfSpace4,
      4 * pd [2, 3] h z.1 ^ 2 + (pd [3, 3] h z.1 - pd [2, 2] h z.1) ^ 2 ≠ 0) :
    AreCurvatureTwoFormsRecurrentWith (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r))
      (ppWaveConformalTwoForm h) := by
  rw [areCurvatureTwoFormsRecurrentWith_iff]
  intro z x₁ x₂ x₃ u v
  let F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c s t ↦
    ppWaveNablaCEntry h a z.1 b c s t + ppWaveNablaCEntry h b z.1 c a s t +
      ppWaveNablaCEntry h c z.1 a b s t -
      (ppWaveConformalTwoForm h z (coordField4 a z) * ppWaveWeylEntry h z.1 b c s t +
        ppWaveConformalTwoForm h z (coordField4 b z) * ppWaveWeylEntry h z.1 c a s t +
        ppWaveConformalTwoForm h z (coordField4 c z) * ppWaveWeylEntry h z.1 a b s t)
  have hNabla_sw1 : ∀ a b c s t,
      ppWaveNablaCEntry h a z.1 b c s t = -ppWaveNablaCEntry h a z.1 c b s t := fun a b c s t ↦ by
    simp only [ppWaveNablaCEntry_def]; ring
  have hNabla_sw2 : ∀ a b c s t,
      ppWaveNablaCEntry h a z.1 b c s t = -ppWaveNablaCEntry h a z.1 b c t s := fun a b c s t ↦ by
    simp only [ppWaveNablaCEntry_def]; ring
  have hWeyl_sw1 : ∀ b c s t, ppWaveWeylEntry h z.1 b c s t = -ppWaveWeylEntry h z.1 c b s t :=
    fun b c s t ↦ by simp only [ppWaveWeylEntry_def]; ring
  have hWeyl_sw2 : ∀ b c s t, ppWaveWeylEntry h z.1 b c s t = -ppWaveWeylEntry h z.1 b c t s :=
    fun b c s t ↦ by simp only [ppWaveWeylEntry_def]; ring
  have hF_cyc : ∀ a b c s t, F a b c s t = F b c a s t := fun a b c s t ↦ by
    dsimp only [F]; ring
  have hF_sw : ∀ a b c s t, F a b c s t = -F b a c s t := fun a b c s t ↦ by
    dsimp only [F]
    rw [hNabla_sw1 a b c s t, hNabla_sw1 b c a s t, hNabla_sw1 c a b s t,
      hWeyl_sw1 b c s t, hWeyl_sw1 c a s t, hWeyl_sw1 a b s t]
    ring
  have hF_uv_sw : ∀ a b c s t, F a b c s t = -F a b c t s := fun a b c s t ↦ by
    dsimp only [F]
    rw [hNabla_sw2 a b c s t, hNabla_sw2 b c a s t, hNabla_sw2 c a b s t,
      hWeyl_sw2 b c s t, hWeyl_sw2 c a s t, hWeyl_sw2 a b s t]
    ring
  have hF_lt_uv : ∀ a b c s t : Fin 4, a < b → b < c → s < t → F a b c s t = 0 := by
    intro a b c s t hab hbc hst
    have hd := hden z
    have hsymm := ppWave_pd_h_symm_table h hh_smooth hh_indep_r z.2
    dsimp only [F]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      try exact absurd hab (by decide)
    all_goals try exact absurd hbc (by decide)
    all_goals fin_cases s <;> fin_cases t <;> try exact absurd hst (by decide)
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveConformalTwoForm_def,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
        ppWaveNablaCEntry_def, ppWaveNablaCBasic_def, ppWaveWeylEntry_def, ppWaveWeylBasic_def,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z.1,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 3 z.1,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z.1,
        hsymm.2.2.2.2.2.1, hsymm.2.2.2.2.2.2.2.2.1,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
    all_goals first
      | ring1
      | (generalize hdeq :
          (4 * pd [2, 3] h z.1 ^ 2 + (pd [3, 3] h z.1 - pd [2, 2] h z.1) ^ 2) = D
         have hD : D ≠ 0 := hdeq ▸ hd
         field_simp [hD]
         clear hD
         subst D
         ring1)
  have hF_eval : ∀ a b c s t : Fin 4, F a b c s t = 0 := fun a b c s t ↦ by
    have hst : ∀ s' t' : Fin 4, s' < t' → F a b c s' t' = 0 := fun s' t' hst' ↦
      ppWave_alt3_eq_zero_of_lt (fun x y z' ↦ hF_cyc x y z' s' t')
        (fun x y z' ↦ hF_sw x y z' s' t') (fun x y z' h1 h2 ↦ hF_lt_uv x y z' s' t' h1 h2 hst')
        a b c
    rcases lt_trichotomy s t with h1 | rfl | h2
    · exact hst s t h1
    · linarith [hF_uv_sw a b c s s]
    · rw [hF_uv_sw a b c s t, hst t s h2, neg_zero]
  conv_lhs => rw [covDeriv04_coord_expand, covDeriv04_coord_expand, covDeriv04_coord_expand]
  conv_rhs =>
    rw [oneForm_coord_expand z _ x₁, tensor04_coord_expand z _ x₂ x₃ u v,
      oneForm_coord_expand z _ x₂, tensor04_coord_expand z _ x₃ x₁ u v,
      oneForm_coord_expand z _ x₃, tensor04_coord_expand z _ x₁ x₂ u v]
  simp only [covDeriv04_ppWave_conformal_eq, conformalCurvature04_ppWaveMetric_eq]
  exact ppWave_sum5_cyc_recurr_eq
    (fun a ↦ coordOneForm4 a z x₁) (fun a ↦ coordOneForm4 a z x₂)
    (fun a ↦ coordOneForm4 a z x₃) (fun a ↦ coordOneForm4 a z u) (fun a ↦ coordOneForm4 a z v)
    (fun a ↦ ppWaveConformalTwoForm h z (coordField4 a z))
    (fun a b c s t ↦ ppWaveNablaCEntry h a z.1 b c s t) (ppWaveWeylEntry h z.1)
    (fun a b c s t ↦ sub_eq_zero.mp (hF_eval a b c s t))

theorem areCurvatureTwoFormsRecurrent_ppWaveMetric_conformal
    (hden : ∀ z : halfSpace4,
      4 * pd [2, 3] h z.1 ^ 2 + (pd [3, 3] h z.1 - pd [2, 2] h z.1) ^ 2 ≠ 0) :
    AreCurvatureTwoFormsRecurrent (ppWaveMetric h hh_smooth hh_indep_r)
      (conformalCurvature04 (ppWaveMetric h hh_smooth hh_indep_r)) := by
  rw [areCurvatureTwoFormsRecurrent_def]
  exact ⟨ppWaveConformalTwoForm h,
    areCurvatureTwoFormsRecurrentWith_ppWaveMetric_conformal h hh_smooth hh_indep_r hden⟩

/-- Dissimilarity 2 (`main.tex` line 586): `ppWaveMetric` is Ricci recurrent unconditionally. -/
theorem isRicciRecurrent_ppWaveMetric :
    IsRicciRecurrent (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [isRicciRecurrent_iff]
  refine ⟨ppWaveRicciOneForm h, fun z hz v x₁ x₂ ↦ ?_⟩
  have hden : pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0 :=
    mt (ricciTensor02_ppWaveMetric_eq_zero_iff h hh_smooth hh_indep_r z).mpr hz
  have hbasis : ∀ v₀ i j : Fin 4,
      ppWaveNablaSEntry h v₀ z.1 i j =
        ppWaveRicciOneForm h z (coordField4 v₀ z) * ppWaveRicciEntry h z.1 i j := fun v₀ i j ↦ by
    fin_cases v₀ <;> fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ppWaveRicciOneForm_def,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, coordOneForm4_basis,
        ppWaveNablaSEntry_def, ppWaveRicciEntry_def,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 2 2 z.1,
        ppWave_pd_h_r_last h hh_smooth hh_indep_r 3 3 z.1,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] <;>
      (field_simp [hden]; ring)
  rw [covDeriv02_coord_expand, oneForm_coord_expand z _ v, bilin_coord_expand z _ x₁ x₂]
  simp only [covDeriv02_ppWave_ricci_eq, ricciTensor02_ppWaveMetric_eq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hbasis v₀ i j]; ring

/-- Similarity 10 (`main.tex` line 577, part 1): `ppWaveMetric` is weakly Ricci symmetric
unconditionally. -/
theorem isWeaklyZSymmetric_ppWaveMetric_ricci :
    IsWeaklyZSymmetric (ppWaveMetric h hh_smooth hh_indep_r)
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) :=
  IsZRecurrent.isWeaklyZSymmetric (ppWaveMetric h hh_smooth hh_indep_r)
    ((isRicciRecurrent_def _).mp (isRicciRecurrent_ppWaveMetric h hh_smooth hh_indep_r))

/-- Similarity 10 (`main.tex` line 577, part 2): when `h₃₃ + h₄₄` is nowhere zero, `ppWaveMetric`
is weakly cyclic Ricci symmetric. -/
theorem isWeaklyCyclicRicciSymmetric_ppWaveMetric
    (hh_nz : ∀ z : halfSpace4, pd [2, 2] h z.1 + pd [3, 3] h z.1 ≠ 0) :
    IsWeaklyCyclicRicciSymmetric (ppWaveMetric h hh_smooth hh_indep_r) := by
  rw [isWeaklyCyclicRicciSymmetric_def]
  obtain ⟨π₀, Ω, Θ, hW⟩ :=
    (isWeaklyZSymmetric_def _ _).mp (isWeaklyZSymmetric_ppWaveMetric_ricci h hh_smooth hh_indep_r)
  have hS : ∀ z : halfSpace4, ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z ≠ 0 :=
    fun z ↦ (ricciTensor02_ppWaveMetric_eq_zero_iff h hh_smooth hh_indep_r z).not.mpr (hh_nz z)
  exact ⟨_, _, _, hW.isWeaklyCyclicRicciSymmetricWith _ hS⟩

private theorem deszcz04_proj_proj_algebra_pp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (gB : LinearMap.BilinForm ℝ V) (R : Tensor04 V) (S : LinearMap.BilinForm ℝ V)
    (P : Tensor04 V) (endoP : V → V → V → V)
    (hg_symm : ∀ a b, gB a b = gB b a)
    (hS_symm : ∀ a b, S a b = S b a)
    (hS_rk1 : ∀ a b c d, S a b * S c d = S a c * S b d)
    (hR_skew : ∀ u v a b, R u v a b = -R u v b a)
    (hP_eq : ∀ a b c d,
      P a b c d = R a b c d - (1 / 3 : ℝ) * (gB a d * S b c - gB b d * S a c))
    (hPg : ∀ u v a b,
      gB (endoP u v a) b + gB a (endoP u v b) =
        -(1 / 3 : ℝ) * (gB u b * S v a - gB v b * S u a + gB u a * S v b - gB v a * S u b))
    (x₁ x₂ x₃ x₄ u v : V)
    (ePR : -R (endoP u v x₁) x₂ x₃ x₄ - R x₁ (endoP u v x₂) x₃ x₄ -
      R x₁ x₂ (endoP u v x₃) x₄ - R x₁ x₂ x₃ (endoP u v x₄) = 0)
    (eQR : S u x₁ * R v x₂ x₃ x₄ + S u x₂ * R x₁ v x₃ x₄ + S u x₃ * R x₁ x₂ v x₄ +
      S u x₄ * R x₁ x₂ x₃ v - S v x₁ * R u x₂ x₃ x₄ - S v x₂ * R x₁ u x₃ x₄ -
      S v x₃ * R x₁ x₂ u x₄ - S v x₄ * R x₁ x₂ x₃ u = 0)
    (ePS1 : -S (endoP u v x₂) x₃ - S x₂ (endoP u v x₃) = 0)
    (ePS2 : -S (endoP u v x₁) x₃ - S x₁ (endoP u v x₃) = 0) :
    -P (endoP u v x₁) x₂ x₃ x₄ - P x₁ (endoP u v x₂) x₃ x₄ -
      P x₁ x₂ (endoP u v x₃) x₄ - P x₁ x₂ x₃ (endoP u v x₄) =
      -(1 / 3 : ℝ) *
        (S u x₁ * P v x₂ x₃ x₄ + S u x₂ * P x₁ v x₃ x₄ + S u x₃ * P x₁ x₂ v x₄ +
          S u x₄ * P x₁ x₂ x₃ v - S v x₁ * P u x₂ x₃ x₄ - S v x₂ * P x₁ u x₃ x₄ -
          S v x₃ * P x₁ x₂ u x₄ - S v x₄ * P x₁ x₂ x₃ u) := by
  have _ := hR_skew
  rw [hP_eq (endoP u v x₁) x₂ x₃ x₄, hP_eq x₁ (endoP u v x₂) x₃ x₄,
    hP_eq x₁ x₂ (endoP u v x₃) x₄, hP_eq x₁ x₂ x₃ (endoP u v x₄),
    hP_eq u x₂ x₃ x₄, hP_eq x₁ u x₃ x₄, hP_eq x₁ x₂ u x₄, hP_eq x₁ x₂ x₃ u,
    hP_eq v x₂ x₃ x₄, hP_eq x₁ v x₃ x₄, hP_eq x₁ x₂ v x₄, hP_eq x₁ x₂ x₃ v]
  have hs_14 : (gB (endoP u v x₁) x₄ + gB x₁ (endoP u v x₄)) * S x₂ x₃ =
      -(1 / 3 : ℝ) * (gB x₄ u * S x₁ v - gB x₄ v * S x₁ u +
        gB x₁ u * S x₄ v - gB x₁ v * S x₄ u) * S x₂ x₃ := by
    rw [hPg, hg_symm u x₄, hg_symm v x₄, hg_symm u x₁, hg_symm v x₁,
      hS_symm v x₁, hS_symm u x₁, hS_symm v x₄, hS_symm u x₄]
  have hs_24 : (gB (endoP u v x₂) x₄ + gB x₂ (endoP u v x₄)) * S x₁ x₃ =
      -(1 / 3 : ℝ) * (gB x₄ u * S x₂ v - gB x₄ v * S x₂ u +
        gB x₂ u * S x₄ v - gB x₂ v * S x₄ u) * S x₁ x₃ := by
    rw [hPg, hg_symm u x₄, hg_symm v x₄, hg_symm u x₂, hg_symm v x₂,
      hS_symm v x₂, hS_symm u x₂, hS_symm v x₄, hS_symm u x₄]
  have h14_sym1 : S x₃ u * S x₂ v - S x₃ v * S x₂ u = 0 := by
    rw [hS_symm x₃ u, hS_symm x₃ v, hS_symm x₂ v, hS_symm x₂ u,
      hS_rk1 u x₃ v x₂, hS_rk1 v x₃ u x₂, hS_symm u v]; ring
  have h14_sym2 : S x₂ u * S x₃ v - S x₂ v * S x₃ u = 0 := by
    rw [hS_symm x₂ u, hS_symm x₂ v, hS_symm x₃ v, hS_symm x₃ u,
      hS_rk1 u x₂ v x₃, hS_rk1 v x₂ u x₃, hS_symm u v]; ring
  have h24_sym1 : S x₃ u * S x₁ v - S x₃ v * S x₁ u = 0 := by
    rw [hS_symm x₃ u, hS_symm x₃ v, hS_symm x₁ v, hS_symm x₁ u,
      hS_rk1 u x₃ v x₁, hS_rk1 v x₃ u x₁, hS_symm u v]; ring
  have h24_sym2 : S x₁ u * S x₃ v - S x₁ v * S x₃ u = 0 := by
    rw [hS_symm x₁ u, hS_symm x₁ v, hS_symm x₃ v, hS_symm x₃ u,
      hS_rk1 u x₁ v x₃, hS_rk1 v x₁ u x₃, hS_symm u v]; ring
  rw [hg_symm u x₄, hg_symm v x₄]
  rw [hS_symm u x₁, hS_symm v x₁, hS_symm u x₂, hS_symm v x₂,
    hS_symm u x₃, hS_symm v x₃, hS_symm u x₄, hS_symm v x₄] at eQR ⊢
  linear_combination ePR + (1 / 3 : ℝ) * eQR + (1 / 3 : ℝ) * hs_14 - (1 / 3 : ℝ) * hs_24 -
    (1 / 3 : ℝ) * gB x₁ x₄ * ePS1 + (1 / 3 : ℝ) * gB x₂ x₄ * ePS2 -
    (1 / 9 : ℝ) * gB x₁ x₄ * h14_sym1 - (1 / 9 : ℝ) * gB x₁ x₄ * h14_sym2 +
    (1 / 9 : ℝ) * gB x₂ x₄ * h24_sym1 + (1 / 9 : ℝ) * gB x₂ x₄ * h24_sym2

/-- Similarity 11 (`main.tex` line 578): `P · P = -(1 / 3) Q(S, P)` identically on
`ppWaveMetric`. -/
theorem deszcz04_ppWave_projective_projective_eq (z : halfSpace4) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) =
    -(1 / 3 : ℝ) • tachibanaQ04
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) := by
  let g := ppWaveMetric h hh_smooth hh_indep_r
  have hdim : (Module.finrank ℝ Coord4 : ℝ) = 4 := by exact_mod_cast finrank_coord4
  have hP_eq : ∀ a b c d, projectiveCurvature04 g z a b c d =
      riemannTensor04 g z a b c d -
        (1 / 3 : ℝ) * (g z a d * ricciTensor02 g z b c - g z b d * ricciTensor02 g z a c) :=
    fun a b c d ↦ by simp only [projectiveCurvature04_apply, hdim]; ring
  have hPg : ∀ u v a b,
      g z (curvatureEndo04 g z (projectiveCurvature04 g z) u v a) b +
        g z a (curvatureEndo04 g z (projectiveCurvature04 g z) u v b) =
        -(1 / 3 : ℝ) * (g z u b * ricciTensor02 g z v a - g z v b * ricciTensor02 g z u a +
          g z u a * ricciTensor02 g z v b - g z v a * ricciTensor02 g z u b) := by
    intro u v a b
    rw [g.apply_comm z a, apply_curvatureEndo04_apply, apply_curvatureEndo04_apply,
      hP_eq u v a b, hP_eq u v b a, riemannTensor04_antisymm_last g z u v a b]
    ring
  have hPR := (isSemisymmetric04_iff _ _ _).mp
    (isSemisymmetric04_ppWave_projective_riemann h hh_smooth hh_indep_r) z
  have hPS := (isSemisymmetric02_iff _ _ _).mp
    (isSemisymmetric02_ppWave_projective_ricci h hh_smooth hh_indep_r) z
  have hQR := tachibanaQ04_ricci_riemann_ppWaveMetric_eq_zero h hh_smooth hh_indep_r z
  have hS_rk1 : ∀ a b c d,
      ricciTensor02 g z a b * ricciTensor02 g z c d =
        ricciTensor02 g z a c * ricciTensor02 g z b d := fun a b c d ↦ by
    have hS0 : ∀ x y, ricciTensor02 g z x y = ppWaveRicciEntry h z.1 0 0 *
        (coordOneForm4 0 z x * coordOneForm4 0 z y) := fun x y ↦ by
      dsimp only [g]
      rw [ricciTensor02_ppWaveMetric_eq_smul_du h hh_smooth hh_indep_r z]
      simp only [LinearMap.smul_apply, smul_eq_mul, oneFormTensorProduct_apply,
        ppWaveRicciEntry_def, and_self, ↓reduceIte]
    rw [hS0 a b, hS0 c d, hS0 a c, hS0 b d]; ring
  ext x₁ x₂ x₃ x₄ u v
  have ePR : deszcz04 g z (projectiveCurvature04 g z) (riemannTensor04 g z)
      x₁ x₂ x₃ x₄ u v = 0 := by rw [hPR]; simp
  have eQR : tachibanaQ04 (ricciTensor02 g z) (riemannTensor04 g z)
      x₁ x₂ x₃ x₄ u v = 0 := by rw [hQR]; simp
  have ePS1 : deszcz02 g z (projectiveCurvature04 g z) (ricciTensor02 g z)
      x₂ x₃ u v = 0 := by rw [hPS]; simp
  have ePS2 : deszcz02 g z (projectiveCurvature04 g z) (ricciTensor02 g z)
      x₁ x₃ u v = 0 := by rw [hPS]; simp
  simp only [deszcz04_apply, deszcz02_apply, tachibanaQ04_apply, LinearMap.smul_apply,
    smul_eq_mul] at ePR eQR ePS1 ePS2 ⊢
  exact deszcz04_proj_proj_algebra_pp (g z).toBilinForm (riemannTensor04 g z) (ricciTensor02 g z)
    (projectiveCurvature04 g z)
    (fun u' v' a ↦ curvatureEndo04 g z (projectiveCurvature04 g z) u' v' a)
    (fun a b ↦ g.apply_comm z a b) (fun a b ↦ (ricciTensor02_isSymm g z).eq a b)
    hS_rk1 (fun u' v' a b ↦ riemannTensor04_antisymm_last g z u' v' a b) hP_eq hPg
    x₁ x₂ x₃ x₄ u v ePR eQR ePS1 ePS2

theorem deszcz04_ppWave_projective_projective_ne_zero_iff (z : halfSpace4) :
    deszcz04 (ppWaveMetric h hh_smooth hh_indep_r) z
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z)
        (projectiveCurvature04 (ppWaveMetric h hh_smooth hh_indep_r) z) ≠ 0 ↔
      ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z ≠ 0 := by
  let g := ppWaveMetric h hh_smooth hh_indep_r
  refine ⟨fun hne hS ↦ hne ?_, fun hS hzero ↦ hS ?_⟩
  · rw [deszcz04_ppWave_projective_projective_eq h hh_smooth hh_indep_r z, hS]
    ext x₁ x₂ x₃ x₄ u v; simp [tachibanaQ04_apply]
  · have he : (-(1 / 3 : ℝ) • tachibanaQ04 (ricciTensor02 g z) (projectiveCurvature04 g z))
        (coordField4 2 z) (coordField4 0 z) (coordField4 0 z) (coordField4 0 z)
        (coordField4 0 z) (coordField4 2 z) = 0 := by
      rw [← deszcz04_ppWave_projective_projective_eq h hh_smooth hh_indep_r z, hzero]; simp
    simp only [LinearMap.smul_apply, smul_eq_mul, tachibanaQ04_apply] at he
    dsimp only [g] at he
    simp only [ricciTensor02_ppWaveMetric_eq, projectiveCurvature04_ppWaveMetric_eq,
      ppWaveRicciEntry_def, ppWaveProjectiveEntry_def, ppWaveProjectiveBasic_def,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] at he
    have hsq : (pd [2, 2] h z.1 + pd [3, 3] h z.1) ^ 2 = 0 := by linarith
    exact (ricciTensor02_ppWaveMetric_eq_zero_iff h hh_smooth hh_indep_r z).mpr
      (sq_eq_zero_iff.mp hsq)

/-! ### 3. Energy-Momentum Tensor `T` of `ppWaveMetric` (Similarity 12 & Dissimilarity 3) -/

private theorem covDeriv02_ppWave_energyMomentum_eq_smul_ricci (c G_grav : ℝ) (z : halfSpace4)
    (v x₁ x₂ : TangentSpace 𝓘(ℝ, Coord4) z) :
    covDeriv02 (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) z v x₁ x₂ =
      (c ^ 4 / (8 * Real.pi * G_grav)) *
        covDeriv02 (ppWaveMetric h hh_smooth hh_indep_r)
          (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r)) z v x₁ x₂ := by
  rw [covDeriv02_coord_expand, covDeriv02_coord_expand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covDeriv02_ppWave_energyMomentum_eq, ppWaveNablaTEntry_def, covDeriv02_ppWave_ricci_eq]; ring

/-- Similarity 12 (`main.tex` line 579): the energy-momentum tensor `T` of `ppWaveMetric` is
semisymmetric (`R · T = 0`). -/
theorem isSemisymmetric02_ppWave_riemann_energyMomentum (c G_grav : ℝ) :
    IsSemisymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r))
      (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) := by
  rw [isSemisymmetric02_iff]; intro z
  ext x₁ x₂ u v
  have hS : deszcz02 (ppWaveMetric h hh_smooth hh_indep_r) z
      (riemannTensor04 (ppWaveMetric h hh_smooth hh_indep_r) z)
      (ricciTensor02 (ppWaveMetric h hh_smooth hh_indep_r) z) x₁ x₂ u v = 0 := by
    rw [(isSemisymmetric02_iff _ _ _).mp
      (isSemisymmetric02_ppWave_riemann_ricci h hh_smooth hh_indep_r) z]
    simp
  simp only [deszcz02_apply, LinearMap.zero_apply] at hS ⊢
  simp only [energyMomentumTensor_apply, scalarCurv_ppWaveMetric_eq_zero, zero_div, zero_mul,
    sub_zero]
  linear_combination (c ^ 4 / (8 * Real.pi * G_grav)) * hS

/-- `T` is covariantly constant on `ppWaveMetric` iff `∇(h₃₃ + h₄₄) = 0`. -/
theorem isSymmetric02_ppWaveMetric_energyMomentum_iff (c G_grav : ℝ) (hc : c ≠ 0)
    (hG : G_grav ≠ 0) :
    IsSymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) ↔
      ∀ z : halfSpace4,
        pd [2, 2, 0] h z.1 + pd [3, 3, 0] h z.1 = 0 ∧
        pd [2, 2, 2] h z.1 + pd [3, 3, 2] h z.1 = 0 ∧
        pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1 = 0 := by
  have hk : c ^ 4 / (8 * Real.pi * G_grav) ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hc) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG)
  rw [isSymmetric02_iff]
  constructor
  · intro hsym z
    have h0 := hsym z (coordField4 0 z) (coordField4 0 z) (coordField4 0 z)
    have h2 := hsym z (coordField4 2 z) (coordField4 0 z) (coordField4 0 z)
    have h3 := hsym z (coordField4 3 z) (coordField4 0 z) (coordField4 0 z)
    simp only [covDeriv02_ppWave_energyMomentum_eq, ppWaveNablaTEntry_def, ppWaveNablaSEntry_def,
      and_self, ↓reduceIte] at h0 h2 h3
    exact ⟨by linarith [(mul_eq_zero.mp h0).resolve_left hk],
      by linarith [(mul_eq_zero.mp h2).resolve_left hk],
      by linarith [(mul_eq_zero.mp h3).resolve_left hk]⟩
  · intro hgrad z v x₁ x₂
    obtain ⟨h0, h2, h3⟩ := hgrad z
    rw [covDeriv02_coord_expand]
    refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j _ ↦ ?_
    rw [covDeriv02_ppWave_energyMomentum_eq, ppWaveNablaTEntry_def]
    have hNS : ppWaveNablaSEntry h v₀ z.1 i j = 0 := by
      by_cases hij : i = 0 ∧ j = 0
      · rcases hij with ⟨rfl, rfl⟩
        fin_cases v₀
        · simp only [ppWaveNablaSEntry_def, Fin.zero_eta, and_self, ↓reduceIte]
          linear_combination h0 / 2
        · exact ppWaveNablaSEntry_v0_one h hh_smooth hh_indep_r z.1 0 0
        · simp only [ppWaveNablaSEntry_def, Fin.reduceFinMk, and_self, ↓reduceIte]
          linear_combination h2 / 2
        · simp only [ppWaveNablaSEntry_def, Fin.reduceFinMk, and_self, ↓reduceIte]
          linear_combination h3 / 2
      · simp [ppWaveNablaSEntry_def, hij]
    rw [hNS, mul_zero, mul_zero]

/-- If `h₃₃ + h₄₄` is constant on `halfSpace4`, then `T` is covariantly constant (`∇T = 0`) on
`ppWaveMetric` for every `(c, G_grav)`. -/
theorem isSymmetric02_ppWaveMetric_energyMomentum_of_const (c G_grav : ℝ)
    (hconst : ∀ z₁ z₂ : Coord4, z₁ ∈ halfSpace4 → z₂ ∈ halfSpace4 →
      pd [2, 2] h z₁ + pd [3, 3] h z₁ = pd [2, 2] h z₂ + pd [3, 3] h z₂) :
    IsSymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
      (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) := by
  rw [isSymmetric02_iff]
  intro z v x₁ x₂
  have hd22 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [2, 2] z.2
  have hd33 := ppWave_differentiableAt_pd_h h hh_smooth hh_indep_r [3, 3] z.2
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ pd [2, 2] h y + pd [3, 3] h y) z.1 := hd22.add hd33
  have hpd_zero : ∀ k : Fin 4, pd [2, 2, k] h z.1 + pd [3, 3, k] h z.1 = 0 := fun k ↦ by
    let γ : ℝ → Coord4 := fun t ↦ z.1 + t • coordVec k
    have hnhds : ∀ᶠ t in nhds (0 : ℝ), γ t ∈ halfSpace4 := by
      have hcont : ContinuousAt γ 0 :=
        continuousAt_const.add ((continuousAt_id).smul continuousAt_const)
      exact hcont.preimage_mem_nhds (by simpa [γ] using halfSpace4.isOpen.mem_nhds z.2)
    have heq : (fun t ↦ pd [2, 2] h (γ t) + pd [3, 3] h (γ t)) =ᶠ[nhds (0 : ℝ)]
        (fun _ ↦ pd [2, 2] h z.1 + pd [3, 3] h z.1) :=
      hnhds.mono fun t ht ↦ hconst (γ t) z.1 ht z.2
    have hline : HasDerivAt γ (coordVec k) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (coordVec k)).const_add z.1
    have hγ0 : γ 0 = z.1 := by simp [γ]
    have hfd : HasFDerivAt (fun y ↦ pd [2, 2] h y + pd [3, 3] h y)
        (fderiv ℝ (fun y ↦ pd [2, 2] h y + pd [3, 3] h y) z.1) (γ 0) := by
      rw [hγ0]; exact hsum_diff.hasFDerivAt
    have hderiv : partialDeriv k (fun y ↦ pd [2, 2] h y + pd [3, 3] h y) z.1 = 0 := by
      rw [partialDeriv_def]
      exact (hfd.comp_hasDerivAt 0 hline).unique
        ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq heq)
    rwa [partialDeriv_add hd22 hd33 k, partialDeriv_pd, partialDeriv_pd] at hderiv
  rw [covDeriv02_coord_expand]
  refine Finset.sum_eq_zero fun v₀ _ ↦ Finset.sum_eq_zero fun i _ ↦
    Finset.sum_eq_zero fun j _ ↦ ?_
  rw [covDeriv02_ppWave_energyMomentum_eq, ppWaveNablaTEntry_def]
  have hNS : ppWaveNablaSEntry h v₀ z.1 i j = 0 := by
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      simp only [ppWaveNablaSEntry_def, and_self, ↓reduceIte]
      linear_combination (hpd_zero v₀) / 2
    · simp [ppWaveNablaSEntry_def, h0]
  rw [hNS, mul_zero, mul_zero]

/-- Characterization of cyclic parallel `T` on `ppWaveMetric` (`main.tex` line 587). -/
theorem isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff (c G_grav : ℝ) (hc : c ≠ 0)
    (hG : G_grav ≠ 0) :
    IsCyclicParallelSumBilin (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) ↔
      ∀ z : halfSpace4,
        pd [2, 2, 0] h z.1 + pd [3, 3, 0] h z.1 = 0 ∧
        pd [2, 2, 2] h z.1 + pd [3, 3, 2] h z.1 = 0 ∧
        pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1 = 0 := by
  have hk : c ^ 4 / (8 * Real.pi * G_grav) ≠ 0 :=
    div_ne_zero (pow_ne_zero 4 hc) (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG)
  constructor
  · intro hcyc z
    rw [isCyclicParallelSumBilin_iff] at hcyc
    have h000 := hcyc z (coordField4 0 z) (coordField4 0 z) (coordField4 0 z)
    have h002 := hcyc z (coordField4 0 z) (coordField4 0 z) (coordField4 2 z)
    have h003 := hcyc z (coordField4 0 z) (coordField4 0 z) (coordField4 3 z)
    simp only [covDeriv02_ppWave_energyMomentum_eq, ppWaveNablaTEntry_def, ppWaveNablaSEntry_def,
      Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, mul_zero, add_zero, zero_add]
      at h000 h002 h003
    have hz0 : c ^ 4 / (8 * Real.pi * G_grav) *
        (pd [2, 2, 0] h z.1 + pd [3, 3, 0] h z.1) = 0 := by linarith
    have hz2 : c ^ 4 / (8 * Real.pi * G_grav) *
        (pd [2, 2, 2] h z.1 + pd [3, 3, 2] h z.1) = 0 := by linarith
    have hz3 : c ^ 4 / (8 * Real.pi * G_grav) *
        (pd [2, 2, 3] h z.1 + pd [3, 3, 3] h z.1) = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hz0).resolve_left hk, (mul_eq_zero.mp hz2).resolve_left hk,
      (mul_eq_zero.mp hz3).resolve_left hk⟩
  · intro hgrad
    exact ((isSymmetric02_ppWaveMetric_energyMomentum_iff h hh_smooth hh_indep_r c G_grav hc hG).mpr
      hgrad).isCyclicParallelSumBilin

/-- Dissimilarity 3 (`main.tex` line 587): for every `ppWaveMetric`, the energy-momentum tensor
`T` is cyclic parallel if and only if it is covariantly constant (`∇T = 0`). -/
theorem isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff_isSymmetric02 (c G_grav : ℝ) :
    IsCyclicParallelSumBilin (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) ↔
      IsSymmetric02 (ppWaveMetric h hh_smooth hh_indep_r)
        (energyMomentumTensor (ppWaveMetric h hh_smooth hh_indep_r) c G_grav) := by
  refine ⟨fun hcyc ↦ ?_, fun hsym ↦ hsym.isCyclicParallelSumBilin⟩
  by_cases hk : c ^ 4 / (8 * Real.pi * G_grav) = 0
  · rw [isSymmetric02_iff]; intro z v x₁ x₂
    rw [covDeriv02_ppWave_energyMomentum_eq_smul_ricci, hk, zero_mul]
  · have hc : c ≠ 0 := fun hc0 ↦ hk (by simp [hc0])
    have hG : G_grav ≠ 0 := fun hG0 ↦ hk (by simp [hG0])
    exact (isSymmetric02_ppWaveMetric_energyMomentum_iff h hh_smooth hh_indep_r c G_grav hc hG).mpr
      ((isCyclicParallelSumBilin_ppWaveMetric_energyMomentum_iff h hh_smooth hh_indep_r c G_grav hc
        hG).mp hcyc)

end PpWaveSymmetry

end Papers.arxiv_1703_10734
