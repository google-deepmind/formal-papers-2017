module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Papers.arxiv_1706_09144.Model

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Existence, Positive Invariance, and Uniform Ultimate Boundedness

Global forward well-posedness, positivity/nonnegativity invariance, exact integrating-factor
identities, compact trapping boxes, and uniform ultimate boundedness for the Leslie–Gower Holling
type-III eco-epidemiological model (Shaikh, Das, and Ali, `arXiv:1706.09144`, Sections 3.1–3.2).

## Main declarations

* `Papers.arxiv_1706_09144.LeslieGowerParams.perCapitaPrey`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.perCapitaSusceptible`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.perCapitaInfected`: per-capita growth factors and
  exact
  integrating-factor formulas `isLocalForwardODESol_coord_zero_eq`,
  `isLocalForwardODESol_coord_one_eq`, `isLocalForwardODESol_coord_two_eq`.
* `LeslieGowerParams.nonnegOrthant_invariant_of_isLocalForwardODESol`,
  `LeslieGowerParams.posOrthant_invariant_of_isLocalForwardODESol`,
  `LeslieGowerParams.nonnegOrthant_and_posOrthant_invariant_of_isLocalForwardODESol`
  (forward invariance of `nonnegOrthant` and `posOrthant` for local solutions in `domainStrip`).
* `Papers.arxiv_1706_09144.LeslieGowerParams.preyBound`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.predatorSumBound`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.trappingBox`: compact a priori trapping region in
  `domainStrip`, with `isCompact_trappingBox`, `trappingBox_subset_domainStrip`, and
  `isLocalForwardODESol_mem_trappingBox`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.existsUnique_globalForwardODESol_domainStrip`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.globalSol`: global existence, uniqueness, and
  semigroup
  flow API on `[0, ∞)` (`globalSol_zero`, `globalSol_mem_domainStrip`,
  `globalSol_mem_nonnegOrthant`, `globalSol_mem_posOrthant`, `globalSol_hasDerivWithinAt`,
  `globalSol_hasDerivAt_pos`, `eqOn_globalSol`, `globalSol_add`).
* `Papers.arxiv_1706_09144.LeslieGowerParams.globalSol_sum_le_trappingBound`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eventually_prey_le`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eventually_predatorSum_le`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eventually_susceptible_le`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.ultimateBound`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.absorbingBall`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isCompact_absorbingBall`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.eventually_mem_absorbingBall`: pointwise and uniform
  ultimate boundedness into the compact absorbing region `absorbingBall`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 3.1 (Existence, L160–170): `perCapitaPrey`, `perCapitaSusceptible`,
  `perCapitaInfected`, `isLocalForwardODESol_coord_zero_eq`,
  `isLocalForwardODESol_coord_one_eq`, `isLocalForwardODESol_coord_two_eq`,
  `nonnegOrthant_and_posOrthant_invariant_of_isLocalForwardODESol`,
  `existsUnique_globalForwardODESol_domainStrip`, and `globalSol`.
- Section 3.2 (Boundedness, L173–194): `preyBound`, `predatorSumBound`, `trappingBox`,
  `globalSol_sum_le_trappingBound`, `eventually_prey_le`, `eventually_predatorSum_le`,
  `eventually_susceptible_le`, `ultimateBound`, `absorbingBall`, `isCompact_absorbingBall`,
  and `eventually_mem_absorbingBall`.

## Formalization notes

- Section 3.1 (L167–168): line 167 writes `x(t) = x(0) e^{\int_0^t f_1(x,y,z) ds}` (and
  similarly for `y`, `z`), omitting division by `x`, `y`, `z` in the exponents; formalized with
  the exact per-capita factors `perCapitaPrey`, `perCapitaSusceptible`, and `perCapitaInfected`.
  Line 168 also invokes continuity to deduce local Lipschitz regularity and states global existence
  on `(0, +∞)` prior to establishing a priori bounds; here global existence uses `C^ω`
  regularity from `Model.lean` together with the compact trapping box `trappingBox`.
- Section 3.2 (L187–192): lines 187–190 drop the competition term
  `-(c₂ y + c₃ z)(y + z)/(x + k₂)` before bounding `(a₂ + μ) y + (a₃ + μ) z` (which requires
  an upper bound on `x` first); line 191 prints `e^{-ut}` for `e^{-μ t}`, and line 192 writes
  `\omega = l/μ + ε` in place of `\omega ≤ l/μ + ε`. We prove the sharp two-stage logistic
  comparison estimate giving uniform ultimate boundedness into `absorbingBall`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped intervalIntegral

namespace Papers.arxiv_1706_09144

namespace LeslieGowerParams

/-! ### 1. Per-Capita Growth Factors, Integrating Factors, and Orthant Invariance -/

/-- Per-capita prey growth rate `f₁(x, y, z) / x` for `(x, y, z) = (s 0, s 1, s 2)`. -/
noncomputable def perCapitaPrey (P : LeslieGowerParams) (s : Fin 3 → ℝ) : ℝ :=
  P.a₁ - P.b₁ * s 0 - P.c₁ * s 0 * s 1 / (P.k₁ + s 0 ^ 2) -
    P.p * P.c₁ * s 0 * s 2 / (P.k₁ + s 0 ^ 2)

/-- Definitional equality for `LeslieGowerParams.perCapitaPrey`. -/
theorem perCapitaPrey_def (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.perCapitaPrey s = P.a₁ - P.b₁ * s 0 - P.c₁ * s 0 * s 1 / (P.k₁ + s 0 ^ 2) -
      P.p * P.c₁ * s 0 * s 2 / (P.k₁ + s 0 ^ 2) := rfl

/-- Exact factorization `s 0 * P.perCapitaPrey s = P.vectorField s 0`. -/
theorem mul_perCapitaPrey_eq (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    s 0 * P.perCapitaPrey s = P.vectorField s 0 := by
  rw [perCapitaPrey_def, vectorField_apply_zero]
  ring

/-- Per-capita susceptible predator growth rate `f₂(x, y, z) / y` for `(x, y, z) = s`. -/
noncomputable def perCapitaSusceptible (P : LeslieGowerParams) (s : Fin 3 → ℝ) : ℝ :=
  P.a₂ - P.c₂ * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 2

/-- Definitional equality for `LeslieGowerParams.perCapitaSusceptible`. -/
theorem perCapitaSusceptible_def (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.perCapitaSusceptible s = P.a₂ - P.c₂ * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 2 := rfl

/-- Exact factorization `s 1 * P.perCapitaSusceptible s = P.vectorField s 1`. -/
theorem mul_perCapitaSusceptible_eq (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    s 1 * P.perCapitaSusceptible s = P.vectorField s 1 := by
  rw [perCapitaSusceptible_def, vectorField_apply_one]
  ring

/-- Per-capita infected predator growth rate `f₃(x, y, z) / z` for `(x, y, z) = s`. -/
noncomputable def perCapitaInfected (P : LeslieGowerParams) (s : Fin 3 → ℝ) : ℝ :=
  P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + s 2) / (P.k₂ + s 0)

/-- Definitional equality for `LeslieGowerParams.perCapitaInfected`. -/
theorem perCapitaInfected_def (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    P.perCapitaInfected s = P.theta * s 1 + P.a₃ - P.c₃ * (s 1 + s 2) / (P.k₂ + s 0) := rfl

/-- Exact factorization `s 2 * P.perCapitaInfected s = P.vectorField s 2`. -/
theorem mul_perCapitaInfected_eq (P : LeslieGowerParams) (s : Fin 3 → ℝ) :
    s 2 * P.perCapitaInfected s = P.vectorField s 2 := by
  rw [perCapitaInfected_def, vectorField_apply_two]
  ring

private lemma continuousOn_coord_of_localSol {P : LeslieGowerParams} {s₀ : Fin 3 → ℝ} {T : ℝ}
    {s : ℝ → Fin 3 → ℝ} (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    (i : Fin 3) : ContinuousOn (fun t ↦ s t i) (Icc 0 T) :=
  (continuous_apply i).comp_continuousOn hs.continuousOn

private lemma hasDerivAt_coord_of_localSol {P : LeslieGowerParams} {s₀ : Fin 3 → ℝ} {T : ℝ}
    {s : ℝ → Fin 3 → ℝ} (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    (i : Fin 3) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ ↦ s τ i) (P.vectorField (s t) i) t :=
  (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i (s t)).comp_hasDerivAt t
    (hs.hasDerivAt ht)

private lemma continuousOn_perCapitaPrey {P : LeslieGowerParams} (hk₁ : 0 < P.k₁)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ContinuousOn (fun t ↦ P.perCapitaPrey (s t)) (Icc 0 T) := by
  have hc0 := continuousOn_coord_of_localSol hs 0
  have hc1 := continuousOn_coord_of_localSol hs 1
  have hc2 := continuousOn_coord_of_localSol hs 2
  have hden : ContinuousOn (fun t ↦ P.k₁ + (s t 0) ^ 2) (Icc 0 T) :=
    continuousOn_const.add (hc0.pow 2)
  have hne : ∀ t ∈ Icc 0 T, P.k₁ + (s t 0) ^ 2 ≠ 0 :=
    fun t _ ↦ (P.k₁_add_sq_pos hk₁ (s t 0)).ne'
  have hcont : ContinuousOn (fun t ↦ P.a₁ - P.b₁ * s t 0 -
      P.c₁ * s t 0 * s t 1 / (P.k₁ + (s t 0) ^ 2) -
      P.p * P.c₁ * s t 0 * s t 2 / (P.k₁ + (s t 0) ^ 2)) (Icc 0 T) :=
    ((continuousOn_const.sub (continuousOn_const.mul hc0)).sub
      (((continuousOn_const.mul hc0).mul hc1).div hden hne)).sub
      (((continuousOn_const.mul hc0).mul hc2).div hden hne)
  exact hcont.congr fun t _ ↦ (P.perCapitaPrey_def (s t)).symm

private lemma continuousOn_perCapitaSusceptible {P : LeslieGowerParams}
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ContinuousOn (fun t ↦ P.perCapitaSusceptible (s t)) (Icc 0 T) := by
  have hc0 := continuousOn_coord_of_localSol hs 0
  have hc1 := continuousOn_coord_of_localSol hs 1
  have hc2 := continuousOn_coord_of_localSol hs 2
  have hden : ContinuousOn (fun t ↦ P.k₂ + s t 0) (Icc 0 T) := continuousOn_const.add hc0
  have hne : ∀ t ∈ Icc 0 T, P.k₂ + s t 0 ≠ 0 :=
    fun t ht ↦ (P.k₂_add_pos_of_mem_domainStrip (hs.mem_domain ht)).ne'
  have hcont : ContinuousOn (fun t ↦ P.a₂ - P.c₂ * (s t 1 + s t 2) / (P.k₂ + s t 0) -
      P.theta * s t 2) (Icc 0 T) :=
    (continuousOn_const.sub ((continuousOn_const.mul (hc1.add hc2)).div hden hne)).sub
      (continuousOn_const.mul hc2)
  exact hcont.congr fun t _ ↦ (P.perCapitaSusceptible_def (s t)).symm

private lemma continuousOn_perCapitaInfected {P : LeslieGowerParams}
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ContinuousOn (fun t ↦ P.perCapitaInfected (s t)) (Icc 0 T) := by
  have hc0 := continuousOn_coord_of_localSol hs 0
  have hc1 := continuousOn_coord_of_localSol hs 1
  have hc2 := continuousOn_coord_of_localSol hs 2
  have hden : ContinuousOn (fun t ↦ P.k₂ + s t 0) (Icc 0 T) := continuousOn_const.add hc0
  have hne : ∀ t ∈ Icc 0 T, P.k₂ + s t 0 ≠ 0 :=
    fun t ht ↦ (P.k₂_add_pos_of_mem_domainStrip (hs.mem_domain ht)).ne'
  have hcont : ContinuousOn (fun t ↦ P.theta * s t 1 + P.a₃ -
      P.c₃ * (s t 1 + s t 2) / (P.k₂ + s t 0)) (Icc 0 T) :=
    ((continuousOn_const.mul hc1).add continuousOn_const).sub
      ((continuousOn_const.mul (hc1.add hc2)).div hden hne)
  exact hcont.congr fun t _ ↦ (P.perCapitaInfected_def (s t)).symm

private lemma eq_mul_exp_integral_of_hasDerivAt {T : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hderiv : ∀ τ ∈ Ioo 0 T, HasDerivAt f (f τ * g τ) τ) :
    ∀ t ∈ Icc 0 T, f t = f 0 * Real.exp (∫ τ in (0 : ℝ)..t, g τ) := by
  intro t ht
  have hf_t : ContinuousOn f (Icc 0 t) := hf.mono (Icc_subset_Icc_right ht.2)
  have hq_cont : ContinuousOn (fun τ ↦ -g τ) (Icc 0 t) :=
    hg.neg.mono (Icc_subset_Icc_right ht.2)
  have hq_int : IntervalIntegrable (fun τ ↦ -g τ) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
    exact hq_cont.integrableOn_Icc
  have hsub : Ioo 0 t ⊆ Ioo 0 T := fun τ hτ ↦ ⟨hτ.1, hτ.2.trans_le ht.2⟩
  have hle := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hf_t
    (hq_cont.mono Ioo_subset_Icc_self) hq_int (fun τ hτ ↦ hderiv τ (hsub hτ))
    (fun τ _ ↦ by simp only [neg_mul]; linarith)
  have hge := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1 hf_t.neg
    (hq_cont.mono Ioo_subset_Icc_self) hq_int (fun τ hτ ↦ (hderiv τ (hsub hτ)).neg)
    (fun τ _ ↦ by simp only [Pi.neg_apply, neg_mul, mul_neg, neg_neg]; linarith)
  rw [intervalIntegral.integral_neg, neg_neg] at hle hge
  simp only [Pi.neg_apply, neg_mul] at hge
  exact le_antisymm (by linarith) hle

/-- **Exact integrating-factor identity for prey (`x`)**: along any local forward solution in
`P.domainStrip`, `s t 0 = s₀ 0 * Real.exp (∫ τ in 0..t, P.perCapitaPrey (s τ))` for all
`t ∈ [0, T]` (correcting the missing division by `x` in the source exponential integrand). -/
theorem isLocalForwardODESol_coord_zero_eq (P : LeslieGowerParams) (hk₁ : 0 < P.k₁)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    s t 0 = s₀ 0 * Real.exp (∫ τ in (0 : ℝ)..t, P.perCapitaPrey (s τ)) := by
  have h := eq_mul_exp_integral_of_hasDerivAt (continuousOn_coord_of_localSol hs 0)
    (continuousOn_perCapitaPrey hk₁ hs)
    (fun τ hτ ↦ (hasDerivAt_coord_of_localSol hs 0 hτ).congr_deriv
      (P.mul_perCapitaPrey_eq (s τ)).symm)
    t ht
  rwa [hs.apply_zero] at h

/-- **Exact integrating-factor identity for susceptible predators (`y`)**: along any local forward
solution in `P.domainStrip`,
`s t 1 = s₀ 1 * Real.exp (∫ τ in 0..t, P.perCapitaSusceptible (s τ))` for all `t ∈ [0, T]`
(correcting the missing division by `y` in the source exponential integrand). -/
theorem isLocalForwardODESol_coord_one_eq (P : LeslieGowerParams)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    s t 1 = s₀ 1 * Real.exp (∫ τ in (0 : ℝ)..t, P.perCapitaSusceptible (s τ)) := by
  have h := eq_mul_exp_integral_of_hasDerivAt (continuousOn_coord_of_localSol hs 1)
    (continuousOn_perCapitaSusceptible hs)
    (fun τ hτ ↦ (hasDerivAt_coord_of_localSol hs 1 hτ).congr_deriv
      (P.mul_perCapitaSusceptible_eq (s τ)).symm)
    t ht
  rwa [hs.apply_zero] at h

/-- **Exact integrating-factor identity for infected predators (`z`)**: along any local forward
solution in `P.domainStrip`, `s t 2 = s₀ 2 * Real.exp (∫ τ in 0..t, P.perCapitaInfected (s τ))`
for all `t ∈ [0, T]` (correcting the missing division by `z` in the source exponential
integrand). -/
theorem isLocalForwardODESol_coord_two_eq (P : LeslieGowerParams)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    s t 2 = s₀ 2 * Real.exp (∫ τ in (0 : ℝ)..t, P.perCapitaInfected (s τ)) := by
  have h := eq_mul_exp_integral_of_hasDerivAt (continuousOn_coord_of_localSol hs 2)
    (continuousOn_perCapitaInfected hs)
    (fun τ hτ ↦ (hasDerivAt_coord_of_localSol hs 2 hτ).congr_deriv
      (P.mul_perCapitaInfected_eq (s τ)).symm)
    t ht
  rwa [hs.apply_zero] at h

/-- **Coordinatewise nonnegativity and positive invariance**: for any local forward ODE solution
in `P.domainStrip` when `0 < P.k₁`, every initially nonnegative (resp. strictly positive)
coordinate remains nonnegative (resp. strictly positive) on `[0, T]`. -/
theorem nonnegOrthant_and_posOrthant_invariant_of_isLocalForwardODESol
    (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    (∀ i : Fin 3, 0 ≤ s₀ i → ∀ t ∈ Icc 0 T, 0 ≤ s t i) ∧
      (∀ i : Fin 3, 0 < s₀ i → ∀ t ∈ Icc 0 T, 0 < s t i) := by
  refine ⟨fun i hi t ht ↦ ?_, fun i hi t ht ↦ ?_⟩
  · fin_cases i
    · change 0 ≤ s t 0
      rw [P.isLocalForwardODESol_coord_zero_eq hk₁ hs ht]
      exact mul_nonneg hi (Real.exp_pos _).le
    · change 0 ≤ s t 1
      rw [P.isLocalForwardODESol_coord_one_eq hs ht]
      exact mul_nonneg hi (Real.exp_pos _).le
    · change 0 ≤ s t 2
      rw [P.isLocalForwardODESol_coord_two_eq hs ht]
      exact mul_nonneg hi (Real.exp_pos _).le
  · fin_cases i
    · change 0 < s t 0
      rw [P.isLocalForwardODESol_coord_zero_eq hk₁ hs ht]
      exact mul_pos hi (Real.exp_pos _)
    · change 0 < s t 1
      rw [P.isLocalForwardODESol_coord_one_eq hs ht]
      exact mul_pos hi (Real.exp_pos _)
    · change 0 < s t 2
      rw [P.isLocalForwardODESol_coord_two_eq hs ht]
      exact mul_pos hi (Real.exp_pos _)

/-- Forward invariance of `Papers.arxiv_1706_09144.nonnegOrthant` for local forward ODE solutions
in
`P.domainStrip` when `0 < P.k₁`. -/
theorem nonnegOrthant_invariant_of_isLocalForwardODESol (P : LeslieGowerParams) (hk₁ : 0 < P.k₁)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    (hs₀ : s₀ ∈ nonnegOrthant) :
    ∀ t ∈ Icc 0 T, s t ∈ nonnegOrthant := fun t ht i ↦
  (P.nonnegOrthant_and_posOrthant_invariant_of_isLocalForwardODESol hk₁ hs).1 i (hs₀ i) t ht

/-- Forward invariance of `Papers.arxiv_1706_09144.posOrthant` for local forward ODE solutions in
`P.domainStrip` when `0 < P.k₁`. -/
theorem posOrthant_invariant_of_isLocalForwardODESol (P : LeslieGowerParams) (hk₁ : 0 < P.k₁)
    {s₀ : Fin 3 → ℝ} {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s)
    (hs₀ : s₀ ∈ posOrthant) :
    ∀ t ∈ Icc 0 T, s t ∈ posOrthant := fun t ht i ↦
  (P.nonnegOrthant_and_posOrthant_invariant_of_isLocalForwardODESol hk₁ hs).2 i (hs₀ i) t ht

/-! ### 2. A Priori Bounds and the Compact Trapping Box -/

/-- A priori upper bound `max (P.a₁ / P.b₁) (s₀ 0)` on the prey density starting from `s₀`. -/
noncomputable def preyBound (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) : ℝ :=
  max (P.a₁ / P.b₁) (s₀ 0)

/-- Definitional equality for `LeslieGowerParams.preyBound`. -/
theorem preyBound_def (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    P.preyBound s₀ = max (P.a₁ / P.b₁) (s₀ 0) := rfl

/-- The initial prey coordinate is bounded by `P.preyBound s₀`. -/
theorem le_preyBound_self (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    s₀ 0 ≤ P.preyBound s₀ := le_max_right _ _

/-- The prey carrying capacity `P.a₁ / P.b₁` is bounded by `P.preyBound s₀`. -/
theorem div_le_preyBound (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    P.a₁ / P.b₁ ≤ P.preyBound s₀ := le_max_left _ _

/-- When `s₀ ∈ nonnegOrthant`, `0 ≤ P.preyBound s₀`. -/
theorem preyBound_nonneg_of_mem_nonnegOrthant (P : LeslieGowerParams) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) : 0 ≤ P.preyBound s₀ :=
  (hs₀ 0).trans (P.le_preyBound_self s₀)

/-- A priori upper bound on the total predator density `y + z` starting from `s₀`. -/
noncomputable def predatorSumBound (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) : ℝ :=
  max (max P.a₂ P.a₃ * (P.k₂ + P.preyBound s₀) / min P.c₂ P.c₃) (s₀ 1 + s₀ 2)

/-- Definitional equality for `LeslieGowerParams.predatorSumBound`. -/
theorem predatorSumBound_def (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    P.predatorSumBound s₀ =
      max (max P.a₂ P.a₃ * (P.k₂ + P.preyBound s₀) / min P.c₂ P.c₃) (s₀ 1 + s₀ 2) := rfl

/-- The initial total predator density is bounded by `P.predatorSumBound s₀`. -/
theorem add_le_predatorSumBound_self (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    s₀ 1 + s₀ 2 ≤ P.predatorSumBound s₀ := le_max_right _ _

/-- When `s₀ ∈ nonnegOrthant`, `0 ≤ P.predatorSumBound s₀`. -/
theorem predatorSumBound_nonneg_of_mem_nonnegOrthant (P : LeslieGowerParams) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) : 0 ≤ P.predatorSumBound s₀ :=
  (add_nonneg (hs₀ 1) (hs₀ 2)).trans (P.add_le_predatorSumBound_self s₀)

/-- Compact trapping region in `nonnegOrthant` containing all trajectories starting at `s₀`. -/
def trappingBox (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {s ∈ nonnegOrthant | s 0 ≤ P.preyBound s₀ ∧ s 1 + s 2 ≤ P.predatorSumBound s₀}

/-- Definitional equality for `LeslieGowerParams.trappingBox`. -/
theorem trappingBox_def (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    P.trappingBox s₀ =
      {s ∈ nonnegOrthant | s 0 ≤ P.preyBound s₀ ∧ s 1 + s 2 ≤ P.predatorSumBound s₀} := rfl

@[simp, grind =]
theorem mem_trappingBox_iff {P : LeslieGowerParams} {s₀ s : Fin 3 → ℝ} :
    s ∈ P.trappingBox s₀ ↔
      s ∈ nonnegOrthant ∧ s 0 ≤ P.preyBound s₀ ∧ s 1 + s 2 ≤ P.predatorSumBound s₀ := Iff.rfl

/-- Every `s₀ ∈ nonnegOrthant` belongs to `P.trappingBox s₀`. -/
theorem mem_trappingBox_self (P : LeslieGowerParams) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) : s₀ ∈ P.trappingBox s₀ :=
  ⟨hs₀, P.le_preyBound_self s₀, P.add_le_predatorSumBound_self s₀⟩

/-- `P.trappingBox s₀` is compact in `Fin 3 → ℝ`. -/
theorem isCompact_trappingBox (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    IsCompact (P.trappingBox s₀) := by
  let R : ℝ := max 0 (max (P.preyBound s₀) (P.predatorSumBound s₀))
  have hclosed : IsClosed (P.trappingBox s₀) := by
    have heq : P.trappingBox s₀ = nonnegOrthant ∩
        ((fun s : Fin 3 → ℝ ↦ s 0) ⁻¹' Iic (P.preyBound s₀)) ∩
        ((fun s : Fin 3 → ℝ ↦ s 1 + s 2) ⁻¹' Iic (P.predatorSumBound s₀)) := by
      ext s
      simp only [mem_trappingBox_iff, mem_inter_iff, mem_preimage, mem_Iic, and_assoc]
    rw [heq]
    exact (isClosed_nonnegOrthant.inter (isClosed_Iic.preimage (continuous_apply 0))).inter
      (isClosed_Iic.preimage ((continuous_apply 1).add (continuous_apply 2)))
  have hsub : P.trappingBox s₀ ⊆ closedBall (0 : Fin 3 → ℝ) R := by
    intro s hs
    rw [mem_trappingBox_iff] at hs
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
    fin_cases i
    · exact hs.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hle : s 1 ≤ s 1 + s 2 := le_add_of_nonneg_right (hs.1 2)
      exact (hle.trans hs.2.2).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hle : s 2 ≤ s 1 + s 2 := le_add_of_nonneg_left (hs.1 1)
      exact (hle.trans hs.2.2).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) R).of_isClosed_subset hclosed hsub

/-- Whenever `0 < P.k₂`, `P.trappingBox s₀` is contained in `P.domainStrip`. -/
theorem trappingBox_subset_domainStrip (P : LeslieGowerParams) (hk₂ : 0 < P.k₂)
    (s₀ : Fin 3 → ℝ) : P.trappingBox s₀ ⊆ P.domainStrip :=
  fun _ hs ↦ P.nonnegOrthant_subset_domainStrip hk₂ hs.1

private lemma rescaled_le_logistic {f f' : ℝ → ℝ} {T r α : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t ≤ r * f t - α * (f t) ^ 2) :
    ∀ t ∈ Icc 0 T, α * f t ≤ ODE.logisticTrajectory r (α * f 0) t := by
  have hu_init : 0 ≤ α * f 0 := mul_nonneg hα.le (hf_nonneg 0 ⟨le_rfl, hT⟩)
  exact ODE.le_logisticTrajectory_of_hasDerivAt_le (r := r) (y₀ := α * f 0)
    (y := fun t ↦ α * f t) (y' := fun t ↦ α * f' t)
    hu_init (continuousOn_const.mul hf_cont) le_rfl
    (fun t ht ↦ (hf' t ht).const_mul α)
    (fun t ht ↦ by
      calc α * f' t ≤ α * (r * f t - α * (f t) ^ 2) :=
            mul_le_mul_of_nonneg_left (hineq t ht) hα.le
        _ = (r - α * f t) * (α * f t) := by ring)

private lemma rescaled_le_max_of_hasDerivAt_le {f f' : ℝ → ℝ} {T r α : ℝ}
    (hT : 0 ≤ T) (hα : 0 < α) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t ≤ r * f t - α * (f t) ^ 2) :
    ∀ t ∈ Icc 0 T, f t ≤ max (r / α) (f 0) := fun t ht ↦ by
  have hu_init : 0 ≤ α * f 0 := mul_nonneg hα.le (hf_nonneg 0 ⟨le_rfl, hT⟩)
  have h1 := rescaled_le_logistic hT hα hf_cont hf_nonneg hf' hineq t ht
  have h2 := ODE.logisticTrajectory_le_max r hu_init ht.1
  have hmax : max r (α * f 0) ≤ α * max (r / α) (f 0) :=
    max_le
      (calc r = α * (r / α) := (mul_div_cancel₀ r hα.ne').symm
        _ ≤ α * max (r / α) (f 0) := mul_le_mul_of_nonneg_left (le_max_left _ _) hα.le)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hα.le)
  exact le_of_mul_le_mul_left ((h1.trans h2).trans hmax) hα

private lemma logisticTrajectory_le_div_one_sub_exp {r y₀ t : ℝ}
    (hr : 0 < r) (hy₀ : 0 ≤ y₀) (ht : 0 < t) :
    ODE.logisticTrajectory r y₀ t ≤ r / (1 - Real.exp (-r * t)) := by
  rw [ODE.logisticTrajectory_of_ne_zero hr.ne']
  have hexp_lt : Real.exp (-r * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsub_pos : 0 < 1 - Real.exp (-r * t) := sub_pos.mpr hexp_lt
  have hden_pos : 0 < (r - y₀) * Real.exp (-r * t) + y₀ :=
    ODE.logisticTrajectory_denom_pos hr hy₀ ht.le
  rw [div_le_div_iff₀ hden_pos hsub_pos]
  have hdiff : r * ((r - y₀) * Real.exp (-r * t) + y₀) - r * y₀ * (1 - Real.exp (-r * t)) =
      r ^ 2 * Real.exp (-r * t) := by ring
  have hsq : 0 ≤ r ^ 2 * Real.exp (-r * t) := by positivity
  linarith

private lemma rescaled_le_div_one_sub_exp_of_hasDerivAt_le {f f' : ℝ → ℝ} {T r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hT : 0 < T) (hf_cont : ContinuousOn f (Icc 0 T))
    (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t ≤ r * f t - α * (f t) ^ 2) :
    f T ≤ (r / α) / (1 - Real.exp (-r * T)) := by
  have hu_init : 0 ≤ α * f 0 := mul_nonneg hα.le (hf_nonneg 0 ⟨le_rfl, hT.le⟩)
  have h1 := rescaled_le_logistic hT.le hα hf_cont hf_nonneg hf' hineq T ⟨hT.le, le_rfl⟩
  have h2 := logisticTrajectory_le_div_one_sub_exp hr hu_init hT
  calc f T = (α * f T) / α := by rw [mul_div_cancel_left₀ _ hα.ne']
    _ ≤ (r / (1 - Real.exp (-r * T))) / α := div_le_div_of_nonneg_right (h1.trans h2) hα.le
    _ = (r / α) / (1 - Real.exp (-r * T)) := by rw [div_right_comm]

private lemma vectorField_zero_le_logistic {P : LeslieGowerParams} (hP : P.IsPositive)
    {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) :
    P.vectorField s 0 ≤ P.a₁ * s 0 - P.b₁ * (s 0) ^ 2 := by
  rw [vectorField_apply_zero]
  have hden := (P.k₁_add_sq_pos hP.k₁_pos (s 0)).le
  have h1 : 0 ≤ P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hP.c₁_nonneg (sq_nonneg _)) (hs 1)) hden
  have h2 : 0 ≤ P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hP.p_nonneg hP.c₁_nonneg) (sq_nonneg _))
      (hs 2)) hden
  linarith

private lemma vectorField_predatorSum_le_logistic {P : LeslieGowerParams} (hP : P.IsPositive)
    {M : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsM : s 0 ≤ M) :
    P.vectorField s 1 + P.vectorField s 2 ≤
      max P.a₂ P.a₃ * (s 1 + s 2) - (min P.c₂ P.c₃ / (P.k₂ + M)) * (s 1 + s 2) ^ 2 := by
  rw [vectorField_apply_one, vectorField_apply_two]
  have ha1 : P.a₂ * s 1 ≤ max P.a₂ P.a₃ * s 1 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hs 1)
  have ha2 : P.a₃ * s 2 ≤ max P.a₂ P.a₃ * s 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (hs 2)
  have hc1 : min P.c₂ P.c₃ * s 1 ≤ P.c₂ * s 1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (hs 1)
  have hc2 : min P.c₂ P.c₃ * s 2 ≤ P.c₃ * s 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (hs 2)
  have hsum_nonneg : 0 ≤ s 1 + s 2 := add_nonneg (hs 1) (hs 2)
  have hc_num : min P.c₂ P.c₃ * (s 1 + s 2) ≤ P.c₂ * s 1 + P.c₃ * s 2 := by linarith
  have hc_prod : min P.c₂ P.c₃ * (s 1 + s 2) ^ 2 ≤ (P.c₂ * s 1 + P.c₃ * s 2) * (s 1 + s 2) := by
    calc min P.c₂ P.c₃ * (s 1 + s 2) ^ 2
        = (min P.c₂ P.c₃ * (s 1 + s 2)) * (s 1 + s 2) := by ring
      _ ≤ (P.c₂ * s 1 + P.c₃ * s 2) * (s 1 + s 2) := mul_le_mul_of_nonneg_right hc_num hsum_nonneg
  have hden1 : 0 < P.k₂ + s 0 := add_pos_of_pos_of_nonneg hP.k₂_pos (hs 0)
  have hden2 : P.k₂ + s 0 ≤ P.k₂ + M := add_le_add_right hsM P.k₂
  have hinv : (P.k₂ + M)⁻¹ ≤ (P.k₂ + s 0)⁻¹ := inv_anti₀ hden1 hden2
  have hc_comb : 0 ≤ (P.c₂ * s 1 + P.c₃ * s 2) * (s 1 + s 2) :=
    mul_nonneg (add_nonneg (mul_nonneg hP.c₂_pos.le (hs 1)) (mul_nonneg hP.c₃_pos.le (hs 2)))
      hsum_nonneg
  have hdiv : min P.c₂ P.c₃ / (P.k₂ + M) * (s 1 + s 2) ^ 2 ≤
      P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) + P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) := by
    calc min P.c₂ P.c₃ / (P.k₂ + M) * (s 1 + s 2) ^ 2
        = (min P.c₂ P.c₃ * (s 1 + s 2) ^ 2) * (P.k₂ + M)⁻¹ := by ring
      _ ≤ ((P.c₂ * s 1 + P.c₃ * s 2) * (s 1 + s 2)) * (P.k₂ + M)⁻¹ :=
          mul_le_mul_of_nonneg_right hc_prod (inv_nonneg.mpr (hden1.le.trans hden2))
      _ ≤ ((P.c₂ * s 1 + P.c₃ * s 2) * (s 1 + s 2)) * (P.k₂ + s 0)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hc_comb
      _ = P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) +
          P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) := by ring
  linarith

private lemma vectorField_one_le_logistic {P : LeslieGowerParams} (hP : P.IsPositive)
    {M : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsM : s 0 ≤ M) :
    P.vectorField s 1 ≤ P.a₂ * s 1 - (P.c₂ / (P.k₂ + M)) * (s 1) ^ 2 := by
  rw [vectorField_apply_one]
  have htheta : 0 ≤ P.theta * s 1 * s 2 := mul_nonneg (mul_nonneg hP.theta_pos.le (hs 1)) (hs 2)
  have hden1 : 0 < P.k₂ + s 0 := add_pos_of_pos_of_nonneg hP.k₂_pos (hs 0)
  have hden2 : P.k₂ + s 0 ≤ P.k₂ + M := add_le_add_right hsM P.k₂
  have hinv : (P.k₂ + M)⁻¹ ≤ (P.k₂ + s 0)⁻¹ := inv_anti₀ hden1 hden2
  have hsq : (s 1) ^ 2 ≤ s 1 * (s 1 + s 2) := by nlinarith [hs 1, hs 2]
  have hnum : P.c₂ * (s 1) ^ 2 ≤ P.c₂ * s 1 * (s 1 + s 2) := by
    calc P.c₂ * (s 1) ^ 2 ≤ P.c₂ * (s 1 * (s 1 + s 2)) :=
          mul_le_mul_of_nonneg_left hsq hP.c₂_pos.le
      _ = P.c₂ * s 1 * (s 1 + s 2) := by ring
  have hdiv : P.c₂ / (P.k₂ + M) * (s 1) ^ 2 ≤ P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) := by
    calc P.c₂ / (P.k₂ + M) * (s 1) ^ 2
        = (P.c₂ * (s 1) ^ 2) * (P.k₂ + M)⁻¹ := by ring
      _ ≤ (P.c₂ * s 1 * (s 1 + s 2)) * (P.k₂ + M)⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (hden1.le.trans hden2))
      _ ≤ (P.c₂ * s 1 * (s 1 + s 2)) * (P.k₂ + s 0)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (mul_nonneg hP.c₂_pos.le (hs 1)) (add_nonneg (hs 1) (hs 2)))
      _ = P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) := by ring
  linarith

/-- **A priori prey bound on local forward solutions**: under `P.IsPositive`, every local forward
solution in `P.domainStrip` starting in `nonnegOrthant` satisfies `s t 0 ≤ P.preyBound s₀` on
`[0, T]`. -/
theorem isLocalForwardODESol_prey_le_preyBound (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ∀ t ∈ Icc 0 T, s t 0 ≤ P.preyBound s₀ := by
  have hnonneg := P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hs hs₀
  have h := rescaled_le_max_of_hasDerivAt_le (f := fun t ↦ s t 0)
    (f' := fun t ↦ P.vectorField (s t) 0) hs.nonneg hP.b₁_pos
    (continuousOn_coord_of_localSol hs 0) (fun t ht ↦ hnonneg t ht 0)
    (fun t ht ↦ hasDerivAt_coord_of_localSol hs 0 ht)
    (fun t ht ↦ vectorField_zero_le_logistic hP (hnonneg t (Ioo_subset_Icc_self ht)))
  intro t ht
  simpa only [hs.apply_zero, preyBound_def] using h t ht

/-- **A priori total predator bound on local forward solutions**: under `P.IsPositive`, every
local forward solution in `P.domainStrip` starting in `nonnegOrthant` satisfies
`s t 1 + s t 2 ≤ P.predatorSumBound s₀` on `[0, T]`. -/
theorem isLocalForwardODESol_predatorSum_le_predatorSumBound (P : LeslieGowerParams)
    (hP : P.IsPositive) {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ∀ t ∈ Icc 0 T, s t 1 + s t 2 ≤ P.predatorSumBound s₀ := by
  have hnonneg := P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hs hs₀
  have hprey := P.isLocalForwardODESol_prey_le_preyBound hP hs₀ hs
  have hc_min_pos : 0 < min P.c₂ P.c₃ := lt_min hP.c₂_pos hP.c₃_pos
  have hden_pos : 0 < P.k₂ + P.preyBound s₀ :=
    add_pos_of_pos_of_nonneg hP.k₂_pos (P.preyBound_nonneg_of_mem_nonnegOrthant hs₀)
  have hα_pos : 0 < min P.c₂ P.c₃ / (P.k₂ + P.preyBound s₀) := div_pos hc_min_pos hden_pos
  have h := rescaled_le_max_of_hasDerivAt_le (f := fun t ↦ s t 1 + s t 2)
    (f' := fun t ↦ P.vectorField (s t) 1 + P.vectorField (s t) 2)
    (r := max P.a₂ P.a₃) (α := min P.c₂ P.c₃ / (P.k₂ + P.preyBound s₀))
    hs.nonneg hα_pos
    ((continuousOn_coord_of_localSol hs 1).add (continuousOn_coord_of_localSol hs 2))
    (fun t ht ↦ add_nonneg (hnonneg t ht 1) (hnonneg t ht 2))
    (fun t ht ↦ (hasDerivAt_coord_of_localSol hs 1 ht).add
      (hasDerivAt_coord_of_localSol hs 2 ht))
    (fun t ht ↦ vectorField_predatorSum_le_logistic hP (hnonneg t (Ioo_subset_Icc_self ht))
      (hprey t (Ioo_subset_Icc_self ht)))
  intro t ht
  have hres := h t ht
  rw [hs.apply_zero, div_div_eq_mul_div] at hres
  exact hres

/-- Every local forward solution in `P.domainStrip` starting at `s₀ ∈ nonnegOrthant` remains
inside the compact trapping box `P.trappingBox s₀` throughout `[0, T]`. -/
theorem isLocalForwardODESol_mem_trappingBox (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {T : ℝ} {s : ℝ → Fin 3 → ℝ}
    (hs : ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ T s) :
    ∀ t ∈ Icc 0 T, s t ∈ P.trappingBox s₀ := fun t ht ↦
  ⟨P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hs hs₀ t ht,
    P.isLocalForwardODESol_prey_le_preyBound hP hs₀ hs t ht,
    P.isLocalForwardODESol_predatorSum_le_predatorSumBound hP hs₀ hs t ht⟩

/-! ### 3. Global Existence, Uniqueness, and Semigroup Flow API -/

/-- **Global existence, uniqueness, and orthant invariance**: under `P.IsPositive`, every initial
state `s₀ ∈ nonnegOrthant` admits a unique global forward ODE solution `s` on `[0, ∞)` in
`P.domainStrip`, preserving `nonnegOrthant` and `posOrthant`. -/
theorem existsUnique_globalForwardODESol_domainStrip (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) :
    ∃ s : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ s ∧
      (∀ t ≥ 0, s t ∈ nonnegOrthant) ∧
      (s₀ ∈ posOrthant → ∀ t ≥ 0, s t ∈ posOrthant) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ y →
        EqOn y s (Ici 0) := by
  obtain ⟨s, hs_sol, hs_trap, hs_uniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    P.isOpen_domainStrip (P.locallyLipschitzOn_vectorField hP.k₁_pos)
    (P.isCompact_trappingBox s₀) (P.trappingBox_subset_domainStrip hP.k₂_pos s₀)
    (P.mem_trappingBox_self hs₀)
    (fun _ _ _ hx t ht ↦ P.isLocalForwardODESol_mem_trappingBox hP hs₀ hx t ht)
  refine ⟨s, hs_sol, fun t ht ↦ (hs_trap t ht).1, fun hs₀_pos t ht ↦ ?_, hs_uniq⟩
  exact P.posOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos (hs_sol.restrict_Icc ht) hs₀_pos
    t ⟨ht, le_rfl⟩

/-- Canonical global forward ODE solution starting at `s₀ ∈ nonnegOrthant` for `P.IsPositive`. -/
noncomputable def globalSol (P : LeslieGowerParams) (hP : P.IsPositive) (s₀ : Fin 3 → ℝ)
    (hs₀ : s₀ ∈ nonnegOrthant) : ℝ → Fin 3 → ℝ :=
  Classical.choose (P.existsUnique_globalForwardODESol_domainStrip hP hs₀)

/-- Defining specification of `LeslieGowerParams.globalSol`. -/
theorem globalSol_spec (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) :
    ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ (P.globalSol hP s₀ hs₀) ∧
      (∀ t ≥ 0, P.globalSol hP s₀ hs₀ t ∈ nonnegOrthant) ∧
      (s₀ ∈ posOrthant → ∀ t ≥ 0, P.globalSol hP s₀ hs₀ t ∈ posOrthant) ∧
      ∀ y : ℝ → Fin 3 → ℝ, ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ y →
        EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) :=
  Classical.choose_spec (P.existsUnique_globalForwardODESol_domainStrip hP hs₀)

/-- `P.globalSol hP s₀ hs₀` is a global forward ODE solution of `P.vectorField` in
`P.domainStrip`. -/
theorem globalSol_isGlobalForwardODESol (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) :
    ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ (P.globalSol hP s₀ hs₀) :=
  (P.globalSol_spec hP hs₀).1

/-- Initial value of `P.globalSol` at `t = 0`. -/
@[simp]
theorem globalSol_zero (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) : P.globalSol hP s₀ hs₀ 0 = s₀ :=
  (P.globalSol_isGlobalForwardODESol hP hs₀).apply_zero

/-- `P.globalSol` remains inside `P.domainStrip` for all `t ≥ 0`. -/
theorem globalSol_mem_domainStrip (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t ∈ P.domainStrip :=
  (P.globalSol_isGlobalForwardODESol hP hs₀).mem_domain ht

/-- `P.globalSol` remains inside `nonnegOrthant` for all `t ≥ 0`. -/
theorem globalSol_mem_nonnegOrthant (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t ∈ nonnegOrthant :=
  (P.globalSol_spec hP hs₀).2.1 t ht

/-- Every coordinate of `P.globalSol` is nonnegative for `t ≥ 0`. -/
theorem globalSol_nonneg (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    0 ≤ P.globalSol hP s₀ hs₀ t i :=
  P.globalSol_mem_nonnegOrthant hP hs₀ ht i

/-- When `s₀ ∈ posOrthant`, `P.globalSol` remains inside `posOrthant` for all `t ≥ 0`. -/
theorem globalSol_mem_posOrthant (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ posOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t ∈ posOrthant :=
  (P.globalSol_spec hP (posOrthant_subset_nonnegOrthant hs₀)).2.2.1 hs₀ t ht

/-- When `s₀ ∈ posOrthant`, every coordinate of `P.globalSol` is strictly positive for
`t ≥ 0`. -/
theorem globalSol_pos (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ posOrthant) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    0 < P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t i :=
  P.globalSol_mem_posOrthant hP hs₀ ht i

/-- `P.globalSol` remains inside `P.trappingBox s₀` for all `t ≥ 0`. -/
theorem globalSol_mem_trappingBox (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t ∈ P.trappingBox s₀ :=
  P.isLocalForwardODESol_mem_trappingBox hP hs₀
    ((P.globalSol_isGlobalForwardODESol hP hs₀).restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Right/interval derivative of `P.globalSol` on `[0, ∞)` at any `t ≥ 0`. -/
theorem globalSol_hasDerivWithinAt (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (P.globalSol hP s₀ hs₀) (P.vectorField (P.globalSol hP s₀ hs₀ t))
      (Ici 0) t :=
  (P.globalSol_isGlobalForwardODESol hP hs₀).hasDerivWithinAt ht

/-- Two-sided derivative of `P.globalSol` at any strictly positive time `0 < t`. -/
theorem globalSol_hasDerivAt_pos (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (P.globalSol hP s₀ hs₀) (P.vectorField (P.globalSol hP s₀ hs₀ t)) t :=
  (P.globalSol_isGlobalForwardODESol hP hs₀).hasDerivAt ht

/-- Continuity of `P.globalSol` on `[0, ∞)`. -/
theorem globalSol_continuousOn (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) :
    ContinuousOn (P.globalSol hP s₀ hs₀) (Ici 0) :=
  (P.globalSol_isGlobalForwardODESol hP hs₀).continuousOn

/-- Uniqueness against any global forward solution in `P.domainStrip` starting at `s₀`. -/
theorem eqOn_globalSol (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {y : ℝ → Fin 3 → ℝ}
    (hy : ODE.IsGlobalForwardODESol P.vectorField P.domainStrip s₀ y) :
    EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) :=
  (P.globalSol_spec hP hs₀).2.2.2 y hy

/-- Uniqueness against any global forward solution in `nonnegOrthant` starting at `s₀`. -/
theorem eqOn_globalSol_of_nonnegOrthant (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {y : ℝ → Fin 3 → ℝ}
    (hy : ODE.IsGlobalForwardODESol P.vectorField nonnegOrthant s₀ y) :
    EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) :=
  P.eqOn_globalSol hP hs₀ (hy.mono_domain (P.nonnegOrthant_subset_domainStrip hP.k₂_pos))

/-- Uniqueness against any global forward solution on `Set.univ` whose trajectory remains in
`P.domainStrip` for `t ≥ 0`. -/
theorem eqOn_globalSol_of_univ (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {y : ℝ → Fin 3 → ℝ}
    (hy : ODE.IsGlobalForwardODESol P.vectorField univ s₀ y)
    (hmem : ∀ t ≥ 0, y t ∈ P.domainStrip) :
    EqOn y (P.globalSol hP s₀ hs₀) (Ici 0) :=
  P.eqOn_globalSol hP hs₀ ⟨hy.apply_zero, fun t ht ↦ hmem t ht, hy.2.2⟩

/-- **Semigroup flow property**: for `t ≥ 0` and `τ ≥ 0`,
`P.globalSol hP s₀ hs₀ (t + τ)` agrees with starting `P.globalSol` at `P.globalSol hP s₀ hs₀ t`
for elapsed time `τ`. -/
theorem globalSol_add (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    P.globalSol hP s₀ hs₀ (t + τ) =
      P.globalSol hP (P.globalSol hP s₀ hs₀ t) (P.globalSol_mem_nonnegOrthant hP hs₀ ht) τ := by
  have hshift := (P.globalSol_isGlobalForwardODESol hP hs₀).shift ht
  have heq := P.eqOn_globalSol hP (P.globalSol_mem_nonnegOrthant hP hs₀ ht) hshift hτ
  rwa [add_comm] at heq

/-! ### 4. Boundedness and Uniform Ultimate Boundedness -/

/-- Pointwise prey bound along `P.globalSol`. -/
theorem globalSol_prey_le_preyBound (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t 0 ≤ P.preyBound s₀ :=
  (P.globalSol_mem_trappingBox hP hs₀ ht).2.1

/-- Pointwise total predator bound along `P.globalSol`. -/
theorem globalSol_predatorSum_le_predatorSumBound (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t 1 + P.globalSol hP s₀ hs₀ t 2 ≤ P.predatorSumBound s₀ :=
  (P.globalSol_mem_trappingBox hP hs₀ ht).2.2

/-- Pointwise total population bound along `P.globalSol` for all `t ≥ 0`. -/
theorem globalSol_sum_le_trappingBound (P : LeslieGowerParams) (hP : P.IsPositive) {s₀ : Fin 3 → ℝ}
    (hs₀ : s₀ ∈ nonnegOrthant) {t : ℝ} (ht : 0 ≤ t) :
    P.globalSol hP s₀ hs₀ t 0 + P.globalSol hP s₀ hs₀ t 1 + P.globalSol hP s₀ hs₀ t 2 ≤
      P.preyBound s₀ + P.predatorSumBound s₀ := by
  have h1 := P.globalSol_prey_le_preyBound hP hs₀ ht
  have h2 := P.globalSol_predatorSum_le_predatorSumBound hP hs₀ ht
  linarith

private lemma exists_pos_div_one_sub_exp_le {r M ε : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∀ t ≥ T, M / (1 - Real.exp (-r * t)) ≤ M + ε := by
  let θ : ℝ := ε / (M + ε)
  have hMε : 0 < M + ε := by linarith
  have hθ_pos : 0 < θ := div_pos hε hMε
  refine ⟨max 1 (-Real.log θ / r), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hsub_pos : 0 < 1 - Real.exp (-r * t) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hlog : -r * t ≤ Real.log θ := by
    have h1 : -Real.log θ / r ≤ t := (le_max_right _ _).trans ht
    have h2 : -Real.log θ ≤ t * r := (div_le_iff₀ hr).mp h1
    linarith
  have hexp_le : Real.exp (-r * t) ≤ θ := by
    calc Real.exp (-r * t) ≤ Real.exp (Real.log θ) := Real.exp_le_exp.mpr hlog
      _ = θ := Real.exp_log hθ_pos
  have hmul : (M + ε) * Real.exp (-r * t) ≤ ε := by
    calc (M + ε) * Real.exp (-r * t) ≤ (M + ε) * θ :=
          mul_le_mul_of_nonneg_left hexp_le hMε.le
      _ = ε := mul_div_cancel₀ ε hMε.ne'
  rw [div_le_iff₀ hsub_pos]
  linarith

/-- **Uniform ultimate bound on prey (`x`)**: for every `ε > 0`, there is a uniform threshold
`T ≥ 0` (independent of `s₀ ∈ nonnegOrthant`) after which
`P.globalSol hP s₀ hs₀ t 0 ≤ P.a₁ / P.b₁ + ε`. -/
theorem eventually_prey_le (P : LeslieGowerParams) (hP : P.IsPositive) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      P.globalSol hP s₀ hs₀ t 0 ≤ P.a₁ / P.b₁ + ε := by
  have hM : 0 ≤ P.a₁ / P.b₁ := div_nonneg hP.a₁_pos.le hP.b₁_pos.le
  obtain ⟨T, hT_pos, hT⟩ := exists_pos_div_one_sub_exp_le hP.a₁_pos hM hε
  refine ⟨T, hT_pos.le, fun s₀ hs₀ t ht ↦ ?_⟩
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hs_loc := (P.globalSol_isGlobalForwardODESol hP hs₀).restrict_Icc ht_pos.le
  have hnonneg := P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hs_loc hs₀
  have hlog := rescaled_le_div_one_sub_exp_of_hasDerivAt_le (f := fun τ ↦ P.globalSol hP s₀ hs₀ τ 0)
    (f' := fun τ ↦ P.vectorField (P.globalSol hP s₀ hs₀ τ) 0)
    hP.a₁_pos hP.b₁_pos ht_pos (continuousOn_coord_of_localSol hs_loc 0)
    (fun τ hτ ↦ hnonneg τ hτ 0) (fun τ hτ ↦ hasDerivAt_coord_of_localSol hs_loc 0 hτ)
    (fun τ hτ ↦ vectorField_zero_le_logistic hP (hnonneg τ (Ioo_subset_Icc_self hτ)))
  exact hlog.trans (hT t ht)

private lemma eventually_rescaled_le_of_vectorField_le (P : LeslieGowerParams) (hP : P.IsPositive)
    {f f' : (Fin 3 → ℝ) → ℝ} {r c ε : ℝ} (hr : 0 < r) (hc : 0 < c) (hε : 0 < ε)
    (hf_cont : ∀ {s₀ : Fin 3 → ℝ} {τ : ℝ} {y : ℝ → Fin 3 → ℝ},
      ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ τ y →
      ContinuousOn (fun u ↦ f (y u)) (Icc 0 τ))
    (hf_nonneg : ∀ {s : Fin 3 → ℝ}, s ∈ nonnegOrthant → 0 ≤ f s)
    (hf_deriv : ∀ {s₀ : Fin 3 → ℝ} {τ : ℝ} {y : ℝ → Fin 3 → ℝ},
      ODE.IsLocalForwardODESol P.vectorField P.domainStrip s₀ τ y →
      ∀ u ∈ Ioo 0 τ, HasDerivAt (fun v ↦ f (y v)) (f' (y u)) u)
    (hf_ineq : ∀ {M_x : ℝ} {s : Fin 3 → ℝ}, s ∈ nonnegOrthant → s 0 ≤ M_x →
      f' s ≤ r * f s - (c / (P.k₂ + M_x)) * (f s) ^ 2) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      f (P.globalSol hP s₀ hs₀ t) ≤ r * (P.k₂ + P.a₁ / P.b₁) / c + ε := by
  let δ : ℝ := (ε / 2) * c / r
  have hδ_pos : 0 < δ := div_pos (mul_pos (half_pos hε) hc) hr
  obtain ⟨T₁, hT₁_nonneg, hT₁⟩ := P.eventually_prey_le hP hδ_pos
  have hden_pos : 0 < P.k₂ + (P.a₁ / P.b₁ + δ) := by
    have hdiv : 0 ≤ P.a₁ / P.b₁ := div_nonneg hP.a₁_pos.le hP.b₁_pos.le
    linarith [hP.k₂_pos]
  let M : ℝ := r * (P.k₂ + (P.a₁ / P.b₁ + δ)) / c
  have hM_nonneg : 0 ≤ M := div_nonneg (mul_nonneg hr.le hden_pos.le) hc.le
  obtain ⟨T₂, hT₂_pos, hT₂⟩ := exists_pos_div_one_sub_exp_le hr hM_nonneg (half_pos hε)
  refine ⟨T₁ + T₂, add_nonneg hT₁_nonneg hT₂_pos.le, fun s₀ hs₀ t ht ↦ ?_⟩
  let τ : ℝ := t - T₁
  have hτ_ge : T₂ ≤ τ := by dsimp [τ]; linarith
  have hτ_pos : 0 < τ := hT₂_pos.trans_le hτ_ge
  let s₁ : Fin 3 → ℝ := P.globalSol hP s₀ hs₀ T₁
  have hs₁ : s₁ ∈ nonnegOrthant := P.globalSol_mem_nonnegOrthant hP hs₀ hT₁_nonneg
  let y : ℝ → Fin 3 → ℝ := P.globalSol hP s₁ hs₁
  have hy_loc := (P.globalSol_isGlobalForwardODESol hP hs₁).restrict_Icc hτ_pos.le
  have hnonneg := P.nonnegOrthant_invariant_of_isLocalForwardODESol hP.k₁_pos hy_loc hs₁
  have hprey_y : ∀ u ∈ Icc 0 τ, y u 0 ≤ P.a₁ / P.b₁ + δ := fun u hu ↦ by
    have heq : y u = P.globalSol hP s₀ hs₀ (T₁ + u) :=
      (P.globalSol_add hP hs₀ hT₁_nonneg hu.1).symm
    rw [heq]
    exact hT₁ s₀ hs₀ (T₁ + u) (by linarith [hu.1])
  have hα_pos : 0 < c / (P.k₂ + (P.a₁ / P.b₁ + δ)) := div_pos hc hden_pos
  have hlog := rescaled_le_div_one_sub_exp_of_hasDerivAt_le (f := fun u ↦ f (y u))
    (f' := fun u ↦ f' (y u)) hr hα_pos hτ_pos (hf_cont hy_loc)
    (fun u hu ↦ hf_nonneg (hnonneg u hu)) (fun u hu ↦ hf_deriv hy_loc u hu)
    (fun u hu ↦ hf_ineq (hnonneg u (Ioo_subset_Icc_self hu)) (hprey_y u (Ioo_subset_Icc_self hu)))
  have hy_eq : P.globalSol hP s₀ hs₀ t = y τ := by
    have ht_eq : t = T₁ + τ := by dsimp [τ]; ring
    rw [ht_eq]
    exact P.globalSol_add hP hs₀ hT₁_nonneg hτ_pos.le
  have hM_eq : r / (c / (P.k₂ + (P.a₁ / P.b₁ + δ))) = M := by
    dsimp [M]; rw [div_div_eq_mul_div]
  have hM_bound : M = r * (P.k₂ + P.a₁ / P.b₁) / c + ε / 2 := by
    have hδ_eq : r * δ / c = ε / 2 := by
      dsimp [δ]
      field_simp [hr.ne', hc.ne']
    calc M = r * (P.k₂ + P.a₁ / P.b₁) / c + r * δ / c := by dsimp [M]; ring
      _ = r * (P.k₂ + P.a₁ / P.b₁) / c + ε / 2 := by rw [hδ_eq]
  rw [hy_eq]
  calc f (y τ) ≤ (r / (c / (P.k₂ + (P.a₁ / P.b₁ + δ)))) / (1 - Real.exp (-r * τ)) := hlog
    _ = M / (1 - Real.exp (-r * τ)) := by rw [hM_eq]
    _ ≤ M + ε / 2 := hT₂ τ hτ_ge
    _ ≤ r * (P.k₂ + P.a₁ / P.b₁) / c + ε := by linarith

/-- **Uniform ultimate bound on total predators (`y + z`)**: for every `ε > 0`, there is a
uniform threshold `T ≥ 0` (independent of `s₀ ∈ nonnegOrthant`) after which
`P.globalSol hP s₀ hs₀ t 1 + P.globalSol hP s₀ hs₀ t 2 ≤`
`max P.a₂ P.a₃ * (P.k₂ + P.a₁ / P.b₁) / min P.c₂ P.c₃ + ε`. -/
theorem eventually_predatorSum_le (P : LeslieGowerParams) (hP : P.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      P.globalSol hP s₀ hs₀ t 1 + P.globalSol hP s₀ hs₀ t 2 ≤
        max P.a₂ P.a₃ * (P.k₂ + P.a₁ / P.b₁) / min P.c₂ P.c₃ + ε :=
  eventually_rescaled_le_of_vectorField_le P hP (f := fun s ↦ s 1 + s 2)
    (f' := fun s ↦ P.vectorField s 1 + P.vectorField s 2)
    (lt_of_lt_of_le hP.a₂_pos (le_max_left _ _)) (lt_min hP.c₂_pos hP.c₃_pos) hε
    (fun hy ↦ (continuousOn_coord_of_localSol hy 1).add (continuousOn_coord_of_localSol hy 2))
    (fun hs ↦ add_nonneg (hs 1) (hs 2))
    (fun hy _ hu ↦ (hasDerivAt_coord_of_localSol hy 1 hu).add
      (hasDerivAt_coord_of_localSol hy 2 hu))
    (fun hs hMx ↦ vectorField_predatorSum_le_logistic hP hs hMx)

/-- **Uniform ultimate bound on susceptible predators (`y`)**: for every `ε > 0`, there is a
uniform threshold `T ≥ 0` (independent of `s₀ ∈ nonnegOrthant`) after which
`P.globalSol hP s₀ hs₀ t 1 ≤ P.a₂ * (P.k₂ + P.a₁ / P.b₁) / P.c₂ + ε`. -/
theorem eventually_susceptible_le (P : LeslieGowerParams) (hP : P.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      P.globalSol hP s₀ hs₀ t 1 ≤ P.a₂ * (P.k₂ + P.a₁ / P.b₁) / P.c₂ + ε :=
  eventually_rescaled_le_of_vectorField_le P hP (f := fun s ↦ s 1) (f' := fun s ↦ P.vectorField s 1)
    hP.a₂_pos hP.c₂_pos hε
    (fun hy ↦ continuousOn_coord_of_localSol hy 1) (fun hs ↦ hs 1)
    (fun hy _ hu ↦ hasDerivAt_coord_of_localSol hy 1 hu)
    (fun hs hMx ↦ vectorField_one_le_logistic hP hs hMx)

/-- Ultimate asymptotic upper bound on total population `x + y + z`. -/
noncomputable def ultimateBound (P : LeslieGowerParams) : ℝ :=
  P.a₁ / P.b₁ + max P.a₂ P.a₃ * (P.k₂ + P.a₁ / P.b₁) / min P.c₂ P.c₃

/-- Definitional equality for `LeslieGowerParams.ultimateBound`. -/
theorem ultimateBound_def (P : LeslieGowerParams) :
    P.ultimateBound = P.a₁ / P.b₁ + max P.a₂ P.a₃ * (P.k₂ + P.a₁ / P.b₁) / min P.c₂ P.c₃ := rfl

/-- Under `P.IsPositive`, `0 < P.ultimateBound`. -/
theorem ultimateBound_pos (P : LeslieGowerParams) (hP : P.IsPositive) : 0 < P.ultimateBound := by
  have h1 : 0 < P.a₁ / P.b₁ := div_pos hP.a₁_pos hP.b₁_pos
  have h2 : 0 < max P.a₂ P.a₃ * (P.k₂ + P.a₁ / P.b₁) / min P.c₂ P.c₃ := by
    have ha : 0 < max P.a₂ P.a₃ := lt_of_lt_of_le hP.a₂_pos (le_max_left _ _)
    have hc : 0 < min P.c₂ P.c₃ := lt_min hP.c₂_pos hP.c₃_pos
    exact div_pos (mul_pos ha (add_pos hP.k₂_pos h1)) hc
  rw [ultimateBound_def]
  exact add_pos h1 h2

/-- Compact absorbing region `{s ∈ nonnegOrthant | s 0 + s 1 + s 2 ≤ P.ultimateBound + ε}`. -/
def absorbingBall (P : LeslieGowerParams) (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {s ∈ nonnegOrthant | s 0 + s 1 + s 2 ≤ P.ultimateBound + ε}

/-- Definitional equality for `LeslieGowerParams.absorbingBall`. -/
theorem absorbingBall_def (P : LeslieGowerParams) (ε : ℝ) :
    P.absorbingBall ε = {s ∈ nonnegOrthant | s 0 + s 1 + s 2 ≤ P.ultimateBound + ε} := rfl

@[simp, grind =]
theorem mem_absorbingBall_iff {P : LeslieGowerParams} {ε : ℝ} {s : Fin 3 → ℝ} :
    s ∈ P.absorbingBall ε ↔ s ∈ nonnegOrthant ∧ s 0 + s 1 + s 2 ≤ P.ultimateBound + ε := Iff.rfl

/-- `P.absorbingBall ε` is compact in `Fin 3 → ℝ` for every `ε : ℝ`. -/
theorem isCompact_absorbingBall (P : LeslieGowerParams) (ε : ℝ) :
    IsCompact (P.absorbingBall ε) := by
  let R : ℝ := max 0 (P.ultimateBound + ε)
  have hclosed : IsClosed (P.absorbingBall ε) := by
    have heq : P.absorbingBall ε = nonnegOrthant ∩
        ((fun s : Fin 3 → ℝ ↦ s 0 + s 1 + s 2) ⁻¹' Iic (P.ultimateBound + ε)) := by
      ext s
      simp only [mem_absorbingBall_iff, mem_inter_iff, mem_preimage, mem_Iic]
    rw [heq]
    exact isClosed_nonnegOrthant.inter
      (isClosed_Iic.preimage (((continuous_apply 0).add (continuous_apply 1)).add
        (continuous_apply 2)))
  have hsub : P.absorbingBall ε ⊆ closedBall (0 : Fin 3 → ℝ) R := by
    intro s hs
    rw [mem_absorbingBall_iff] at hs
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
    fin_cases i
    · have hle : s 0 ≤ s 0 + s 1 + s 2 := by linarith [hs.1 1, hs.1 2]
      exact (hle.trans hs.2).trans (le_max_right _ _)
    · have hle : s 1 ≤ s 0 + s 1 + s 2 := by linarith [hs.1 0, hs.1 2]
      exact (hle.trans hs.2).trans (le_max_right _ _)
    · have hle : s 2 ≤ s 0 + s 1 + s 2 := by linarith [hs.1 0, hs.1 1]
      exact (hle.trans hs.2).trans (le_max_right _ _)
  exact (isCompact_closedBall (0 : Fin 3 → ℝ) R).of_isClosed_subset hclosed hsub

/-- Whenever `0 < P.k₂`, `P.absorbingBall ε` is contained in `P.domainStrip`. -/
theorem absorbingBall_subset_domainStrip (P : LeslieGowerParams) (hk₂ : 0 < P.k₂) (ε : ℝ) :
    P.absorbingBall ε ⊆ P.domainStrip :=
  fun _ hs ↦ P.nonnegOrthant_subset_domainStrip hk₂ hs.1

/-- Under `P.IsPositive` and `0 ≤ ε`, the origin lies in `P.absorbingBall ε`. -/
theorem zero_mem_absorbingBall (P : LeslieGowerParams) (hP : P.IsPositive) {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : Fin 3 → ℝ) ∈ P.absorbingBall ε := by
  refine ⟨zero_mem_nonnegOrthant, ?_⟩
  simp only [Pi.zero_apply, add_zero]
  linarith [P.ultimateBound_pos hP]

/-- **Uniform ultimate boundedness**: under `P.IsPositive`, for every `ε > 0`, there is a uniform
entry time `T ≥ 0` such that every trajectory starting in `nonnegOrthant` lies in the compact
absorbing region `P.absorbingBall ε` for all `t ≥ T`. -/
theorem eventually_mem_absorbingBall (P : LeslieGowerParams) (hP : P.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      P.globalSol hP s₀ hs₀ t ∈ P.absorbingBall ε := by
  obtain ⟨T₁, hT₁_nonneg, hT₁⟩ := P.eventually_prey_le hP (half_pos hε)
  obtain ⟨T₂, hT₂_nonneg, hT₂⟩ := P.eventually_predatorSum_le hP (half_pos hε)
  refine ⟨max T₁ T₂, le_max_of_le_left hT₁_nonneg, fun s₀ hs₀ t ht ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := hT₁_nonneg.trans ((le_max_left T₁ T₂).trans ht)
  refine ⟨P.globalSol_mem_nonnegOrthant hP hs₀ ht_nonneg, ?_⟩
  have h1 := hT₁ s₀ hs₀ t ((le_max_left T₁ T₂).trans ht)
  have h2 := hT₂ s₀ hs₀ t ((le_max_right T₁ T₂).trans ht)
  rw [ultimateBound_def]
  linarith

end LeslieGowerParams

end Papers.arxiv_1706_09144
