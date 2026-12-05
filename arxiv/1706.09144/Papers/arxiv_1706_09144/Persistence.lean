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

public import PaperLib.Dynamics.Semigroup.Persistence
public import Papers.arxiv_1706_09144.Equilibria
public import Papers.arxiv_1706_09144.ExistenceBoundedness

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Persistence, Average Lyapunov Function, and Uniform Persistence Repair

Uniform persistence, semigroup persistence bridge, average Lyapunov function evaluations along
boundary equilibria, impossibility proofs for the source persistence conditions, and repaired
boundary-rate and explicit differential-comparison persistence theorems for the Leslie–Gower
Holling type-III eco-epidemiological model (Shaikh, Das, and Ali, `arXiv:1706.09144`,
Section 6).

## Main declarations

* `Papers.arxiv_1706_09144.LeslieGowerParams.IsPersistent`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.semiflowMap`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.IsPersistent.isUniformlyPersistentOn`: Section 6
  persistence
  definition, forward semiflow map on `Fin 3 → ℝ`, and bridge to
  `Dynamics.Semigroup.IsUniformlyPersistentOn`.
* `Papers.arxiv_1706_09144.avgLyapunov`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.avgLyapunovRate`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.hasDerivAt_avgLyapunov_eq`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.avgLyapunovRate_eqZero`–`avgLyapunovRate_eqSix`:
  average
  Lyapunov function `V(x, y, z) = x^γ₀ y^γ₁ z^γ₂`, logarithmic time-derivative rate `Π`, exact
  trajectory derivative identity, and boundary-equilibrium evaluations.
* `Papers.arxiv_1706_09144.LeslieGowerParams.paperPersistenceCond`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.not_paperPersistenceCond_one_and_two`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.not_paperPersistenceCond_three_at_eqFive`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.not_paperPersistenceCond_four_at_eqSix`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.not_paperPersistenceCond`: literal source persistence
  conditions and impossibility theorems for positive parameters.
* `Papers.arxiv_1706_09144.LeslieGowerParams.avgLyapunovRate_pos_boundary`,
  `Papers.arxiv_1706_09144.exists_repaired_boundary_pos_paramS1`: repaired boundary-equilibrium
  rate
  positivity lemma and Table 2 witness on `paramS1`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.eventually_infected_le`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_explicit_bounds`,
  `Papers.arxiv_1706_09144.isPersistent_paramPersistent`: asymptotic infected-predator upper
  bound,
  unconditional uniform persistence theorem via logistic differential comparison, and concrete
  witness on `paramPersistent`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 6 (Persistence, L416–467): `IsPersistent`, `semiflowMap`,
  `IsPersistent.isUniformlyPersistentOn`, `avgLyapunov`, `avgLyapunovRate`,
  `hasDerivAt_avgLyapunov_eq`, `avgLyapunovRate_eqZero`–`avgLyapunovRate_eqSix`, and
  `paperPersistenceCond`.

## Formalization notes

- Section 6 (L422–429): Conditions 1 and 2 of the source persistence proposition are mutually
  contradictory for positive parameters (`not_paperPersistenceCond_one_and_two`, omitting
  `+ a₂ k₂ θ` in Condition 2 relative to L443), and the prey-factor inequalities in Conditions 3
  and 4 fail identically at `E₅` (`not_paperPersistenceCond_three_at_eqFive`) and `E₆`
  (`not_paperPersistenceCond_four_at_eqSix`) because `perCapitaPrey` vanishes at positive-prey
  equilibria. We formalize the repaired boundary-equilibrium rate positivity theorem
  (`avgLyapunovRate_pos_boundary`, verified on `paramS1`, and lifted to full average-Lyapunov
  uniform persistence `IsPersistent` and `IsUniformlyPersistentOn` in
  `Papers.arxiv_1706_09144.AverageLyapunovPersistence`) and an unconditional persistence
  criterion via explicit absorbing bounds and logistic differential comparison
  (`isPersistent_of_explicit_bounds`, verified on `paramPersistent`).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_1706_09144

namespace LeslieGowerParams

/-! ### 1. Persistence Definition and Semigroup Bridge -/

/-- A positive parameter record `P` is persistent if there exists a compact subset `D` of the
strictly positive orthant `posOrthant` that every trajectory starting in `posOrthant` eventually
enters and remains in. -/
def IsPersistent (P : LeslieGowerParams) (hP : P.IsPositive) : Prop :=
  ∃ D : Set (Fin 3 → ℝ), IsCompact D ∧ D ⊆ posOrthant ∧
    ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ posOrthant),
      ∃ T ≥ (0 : ℝ), ∀ t ≥ T, P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t ∈ D

/-- Definitional equality for `LeslieGowerParams.IsPersistent`. -/
theorem isPersistent_def (P : LeslieGowerParams) (hP : P.IsPositive) :
    P.IsPersistent hP = (∃ D : Set (Fin 3 → ℝ), IsCompact D ∧ D ⊆ posOrthant ∧
      ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ posOrthant),
        ∃ T ≥ (0 : ℝ), ∀ t ≥ T, P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t ∈ D) :=
  rfl

@[simp, grind =]
theorem isPersistent_iff {P : LeslieGowerParams} {hP : P.IsPositive} :
    P.IsPersistent hP ↔ ∃ D : Set (Fin 3 → ℝ), IsCompact D ∧ D ⊆ posOrthant ∧
      ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ posOrthant),
        ∃ T ≥ (0 : ℝ), ∀ t ≥ T, P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t ∈ D :=
  Iff.rfl

/-- Forward semiflow map associated with `P.globalSol` on `nonnegOrthant`, extended by the
identity outside `nonnegOrthant` and for `t < 0`. -/
noncomputable def semiflowMap (P : LeslieGowerParams) (hP : P.IsPositive) (t : ℝ)
    (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  @dite (Fin 3 → ℝ) (s ∈ nonnegOrthant) (Classical.propDecidable _)
    (fun hs ↦ if 0 ≤ t then P.globalSol hP s hs t else s) (fun _ ↦ s)

/-- Definitional equality for `LeslieGowerParams.semiflowMap`. -/
theorem semiflowMap_def (P : LeslieGowerParams) (hP : P.IsPositive) (t : ℝ) (s : Fin 3 → ℝ) :
    P.semiflowMap hP t s =
      @dite (Fin 3 → ℝ) (s ∈ nonnegOrthant) (Classical.propDecidable _)
        (fun hs ↦ if 0 ≤ t then P.globalSol hP s hs t else s) (fun _ ↦ s) := rfl

@[simp, grind =]
theorem semiflowMap_apply_of_mem_of_nonneg (P : LeslieGowerParams) (hP : P.IsPositive)
    {t : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (ht : 0 ≤ t) :
    P.semiflowMap hP t s = P.globalSol hP s hs t := by
  classical
  rw [semiflowMap_def]
  split_ifs; rfl

/-- At `t = 0`, `P.semiflowMap hP 0` is the identity on `Fin 3 → ℝ`. -/
@[simp]
theorem semiflowMap_zero (P : LeslieGowerParams) (hP : P.IsPositive) (s : Fin 3 → ℝ) :
    P.semiflowMap hP 0 s = s := by
  by_cases hs : s ∈ nonnegOrthant
  · rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs le_rfl, P.globalSol_zero hP hs]
  · classical
    rw [semiflowMap_def]; split_ifs; rfl

/-- `P.semiflowMap hP` preserves `nonnegOrthant` for all `t : ℝ`. -/
theorem semiflowMap_mem_nonnegOrthant (P : LeslieGowerParams) (hP : P.IsPositive)
    {t : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) :
    P.semiflowMap hP t s ∈ nonnegOrthant := by
  by_cases ht : 0 ≤ t
  · rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs ht]
    exact P.globalSol_mem_nonnegOrthant hP hs ht
  · classical
    rw [semiflowMap_def]; split_ifs; exact hs

/-- `P.semiflowMap hP` preserves `posOrthant` for all `t : ℝ`. -/
theorem semiflowMap_mem_posOrthant (P : LeslieGowerParams) (hP : P.IsPositive)
    {t : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ posOrthant) :
    P.semiflowMap hP t s ∈ posOrthant := by
  by_cases ht : 0 ≤ t
  · rw [P.semiflowMap_apply_of_mem_of_nonneg hP (posOrthant_subset_nonnegOrthant hs) ht]
    exact P.globalSol_mem_posOrthant hP hs ht
  · classical
    rw [semiflowMap_def]; split_ifs <;> exact hs

/-- Semigroup property for `P.semiflowMap hP` on `nonnegOrthant` for `0 ≤ t`, `0 ≤ τ`. -/
theorem semiflowMap_add (P : LeslieGowerParams) (hP : P.IsPositive)
    {t τ : ℝ} {s : Fin 3 → ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hs : s ∈ nonnegOrthant) :
    P.semiflowMap hP (t + τ) s = P.semiflowMap hP τ (P.semiflowMap hP t s) := by
  rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs (add_nonneg ht hτ),
    P.semiflowMap_apply_of_mem_of_nonneg hP hs ht,
    P.semiflowMap_apply_of_mem_of_nonneg hP (P.globalSol_mem_nonnegOrthant hP hs ht) hτ]
  exact P.globalSol_add hP hs ht hτ

/-- **Bridge from compact-set persistence to semigroup uniform persistence**: if
`P.IsPersistent hP`, then `P.semiflowMap hP` is uniformly persistent on `nonnegOrthant` with
respect to the coordinate-minimum functional `s ↦ min (s 0) (min (s 1) (s 2))`. -/
theorem IsPersistent.isUniformlyPersistentOn {P : LeslieGowerParams} {hP : P.IsPositive}
    (h : P.IsPersistent hP) :
    Dynamics.Semigroup.IsUniformlyPersistentOn (P.semiflowMap hP) nonnegOrthant
      (fun s ↦ min (s 0) (min (s 1) (s 2))) := by
  rcases h with ⟨D, hD_comp, hD_sub, hD_ev⟩
  let ρ : (Fin 3 → ℝ) → ℝ := fun s ↦ min (s 0) (min (s 1) (s 2))
  have hρ_cont : Continuous ρ :=
    (continuous_apply 0).min ((continuous_apply 1).min (continuous_apply 2))
  obtain ⟨ε, hε, hD_ge⟩ := hD_comp.exists_forall_le' hρ_cont.continuousOn (a := (0 : ℝ))
    fun s hs ↦ lt_min (hD_sub hs 0) (lt_min (hD_sub hs 1) (hD_sub hs 2))
  refine Dynamics.Semigroup.isUniformlyPersistentOn_of_eventually_ge hε ?_ ?_
  · intro s₀ hs₀ _
    refine isCoboundedUnder_ge_of_eventually_le atTop (x := P.preyBound s₀) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs₀ ht]
    exact (min_le_left _ _).trans (P.globalSol_prey_le_preyBound hP hs₀ ht)
  · intro s₀ _ hρs₀
    have hs₀_pos : s₀ ∈ posOrthant := fun i ↦ by
      have hm := lt_min_iff.mp hρs₀; have hm' := lt_min_iff.mp hm.2
      fin_cases i
      · exact hm.1
      · exact hm'.1
      · exact hm'.2
    obtain ⟨T, _, hT⟩ := hD_ev s₀ hs₀_pos
    filter_upwards [eventually_ge_atTop (max T 0)] with t ht
    rw [P.semiflowMap_apply_of_mem_of_nonneg hP (posOrthant_subset_nonnegOrthant hs₀_pos)
      ((le_max_right T 0).trans ht)]
    exact hD_ge _ (hT t ((le_max_left T 0).trans ht))

end LeslieGowerParams

/-! ### 2. Average Lyapunov Function and Boundary Evaluations -/

/-- Average Lyapunov function `V(x, y, z) = x ^ γ₀ * y ^ γ₁ * z ^ γ₂` for weights
`γ : Fin 3 → ℝ`. -/
noncomputable def avgLyapunov (γ : Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℝ :=
  s 0 ^ γ 0 * s 1 ^ γ 1 * s 2 ^ γ 2

/-- Definitional equality for `Papers.arxiv_1706_09144.avgLyapunov`. -/
theorem avgLyapunov_def (γ : Fin 3 → ℝ) (s : Fin 3 → ℝ) :
    avgLyapunov γ s = s 0 ^ γ 0 * s 1 ^ γ 1 * s 2 ^ γ 2 := rfl

/-- On `posOrthant`, `avgLyapunov γ s` is strictly positive for every exponent vector `γ`. -/
theorem avgLyapunov_pos (γ : Fin 3 → ℝ) {s : Fin 3 → ℝ} (hs : s ∈ posOrthant) :
    0 < avgLyapunov γ s := by
  rw [avgLyapunov_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hs 0) _) (Real.rpow_pos_of_pos (hs 1) _))
    (Real.rpow_pos_of_pos (hs 2) _)

namespace LeslieGowerParams

/-- Logarithmic derivative rate `Π(x, y, z) = V̇ / V` of the average Lyapunov function along
trajectories of `P.vectorField`. -/
noncomputable def avgLyapunovRate (P : LeslieGowerParams) (γ : Fin 3 → ℝ) (s : Fin 3 → ℝ) : ℝ :=
  γ 0 * P.perCapitaPrey s + γ 1 * P.perCapitaSusceptible s + γ 2 * P.perCapitaInfected s

/-- Definitional equality for `LeslieGowerParams.avgLyapunovRate`. -/
theorem avgLyapunovRate_def (P : LeslieGowerParams) (γ : Fin 3 → ℝ) (s : Fin 3 → ℝ) :
    P.avgLyapunovRate γ s =
      γ 0 * P.perCapitaPrey s + γ 1 * P.perCapitaSusceptible s +
        γ 2 * P.perCapitaInfected s := rfl

/-- **Exact time derivative of the average Lyapunov function**: along any interior global forward
solution `s` starting at `s₀ ∈ posOrthant` and for every `t > 0`, `V(s τ)` has derivative
`V(s t) * P.avgLyapunovRate γ (s t)` at `t`. -/
theorem hasDerivAt_avgLyapunov_eq (P : LeslieGowerParams) (hP : P.IsPositive) (γ : Fin 3 → ℝ)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ posOrthant) {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ avgLyapunov γ (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) τ))
      (avgLyapunov γ (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t) *
        P.avgLyapunovRate γ (P.globalSol hP s₀ (posOrthant_subset_nonnegOrthant hs₀) t))
      t := by
  have hs₀_nn : s₀ ∈ nonnegOrthant := posOrthant_subset_nonnegOrthant hs₀
  let s : ℝ → Fin 3 → ℝ := P.globalSol hP s₀ hs₀_nn
  have hs_deriv : HasDerivAt s (P.vectorField (s t)) t := P.globalSol_hasDerivAt_pos hP hs₀_nn ht
  have hcoord (i : Fin 3) : HasDerivAt (fun τ ↦ s τ i) (P.vectorField (s t) i) t :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i (s t)).comp_hasDerivAt t hs_deriv
  have hpos (i : Fin 3) : 0 < s t i := P.globalSol_pos hP hs₀ ht.le i
  have hrpow (i : Fin 3) :
      HasDerivAt (fun τ ↦ s τ i ^ γ i)
        (γ i * s t i ^ γ i * (P.vectorField (s t) i / s t i)) t := by
    refine ((hcoord i).rpow_const (Or.inl (hpos i).ne')).congr_deriv ?_
    have hpow : s t i ^ (γ i - 1) * s t i = s t i ^ γ i := by
      calc s t i ^ (γ i - 1) * s t i = s t i ^ (γ i - 1) * s t i ^ (1 : ℝ) := by
            rw [Real.rpow_one]
        _ = s t i ^ (γ i - 1 + 1) := (Real.rpow_add (hpos i) _ _).symm
        _ = s t i ^ γ i := by ring_nf
    calc P.vectorField (s t) i * γ i * s t i ^ (γ i - 1)
        = γ i * (s t i ^ (γ i - 1) * s t i) * (P.vectorField (s t) i / s t i) := by
          field_simp [(hpos i).ne']
      _ = γ i * s t i ^ γ i * (P.vectorField (s t) i / s t i) := by rw [hpow]
  refine (((hrpow 0).fun_mul (hrpow 1)).fun_mul (hrpow 2)).congr_deriv ?_
  have hr0 : P.vectorField (s t) 0 / s t 0 = P.perCapitaPrey (s t) := by
    rw [← P.mul_perCapitaPrey_eq (s t), mul_div_cancel_left₀ _ (hpos 0).ne']
  have hr1 : P.vectorField (s t) 1 / s t 1 = P.perCapitaSusceptible (s t) := by
    rw [← P.mul_perCapitaSusceptible_eq (s t), mul_div_cancel_left₀ _ (hpos 1).ne']
  have hr2 : P.vectorField (s t) 2 / s t 2 = P.perCapitaInfected (s t) := by
    rw [← P.mul_perCapitaInfected_eq (s t), mul_div_cancel_left₀ _ (hpos 2).ne']
  rw [hr0, hr1, hr2, avgLyapunov_def, avgLyapunovRate_def]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₀ = (0, 0, 0)`. -/
theorem avgLyapunovRate_eqZero (P : LeslieGowerParams) (γ : Fin 3 → ℝ) :
    P.avgLyapunovRate γ eqZero = γ 0 * P.a₁ + γ 1 * P.a₂ + γ 2 * P.a₃ := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqZero_apply_zero, eqZero_apply_one, eqZero_apply_two]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₁ = (0, 0, a₃ k₂ / c₃)`. -/
theorem avgLyapunovRate_eqOne (P : LeslieGowerParams) (γ : Fin 3 → ℝ)
    (hc₃ : P.c₃ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.avgLyapunovRate γ P.eqOne =
      γ 0 * P.a₁ + γ 1 * ((P.a₂ * P.c₃ - P.a₃ * (P.c₂ + P.k₂ * P.theta)) / P.c₃) := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqOne_apply_zero, eqOne_apply_one, eqOne_apply_two]
  field_simp [hc₃, hk₂]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₂ = (0, a₂ k₂ / c₂, 0)`. -/
theorem avgLyapunovRate_eqTwo (P : LeslieGowerParams) (γ : Fin 3 → ℝ)
    (hc₂ : P.c₂ ≠ 0) (hk₂ : P.k₂ ≠ 0) :
    P.avgLyapunovRate γ P.eqTwo =
      γ 0 * P.a₁ + γ 2 * ((P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta) / P.c₂) := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqTwo_apply_zero, eqTwo_apply_one, eqTwo_apply_two]
  field_simp [hc₂, hk₂]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₃ = (0, y₃, z₃)`. -/
theorem avgLyapunovRate_eqThree (P : LeslieGowerParams) (γ : Fin 3 → ℝ)
    (hθ : P.theta ≠ 0) (hk₂ : P.k₂ ≠ 0) (hden : P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0) :
    P.avgLyapunovRate γ P.eqThree = γ 0 * P.a₁ := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqThree_apply_zero, eqThree_apply_one, eqThree_apply_two,
    eqThreeY_def, eqThreeZ_def]
  field_simp [hk₂, mul_ne_zero hθ hden]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₄ = (a₁ / b₁, 0, 0)`. -/
theorem avgLyapunovRate_eqFour (P : LeslieGowerParams) (γ : Fin 3 → ℝ) (hb₁ : P.b₁ ≠ 0) :
    P.avgLyapunovRate γ P.eqFour = γ 1 * P.a₂ + γ 2 * P.a₃ := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqFour_apply_zero, eqFour_apply_one, eqFour_apply_two]
  field_simp [hb₁]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₅(x₅) = (x₅, y₅(x₅), 0)`. -/
theorem avgLyapunovRate_eqFive (P : LeslieGowerParams) (γ : Fin 3 → ℝ) (x₅ : ℝ)
    (hc₂ : P.c₂ ≠ 0) (hk₁x : P.k₁ + x₅ ^ 2 ≠ 0) (hk₂x : P.k₂ + x₅ ≠ 0) :
    P.avgLyapunovRate γ (P.eqFive x₅) =
      γ 0 * (P.a₁ - (P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2)))) +
      γ 2 * ((P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta + P.a₂ * x₅ * P.theta) / P.c₂) := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqFive_apply_zero, eqFive_apply_one, eqFive_apply_two, eqFiveY_def]
  field_simp [hc₂, hk₁x, hk₂x]; ring

/-- Evaluation of `P.avgLyapunovRate` at `E₆(x₆) = (x₆, 0, z₆(x₆))`. -/
theorem avgLyapunovRate_eqSix (P : LeslieGowerParams) (γ : Fin 3 → ℝ) (x₆ : ℝ)
    (hc₃ : P.c₃ ≠ 0) (hk₁x : P.k₁ + x₆ ^ 2 ≠ 0) (hk₂x : P.k₂ + x₆ ≠ 0) :
    P.avgLyapunovRate γ (P.eqSix x₆) =
      γ 0 * ((P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) -
        x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2))) /
        (P.c₃ * (P.k₁ + x₆ ^ 2))) +
      γ 1 * ((P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / P.c₃) := by
  simp only [avgLyapunovRate_def, perCapitaPrey_def, perCapitaSusceptible_def,
    perCapitaInfected_def, eqSix_apply_zero, eqSix_apply_one, eqSix_apply_two, eqSixZ_def]
  field_simp [hc₃, hk₁x, hk₂x]; ring

/-! ### 3. Impossibility of the Source Persistence Conditions -/

/-- Literal statement of the four persistence conditions from Section 6 of the paper. -/
def paperPersistenceCond (P : LeslieGowerParams) (x₅ x₆ : ℝ) : Prop :=
  (P.a₂ * P.c₃ / P.a₃ > P.c₂ + P.k₂ * P.theta) ∧
  (P.a₃ * P.c₂ > P.a₂ * P.c₃) ∧
  (P.a₃ * P.c₂ > P.a₂ * P.c₃ ∧
    P.a₁ > P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2))) ∧
  (P.a₂ * P.c₃ / P.a₃ > P.c₂ + (P.k₂ + x₆) * P.theta ∧
    P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) >
      x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2)))

/-- Definitional equality for `LeslieGowerParams.paperPersistenceCond`. -/
theorem paperPersistenceCond_def (P : LeslieGowerParams) (x₅ x₆ : ℝ) :
    P.paperPersistenceCond x₅ x₆ =
      ((P.a₂ * P.c₃ / P.a₃ > P.c₂ + P.k₂ * P.theta) ∧ (P.a₃ * P.c₂ > P.a₂ * P.c₃) ∧
      (P.a₃ * P.c₂ > P.a₂ * P.c₃ ∧
        P.a₁ > P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2))) ∧
      (P.a₂ * P.c₃ / P.a₃ > P.c₂ + (P.k₂ + x₆) * P.theta ∧
        P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) >
          x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2)))) := rfl

@[simp, grind =]
theorem paperPersistenceCond_iff {P : LeslieGowerParams} {x₅ x₆ : ℝ} :
    P.paperPersistenceCond x₅ x₆ ↔
      (P.a₂ * P.c₃ / P.a₃ > P.c₂ + P.k₂ * P.theta) ∧ (P.a₃ * P.c₂ > P.a₂ * P.c₃) ∧
      (P.a₃ * P.c₂ > P.a₂ * P.c₃ ∧
        P.a₁ > P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2))) ∧
      (P.a₂ * P.c₃ / P.a₃ > P.c₂ + (P.k₂ + x₆) * P.theta ∧
        P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) >
          x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2))) := Iff.rfl

/-- **Conditions 1 and 2**: under `P.IsPositive`, the inequalities
`P.a₂ * P.c₃ / P.a₃ > P.c₂ + P.k₂ * P.theta` and `P.a₃ * P.c₂ > P.a₂ * P.c₃` can never hold
simultaneously. -/
theorem not_paperPersistenceCond_one_and_two (P : LeslieGowerParams) (hP : P.IsPositive) :
    ¬ (P.a₂ * P.c₃ / P.a₃ > P.c₂ + P.k₂ * P.theta ∧ P.a₃ * P.c₂ > P.a₂ * P.c₃) := by
  rintro ⟨h1, h2⟩
  have h1' : P.a₃ * (P.c₂ + P.k₂ * P.theta) < P.a₂ * P.c₃ := (lt_div_iff₀' hP.a₃_pos).mp h1
  have hpos : 0 < P.a₃ * P.k₂ * P.theta := mul_pos (mul_pos hP.a₃_pos hP.k₂_pos) hP.theta_pos
  linarith

/-- Exact prey balance identity at any positive-prey equilibrium `P.eqFive x₅`. -/
theorem eqFive_prey_balance_eq (P : LeslieGowerParams) (hP : P.IsPositive) {x₅ : ℝ}
    (hx₅ : 0 < x₅) (heq : P.vectorField (P.eqFive x₅) = 0) :
    P.a₁ = P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2)) := by
  have hf0 : P.vectorField (P.eqFive x₅) 0 = 0 := congrFun heq 0
  rw [← P.mul_perCapitaPrey_eq (P.eqFive x₅), eqFive_apply_zero] at hf0
  have hpc : P.perCapitaPrey (P.eqFive x₅) = 0 := (mul_eq_zero.mp hf0).resolve_left hx₅.ne'
  simp only [perCapitaPrey_def, eqFive_apply_zero, eqFive_apply_one, eqFive_apply_two,
    eqFiveY_def] at hpc
  field_simp [hP.c₂_pos.ne', (P.k₁_add_sq_pos hP.k₁_pos x₅).ne'] at hpc ⊢; linarith

/-- **Condition 3 at `E₅`**: whenever `P.vectorField (P.eqFive x₅) = 0` with
`0 < x₅`, the second inequality in Condition 3 fails because both sides are equal. -/
theorem not_paperPersistenceCond_three_at_eqFive (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₅ : ℝ} (hx₅ : 0 < x₅) (heq : P.vectorField (P.eqFive x₅) = 0) :
    ¬ (P.a₁ > P.b₁ * x₅ + P.a₂ * P.c₁ * x₅ * (P.k₂ + x₅) / (P.c₂ * (P.k₁ + x₅ ^ 2))) := by
  linarith [P.eqFive_prey_balance_eq hP hx₅ heq]

/-- Exact prey balance identity at any positive-prey equilibrium `P.eqSix x₆`. -/
theorem eqSix_prey_balance_eq (P : LeslieGowerParams) (hP : P.IsPositive) {x₆ : ℝ}
    (hx₆ : 0 < x₆) (heq : P.vectorField (P.eqSix x₆) = 0) :
    P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) =
      x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2)) := by
  have hf0 : P.vectorField (P.eqSix x₆) 0 = 0 := congrFun heq 0
  rw [← P.mul_perCapitaPrey_eq (P.eqSix x₆), eqSix_apply_zero] at hf0
  have hpc : P.perCapitaPrey (P.eqSix x₆) = 0 := (mul_eq_zero.mp hf0).resolve_left hx₆.ne'
  simp only [perCapitaPrey_def, eqSix_apply_zero, eqSix_apply_one, eqSix_apply_two,
    eqSixZ_def] at hpc
  field_simp [hP.c₃_pos.ne', (P.k₁_add_sq_pos hP.k₁_pos x₆).ne'] at hpc; linarith

/-- **Condition 4 at `E₆`**: whenever `P.vectorField (P.eqSix x₆) = 0` with
`0 < x₆`, the second inequality in Condition 4 fails because both sides are equal. -/
theorem not_paperPersistenceCond_four_at_eqSix (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₆ : ℝ} (hx₆ : 0 < x₆) (heq : P.vectorField (P.eqSix x₆) = 0) :
    ¬ (P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) >
      x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2))) := by
  linarith [P.eqSix_prey_balance_eq hP hx₆ heq]

/-- Under `P.IsPositive`, the source persistence conditions `P.paperPersistenceCond x₅ x₆` are
unsatisfiable for all `x₅, x₆ : ℝ`. -/
theorem not_paperPersistenceCond (P : LeslieGowerParams) (hP : P.IsPositive) (x₅ x₆ : ℝ) :
    ¬ P.paperPersistenceCond x₅ x₆ := fun h ↦
  P.not_paperPersistenceCond_one_and_two hP ⟨h.1, h.2.1⟩

/-! ### 4. Repair A: Corrected Boundary-Equilibrium Rate Positivity -/

/-- **Repair A (Corrected boundary-equilibrium `Π > 0` lemma)**: replacing Condition 2 by
`0 < P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta` and Conditions 3–4 by the transverse
eigenvalues `m₃₃(E₅) > 0` and `m₂₂(E₆) > 0` makes `P.avgLyapunovRate γ` strictly positive at all
seven boundary equilibria `E₀`–`E₆` for every choice of positive weights `γ 0, γ 1, γ 2 > 0`. -/
theorem avgLyapunovRate_pos_boundary (P : LeslieGowerParams) (hP : P.IsPositive)
    {x₅ x₆ : ℝ} (hx₅ : 0 < x₅) (hx₆ : 0 < x₆)
    (heq₅ : P.vectorField (P.eqFive x₅) = 0) (heq₆ : P.vectorField (P.eqSix x₆) = 0)
    (h1 : 0 < P.a₂ * P.c₃ - P.a₃ * (P.c₂ + P.k₂ * P.theta))
    (h2 : 0 < P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta)
    (h3 : P.k₂ * P.theta + P.c₂ - P.c₃ ≠ 0)
    (h5 : 0 < P.theta * P.eqFiveY x₅ + P.a₃ - P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂))
    (h6 : 0 < P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆)
    {γ : Fin 3 → ℝ} (hγ₀ : 0 < γ 0) (hγ₁ : 0 < γ 1) (hγ₂ : 0 < γ 2) :
    0 < P.avgLyapunovRate γ eqZero ∧ 0 < P.avgLyapunovRate γ P.eqOne ∧
    0 < P.avgLyapunovRate γ P.eqTwo ∧ 0 < P.avgLyapunovRate γ P.eqThree ∧
    0 < P.avgLyapunovRate γ P.eqFour ∧ 0 < P.avgLyapunovRate γ (P.eqFive x₅) ∧
    0 < P.avgLyapunovRate γ (P.eqSix x₆) := by
  have hhk₂_5 : P.k₂ + x₅ ≠ 0 := by linarith [hP.k₂_pos, hx₅]
  have hhk₂_6 : P.k₂ + x₆ ≠ 0 := by linarith [hP.k₂_pos, hx₆]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P.avgLyapunovRate_eqZero]
    exact add_pos (add_pos (mul_pos hγ₀ hP.a₁_pos) (mul_pos hγ₁ hP.a₂_pos)) (mul_pos hγ₂ hP.a₃_pos)
  · rw [P.avgLyapunovRate_eqOne γ hP.c₃_pos.ne' hP.k₂_pos.ne']
    exact add_pos (mul_pos hγ₀ hP.a₁_pos) (mul_pos hγ₁ (div_pos h1 hP.c₃_pos))
  · rw [P.avgLyapunovRate_eqTwo γ hP.c₂_pos.ne' hP.k₂_pos.ne']
    exact add_pos (mul_pos hγ₀ hP.a₁_pos) (mul_pos hγ₂ (div_pos h2 hP.c₂_pos))
  · rw [P.avgLyapunovRate_eqThree γ hP.theta_pos.ne' hP.k₂_pos.ne' h3]
    exact mul_pos hγ₀ hP.a₁_pos
  · rw [P.avgLyapunovRate_eqFour γ hP.b₁_pos.ne']
    exact add_pos (mul_pos hγ₁ hP.a₂_pos) (mul_pos hγ₂ hP.a₃_pos)
  · rw [P.avgLyapunovRate_eqFive γ x₅ hP.c₂_pos.ne' (P.k₁_add_sq_pos hP.k₁_pos x₅).ne' hhk₂_5]
    have hzero5 := sub_eq_zero.mpr (P.eqFive_prey_balance_eq hP hx₅ heq₅)
    have hhk₂_5' : x₅ + P.k₂ ≠ 0 := by linarith [hP.k₂_pos, hx₅]
    have heq_m33 : (P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta + P.a₂ * x₅ * P.theta) /
        P.c₂ = P.theta * P.eqFiveY x₅ + P.a₃ - P.c₃ * P.eqFiveY x₅ / (x₅ + P.k₂) := by
      rw [eqFiveY_def]; field_simp [hP.c₂_pos.ne', hhk₂_5']; ring
    rw [hzero5, mul_zero, zero_add, heq_m33]; exact mul_pos hγ₂ h5
  · rw [P.avgLyapunovRate_eqSix γ x₆ hP.c₃_pos.ne' (P.k₁_add_sq_pos hP.k₁_pos x₆).ne' hhk₂_6]
    have hzero6 : (P.a₁ * P.c₃ * (P.k₁ + x₆ ^ 2) -
        x₆ * (P.a₃ * P.c₁ * P.p * (P.k₂ + x₆) + P.b₁ * P.c₃ * (P.k₁ + x₆ ^ 2))) /
        (P.c₃ * (P.k₁ + x₆ ^ 2)) = 0 := by
      rw [sub_eq_zero.mpr (P.eqSix_prey_balance_eq hP hx₆ heq₆), zero_div]
    have hhk₂_6' : x₆ + P.k₂ ≠ 0 := by linarith [hP.k₂_pos, hx₆]
    have heq_m22 : (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / P.c₃ =
        P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆ := by
      rw [eqSixZ_def]; field_simp [hP.c₃_pos.ne', hhk₂_6']; ring
    rw [hzero6, mul_zero, zero_add, heq_m22]; exact mul_pos hγ₁ h6

end LeslieGowerParams

/-- **Concrete witness for Repair A on Table 2 parameter set `paramS1`**: there exist feasible
boundary equilibria `E₅(x₅)` (`x₅ ∈ (1 / 2, 3 / 5)`) and `E₆(x₆)` (`x₆ ∈ (59, 60)`) such that
`paramS1.avgLyapunovRate γ > 0` at all seven boundary equilibria `E₀`–`E₆` for every positive
weight vector `γ`. -/
theorem exists_repaired_boundary_pos_paramS1 :
    ∃ x₅ ∈ Set.Ioo (1 / 2 : ℝ) (3 / 5), ∃ x₆ ∈ Set.Ioo (59 : ℝ) 60,
      paramS1.vectorField (paramS1.eqFive x₅) = 0 ∧
      paramS1.vectorField (paramS1.eqSix x₆) = 0 ∧
      ∀ {γ : Fin 3 → ℝ}, 0 < γ 0 → 0 < γ 1 → 0 < γ 2 →
        0 < paramS1.avgLyapunovRate γ eqZero ∧ 0 < paramS1.avgLyapunovRate γ paramS1.eqOne ∧
        0 < paramS1.avgLyapunovRate γ paramS1.eqTwo ∧
        0 < paramS1.avgLyapunovRate γ paramS1.eqThree ∧
        0 < paramS1.avgLyapunovRate γ paramS1.eqFour ∧
        0 < paramS1.avgLyapunovRate γ (paramS1.eqFive x₅) ∧
        0 < paramS1.avgLyapunovRate γ (paramS1.eqSix x₆) := by
  have hP := paramS1_isBiological.isPositive
  have hQ0 : paramS1.polyQ.eval (1 / 2) < 0 := by
    rw [LeslieGowerParams.eval_polyQ]
    simp only [paramS1_a₁, paramS1_a₂, paramS1_b₁, paramS1_c₁, paramS1_c₂, paramS1_k₁, paramS1_k₂]
    norm_num
  have hQ1 : 0 < paramS1.polyQ.eval (3 / 5) := by
    rw [LeslieGowerParams.eval_polyQ]
    simp only [paramS1_a₁, paramS1_a₂, paramS1_b₁, paramS1_c₁, paramS1_c₂, paramS1_k₁, paramS1_k₂]
    norm_num
  obtain ⟨x₅, hx₅_mem, hx₅_eval⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 3 / 5)
    paramS1.polyQ.continuous.continuousOn ⟨hQ0, hQ1⟩
  have hR0 : paramS1.polyR.eval 59 < 0 := by
    rw [LeslieGowerParams.eval_polyR]
    simp only [paramS1_a₁, paramS1_a₃, paramS1_b₁, paramS1_c₁, paramS1_c₃, paramS1_k₁, paramS1_k₂,
      paramS1_p]; norm_num
  have hR1 : 0 < paramS1.polyR.eval 60 := by
    rw [LeslieGowerParams.eval_polyR]
    simp only [paramS1_a₁, paramS1_a₃, paramS1_b₁, paramS1_c₁, paramS1_c₃, paramS1_k₁, paramS1_k₂,
      paramS1_p]; norm_num
  obtain ⟨x₆, hx₆_mem, hx₆_eval⟩ := intermediate_value_Ioo (by norm_num : (59 : ℝ) ≤ 60)
    paramS1.polyR.continuous.continuousOn ⟨hR0, hR1⟩
  have hx₅_pos : 0 < x₅ := by linarith [hx₅_mem.1]
  have hx₆_pos : 0 < x₆ := by linarith [hx₆_mem.1]
  have heq₅ : paramS1.vectorField (paramS1.eqFive x₅) = 0 :=
    (paramS1.vectorField_eqFive_eq_zero_iff hP.c₂_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₅_pos]) hx₅_pos.ne').mpr hx₅_eval
  have heq₆ : paramS1.vectorField (paramS1.eqSix x₆) = 0 :=
    (paramS1.vectorField_eqSix_eq_zero_iff hP.c₃_pos hP.k₁_pos
      (by linarith [hP.k₂_pos, hx₆_pos]) hx₆_pos.ne').mpr hx₆_eval
  have h1 : 0 < paramS1.a₂ * paramS1.c₃ -
      paramS1.a₃ * (paramS1.c₂ + paramS1.k₂ * paramS1.theta) := by
    simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]; norm_num
  have h2 : 0 < paramS1.a₃ * paramS1.c₂ - paramS1.a₂ * paramS1.c₃ +
      paramS1.a₂ * paramS1.k₂ * paramS1.theta := by
    simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]; norm_num
  have h3 : paramS1.k₂ * paramS1.theta + paramS1.c₂ - paramS1.c₃ ≠ 0 := by
    simp only [paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]; norm_num
  have h5 : 0 < paramS1.theta * paramS1.eqFiveY x₅ + paramS1.a₃ -
      paramS1.c₃ * paramS1.eqFiveY x₅ / (x₅ + paramS1.k₂) := by
    rw [LeslieGowerParams.eqFiveY_def]
    have hhk₂ : x₅ + paramS1.k₂ ≠ 0 := by linarith [hP.k₂_pos, hx₅_pos]
    rw [show paramS1.theta * (paramS1.a₂ * (x₅ + paramS1.k₂) / paramS1.c₂) + paramS1.a₃ -
        paramS1.c₃ * (paramS1.a₂ * (x₅ + paramS1.k₂) / paramS1.c₂) / (x₅ + paramS1.k₂) =
        ((paramS1.a₃ * paramS1.c₂ - paramS1.a₂ * paramS1.c₃ +
          paramS1.a₂ * paramS1.k₂ * paramS1.theta + paramS1.a₂ * x₅ * paramS1.theta) *
          (x₅ + paramS1.k₂)) / (paramS1.c₂ * (x₅ + paramS1.k₂)) by
        field_simp [hP.c₂_pos.ne', hhk₂]; ring]
    exact div_pos (mul_pos (by nlinarith [mul_pos hP.a₂_pos (mul_pos hx₅_pos hP.theta_pos)])
      (by linarith [hP.k₂_pos, hx₅_pos])) (mul_pos hP.c₂_pos (by linarith [hP.k₂_pos, hx₅_pos]))
  have h6 : 0 < paramS1.a₂ - paramS1.c₂ * paramS1.eqSixZ x₆ / (x₆ + paramS1.k₂) -
      paramS1.theta * paramS1.eqSixZ x₆ := by
    rw [LeslieGowerParams.eqSixZ_def]
    have hhk₂ : x₆ + paramS1.k₂ ≠ 0 := by linarith [hP.k₂_pos, hx₆_pos]
    rw [show paramS1.a₂ - paramS1.c₂ * (paramS1.a₃ * (x₆ + paramS1.k₂) / paramS1.c₃) /
          (x₆ + paramS1.k₂) - paramS1.theta * (paramS1.a₃ * (x₆ + paramS1.k₂) / paramS1.c₃) =
        ((paramS1.a₂ * paramS1.c₃ - paramS1.a₃ * (paramS1.c₂ + (paramS1.k₂ + x₆) * paramS1.theta)) *
          (x₆ + paramS1.k₂)) / (paramS1.c₃ * (x₆ + paramS1.k₂)) by
        field_simp [hP.c₃_pos.ne', hhk₂]; ring]
    refine div_pos (mul_pos ?_ (by linarith [hP.k₂_pos, hx₆_pos]))
      (mul_pos hP.c₃_pos (by linarith [hP.k₂_pos, hx₆_pos]))
    simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]
    linarith [hx₆_mem.2]
  exact ⟨x₅, hx₅_mem, x₆, hx₆_mem, heq₅, heq₆, fun hγ₀ hγ₁ hγ₂ ↦
    paramS1.avgLyapunovRate_pos_boundary hP hx₅_pos hx₆_pos heq₅ heq₆ h1 h2 h3 h5 h6 hγ₀ hγ₁ hγ₂⟩

/-! ### 5. Repair B: Uniform Persistence via Differential Comparison and Concrete Witness -/

namespace LeslieGowerParams

/-- Asymptotic upper bound `X_u = a₁ / b₁` on the prey density. -/
noncomputable def preyAsymptoticBound (P : LeslieGowerParams) : ℝ := P.a₁ / P.b₁

/-- Definitional equality for `LeslieGowerParams.preyAsymptoticBound`. -/
theorem preyAsymptoticBound_def (P : LeslieGowerParams) :
    P.preyAsymptoticBound = P.a₁ / P.b₁ := rfl

/-- Asymptotic upper bound `N_u` on the total predator density `y + z`. -/
noncomputable def predatorSumAsymptoticBound (P : LeslieGowerParams) : ℝ :=
  max P.a₂ P.a₃ * (P.k₂ + P.preyAsymptoticBound) / min P.c₂ P.c₃

/-- Definitional equality for `LeslieGowerParams.predatorSumAsymptoticBound`. -/
theorem predatorSumAsymptoticBound_def (P : LeslieGowerParams) :
    P.predatorSumAsymptoticBound =
      max P.a₂ P.a₃ * (P.k₂ + P.preyAsymptoticBound) / min P.c₂ P.c₃ := rfl

/-- Asymptotic upper bound `Y_u` on the susceptible predator density `y`. -/
noncomputable def susceptibleAsymptoticBound (P : LeslieGowerParams) : ℝ :=
  P.a₂ * (P.k₂ + P.preyAsymptoticBound) / P.c₂

/-- Definitional equality for `LeslieGowerParams.susceptibleAsymptoticBound`. -/
theorem susceptibleAsymptoticBound_def (P : LeslieGowerParams) :
    P.susceptibleAsymptoticBound = P.a₂ * (P.k₂ + P.preyAsymptoticBound) / P.c₂ := rfl

/-- Asymptotic upper bound `Z_u` on the infected predator density `z`. -/
noncomputable def infectedAsymptoticBound (P : LeslieGowerParams) : ℝ :=
  (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + P.preyAsymptoticBound)) *
    P.susceptibleAsymptoticBound) * (P.k₂ + P.preyAsymptoticBound) / P.c₃

/-- Definitional equality for `LeslieGowerParams.infectedAsymptoticBound`. -/
theorem infectedAsymptoticBound_def (P : LeslieGowerParams) :
    P.infectedAsymptoticBound =
      (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + P.preyAsymptoticBound)) *
        P.susceptibleAsymptoticBound) * (P.k₂ + P.preyAsymptoticBound) / P.c₃ := rfl

private lemma hasDerivAt_globalSol_coord (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ P.globalSol hP s₀ hs₀ τ i)
      (P.vectorField (P.globalSol hP s₀ hs₀ t) i) t :=
  (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i (P.globalSol hP s₀ hs₀ t)).comp_hasDerivAt
    t (P.globalSol_hasDerivAt_pos hP hs₀ ht)

private lemma rescaled_le_div_one_sub_exp {f f' : ℝ → ℝ} {T r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hT : 0 < T)
    (hf_cont : ContinuousOn f (Icc 0 T)) (hf_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hf' : ∀ t ∈ Ioo 0 T, HasDerivAt f (f' t) t)
    (hineq : ∀ t ∈ Ioo 0 T, f' t ≤ r * f t - α * (f t) ^ 2) :
    f T ≤ (r / α) / (1 - Real.exp (-r * T)) := by
  have hu₀ : 0 ≤ α * f 0 := mul_nonneg hα.le (hf_nonneg 0 ⟨le_rfl, hT.le⟩)
  have h1 := ODE.le_logisticTrajectory_of_hasDerivAt_le (r := r) (y₀ := α * f 0)
    (y := fun t ↦ α * f t) (y' := fun t ↦ α * f' t) hu₀ (continuousOn_const.mul hf_cont) le_rfl
    (fun t ht ↦ (hf' t ht).const_mul α)
    (fun t ht ↦ by nlinarith [hineq t ht, hα.le]) T ⟨hT.le, le_rfl⟩
  have hden := ODE.logisticTrajectory_denom_pos hr hu₀ hT.le
  have hsub : 0 < 1 - Real.exp (-r * T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have h2 : ODE.logisticTrajectory r (α * f 0) T ≤ r / (1 - Real.exp (-r * T)) := by
    rw [ODE.logisticTrajectory_of_ne_zero hr.ne', div_le_div_iff₀ hden hsub]
    nlinarith [mul_nonneg (sq_nonneg r) (Real.exp_pos (-r * T)).le]
  calc f T = (α * f T) / α := (mul_div_cancel_left₀ _ hα.ne').symm
    _ ≤ (r / (1 - Real.exp (-r * T))) / α := div_le_div_of_nonneg_right (h1.trans h2) hα.le
    _ = (r / α) / (1 - Real.exp (-r * T)) := by rw [div_right_comm]

private lemma exists_pos_div_one_sub_exp_le {r M ε : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∀ t ≥ T, M / (1 - Real.exp (-r * t)) ≤ M + ε := by
  let θ := ε / (M + ε)
  have hMε : 0 < M + ε := by linarith
  refine ⟨max 1 (-Real.log θ / r), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hsub : 0 < 1 - Real.exp (-r * t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hlog : -r * t ≤ Real.log θ := by
    linarith [(div_le_iff₀ hr).mp ((le_max_right _ _).trans ht)]
  have hexp : Real.exp (-r * t) ≤ θ :=
    (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hε hMε))
  have hmul : (M + ε) * Real.exp (-r * t) ≤ ε :=
    (mul_le_mul_of_nonneg_left hexp hMε.le).trans_eq (mul_div_cancel₀ ε hMε.ne')
  rw [div_le_iff₀ hsub]; linarith

private lemma rescaled_logistic_lower_bound {y y' : ℝ → ℝ} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hy₀ : 0 < y 0) (hy_cont : ContinuousOn y (Ici 0))
    (hy' : ∀ τ > 0, HasDerivAt y (y' τ) τ)
    (hineq : ∀ τ > 0, r * y τ - α * (y τ) ^ 2 ≤ y' τ) :
    ∀ τ ≥ max 0 (Real.log (r / (α * y 0)) / r), r / (2 * α) ≤ y τ := by
  intro τ hτ
  have hτ_nn : 0 ≤ τ := (le_max_left _ _).trans hτ
  have hu₀ : 0 < α * y 0 := mul_pos hα hy₀
  have hlog : -r * τ ≤ Real.log ((α * y 0) / r) := by
    have h1 : Real.log (r / (α * y 0)) ≤ r * τ := by
      have h2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hτ) hr.le
      rw [div_mul_cancel₀ _ hr.ne'] at h2; linarith
    rw [Real.log_div hr.ne' hu₀.ne'] at h1; rw [Real.log_div hu₀.ne' hr.ne']; linarith
  have hexp : Real.exp (-r * τ) ≤ (α * y 0) / r :=
    (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (div_pos hu₀ hr))
  have hden_le : (r - α * y 0) * Real.exp (-r * τ) + α * y 0 ≤ 2 * (α * y 0) := by
    have hrexp := (mul_le_mul_of_nonneg_left hexp hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')
    nlinarith [Real.exp_pos (-r * τ)]
  have hlog_ge : r / 2 ≤ ODE.logisticTrajectory r (α * y 0) τ := by
    rw [ODE.logisticTrajectory_of_ne_zero hr.ne',
      le_div_iff₀ (ODE.logisticTrajectory_denom_pos hr hu₀.le hτ_nn)]
    nlinarith [mul_le_mul_of_nonneg_left hden_le (half_pos hr).le]
  have hcmp := ODE.logisticTrajectory_le_of_le_hasDerivAt (r := r) (y₀ := α * y 0) (T := τ)
    (y := fun u ↦ α * y u) (y' := fun u ↦ α * y' u)
    hu₀.le (continuousOn_const.mul (hy_cont.mono Icc_subset_Ici_self)) le_rfl
    (fun u hu ↦ (hy' u hu.1).const_mul α)
    (fun u hu ↦ by nlinarith [hineq u hu.1, hα.le]) τ ⟨hτ_nn, le_rfl⟩
  rw [div_le_iff₀ (mul_pos two_pos hα)]; linarith

private lemma vectorField_two_le_logistic (P : LeslieGowerParams) (hP : P.IsPositive)
    {M_x M_y : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsx : s 0 ≤ M_x) (hsy : s 1 ≤ M_y) :
    P.vectorField s 2 ≤
      (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + M_x)) * M_y) * s 2 -
        (P.c₃ / (P.k₂ + M_x)) * (s 2) ^ 2 := by
  rw [vectorField_apply_two]
  have hden1 : 0 < P.k₂ + s 0 := add_pos_of_pos_of_nonneg hP.k₂_pos (hs 0)
  have hinv : (P.k₂ + M_x)⁻¹ ≤ (P.k₂ + s 0)⁻¹ := inv_anti₀ hden1 (add_le_add_right hsx P.k₂)
  have hc3_le : P.c₃ / (P.k₂ + M_x) ≤ P.c₃ / (P.k₂ + s 0) :=
    mul_le_mul_of_nonneg_left hinv hP.c₃_pos.le
  have hcoeff : P.theta - P.c₃ / (P.k₂ + s 0) ≤ max 0 (P.theta - P.c₃ / (P.k₂ + M_x)) :=
    (sub_le_sub_left hc3_le P.theta).trans (le_max_right _ _)
  have h1 : (P.theta - P.c₃ / (P.k₂ + s 0)) * s 1 ≤
      max 0 (P.theta - P.c₃ / (P.k₂ + M_x)) * M_y :=
    (mul_le_mul_of_nonneg_right hcoeff (hs 1)).trans
      (mul_le_mul_of_nonneg_left hsy (le_max_left _ _))
  have h2 := mul_le_mul_of_nonneg_right hc3_le (sq_nonneg (s 2))
  have h1z := mul_le_mul_of_nonneg_right (add_le_add_right h1 P.a₃) (hs 2)
  linarith [show P.theta * s 1 * s 2 + P.a₃ * s 2 - P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) =
      (P.a₃ + (P.theta - P.c₃ / (P.k₂ + s 0)) * s 1) * s 2 - P.c₃ * s 2 * s 2 / (P.k₂ + s 0) by
    ring, show P.c₃ / (P.k₂ + s 0) * s 2 ^ 2 = P.c₃ * s 2 * s 2 / (P.k₂ + s 0) by ring]

private lemma infectedBound_split (P : LeslieGowerParams) (hP : P.IsPositive)
    {X Y : ℝ} (hX : 0 < P.k₂ + X) :
    (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + X)) * Y) * (P.k₂ + X) / P.c₃ =
      P.a₃ * (P.k₂ + X) / P.c₃ + max 0 (P.theta * (P.k₂ + X) / P.c₃ - 1) * Y := by
  have hmul : max 0 (P.theta - P.c₃ / (P.k₂ + X)) * ((P.k₂ + X) / P.c₃) =
      max 0 (P.theta * (P.k₂ + X) / P.c₃ - 1) := by
    have hq : 0 < (P.k₂ + X) / P.c₃ := div_pos hX hP.c₃_pos
    have heq : (P.theta - P.c₃ / (P.k₂ + X)) * ((P.k₂ + X) / P.c₃) =
        P.theta * (P.k₂ + X) / P.c₃ - 1 := by field_simp [hP.c₃_pos.ne', hX.ne']
    rcases le_or_gt (P.theta - P.c₃ / (P.k₂ + X)) 0 with hle | hlt
    · rw [max_eq_left hle, zero_mul, max_eq_left (by nlinarith)]
    · rw [max_eq_right hlt.le, heq, max_eq_right (by nlinarith)]
  calc (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + X)) * Y) * (P.k₂ + X) / P.c₃
      = P.a₃ * (P.k₂ + X) / P.c₃ +
          (max 0 (P.theta - P.c₃ / (P.k₂ + X)) * ((P.k₂ + X) / P.c₃)) * Y := by ring
    _ = P.a₃ * (P.k₂ + X) / P.c₃ + max 0 (P.theta * (P.k₂ + X) / P.c₃ - 1) * Y := by rw [hmul]

/-- **Uniform ultimate bound on infected predators (`z`)**: for every `ε > 0`, there is a
uniform threshold `T ≥ 0` (independent of `s₀ ∈ nonnegOrthant`) after which
`P.globalSol hP s₀ hs₀ t 2 ≤ P.infectedAsymptoticBound + ε`. -/
theorem eventually_infected_le (P : LeslieGowerParams) (hP : P.IsPositive)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T ≥ (0 : ℝ), ∀ (s₀ : Fin 3 → ℝ) (hs₀ : s₀ ∈ nonnegOrthant), ∀ t ≥ T,
      P.globalSol hP s₀ hs₀ t 2 ≤ P.infectedAsymptoticBound + ε := by
  let X_u := P.preyAsymptoticBound; let Y_u := P.susceptibleAsymptoticBound
  have hXu_nn : 0 ≤ X_u := div_nonneg hP.a₁_pos.le hP.b₁_pos.le
  have hYu_nn : 0 ≤ Y_u :=
    div_nonneg (mul_nonneg hP.a₂_pos.le (add_nonneg hP.k₂_pos.le hXu_nn)) hP.c₂_pos.le
  let A := P.theta * (P.k₂ + X_u) / P.c₃ - 1; let B := P.theta / P.c₃
  let C := P.a₃ / P.c₃ + max 0 A + B * Y_u + B + 1
  have hB_nn : 0 ≤ B := div_nonneg hP.theta_pos.le hP.c₃_pos.le
  have hC_pos : 0 < C := by
    linarith [div_nonneg hP.a₃_pos.le hP.c₃_pos.le, le_max_left 0 A, mul_nonneg hB_nn hYu_nn]
  let δ := min 1 ((ε / 2) / C)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hC_pos)
  have hδC : δ * C ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le).trans_eq
      (div_mul_cancel₀ _ hC_pos.ne')
  obtain ⟨Tx, hTx_nn, hTx⟩ := P.eventually_prey_le hP hδ_pos
  obtain ⟨Ty, _, hTy⟩ := P.eventually_susceptible_le hP hδ_pos
  let T₁ := max Tx Ty; let X_hi := X_u + δ; let Y_hi := Y_u + δ
  have hY_hi_nn : 0 ≤ Y_hi := add_nonneg hYu_nn hδ_pos.le
  have hden_pos : 0 < P.k₂ + X_hi := by linarith [hP.k₂_pos, hXu_nn, hδ_pos]
  let r := P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + X_hi)) * Y_hi
  let α := P.c₃ / (P.k₂ + X_hi)
  have hr_pos : 0 < r := by
    linarith [hP.a₃_pos, mul_nonneg (le_max_left 0 (P.theta - P.c₃ / (P.k₂ + X_hi))) hY_hi_nn]
  have hα_pos : 0 < α := div_pos hP.c₃_pos hden_pos
  obtain ⟨T₂, hT₂_pos, hT₂⟩ :=
    exists_pos_div_one_sub_exp_le hr_pos (div_nonneg hr_pos.le hα_pos.le) (half_pos hε)
  have hZu_eq : P.infectedAsymptoticBound = P.a₃ * (P.k₂ + X_u) / P.c₃ + max 0 A * Y_u := by
    rw [infectedAsymptoticBound_def]
    exact P.infectedBound_split hP (add_pos_of_pos_of_nonneg hP.k₂_pos hXu_nn)
  have hM_eq : r / α = P.a₃ * (P.k₂ + X_hi) / P.c₃ + max 0 (A + B * δ) * Y_hi := by
    have h1 : P.theta * (P.k₂ + X_hi) / P.c₃ - 1 = A + B * δ := by
      dsimp [A, B, X_hi]; field_simp [hP.c₃_pos.ne']; ring
    rw [show r / α = (P.a₃ + max 0 (P.theta - P.c₃ / (P.k₂ + X_hi)) * Y_hi) *
        (P.k₂ + X_hi) / P.c₃ by dsimp [r, α]; field_simp [hden_pos.ne'],
      P.infectedBound_split hP hden_pos, h1]
  have hM_bound : r / α ≤ P.infectedAsymptoticBound + ε / 2 := by
    rw [hM_eq, hZu_eq]
    have hmax_le : max 0 (A + B * δ) ≤ max 0 A + B * δ :=
      max_le (by linarith [le_max_left 0 A, mul_nonneg hB_nn hδ_pos.le])
        (by linarith [le_max_right 0 A])
    have hmul : max 0 (A + B * δ) * (Y_u + δ) ≤ max 0 A * Y_u + δ * (max 0 A + B * Y_u + B) :=
      calc max 0 (A + B * δ) * (Y_u + δ)
          ≤ (max 0 A + B * δ) * (Y_u + δ) := mul_le_mul_of_nonneg_right hmax_le hY_hi_nn
        _ = max 0 A * Y_u + δ * (max 0 A + B * Y_u + B * δ) := by ring
        _ ≤ max 0 A * Y_u + δ * (max 0 A + B * Y_u + B) := by
            gcongr; exact mul_le_of_le_one_right hB_nn (min_le_left _ _)
    have ha3_eq : P.a₃ * (P.k₂ + (X_u + δ)) / P.c₃ =
        P.a₃ * (P.k₂ + X_u) / P.c₃ + δ * (P.a₃ / P.c₃) := by ring
    dsimp [C] at hδC; dsimp [X_hi, Y_hi]; linarith
  refine ⟨T₁ + T₂, add_nonneg (le_max_of_le_left hTx_nn) hT₂_pos.le, fun s₀ hs₀ t ht ↦ ?_⟩
  let τ := t - T₁; have hτ_ge : T₂ ≤ τ := by dsimp [τ]; linarith
  let s₁ := P.globalSol hP s₀ hs₀ T₁
  have hs₁ : s₁ ∈ nonnegOrthant := P.globalSol_mem_nonnegOrthant hP hs₀ (le_max_of_le_left hTx_nn)
  have hlog := rescaled_le_div_one_sub_exp hr_pos hα_pos (hT₂_pos.trans_le hτ_ge)
    ((continuous_apply 2).comp_continuousOn ((P.globalSol_continuousOn hP hs₁).mono
      Icc_subset_Ici_self))
    (fun u hu ↦ P.globalSol_nonneg hP hs₁ hu.1 2)
    (fun u hu ↦ P.hasDerivAt_globalSol_coord hP hs₁ 2 hu.1)
    (fun u hu ↦ P.vectorField_two_le_logistic hP (P.globalSol_mem_nonnegOrthant hP hs₁ hu.1.le)
      (by rw [← P.globalSol_add hP hs₀ (le_max_of_le_left hTx_nn) hu.1.le]
          exact hTx s₀ hs₀ (T₁ + u) ((le_max_left Tx Ty).trans (by dsimp [T₁]; linarith [hu.1])))
      (by rw [← P.globalSol_add hP hs₀ (le_max_of_le_left hTx_nn) hu.1.le]
          exact hTy s₀ hs₀ (T₁ + u) ((le_max_right Tx Ty).trans (by dsimp [T₁]; linarith [hu.1]))))
  have ht_eq : P.globalSol hP s₀ hs₀ t = P.globalSol hP s₁ hs₁ τ := by
    rw [show t = T₁ + τ by dsimp [τ]; ring]
    exact P.globalSol_add hP hs₀ (le_max_of_le_left hTx_nn) (hT₂_pos.trans_le hτ_ge).le
  exact ht_eq ▸ hlog.trans ((hT₂ τ hτ_ge).trans (by linarith))

private lemma prey_quotient_le_inv_two_sqrt (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) (x : ℝ) :
    x / (P.k₁ + x ^ 2) ≤ 1 / (2 * Real.sqrt P.k₁) := by
  have hden1 : 0 < P.k₁ + x ^ 2 := P.k₁_add_sq_pos hk₁ x
  have hden2 : 0 < 2 * Real.sqrt P.k₁ := mul_pos two_pos (Real.sqrt_pos.mpr hk₁)
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have hdiff : P.k₁ + x ^ 2 - x * (2 * Real.sqrt P.k₁) = (x - Real.sqrt P.k₁) ^ 2 := by
    rw [sub_sq, Real.sq_sqrt hk₁.le]; ring
  nlinarith [sq_nonneg (x - Real.sqrt P.k₁)]

private lemma vectorField_zero_ge_logistic (P : LeslieGowerParams) (hP : P.IsPositive)
    {N_hi : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsN : s 1 + s 2 ≤ N_hi) :
    (P.a₁ - P.c₁ * max 1 P.p * N_hi / (2 * Real.sqrt P.k₁)) * s 0 - P.b₁ * (s 0) ^ 2 ≤
      P.vectorField s 0 := by
  rw [vectorField_apply_zero]
  have hq := P.prey_quotient_le_inv_two_sqrt hP.k₁_pos (s 0)
  have hsum : P.c₁ * s 1 + P.p * P.c₁ * s 2 ≤ P.c₁ * max 1 P.p * N_hi := by
    have h1 : s 1 ≤ max 1 P.p * s 1 := le_mul_of_one_le_left (hs 1) (le_max_left _ _)
    have h2 : P.p * s 2 ≤ max 1 P.p * s 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (hs 2)
    calc P.c₁ * s 1 + P.p * P.c₁ * s 2 = P.c₁ * (s 1 + P.p * s 2) := by ring
      _ ≤ P.c₁ * (max 1 P.p * (s 1 + s 2)) := mul_le_mul_of_nonneg_left (by linarith) hP.c₁_nonneg
      _ ≤ P.c₁ * (max 1 P.p * N_hi) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsN (zero_le_one.trans (le_max_left _ _))) hP.c₁_nonneg
      _ = P.c₁ * max 1 P.p * N_hi := by ring
  have hsqrt_pos : 0 < 2 * Real.sqrt P.k₁ := mul_pos two_pos (Real.sqrt_pos.mpr hP.k₁_pos)
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hq (hs 0)) hsum
    (add_nonneg (mul_nonneg hP.c₁_nonneg (hs 1))
      (mul_nonneg (mul_nonneg hP.p_nonneg hP.c₁_nonneg) (hs 2)))
    (mul_nonneg (hs 0) (div_nonneg zero_le_one hsqrt_pos.le))
  linarith [show P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) +
      P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2) =
      s 0 * (s 0 / (P.k₁ + s 0 ^ 2)) * (P.c₁ * s 1 + P.p * P.c₁ * s 2) by ring,
    show s 0 * (1 / (2 * Real.sqrt P.k₁)) * (P.c₁ * max 1 P.p * N_hi) =
      (P.c₁ * max 1 P.p * N_hi / (2 * Real.sqrt P.k₁)) * s 0 by ring]

private lemma vectorField_one_ge_logistic (P : LeslieGowerParams) (hP : P.IsPositive)
    {Z_hi : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsz : s 2 ≤ Z_hi) :
    (P.a₂ - (P.c₂ / P.k₂ + P.theta) * Z_hi) * s 1 - (P.c₂ / P.k₂) * (s 1) ^ 2 ≤
      P.vectorField s 1 := by
  rw [vectorField_apply_one]
  have hc2_le : P.c₂ / (P.k₂ + s 0) ≤ P.c₂ / P.k₂ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hP.k₂_pos (le_add_of_nonneg_right (hs 0))) hP.c₂_pos.le
  have hz_term : (P.c₂ / (P.k₂ + s 0) + P.theta) * s 2 ≤ (P.c₂ / P.k₂ + P.theta) * Z_hi :=
    mul_le_mul (by linarith) hsz (hs 2)
      (add_nonneg (div_nonneg hP.c₂_pos.le hP.k₂_pos.le) hP.theta_pos.le)
  have hy_sq := mul_le_mul_of_nonneg_right hc2_le (sq_nonneg (s 1))
  have hlin := mul_le_mul_of_nonneg_right (sub_le_sub_left hz_term P.a₂) (hs 1)
  linarith [show P.a₂ * s 1 - P.c₂ * s 1 * (s 1 + s 2) / (P.k₂ + s 0) - P.theta * s 1 * s 2 =
    (P.a₂ - (P.c₂ / (P.k₂ + s 0) + P.theta) * s 2) * s 1 - P.c₂ / (P.k₂ + s 0) * (s 1) ^ 2 by ring]

private lemma vectorField_two_ge_logistic (P : LeslieGowerParams) (hP : P.IsPositive)
    {Y_hi : ℝ} {s : Fin 3 → ℝ} (hs : s ∈ nonnegOrthant) (hsy : s 1 ≤ Y_hi) :
    (P.a₃ - max 0 (P.c₃ / P.k₂ - P.theta) * Y_hi) * s 2 - (P.c₃ / P.k₂) * (s 2) ^ 2 ≤
      P.vectorField s 2 := by
  rw [vectorField_apply_two]
  have hc3_le : P.c₃ / (P.k₂ + s 0) ≤ P.c₃ / P.k₂ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ hP.k₂_pos (le_add_of_nonneg_right (hs 0))) hP.c₃_pos.le
  have hcoeff : -max 0 (P.c₃ / P.k₂ - P.theta) ≤ P.theta - P.c₃ / (P.k₂ + s 0) := by
    linarith [le_max_right 0 (P.c₃ / P.k₂ - P.theta)]
  have hy_term : -max 0 (P.c₃ / P.k₂ - P.theta) * Y_hi ≤ (P.theta - P.c₃ / (P.k₂ + s 0)) * s 1 :=
    (mul_le_mul_of_nonpos_left hsy (neg_nonpos.mpr (le_max_left _ _))).trans
      (mul_le_mul_of_nonneg_right hcoeff (hs 1))
  have hz_sq := mul_le_mul_of_nonneg_right hc3_le (sq_nonneg (s 2))
  have hlin := mul_le_mul_of_nonneg_right (by linarith :
    P.a₃ - max 0 (P.c₃ / P.k₂ - P.theta) * Y_hi ≤ P.a₃ + (P.theta - P.c₃ / (P.k₂ + s 0)) * s 1)
    (hs 2)
  linarith [show P.theta * s 1 * s 2 + P.a₃ * s 2 - P.c₃ * s 2 * (s 1 + s 2) / (P.k₂ + s 0) =
    (P.a₃ + (P.theta - P.c₃ / (P.k₂ + s 0)) * s 1) * s 2 - P.c₃ / (P.k₂ + s 0) * (s 2) ^ 2 by ring]

private lemma margin_pos_of_mul_lt {a C M : ℝ} (hC : 0 ≤ C) (h : C * M < a) :
    0 < (a - C * M) / (2 * (C + 1)) ∧ 0 < a - C * (M + (a - C * M) / (2 * (C + 1))) := by
  let ε : ℝ := (a - C * M) / (2 * (C + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by linarith)
  have hCε : C * ε ≤ (a - C * M) / 2 := by
    calc C * ε ≤ (C + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = (a - C * M) / 2 := by dsimp [ε]; field_simp [show (C + 1) ≠ 0 by linarith]
  exact ⟨hε, by linarith⟩

private lemma globalSol_coord_lower (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₁ : Fin 3 → ℝ} (hs₁ : s₁ ∈ posOrthant) (i : Fin 3) {r α τ : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hge : ∀ u > 0, r * P.globalSol hP s₁ (posOrthant_subset_nonnegOrthant hs₁) u i -
      α * (P.globalSol hP s₁ (posOrthant_subset_nonnegOrthant hs₁) u i) ^ 2 ≤
      P.vectorField (P.globalSol hP s₁ (posOrthant_subset_nonnegOrthant hs₁) u) i)
    (hτ : max 0 (Real.log (r / (α * s₁ i)) / r) ≤ τ) :
    r / (2 * α) ≤ P.globalSol hP s₁ (posOrthant_subset_nonnegOrthant hs₁) τ i := by
  have hs₁_nn := posOrthant_subset_nonnegOrthant hs₁
  exact rescaled_logistic_lower_bound (y := fun u ↦ P.globalSol hP s₁ hs₁_nn u i) hr hα
    (by simpa only [P.globalSol_zero hP hs₁_nn] using hs₁ i)
    ((continuous_apply i).comp_continuousOn (P.globalSol_continuousOn hP hs₁_nn))
    (fun u hu ↦ P.hasDerivAt_globalSol_coord hP hs₁_nn i hu) hge τ
    (by simpa only [P.globalSol_zero hP hs₁_nn] using hτ)

/-- **Repair B (Unconditional uniform persistence via differential comparison)**: under
`P.IsPositive`, if the three explicit open persistence inequalities hold against the asymptotic
upper bounds `N_u = P.predatorSumAsymptoticBound`, `Y_u = P.susceptibleAsymptoticBound`, and
`Z_u = P.infectedAsymptoticBound`, then `P.IsPersistent hP` holds unconditionally (via an explicit
compact box `D = [x_lo, X_hi] × [y_lo, Y_hi] × [z_lo, Z_hi] ⊂ posOrthant`). -/
theorem isPersistent_of_explicit_bounds (P : LeslieGowerParams) (hP : P.IsPositive)
    (h_prey : P.c₁ * max 1 P.p * P.predatorSumAsymptoticBound / (2 * Real.sqrt P.k₁) < P.a₁)
    (h_inf : max 0 (P.c₃ / P.k₂ - P.theta) * P.susceptibleAsymptoticBound < P.a₃)
    (h_susc : (P.c₂ / P.k₂ + P.theta) * P.infectedAsymptoticBound < P.a₂) :
    P.IsPersistent hP := by
  let C₁ := P.c₁ * max 1 P.p / (2 * Real.sqrt P.k₁)
  let C₂ := max 0 (P.c₃ / P.k₂ - P.theta); let C₃ := P.c₂ / P.k₂ + P.theta
  have hsqrt_pos : 0 < 2 * Real.sqrt P.k₁ := mul_pos two_pos (Real.sqrt_pos.mpr hP.k₁_pos)
  have hC₁_nn : 0 ≤ C₁ :=
    div_nonneg (mul_nonneg hP.c₁_nonneg (zero_le_one.trans (le_max_left _ _))) hsqrt_pos.le
  have h_prey' : C₁ * P.predatorSumAsymptoticBound < P.a₁ := by
    dsimp [C₁]; linarith [show C₁ * P.predatorSumAsymptoticBound =
      P.c₁ * max 1 P.p * P.predatorSumAsymptoticBound / (2 * Real.sqrt P.k₁) by dsimp [C₁]; ring]
  let ε₁ := (P.a₁ - C₁ * P.predatorSumAsymptoticBound) / (2 * (C₁ + 1))
  let ε₂ := (P.a₃ - C₂ * P.susceptibleAsymptoticBound) / (2 * (C₂ + 1))
  let ε₃ := (P.a₂ - C₃ * P.infectedAsymptoticBound) / (2 * (C₃ + 1))
  obtain ⟨hε₁_pos, hr_x_pos'⟩ := margin_pos_of_mul_lt hC₁_nn h_prey'
  obtain ⟨hε₂_pos, hr_z_pos⟩ := margin_pos_of_mul_lt (le_max_left 0 _) h_inf
  obtain ⟨hε₃_pos, hr_y_pos⟩ :=
    margin_pos_of_mul_lt (add_pos (div_pos hP.c₂_pos hP.k₂_pos) hP.theta_pos).le h_susc
  let X_hi := P.preyAsymptoticBound + 1; let N_hi := P.predatorSumAsymptoticBound + ε₁
  let Y_hi := P.susceptibleAsymptoticBound + ε₂; let Z_hi := P.infectedAsymptoticBound + ε₃
  let r_x := P.a₁ - P.c₁ * max 1 P.p * N_hi / (2 * Real.sqrt P.k₁)
  let r_y := P.a₂ - (P.c₂ / P.k₂ + P.theta) * Z_hi
  let r_z := P.a₃ - max 0 (P.c₃ / P.k₂ - P.theta) * Y_hi
  have hr_x_pos : 0 < r_x := by
    have heq : P.c₁ * max 1 P.p * N_hi / (2 * Real.sqrt P.k₁) = C₁ * N_hi := by
      dsimp [C₁, N_hi]; ring
    dsimp [r_x]; linarith [hr_x_pos', heq]
  have hα_y : 0 < P.c₂ / P.k₂ := div_pos hP.c₂_pos hP.k₂_pos
  have hα_z : 0 < P.c₃ / P.k₂ := div_pos hP.c₃_pos hP.k₂_pos
  let x_lo := r_x / (2 * P.b₁); let y_lo := r_y / (2 * (P.c₂ / P.k₂))
  let z_lo := r_z / (2 * (P.c₃ / P.k₂))
  let D : Set (Fin 3 → ℝ) :=
    {s | x_lo ≤ s 0 ∧ s 0 ≤ X_hi ∧ y_lo ≤ s 1 ∧ s 1 ≤ Y_hi ∧ z_lo ≤ s 2 ∧ s 2 ≤ Z_hi}
  have hD_comp : IsCompact D := by
    have hDB : D = Set.pi Set.univ (fun i : Fin 3 ↦
        match i with | 0 => Icc x_lo X_hi | 1 => Icc y_lo Y_hi | 2 => Icc z_lo Z_hi) := by
      ext s
      refine ⟨fun ⟨h0l, h0u, h1l, h1u, h2l, h2u⟩ i _ ↦ ?_, fun h ↦
        ⟨(h 0 (mem_univ _)).1, (h 0 (mem_univ _)).2, (h 1 (mem_univ _)).1,
          (h 1 (mem_univ _)).2, (h 2 (mem_univ _)).1, (h 2 (mem_univ _)).2⟩⟩
      fin_cases i <;> exact ⟨‹_›, ‹_›⟩
    rw [hDB]; refine isCompact_univ_pi fun i ↦ ?_; fin_cases i <;> exact isCompact_Icc
  have hD_sub : D ⊆ posOrthant := fun s hs i ↦ by
    fin_cases i
    · exact (div_pos hr_x_pos (by positivity [hP.b₁_pos])).trans_le hs.1
    · exact (div_pos hr_y_pos (by positivity)).trans_le hs.2.2.1
    · exact (div_pos hr_z_pos (by positivity)).trans_le hs.2.2.2.2.1
  obtain ⟨Tx, hTx_nn, hTx⟩ := P.eventually_prey_le hP zero_lt_one
  obtain ⟨TN, _, hTN⟩ := P.eventually_predatorSum_le hP hε₁_pos
  obtain ⟨Ty, _, hTy⟩ := P.eventually_susceptible_le hP hε₂_pos
  obtain ⟨Tz, _, hTz⟩ := P.eventually_infected_le hP hε₃_pos
  let T_up := max (max Tx TN) (max Ty Tz)
  have hT_up_nn : 0 ≤ T_up := le_max_of_le_left (le_max_of_le_left hTx_nn)
  have hle_up : Tx ≤ T_up ∧ TN ≤ T_up ∧ Ty ≤ T_up ∧ Tz ≤ T_up :=
    ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  refine ⟨D, hD_comp, hD_sub, fun s₀ hs₀ ↦ ?_⟩
  have hs₀_nn := posOrthant_subset_nonnegOrthant hs₀
  let s₁ := P.globalSol hP s₀ hs₀_nn T_up
  have hs₁_pos := P.globalSol_mem_posOrthant hP hs₀ hT_up_nn
  have hs₁_nn := posOrthant_subset_nonnegOrthant hs₁_pos
  let Δx := max 0 (Real.log (r_x / (P.b₁ * s₁ 0)) / r_x)
  let Δy := max 0 (Real.log (r_y / (P.c₂ / P.k₂ * s₁ 1)) / r_y)
  let Δz := max 0 (Real.log (r_z / (P.c₃ / P.k₂ * s₁ 2)) / r_z)
  let Δ := max Δx (max Δy Δz)
  have hΔ_nn : 0 ≤ Δ := le_max_of_le_left (le_max_left _ _)
  refine ⟨T_up + Δ, add_nonneg hT_up_nn hΔ_nn, fun t ht ↦ ?_⟩
  let τ := t - T_up; have hτ_Δ : Δ ≤ τ := by dsimp [τ]; linarith
  have hst_eq : P.globalSol hP s₀ hs₀_nn t = P.globalSol hP s₁ hs₁_nn τ := by
    rw [show t = T_up + τ by dsimp [τ]; ring]
    exact P.globalSol_add hP hs₀_nn hT_up_nn (hΔ_nn.trans hτ_Δ)
  have hx_low := P.globalSol_coord_lower hP hs₁_pos 0 hr_x_pos hP.b₁_pos
    (fun u hu ↦ P.vectorField_zero_ge_logistic hP (P.globalSol_mem_nonnegOrthant hP hs₁_nn hu.le)
      (by rw [← P.globalSol_add hP hs₀_nn hT_up_nn hu.le]
          exact hTN s₀ hs₀_nn (T_up + u) (hle_up.2.1.trans (by linarith [hu]))))
    ((le_max_left Δx _).trans hτ_Δ)
  have hy_low := P.globalSol_coord_lower hP hs₁_pos 1 hr_y_pos hα_y
    (fun u hu ↦ P.vectorField_one_ge_logistic hP (P.globalSol_mem_nonnegOrthant hP hs₁_nn hu.le)
      (by rw [← P.globalSol_add hP hs₀_nn hT_up_nn hu.le]
          exact hTz s₀ hs₀_nn (T_up + u) (hle_up.2.2.2.trans (by linarith [hu]))))
    ((le_trans (le_max_left Δy Δz) (le_max_right Δx _)).trans hτ_Δ)
  have hz_low := P.globalSol_coord_lower hP hs₁_pos 2 hr_z_pos hα_z
    (fun u hu ↦ P.vectorField_two_ge_logistic hP (P.globalSol_mem_nonnegOrthant hP hs₁_nn hu.le)
      (by rw [← P.globalSol_add hP hs₀_nn hT_up_nn hu.le]
          exact hTy s₀ hs₀_nn (T_up + u) (hle_up.2.2.1.trans (by linarith [hu]))))
    ((le_trans (le_max_right Δy Δz) (le_max_right Δx _)).trans hτ_Δ)
  refine ⟨by rw [hst_eq]; exact hx_low, ?_, by rw [hst_eq]; exact hy_low, ?_,
    by rw [hst_eq]; exact hz_low, ?_⟩
  · exact hTx s₀ hs₀_nn t (hle_up.1.trans (by linarith))
  · exact hTy s₀ hs₀_nn t (hle_up.2.2.1.trans (by linarith))
  · exact hTz s₀ hs₀_nn t (hle_up.2.2.2.trans (by linarith))

end LeslieGowerParams

/-- **Concrete persistence witness**: `paramPersistent` satisfies `IsPersistent` (verified via
`isPersistent_of_explicit_bounds`). -/
theorem isPersistent_paramPersistent :
    paramPersistent.IsPersistent paramPersistent_isBiological.isPositive := by
  refine paramPersistent.isPersistent_of_explicit_bounds paramPersistent_isBiological.isPositive
    ?_ ?_ ?_
  · rw [LeslieGowerParams.predatorSumAsymptoticBound_def, LeslieGowerParams.preyAsymptoticBound_def]
    simp only [paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃, paramPersistent_b₁,
      paramPersistent_c₁, paramPersistent_c₂, paramPersistent_c₃, paramPersistent_k₁,
      paramPersistent_k₂, paramPersistent_p]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · rw [LeslieGowerParams.susceptibleAsymptoticBound_def, LeslieGowerParams.preyAsymptoticBound_def]
    simp only [paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃, paramPersistent_b₁,
      paramPersistent_c₂, paramPersistent_c₃, paramPersistent_k₂, paramPersistent_theta]; norm_num
  · rw [LeslieGowerParams.infectedAsymptoticBound_def,
      LeslieGowerParams.susceptibleAsymptoticBound_def, LeslieGowerParams.preyAsymptoticBound_def]
    simp only [paramPersistent_a₁, paramPersistent_a₂, paramPersistent_a₃, paramPersistent_b₁,
      paramPersistent_c₂, paramPersistent_c₃, paramPersistent_k₂, paramPersistent_theta]; norm_num

/-- `paramPersistent.semiflowMap` is uniformly persistent on `nonnegOrthant` with respect to
`s ↦ min (s 0) (min (s 1) (s 2))`. -/
theorem isUniformlyPersistentOn_paramPersistent :
    Dynamics.Semigroup.IsUniformlyPersistentOn
      (paramPersistent.semiflowMap paramPersistent_isBiological.isPositive) nonnegOrthant
      (fun s ↦ min (s 0) (min (s 1) (s 2))) :=
  isPersistent_paramPersistent.isUniformlyPersistentOn

end Papers.arxiv_1706_09144
