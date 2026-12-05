module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v3), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2019 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.ThermostatDefs
public import Papers.arxiv_1710_07160.JunctionViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Twofold Convexification, Constant-Velocity Switching Value Functions, and Lemma 3.3

This module formalizes the twofold junction convexification set, periodic switching controls, the
constant-velocity switching value function `\bar{V}_ε`, Lemma 3.3, and the approximate
supersolution estimates of Bagagiolo and Maggistro (`arXiv:1710.07160v3`) under standard Lean
axioms:

1. **Twofold convexification (`A_0`, `u_0(0)`)**: compactness, nonemptiness, and minimum
   attainment of `twofoldA0` and `twofoldConvexVal`.
2. **Periodic switching control and `\bar{V}_ε` (`\label{vbarrainfinito}`, `\label{eq:vbarra}`,
   `\label{uguaglianzavbarra}`)**: measurable alternating control `twoBranchPeriodicCtrl`,
   constant-velocity switching value function `twofoldBarVal`, exact discounted-cost integral
   representations, boundary equalities at `±ε`, and exact match with the two-branch delayed
   thermostat on constant branch dynamics and costs.
3. **Derivatives, uniform convergence, Lemma 3.3 (`\label{lem:vbarra}`, `\label{DifferenzaNulla}`),
   and supersolution bounds (`\label{Hamiltonianatrovata}`)**: smoothness and exact derivatives of
   `twofoldBarVal`, uniform convergence of values to `u_0(0)` and derivatives to a common slope on
   `[-ε, ε]` as `ε → 0⁺`, exact ODE identities at `0`, and approximate supersolution inequalities
   including one-sided subgradient versions on `(-ε, ε]` and `[-ε, ε)`.

## Main declarations

* `twofoldA0`, `isCompact_twofoldA0`, `nonempty_twofoldA0`, `twofoldConvexVal`,
  `exists_mem_twofoldA0_eq`, `twofoldConvexVal_le`, `le_twofoldConvexVal`
* `twoBranchPeriodicCtrl`, `measurable_twoBranchPeriodicCtrl`, `twofoldBarVal`,
  `twofoldBarVal_true_eq_integral`, `twofoldBarVal_false_eq_integral`,
  `twofoldBarVal_neg_eps_eq`, `twofoldBarVal_pos_eps_eq`,
  `twofoldBarVal_eq_discountedCost_true`, `twofoldBarVal_eq_discountedCost_false`
* `hasDerivAt_twofoldBarVal_true`, `hasDerivAt_twofoldBarVal_false`, `contDiff_twofoldBarVal`,
  `twofoldBarVal_tendsto_uniform`, `deriv_twofoldBarVal_tendsto_uniform`,
  `lemma_3_4_deriv_diff_tendsto`, `lemma_3_4_of_mem_twofoldA0`
* `twofoldBarVal_ode_eq_zero_true`, `twofoldBarVal_ode_eq_zero_false`,
  `twofoldBarVal_supersol_approx_true`, `twofoldBarVal_supersol_approx_false`,
  `twofoldBarVal_supersol_subgrad_true`, `twofoldBarVal_supersol_subgrad_false`

## Source correspondence

* `(11)`–`(12)` (`\label{eq:date}`, `\label{eq:A0}`): `twofoldA0`, `twofoldConvexVal`,
  `exists_mem_twofoldA0_eq`.
* `(17)`–`(20)` (`\label{vbarrainfinito}`, `\label{eq:vbarra}`, `\label{uguaglianzavbarra}`):
  `twoBranchPeriodicCtrl`, `twofoldBarVal`, `twofoldBarVal_true_eq_integral`,
  `twofoldBarVal_false_eq_integral`, `twofoldBarVal_neg_eps_eq`, `twofoldBarVal_pos_eps_eq`,
  `twofoldBarVal_eq_discountedCost_true`, `twofoldBarVal_eq_discountedCost_false`.
* Lemma 3.3 (`\label{lem:vbarra}`, `\label{DifferenzaNulla}`): `twofoldBarVal_tendsto_uniform`,
  `deriv_twofoldBarVal_tendsto_uniform`, `lemma_3_4_deriv_diff_tendsto`,
  `lemma_3_4_of_mem_twofoldA0`.
* `(23)` (`\label{Hamiltonianatrovata}`): `twofoldBarVal_ode_eq_zero_true`,
  `twofoldBarVal_ode_eq_zero_false`, `twofoldBarVal_supersol_approx_true`,
  `twofoldBarVal_supersol_approx_false`, `twofoldBarVal_supersol_subgrad_true`,
  `twofoldBarVal_supersol_subgrad_false`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Twofold Convexification (`A_0`, `u_0(0)`), Lemma 3.3, and 2-Branch Bounds -/

section TwofoldConvexification

variable {A : Type*}

/-- Twofold junction convexification set `A_0` (`\label{eq:A0}`): triples `(μ, a_{-1}, a_1)` in
`[0, 1] × A × A` balancing `f_1(0, a_1) ≤ 0` and `f_{-1}(0, a_{-1}) ≥ 0` at `0`. -/
def twofoldA0 (f₁ f₂ : ℝ → A → ℝ) : Set (ℝ × A × A) :=
  {z | z.1 ∈ Set.Icc 0 1 ∧ z.1 * f₂ 0 z.2.1 + (1 - z.1) * f₁ 0 z.2.2 = 0 ∧
    f₁ 0 z.2.2 ≤ 0 ∧ 0 ≤ f₂ 0 z.2.1}

theorem twofoldA0_def (f₁ f₂ : ℝ → A → ℝ) :
    twofoldA0 f₁ f₂ = {z | z.1 ∈ Set.Icc 0 1 ∧
      z.1 * f₂ 0 z.2.1 + (1 - z.1) * f₁ 0 z.2.2 = 0 ∧ f₁ 0 z.2.2 ≤ 0 ∧ 0 ≤ f₂ 0 z.2.1} := by
  rw [twofoldA0]

@[grind =]
theorem mem_twofoldA0_iff {f₁ f₂ : ℝ → A → ℝ} {z : ℝ × A × A} :
    z ∈ twofoldA0 f₁ f₂ ↔ z.1 ∈ Set.Icc 0 1 ∧
      z.1 * f₂ 0 z.2.1 + (1 - z.1) * f₁ 0 z.2.2 = 0 ∧ f₁ 0 z.2.2 ≤ 0 ∧ 0 ≤ f₂ 0 z.2.1 := by
  rw [twofoldA0_def]; rfl

/-- Compactness of `twofoldA0 f₁ f₂` under compact `A` and continuous branch dynamics. -/
theorem isCompact_twofoldA0 [TopologicalSpace A] [CompactSpace A] {f₁ f₂ : ℝ → A → ℝ}
    (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂) :
    IsCompact (twofoldA0 f₁ f₂) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (A × A))) :=
    isCompact_Icc.prod isCompact_univ
  have hf1c : Continuous fun z : ℝ × A × A ↦ f₁ 0 z.2.2 :=
    (hf₁.continuous_right 0).comp (continuous_snd.comp continuous_snd)
  have hf2c : Continuous fun z : ℝ × A × A ↦ f₂ 0 z.2.1 :=
    (hf₂.continuous_right 0).comp (continuous_fst.comp continuous_snd)
  have hcl : IsClosed {z : ℝ × A × A | z.1 * f₂ 0 z.2.1 + (1 - z.1) * f₁ 0 z.2.2 = 0 ∧
      f₁ 0 z.2.2 ≤ 0 ∧ 0 ≤ f₂ 0 z.2.1} :=
    (isClosed_eq ((continuous_fst.mul hf2c).add ((continuous_const.sub continuous_fst).mul hf1c))
      continuous_const).inter ((isClosed_le hf1c continuous_const).inter
      (isClosed_le continuous_const hf2c))
  have heq : twofoldA0 f₁ f₂ = (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (A × A))) ∩
      {z : ℝ × A × A | z.1 * f₂ 0 z.2.1 + (1 - z.1) * f₁ 0 z.2.2 = 0 ∧
        f₁ 0 z.2.2 ≤ 0 ∧ 0 ≤ f₂ 0 z.2.1} := by
    ext z; simp [mem_twofoldA0_iff]
  rw [heq]; exact hcomp.inter_right hcl

/-- Nonemptiness of `twofoldA0 f₁ f₂` whenever there exist inward-pointing controls on both
branches at `0`. -/
theorem nonempty_twofoldA0 {f₁ f₂ : ℝ → A → ℝ}
    (h : ∃ a₁ a₂ : A, f₁ 0 a₁ ≤ 0 ∧ 0 ≤ f₂ 0 a₂) : (twofoldA0 f₁ f₂).Nonempty := by
  rcases h with ⟨a₁, a₂, h1, h2⟩
  by_cases h20 : f₂ 0 a₂ = 0
  · exact ⟨(1, a₂, a₁), mem_twofoldA0_iff.mpr ⟨⟨by norm_num, le_rfl⟩, by simp [h20], h1, h2⟩⟩
  · have h2p : 0 < f₂ 0 a₂ := lt_of_le_of_ne h2 (Ne.symm h20)
    have hden : 0 < f₂ 0 a₂ - f₁ 0 a₁ := by linarith
    refine ⟨(-f₁ 0 a₁ / (f₂ 0 a₂ - f₁ 0 a₁), a₂, a₁), mem_twofoldA0_iff.mpr
      ⟨⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩, ?_, h1, h2⟩⟩
    field_simp; ring

/-- Twofold junction convexification value `u_0(0)` (`\label{eq:date}`). -/
def twofoldConvexVal (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) : ℝ :=
  (1 / lam) * sInf {c : ℝ | ∃ z ∈ twofoldA0 f₁ f₂, c = z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2}

theorem twofoldConvexVal_def (lam : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) :
    twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ = (1 / lam) *
      sInf {c : ℝ | ∃ z ∈ twofoldA0 f₁ f₂, c = z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2} := by
  rw [twofoldConvexVal]

private lemma bddBelow_twofoldCostSet [TopologicalSpace A] {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) :
    BddBelow {c : ℝ | ∃ z ∈ twofoldA0 f₁ f₂, c = z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hμ := (mem_twofoldA0_iff.mp hz).1
  exact add_nonneg (mul_nonneg hμ.1 (hℓ₂.nonneg 0 z.2.1))
    (mul_nonneg (sub_nonneg.mpr hμ.2) (hℓ₁.nonneg 0 z.2.2))

/-- Minimum attainment for `twofoldConvexVal` on compact `A`. -/
theorem exists_mem_twofoldA0_eq [TopologicalSpace A] [CompactSpace A] (lam : ℝ)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hf₁ : IsBranchDynamics f₁) (hf₂ : IsBranchDynamics f₂)
    (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂) (hne : (twofoldA0 f₁ f₂).Nonempty) :
    ∃ z ∈ twofoldA0 f₁ f₂, twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ =
      (1 / lam) * (z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2) := by
  let g : ℝ × A × A → ℝ := fun z ↦ z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2
  have hg : Continuous g :=
    (continuous_fst.mul ((hℓ₂.continuous_right 0).comp (continuous_fst.comp continuous_snd))).add
      ((continuous_const.sub continuous_fst).mul
        ((hℓ₁.continuous_right 0).comp (continuous_snd.comp continuous_snd)))
  rcases (isCompact_twofoldA0 hf₁ hf₂).exists_isMinOn hne hg.continuousOn with ⟨z, hz, hmin⟩
  refine ⟨z, hz, ?_⟩
  rw [twofoldConvexVal_def]; congr 1
  refine le_antisymm (csInf_le (bddBelow_twofoldCostSet hℓ₁ hℓ₂) ⟨z, hz, rfl⟩)
    (le_csInf ⟨g z, z, hz, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩; exact hmin hw

/-- Upper bound on `twofoldConvexVal` by any admissible triple in `twofoldA0 f₁ f₂`. -/
theorem twofoldConvexVal_le [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} (hℓ₁ : IsBranchCost ℓ₁) (hℓ₂ : IsBranchCost ℓ₂)
    {z : ℝ × A × A} (hz : z ∈ twofoldA0 f₁ f₂) :
    twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ ≤
      (1 / lam) * (z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2) := by
  rw [twofoldConvexVal_def]
  exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_twofoldCostSet hℓ₁ hℓ₂) ⟨z, hz, rfl⟩)
    (by positivity)

/-- Lower bound on `twofoldConvexVal` from a uniform lower bound on `twofoldA0 f₁ f₂`. -/
theorem le_twofoldConvexVal {lam C : ℝ} (hlam : 0 < lam) {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ}
    (hne : (twofoldA0 f₁ f₂).Nonempty)
    (hC : ∀ z ∈ twofoldA0 f₁ f₂, C ≤ (1 / lam) * (z.1 * ℓ₂ 0 z.2.1 + (1 - z.1) * ℓ₁ 0 z.2.2)) :
    C ≤ twofoldConvexVal lam f₁ f₂ ℓ₁ ℓ₂ := by
  rcases hne with ⟨z₀, hz₀⟩
  rw [twofoldConvexVal_def, one_div, ← div_eq_inv_mul, le_div_iff₀ hlam]
  refine le_csInf ⟨z₀.1 * ℓ₂ 0 z₀.2.1 + (1 - z₀.1) * ℓ₁ 0 z₀.2.2, z₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := mul_le_mul_of_nonneg_left (hC z hz) hlam.le
  rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hlam), one_mul] at h1
  linarith

end TwofoldConvexification

/-! ### Section 2: Periodic Switching Control and Constant-Velocity `\bar{V}_ε` -/

section TwofoldBarVal

variable {A : Type*}

/-- Periodic alternating control with initial offset `T₀` and phase durations `T₁`, `T₂`:
returns `a₁` on `(-∞, T₀)` and on `[T₀ + k(T₁ + T₂) + T₂, T₀ + (k + 1)(T₁ + T₂))`, and `a₂` on
`[T₀ + k(T₁ + T₂), T₀ + k(T₁ + T₂) + T₂)` for each `k : ℕ`. -/
def twoBranchPeriodicCtrl (T₀ T₁ T₂ : ℝ) (a₁ a₂ : A) (t : ℝ) : A :=
  if t < T₀ then a₁
  else
    let s := t - T₀
    let P := T₁ + T₂
    let r := s - (⌊s / P⌋ : ℝ) * P
    if r < T₂ then a₂ else a₁

theorem twoBranchPeriodicCtrl_def (T₀ T₁ T₂ : ℝ) (a₁ a₂ : A) (t : ℝ) :
    twoBranchPeriodicCtrl T₀ T₁ T₂ a₁ a₂ t =
      if t < T₀ then a₁
      else if t - T₀ - (⌊(t - T₀) / (T₁ + T₂)⌋ : ℝ) * (T₁ + T₂) < T₂ then a₂ else a₁ := by
  rw [twoBranchPeriodicCtrl]

/-- Measurability of the periodic alternating control `twoBranchPeriodicCtrl`. -/
theorem measurable_twoBranchPeriodicCtrl [MeasurableSpace A]
    (T₀ T₁ T₂ : ℝ) (a₁ a₂ : A) :
    Measurable (twoBranchPeriodicCtrl T₀ T₁ T₂ a₁ a₂) := by
  have heq : twoBranchPeriodicCtrl T₀ T₁ T₂ a₁ a₂ = fun t ↦
      if t < T₀ then a₁
      else if t - T₀ - (⌊(t - T₀) / (T₁ + T₂)⌋ : ℝ) * (T₁ + T₂) < T₂ then a₂ else a₁ :=
    funext (twoBranchPeriodicCtrl_def T₀ T₁ T₂ a₁ a₂)
  rw [heq]
  have hcast : Measurable fun z : ℤ ↦ (z : ℝ) := measurable_from_top
  have hrem : Measurable fun t : ℝ ↦
      t - T₀ - (⌊(t - T₀) / (T₁ + T₂)⌋ : ℝ) * (T₁ + T₂) :=
    (measurable_id.sub measurable_const).sub
      ((hcast.comp (((measurable_id.sub measurable_const).div_const (T₁ + T₂)).floor)).mul
        measurable_const)
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite (measurableSet_Iio.preimage hrem) measurable_const measurable_const)

/-- Constant-velocity two-branch switching value function `\bar{V}_ε(x, b)`
(`\label{vbarrainfinito}`, `\label{eq:vbarra}`) associated with constant controls `a₁` on branch
`+1` (`true`) and `a₂` on branch `-1` (`false`). -/
def twofoldBarVal (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (b : Bool) (x : ℝ) : ℝ :=
  let T₁ := 2 * ε / (-f₁ 0 a₁)
  let T₂ := 2 * ε / (f₂ 0 a₂)
  let c₁ := ((1 - Real.exp (-lam * T₁)) / lam) * ℓ₁ 0 a₁
  let c₂ := ((1 - Real.exp (-lam * T₂)) / lam) * ℓ₂ 0 a₂
  let V_minus := (c₂ + Real.exp (-lam * T₂) * c₁) / (1 - Real.exp (-lam * (T₁ + T₂)))
  let V_plus := (c₁ + Real.exp (-lam * T₁) * c₂) / (1 - Real.exp (-lam * (T₁ + T₂)))
  if b then
    ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam) * ℓ₁ 0 a₁ +
      Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) * V_minus
  else
    ((1 - Real.exp (-lam * (ε - x) / (f₂ 0 a₂))) / lam) * ℓ₂ 0 a₂ +
      Real.exp (-lam * (ε - x) / (f₂ 0 a₂)) * V_plus

theorem twofoldBarVal_def (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (b : Bool) (x : ℝ) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ b x =
      let T₁ := 2 * ε / (-f₁ 0 a₁)
      let T₂ := 2 * ε / (f₂ 0 a₂)
      let c₁ := ((1 - Real.exp (-lam * T₁)) / lam) * ℓ₁ 0 a₁
      let c₂ := ((1 - Real.exp (-lam * T₂)) / lam) * ℓ₂ 0 a₂
      let V_minus := (c₂ + Real.exp (-lam * T₂) * c₁) / (1 - Real.exp (-lam * (T₁ + T₂)))
      let V_plus := (c₁ + Real.exp (-lam * T₁) * c₂) / (1 - Real.exp (-lam * (T₁ + T₂)))
      if b then
        ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam) * ℓ₁ 0 a₁ +
          Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) * V_minus
      else
        ((1 - Real.exp (-lam * (ε - x) / (f₂ 0 a₂))) / lam) * ℓ₂ 0 a₂ +
          Real.exp (-lam * (ε - x) / (f₂ 0 a₂)) * V_plus := by
  rw [twofoldBarVal]

/-- Closed-form boundary value of `twofoldBarVal` at `(-ε, true)`. -/
theorem twofoldBarVal_true_neg_eps (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε) =
      (((1 - Real.exp (-lam * (2 * ε / f₂ 0 a₂))) / lam) * ℓ₂ 0 a₂ +
        Real.exp (-lam * (2 * ε / f₂ 0 a₂)) *
          (((1 - Real.exp (-lam * (2 * ε / (-f₁ 0 a₁)))) / lam) * ℓ₁ 0 a₁)) /
        (1 - Real.exp (-lam * (2 * ε / (-f₁ 0 a₁) + 2 * ε / f₂ 0 a₂))) := by
  rw [twofoldBarVal_def]; simp [neg_add_cancel]

/-- Closed-form boundary value of `twofoldBarVal` at `(ε, false)`. -/
theorem twofoldBarVal_false_pos_eps (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε =
      (((1 - Real.exp (-lam * (2 * ε / (-f₁ 0 a₁)))) / lam) * ℓ₁ 0 a₁ +
        Real.exp (-lam * (2 * ε / (-f₁ 0 a₁))) *
          (((1 - Real.exp (-lam * (2 * ε / f₂ 0 a₂))) / lam) * ℓ₂ 0 a₂)) /
        (1 - Real.exp (-lam * (2 * ε / (-f₁ 0 a₁) + 2 * ε / f₂ 0 a₂))) := by
  rw [twofoldBarVal_def]; simp [sub_self]

/-- Evaluation of `twofoldBarVal` on branch `true` (`+1`) in terms of its value at `-ε`. -/
theorem twofoldBarVal_true (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (x : ℝ) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x =
      ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam) * ℓ₁ 0 a₁ +
        Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) *
          twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε) := by
  rw [twofoldBarVal_def, twofoldBarVal_true_neg_eps]; simp

/-- Evaluation of `twofoldBarVal` on branch `false` (`-1`) in terms of its value at `ε`. -/
theorem twofoldBarVal_false (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (x : ℝ) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x =
      ((1 - Real.exp (-lam * (ε - x) / (f₂ 0 a₂))) / lam) * ℓ₂ 0 a₂ +
        Real.exp (-lam * (ε - x) / (f₂ 0 a₂)) *
          twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε := by
  rw [twofoldBarVal_def, twofoldBarVal_false_pos_eps]; simp

private lemma integral_exp_neg_mul_const {lam T C : ℝ} (hlam : 0 < lam) :
    (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * C) = ((1 - Real.exp (-lam * T)) / lam) * C := by
  rw [intervalIntegral.integral_mul_const]; congr 1
  have hd : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam) (Real.exp (-lam * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-lam * s) / lam)
        (-(Real.exp (-lam * t) * (-lam)) / lam) t := by
      simpa using (((hasDerivAt_id t).const_mul (-lam)).exp.fun_neg).div_const lam
    have hval : -(Real.exp (-lam * t) * (-lam)) / lam = Real.exp (-lam * t) := by
      field_simp [hlam.ne']
    rwa [hval] at h1
  have hint : IntervalIntegrable (fun s ↦ Real.exp (-lam * s)) volume 0 T :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [mul_zero, Real.exp_zero]; field_simp; ring

/-- Exact renewal / integral representation `(19)` (`\label{eq:vbarra}`) of
`twofoldBarVal ... true x`. -/
theorem twofoldBarVal_true_eq_integral {lam ε : ℝ} (hlam : 0 < lam)
    (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (x : ℝ) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x =
      (∫ t in (0 : ℝ)..((x + ε) / (-f₁ 0 a₁)), Real.exp (-lam * t) * ℓ₁ 0 a₁) +
        Real.exp (-lam * ((x + ε) / (-f₁ 0 a₁))) *
          twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε) := by
  rw [twofoldBarVal_true, integral_exp_neg_mul_const hlam, mul_div_assoc]

/-- Exact renewal / integral representation `(19)` (`\label{eq:vbarra}`) of
`twofoldBarVal ... false x`. -/
theorem twofoldBarVal_false_eq_integral {lam ε : ℝ} (hlam : 0 < lam)
    (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (x : ℝ) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x =
      (∫ t in (0 : ℝ)..((ε - x) / f₂ 0 a₂), Real.exp (-lam * t) * ℓ₂ 0 a₂) +
        Real.exp (-lam * ((ε - x) / f₂ 0 a₂)) *
          twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε := by
  rw [twofoldBarVal_false, integral_exp_neg_mul_const hlam, mul_div_assoc]

/-- Exact boundary equality `(20)` (`\label{uguaglianzavbarra}`) at `x = -ε`. -/
theorem twofoldBarVal_neg_eps_eq {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε) =
      twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false (-ε) := by
  rw [twofoldBarVal_false, twofoldBarVal_true_neg_eps, twofoldBarVal_false_pos_eps]
  set T₁ := 2 * ε / (-f₁ 0 a₁)
  set T₂ := 2 * ε / (f₂ 0 a₂)
  set c₁ := ((1 - Real.exp (-lam * T₁)) / lam) * ℓ₁ 0 a₁
  set c₂ := ((1 - Real.exp (-lam * T₂)) / lam) * ℓ₂ 0 a₂
  have hT₁ : 0 < T₁ := div_pos (by positivity) (neg_pos.mpr hf₁)
  have hT₂ : 0 < T₂ := div_pos (by positivity) hf₂
  have hden : 1 - Real.exp (-lam * (T₁ + T₂)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hexp_eq : -lam * (ε - -ε) / f₂ 0 a₂ = -lam * T₂ := by simp only [T₂]; ring
  have hexp_mul : Real.exp (-lam * T₂) * Real.exp (-lam * T₁) = Real.exp (-lam * (T₁ + T₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  change (c₂ + Real.exp (-lam * T₂) * c₁) / (1 - Real.exp (-lam * (T₁ + T₂))) =
    c₂ + Real.exp (-lam * T₂) *
      ((c₁ + Real.exp (-lam * T₁) * c₂) / (1 - Real.exp (-lam * (T₁ + T₂))))
  rw [div_eq_iff hden, add_mul, mul_assoc (Real.exp (-lam * T₂)), div_mul_cancel₀ _ hden]
  calc c₂ + Real.exp (-lam * T₂) * c₁
      = c₂ * (1 - Real.exp (-lam * (T₁ + T₂))) + Real.exp (-lam * T₂) * c₁ +
          Real.exp (-lam * (T₁ + T₂)) * c₂ := by ring
    _ = c₂ * (1 - Real.exp (-lam * (T₁ + T₂))) +
          Real.exp (-lam * T₂) * (c₁ + Real.exp (-lam * T₁) * c₂) := by
        rw [← hexp_mul]; ring

/-- Exact boundary equality `(20)` (`\label{uguaglianzavbarra}`) at `x = ε`. -/
theorem twofoldBarVal_pos_eps_eq {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε =
      twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true ε := by
  rw [twofoldBarVal_true, twofoldBarVal_false_pos_eps, twofoldBarVal_true_neg_eps]
  set T₁ := 2 * ε / (-f₁ 0 a₁)
  set T₂ := 2 * ε / (f₂ 0 a₂)
  set c₁ := ((1 - Real.exp (-lam * T₁)) / lam) * ℓ₁ 0 a₁
  set c₂ := ((1 - Real.exp (-lam * T₂)) / lam) * ℓ₂ 0 a₂
  have hT₁ : 0 < T₁ := div_pos (by positivity) (neg_pos.mpr hf₁)
  have hT₂ : 0 < T₂ := div_pos (by positivity) hf₂
  have hden : 1 - Real.exp (-lam * (T₁ + T₂)) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  have hexp_eq : -lam * (ε + ε) / (-f₁ 0 a₁) = -lam * T₁ := by simp only [T₁]; ring
  have hexp_mul : Real.exp (-lam * T₁) * Real.exp (-lam * T₂) = Real.exp (-lam * (T₁ + T₂)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq]
  change (c₁ + Real.exp (-lam * T₁) * c₂) / (1 - Real.exp (-lam * (T₁ + T₂))) =
    c₁ + Real.exp (-lam * T₁) *
      ((c₂ + Real.exp (-lam * T₂) * c₁) / (1 - Real.exp (-lam * (T₁ + T₂))))
  rw [div_eq_iff hden, add_mul, mul_assoc (Real.exp (-lam * T₁)), div_mul_cancel₀ _ hden]
  calc c₁ + Real.exp (-lam * T₁) * c₂
      = c₁ * (1 - Real.exp (-lam * (T₁ + T₂))) + Real.exp (-lam * T₁) * c₂ +
          Real.exp (-lam * (T₁ + T₂)) * c₁ := by ring
    _ = c₁ * (1 - Real.exp (-lam * (T₁ + T₂))) +
          Real.exp (-lam * T₁) * (c₂ + Real.exp (-lam * T₂) * c₁) := by
        rw [← hexp_mul]; ring

private lemma isBranchCost_const [TopologicalSpace A] {c : ℝ} (hc : 0 ≤ c) :
    IsBranchCost (fun (_ : ℝ) (_ : A) ↦ c) :=
  isBranchCost_iff.mpr ⟨continuous_const, fun _ _ ↦ hc, ⟨c, hc, fun _ _ ↦ le_rfl⟩,
    ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp⟩⟩

private lemma branchTraj_const_vel [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    (v : ℝ) (hf : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ v))
    (α : ℝ → A) (hα : Measurable α) (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    branchTraj (fun _ _ ↦ v) hf α hα x₀ t = x₀ + v * t := by
  symm
  exact eq_branchTraj_of_eq_add_intervalIntegral hf hα
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    (fun r _ ↦ by simp [mul_comm]) t ht

private lemma firstExitIci_linear_neg {a x₀ v : ℝ} (hx : a ≤ x₀) (hv : v < 0)
    {y : ℝ → ℝ} (hy : ∀ t ≥ 0, y t = x₀ + v * t) :
    firstExitIci a y = (((x₀ - a) / (-v) : ℝ) : WithTop ℝ) := by
  set T := (x₀ - a) / (-v)
  have hv_pos : 0 < -v := neg_pos.mpr hv
  have hT0 : 0 ≤ T := div_nonneg (sub_nonneg.mpr hx) hv_pos.le
  have hyT : x₀ + v * T = a := by simp only [T]; field_simp [hv.ne]; ring
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    cases u with
    | top => exact le_top
    | coe s =>
      have hTs : T < s := WithTop.coe_lt_coe.mp hu
      have hs0 : 0 ≤ s := hT0.trans hTs.le
      have hys : y s < a := by
        rw [hy s hs0]
        have : v * s < v * T := mul_lt_mul_of_neg_left hTs hv
        linarith
      rw [firstExitIci_def]
      exact (WithTop.isGLB_sInf' ⟨((0 : ℝ) : WithTop ℝ), by
        rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.mpr ht.1⟩).1 ⟨s, ⟨hs0, hys⟩, rfl⟩
  · rw [coe_le_firstExitIci_iff_Ico]
    intro r hr
    rw [hy r hr.1]
    have : v * T < v * r := mul_lt_mul_of_neg_left hr.2 hv
    linarith

private lemma firstExitIic_linear_pos {b x₀ v : ℝ} (hx : x₀ ≤ b) (hv : 0 < v)
    {y : ℝ → ℝ} (hy : ∀ t ≥ 0, y t = x₀ + v * t) :
    firstExitIic b y = (((b - x₀) / v : ℝ) : WithTop ℝ) := by
  rw [firstExitIic_eq_reflect]
  have h := firstExitIci_linear_neg (a := -b) (x₀ := -x₀) (v := -v)
    (neg_le_neg hx) (neg_lt_zero.mpr hv) (y := fun t ↦ -y t)
    (fun t ht ↦ by rw [hy t ht]; ring)
  simpa only [sub_neg_eq_add, neg_neg, show -x₀ + b = b - x₀ by ring] using h

private lemma twofoldBarVal_eq_discountedCost_aux [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₁_neg : f₁ 0 a₁ < 0) (hf₂_pos : 0 < f₂ 0 a₂)
    (hℓ₁_nn : 0 ≤ ℓ₁ 0 a₁) (hℓ₂_nn : 0 ≤ ℓ₂ 0 a₂)
    (hf₁_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₁ 0 a₁))
    (hf₂_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₂ 0 a₂)) :
    let J : ∀ (α : ℝ → A), Measurable α → Bool → ℝ → ℝ := fun α hα b x ↦
      discountedCost lam (twoThermRunningCost ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂)
        (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂) hf₁_c hf₂_c α hα b x)
    (∀ (α : ℝ → A) (hα : Measurable α) (x : ℝ), -ε ≤ x →
      twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x = J α hα true x) ∧
    (∀ (α : ℝ → A) (hα : Measurable α) (x : ℝ), x ≤ ε →
      twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x = J α hα false x) := by
  have hℓ₁_c := isBranchCost_const (A := A) hℓ₁_nn
  have hℓ₂_c := isBranchCost_const (A := A) hℓ₂_nn
  set J : ∀ (α : ℝ → A), Measurable α → Bool → ℝ → ℝ := fun α hα b x ↦
    discountedCost lam (twoThermRunningCost ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂)
      (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂) hf₁_c hf₂_c α hα b x)
  set V : Bool → ℝ → ℝ := twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂
  have hstep_true : ∀ (α : ℝ → A) (hα : Measurable α) (x : ℝ), -ε ≤ x →
      |J α hα true x - V true x| = Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) *
        |J (shiftControl ((x + ε) / (-f₁ 0 a₁)) α) (measurable_shiftControl _ hα) false (-ε) -
          V false (-ε)| := by
    intro α hα x hx
    have hsp := twoThermRunningCost_discountedCost_split hlam hε
      (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂) (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂)
      hf₁_c hf₂_c hℓ₁_c hℓ₂_c α hα true x
    have hep : (twoThermEpoch ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂) hf₁_c hf₂_c
        α hα true x 1).1 = (((x + ε) / (-f₁ 0 a₁) : ℝ) : WithTop ℝ) := by
      rw [twoThermEpoch_one]; simp only [↓reduceIte]
      simpa only [sub_neg_eq_add] using firstExitIci_linear_neg hx hf₁_neg
        (fun t ht ↦ branchTraj_const_vel (f₁ 0 a₁) hf₁_c α hα x ht)
    change J α hα true x = _ at hsp
    rw [hep] at hsp; simp only [↓reduceIte, Bool.not_true] at hsp
    rw [integral_exp_neg_mul_const hlam, ← mul_div_assoc] at hsp
    have hV : V true x = ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam) * ℓ₁ 0 a₁ +
        Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) * V false (-ε) := by
      change twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x = _
      rw [twofoldBarVal_true, twofoldBarVal_neg_eps_eq hlam hε ℓ₁ ℓ₂ hf₁_neg hf₂_pos]
    rw [hsp, hV]
    have hsub : ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam * ℓ₁ 0 a₁ +
        Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) *
          J (shiftControl ((x + ε) / (-f₁ 0 a₁)) α) (measurable_shiftControl _ hα) false (-ε)) -
        ((1 - Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) / lam * ℓ₁ 0 a₁ +
          Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) * V false (-ε)) =
        Real.exp (-lam * (x + ε) / (-f₁ 0 a₁)) *
          (J (shiftControl ((x + ε) / (-f₁ 0 a₁)) α) (measurable_shiftControl _ hα) false (-ε) -
            V false (-ε)) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hstep_false : ∀ (α : ℝ → A) (hα : Measurable α) (x : ℝ), x ≤ ε →
      |J α hα false x - V false x| = Real.exp (-lam * (ε - x) / f₂ 0 a₂) *
        |J (shiftControl ((ε - x) / f₂ 0 a₂) α) (measurable_shiftControl _ hα) true ε -
          V true ε| := by
    intro α hα x hx
    have hsp := twoThermRunningCost_discountedCost_split hlam hε
      (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂) (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂)
      hf₁_c hf₂_c hℓ₁_c hℓ₂_c α hα false x
    have hep : (twoThermEpoch ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂) hf₁_c hf₂_c
        α hα false x 1).1 = (((ε - x) / f₂ 0 a₂ : ℝ) : WithTop ℝ) := by
      rw [twoThermEpoch_one]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact firstExitIic_linear_pos hx hf₂_pos
        (fun t ht ↦ branchTraj_const_vel (f₂ 0 a₂) hf₂_c α hα x ht)
    change J α hα false x = _ at hsp
    rw [hep] at hsp; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hsp
    rw [integral_exp_neg_mul_const hlam, ← mul_div_assoc] at hsp
    have hV : V false x = ((1 - Real.exp (-lam * (ε - x) / f₂ 0 a₂)) / lam) * ℓ₂ 0 a₂ +
        Real.exp (-lam * (ε - x) / f₂ 0 a₂) * V true ε := by
      change twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x = _
      rw [twofoldBarVal_false, twofoldBarVal_pos_eps_eq hlam hε ℓ₁ ℓ₂ hf₁_neg hf₂_pos]
    rw [hsp, hV]
    have hsub : ((1 - Real.exp (-lam * (ε - x) / f₂ 0 a₂)) / lam * ℓ₂ 0 a₂ +
        Real.exp (-lam * (ε - x) / f₂ 0 a₂) *
          J (shiftControl ((ε - x) / f₂ 0 a₂) α) (measurable_shiftControl _ hα) true ε) -
        ((1 - Real.exp (-lam * (ε - x) / f₂ 0 a₂)) / lam * ℓ₂ 0 a₂ +
          Real.exp (-lam * (ε - x) / f₂ 0 a₂) * V true ε) =
        Real.exp (-lam * (ε - x) / f₂ 0 a₂) *
          (J (shiftControl ((ε - x) / f₂ 0 a₂) α) (measurable_shiftControl _ hα) true ε -
            V true ε) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
  set B := max (ℓ₁ 0 a₁) (ℓ₂ 0 a₂) / lam + |V true ε|
  have hB_bound : ∀ (α : ℝ → A) (hα : Measurable α), |J α hα true ε - V true ε| ≤ B := by
    intro α hα
    have hJ : |J α hα true ε| ≤ max (ℓ₁ 0 a₁) (ℓ₂ 0 a₂) / lam := by
      refine abs_discountedCost_le_div hlam
        (measurable_twoThermRunningCost hε _ _ _ _ hf₁_c hf₂_c hℓ₁_c hℓ₂_c α hα true
          ε).aestronglyMeasurable fun t _ ↦ ?_
      rw [twoThermRunningCost_def]
      split_ifs
      · rw [abs_of_nonneg hℓ₁_nn]; exact le_max_left _ _
      · rw [abs_of_nonneg hℓ₂_nn]; exact le_max_right _ _
    linarith [abs_sub (J α hα true ε) (V true ε)]
  set q := Real.exp (-lam * (ε + ε) / (-f₁ 0 a₁)) * Real.exp (-lam * (ε - -ε) / f₂ 0 a₂)
  have hq_nn : 0 ≤ q := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hq_lt1 : q < 1 := by
    rw [show q = Real.exp (-lam * (ε + ε) / (-f₁ 0 a₁) + -lam * (ε - -ε) / f₂ 0 a₂) from
      (Real.exp_add _ _).symm]
    exact Real.exp_lt_one_iff.mpr (add_neg
      (div_neg_of_neg_of_pos (by nlinarith) (neg_pos.mpr hf₁_neg))
      (div_neg_of_neg_of_pos (by nlinarith) hf₂_pos))
  have hind : ∀ n : ℕ, ∀ (α : ℝ → A) (hα : Measurable α),
      |J α hα true ε - V true ε| ≤ q ^ n * B := by
    intro n; induction n with
    | zero => intro α hα; simpa using hB_bound α hα
    | succ k ih =>
      intro α hα
      rw [hstep_true α hα ε (by linarith), hstep_false _ _ (-ε) (by linarith), ← mul_assoc]
      calc q * |J _ _ true ε - V true ε| ≤ q * (q ^ k * B) :=
            mul_le_mul_of_nonneg_left (ih _ _) hq_nn
        _ = q ^ (k + 1) * B := by rw [pow_succ']; ring
  have htrue_eps : ∀ (α : ℝ → A) (hα : Measurable α), J α hα true ε = V true ε := by
    intro α hα
    have h0 : |J α hα true ε - V true ε| ≤ 0 := ge_of_tendsto
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1).mul_const B)
      (Eventually.of_forall fun n ↦ hind n α hα)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have hfalse_all : ∀ (α : ℝ → A) (hα : Measurable α) (x : ℝ), x ≤ ε →
      V false x = J α hα false x := by
    intro α hα x hx
    have h := hstep_false α hα x hx
    rw [htrue_eps, sub_self, abs_zero, mul_zero, abs_eq_zero, sub_eq_zero] at h
    exact h.symm
  refine ⟨fun α hα x hx ↦ ?_, hfalse_all⟩
  have h := hstep_true α hα x hx
  rw [(hfalse_all _ _ (-ε) (by linarith)).symm, sub_self, abs_zero, mul_zero, abs_eq_zero,
    sub_eq_zero] at h
  exact h.symm

/-- Exact match `(17)` (`\label{vbarrainfinito}`) between `twofoldBarVal ... true x` and the
infinite-horizon discounted cost of the constant-velocity two-branch delayed thermostat on
`[-ε, ∞)`. -/
theorem twofoldBarVal_eq_discountedCost_true [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₁_neg : f₁ 0 a₁ < 0) (hf₂_pos : 0 < f₂ 0 a₂)
    (hℓ₁_nn : 0 ≤ ℓ₁ 0 a₁) (hℓ₂_nn : 0 ≤ ℓ₂ 0 a₂)
    (hf₁_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₁ 0 a₁))
    (hf₂_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₂ 0 a₂))
    (α : ℝ → A) (hα : Measurable α) {x : ℝ} (hx : -ε ≤ x) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x =
      discountedCost lam (twoThermRunningCost ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂)
        (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂) hf₁_c hf₂_c α hα true x) :=
  (twofoldBarVal_eq_discountedCost_aux hlam hε hf₁_neg hf₂_pos hℓ₁_nn hℓ₂_nn hf₁_c hf₂_c).1
    α hα x hx

/-- Exact match `(17)` (`\label{vbarrainfinito}`) between `twofoldBarVal ... false x` and the
infinite-horizon discounted cost of the constant-velocity two-branch delayed thermostat on
`(-∞, ε]`. -/
theorem twofoldBarVal_eq_discountedCost_false [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₁_neg : f₁ 0 a₁ < 0) (hf₂_pos : 0 < f₂ 0 a₂)
    (hℓ₁_nn : 0 ≤ ℓ₁ 0 a₁) (hℓ₂_nn : 0 ≤ ℓ₂ 0 a₂)
    (hf₁_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₁ 0 a₁))
    (hf₂_c : IsBranchDynamics (fun (_ : ℝ) (_ : A) ↦ f₂ 0 a₂))
    (α : ℝ → A) (hα : Measurable α) {x : ℝ} (hx : x ≤ ε) :
    twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x =
      discountedCost lam (twoThermRunningCost ε (fun _ _ ↦ f₁ 0 a₁) (fun _ _ ↦ f₂ 0 a₂)
        (fun _ _ ↦ ℓ₁ 0 a₁) (fun _ _ ↦ ℓ₂ 0 a₂) hf₁_c hf₂_c α hα false x) :=
  (twofoldBarVal_eq_discountedCost_aux hlam hε hf₁_neg hf₂_pos hℓ₁_nn hℓ₂_nn hf₁_c hf₂_c).2
    α hα x hx

end TwofoldBarVal

/-! ### Section 3: Derivatives, Uniform Convergence, Lemma 3.3, and Supersolution Bounds -/

section Lemma34AndSupersol

variable {A : Type*}

/-- Exact derivative of `x ↦ twofoldBarVal ... true x` at every `x : ℝ`. -/
theorem hasDerivAt_twofoldBarVal_true {lam ε : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₁ : f₁ 0 a₁ < 0) (x : ℝ) :
    HasDerivAt (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true)
      ((ℓ₁ 0 a₁ - lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε)) / (-f₁ 0 a₁) *
        Real.exp (-lam * (x + ε) / (-f₁ 0 a₁))) x := by
  set v₁ := -f₁ 0 a₁
  have hv₁ : 0 < v₁ := neg_pos.mpr hf₁
  set Vm := twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε)
  have heq : twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true = fun y ↦
      ((1 - Real.exp (-lam * (y + ε) / v₁)) / lam) * ℓ₁ 0 a₁ +
        Real.exp (-lam * (y + ε) / v₁) * Vm := funext (twofoldBarVal_true lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂)
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -lam * (y + ε) / v₁) (-lam / v₁) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -lam * (y + ε)) (-lam * 1) x :=
      ((hasDerivAt_id x).add_const ε).const_mul (-lam)
    simpa using h1.div_const v₁
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * (y + ε) / v₁))
      (Real.exp (-lam * (x + ε) / v₁) * (-lam / v₁)) x := hlin.exp
  have hterm1 : HasDerivAt (fun y : ℝ ↦ ((1 - Real.exp (-lam * (y + ε) / v₁)) / lam) * ℓ₁ 0 a₁)
      ((-(Real.exp (-lam * (x + ε) / v₁) * (-lam / v₁)) / lam) * ℓ₁ 0 a₁) x :=
    (((hexp.const_sub 1).div_const lam)).mul_const (ℓ₁ 0 a₁)
  have hterm2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * (y + ε) / v₁) * Vm)
      ((Real.exp (-lam * (x + ε) / v₁) * (-lam / v₁)) * Vm) x := hexp.mul_const Vm
  convert hterm1.add hterm2 using 1
  field_simp [hlam.ne', hv₁.ne']; ring

/-- Exact derivative of `x ↦ twofoldBarVal ... false x` at every `x : ℝ`. -/
theorem hasDerivAt_twofoldBarVal_false {lam ε : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₂ : 0 < f₂ 0 a₂) (x : ℝ) :
    HasDerivAt (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false)
      ((lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε - ℓ₂ 0 a₂) / f₂ 0 a₂ *
        Real.exp (-lam * (ε - x) / f₂ 0 a₂)) x := by
  set v₂ := f₂ 0 a₂
  set Vp := twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε
  have heq : twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false = fun y ↦
      ((1 - Real.exp (-lam * (ε - y) / v₂)) / lam) * ℓ₂ 0 a₂ +
        Real.exp (-lam * (ε - y) / v₂) * Vp := funext (twofoldBarVal_false lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂)
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ ↦ -lam * (ε - y) / v₂) (lam / v₂) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -lam * (ε - y)) (-lam * -1) x :=
      ((hasDerivAt_id x).const_sub ε).const_mul (-lam)
    simpa [mul_neg, neg_neg] using h1.div_const v₂
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * (ε - y) / v₂))
      (Real.exp (-lam * (ε - x) / v₂) * (lam / v₂)) x := hlin.exp
  have hterm1 : HasDerivAt (fun y : ℝ ↦ ((1 - Real.exp (-lam * (ε - y) / v₂)) / lam) * ℓ₂ 0 a₂)
      ((-(Real.exp (-lam * (ε - x) / v₂) * (lam / v₂)) / lam) * ℓ₂ 0 a₂) x :=
    (((hexp.const_sub 1).div_const lam)).mul_const (ℓ₂ 0 a₂)
  have hterm2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-lam * (ε - y) / v₂) * Vp)
      ((Real.exp (-lam * (ε - x) / v₂) * (lam / v₂)) * Vp) x := hexp.mul_const Vp
  convert hterm1.add hterm2 using 1
  field_simp [hlam.ne', hf₂.ne']; ring

/-- Smoothness (`C^∞`) of `x ↦ twofoldBarVal ... b x` on `ℝ`. -/
theorem contDiff_twofoldBarVal (lam ε : ℝ) (f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ) (a₁ a₂ : A) (b : Bool)
    {n : WithTop ℕ∞} :
    ContDiff ℝ n (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ b) := by
  cases b
  · rw [show twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false = _ from
      funext (twofoldBarVal_false lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂)]
    have hexp : ContDiff ℝ n (fun y : ℝ ↦ Real.exp (-lam * (ε - y) / f₂ 0 a₂)) :=
      Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _)
    exact (((contDiff_const.sub hexp).div_const _).mul contDiff_const).add
      (hexp.mul contDiff_const)
  · rw [show twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true = _ from
      funext (twofoldBarVal_true lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂)]
    have hexp : ContDiff ℝ n (fun y : ℝ ↦ Real.exp (-lam * (y + ε) / (-f₁ 0 a₁))) :=
      Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const _)
    exact (((contDiff_const.sub hexp).div_const _).mul contDiff_const).add
      (hexp.mul contDiff_const)

private lemma tendsto_one_sub_exp_div (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-c * ε)) / ε) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun x : ℝ ↦ -Real.exp (-c * x)) c 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp).fun_neg
    simpa using h1
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  change ε⁻¹ • (-Real.exp (-c * (0 + ε)) - -Real.exp (-c * 0)) = (1 - Real.exp (-c * ε)) / ε
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
  ring

private lemma tendsto_renewal_ratio {lam kₐ k_b cₐ c_b : ℝ}
    (hlam : 0 < lam) (hkₐ : 0 < kₐ) (hk_b : 0 < k_b) :
    Tendsto (fun ε : ℝ ↦
      (((1 - Real.exp (-kₐ * ε)) / lam) * cₐ +
        Real.exp (-kₐ * ε) * (((1 - Real.exp (-k_b * ε)) / lam) * c_b)) /
        (1 - Real.exp (-(kₐ + k_b) * ε))) (𝓝[>] 0)
      (𝓝 ((1 / lam) * ((kₐ * cₐ + k_b * c_b) / (kₐ + k_b)))) := by
  have hqₐ := tendsto_one_sub_exp_div kₐ
  have hq_b := tendsto_one_sub_exp_div k_b
  have hq_ab := tendsto_one_sub_exp_div (kₐ + k_b)
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-kₐ * ε)) (𝓝[>] 0) (𝓝 1) := by
    have h0 : ContinuousAt (fun ε : ℝ ↦ Real.exp (-kₐ * ε)) 0 :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun ε : ℝ ↦
      ((1 - Real.exp (-kₐ * ε)) / ε) / lam * cₐ +
        Real.exp (-kₐ * ε) * (((1 - Real.exp (-k_b * ε)) / ε) / lam * c_b))
      (𝓝[>] 0) (𝓝 (kₐ / lam * cₐ + 1 * (k_b / lam * c_b))) :=
    ((hqₐ.div_const lam).mul_const cₐ).add (hexp.mul ((hq_b.div_const lam).mul_const c_b))
  have hdiv : Tendsto (fun ε : ℝ ↦
      (((1 - Real.exp (-kₐ * ε)) / ε) / lam * cₐ +
        Real.exp (-kₐ * ε) * (((1 - Real.exp (-k_b * ε)) / ε) / lam * c_b)) /
        ((1 - Real.exp (-(kₐ + k_b) * ε)) / ε))
      (𝓝[>] 0) (𝓝 ((kₐ / lam * cₐ + 1 * (k_b / lam * c_b)) / (kₐ + k_b))) :=
    hnum.div hq_ab (by positivity)
  have hlim : (kₐ / lam * cₐ + 1 * (k_b / lam * c_b)) / (kₐ + k_b) =
      (1 / lam) * ((kₐ * cₐ + k_b * c_b) / (kₐ + k_b)) := by
    field_simp [hlam.ne', (show kₐ + k_b ≠ 0 by linarith)]
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hden : 1 - Real.exp (-(kₐ + k_b) * ε) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by nlinarith)))
  field_simp [hε.ne', hlam.ne', hden]

private lemma tendsto_twofoldBarVal_neg_eps {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    let μ := (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)
    Tendsto (fun ε ↦ twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε)) (𝓝[>] 0)
      (𝓝 ((1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁))) := by
  set v₁ := -f₁ 0 a₁
  set v₂ := f₂ 0 a₂
  have hv₁ : 0 < v₁ := neg_pos.mpr hf₁
  have hv₂ : 0 < v₂ := hf₂
  set k₁ := lam * (2 / v₁)
  set k₂ := lam * (2 / v₂)
  have h := tendsto_renewal_ratio (cₐ := ℓ₂ 0 a₂) (c_b := ℓ₁ 0 a₁) hlam (by positivity : 0 < k₂)
    (by positivity : 0 < k₁)
  have hlim : (1 / lam) * ((k₂ * ℓ₂ 0 a₂ + k₁ * ℓ₁ 0 a₁) / (k₂ + k₁)) =
      (1 / lam) * (((-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)) * ℓ₂ 0 a₂ +
        (1 - (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)) * ℓ₁ 0 a₁) := by
    have hk_pos : k₂ + k₁ ≠ 0 := by positivity
    have hsum : v₂ + v₁ ≠ 0 := by linarith
    rw [show f₂ 0 a₂ - f₁ 0 a₁ = v₂ + v₁ by simp only [v₁, v₂]; ring]
    change (1 / lam) * ((k₂ * ℓ₂ 0 a₂ + k₁ * ℓ₁ 0 a₁) / (k₂ + k₁)) =
      (1 / lam) * ((v₁ / (v₂ + v₁)) * ℓ₂ 0 a₂ + (1 - v₁ / (v₂ + v₁)) * ℓ₁ 0 a₁)
    congr 1
    rw [div_eq_iff hk_pos]
    have hnum : k₂ * ℓ₂ 0 a₂ + k₁ * ℓ₁ 0 a₁ = (2 * lam / (v₁ * v₂)) *
        (v₁ * ℓ₂ 0 a₂ + v₂ * ℓ₁ 0 a₁) := by
      simp only [k₁, k₂]; field_simp [hv₁.ne', hv₂.ne']
    have hden : k₂ + k₁ = (2 * lam / (v₁ * v₂)) * (v₂ + v₁) := by
      simp only [k₁, k₂]; field_simp [hv₁.ne', hv₂.ne']; ring
    rw [hnum, hden]
    have hfrac : (v₁ / (v₂ + v₁) * ℓ₂ 0 a₂ + (1 - v₁ / (v₂ + v₁)) * ℓ₁ 0 a₁) * (v₂ + v₁) =
        v₁ * ℓ₂ 0 a₂ + v₂ * ℓ₁ 0 a₁ := by field_simp [hsum]; ring
    rw [← hfrac]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [twofoldBarVal_true_neg_eps]
  have e1 : -lam * (2 * ε / (-f₁ 0 a₁)) = -k₁ * ε := by simp only [k₁, v₁]; ring
  have e2 : -lam * (2 * ε / f₂ 0 a₂) = -k₂ * ε := by simp only [k₂, v₂]; ring
  have e12 : -lam * (2 * ε / (-f₁ 0 a₁) + 2 * ε / f₂ 0 a₂) = -(k₂ + k₁) * ε := by
    simp only [k₁, k₂, v₁, v₂]; ring
  rw [e1, e2, e12]

private lemma tendsto_twofoldBarVal_pos_eps {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    let μ := (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)
    Tendsto (fun ε ↦ twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε) (𝓝[>] 0)
      (𝓝 ((1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁))) := by
  set v₁ := -f₁ 0 a₁
  set v₂ := f₂ 0 a₂
  have hv₁ : 0 < v₁ := neg_pos.mpr hf₁
  have hv₂ : 0 < v₂ := hf₂
  set k₁ := lam * (2 / v₁)
  set k₂ := lam * (2 / v₂)
  have h := tendsto_renewal_ratio (cₐ := ℓ₁ 0 a₁) (c_b := ℓ₂ 0 a₂) hlam (by positivity : 0 < k₁)
    (by positivity : 0 < k₂)
  have hlim : (1 / lam) * ((k₁ * ℓ₁ 0 a₁ + k₂ * ℓ₂ 0 a₂) / (k₁ + k₂)) =
      (1 / lam) * (((-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)) * ℓ₂ 0 a₂ +
        (1 - (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)) * ℓ₁ 0 a₁) := by
    have hk_pos : k₁ + k₂ ≠ 0 := by positivity
    have hsum : v₂ + v₁ ≠ 0 := by linarith
    rw [show f₂ 0 a₂ - f₁ 0 a₁ = v₂ + v₁ by simp only [v₁, v₂]; ring]
    change (1 / lam) * ((k₁ * ℓ₁ 0 a₁ + k₂ * ℓ₂ 0 a₂) / (k₁ + k₂)) =
      (1 / lam) * ((v₁ / (v₂ + v₁)) * ℓ₂ 0 a₂ + (1 - v₁ / (v₂ + v₁)) * ℓ₁ 0 a₁)
    congr 1
    rw [div_eq_iff hk_pos]
    have hnum : k₁ * ℓ₁ 0 a₁ + k₂ * ℓ₂ 0 a₂ = (2 * lam / (v₁ * v₂)) *
        (v₁ * ℓ₂ 0 a₂ + v₂ * ℓ₁ 0 a₁) := by
      simp only [k₁, k₂]; field_simp [hv₁.ne', hv₂.ne']; ring
    have hden : k₁ + k₂ = (2 * lam / (v₁ * v₂)) * (v₂ + v₁) := by
      simp only [k₁, k₂]; field_simp [hv₁.ne', hv₂.ne']
    rw [hnum, hden]
    have hfrac : (v₁ / (v₂ + v₁) * ℓ₂ 0 a₂ + (1 - v₁ / (v₂ + v₁)) * ℓ₁ 0 a₁) * (v₂ + v₁) =
        v₁ * ℓ₂ 0 a₂ + v₂ * ℓ₁ 0 a₁ := by field_simp [hsum]; ring
    rw [← hfrac]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  rw [twofoldBarVal_false_pos_eps]
  have e1 : -lam * (2 * ε / (-f₁ 0 a₁)) = -k₁ * ε := by simp only [k₁, v₁]; ring
  have e2 : -lam * (2 * ε / f₂ 0 a₂) = -k₂ * ε := by simp only [k₂, v₂]; ring
  have e12 : -lam * (2 * ε / (-f₁ 0 a₁) + 2 * ε / f₂ 0 a₂) = -(k₁ + k₂) * ε := by
    simp only [k₁, k₂, v₁, v₂]; ring
  rw [e1, e2, e12]

private lemma eventually_one_sub_exp_mul_lt {k C η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - Real.exp (-k * ε)) * C < η := by
  have ht : Tendsto (fun ε : ℝ ↦ (1 - Real.exp (-k * ε)) * C) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 - Real.exp (-k * ε)) * C) 0 :=
      ((continuous_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul continuous_const).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.eventually (gt_mem_nhds hη)

/-- Uniform convergence of `twofoldBarVal ... b x` on `[-ε, ε]` to the convexified junction value
`u₀ = (1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁)` as `ε → 0⁺`. -/
theorem twofoldBarVal_tendsto_uniform {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    let μ := (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁)
    let u₀ := (1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁)
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : Bool, ∀ x ∈ Set.Icc (-ε) ε,
      |twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ b x - u₀| < η := by
  intro μ u₀ η hη
  set v₁ := -f₁ 0 a₁
  set v₂ := f₂ 0 a₂
  have hv₁ : 0 < v₁ := neg_pos.mpr hf₁
  have hv₂ : 0 < v₂ := hf₂
  have hVm := (Metric.tendsto_nhds.mp (tendsto_twofoldBarVal_neg_eps hlam ℓ₁ ℓ₂ hf₁ hf₂)) (η / 3)
    (by linarith)
  have hVp := (Metric.tendsto_nhds.mp (tendsto_twofoldBarVal_pos_eps hlam ℓ₁ ℓ₂ hf₁ hf₂)) (η / 3)
    (by linarith)
  have hexp₁ := eventually_one_sub_exp_mul_lt (k := lam * 2 / v₁)
    (C := |ℓ₁ 0 a₁| / lam + |u₀| + η / 3) (show 0 < η / 3 by linarith)
  have hexp₂ := eventually_one_sub_exp_mul_lt (k := lam * 2 / v₂)
    (C := |ℓ₂ 0 a₂| / lam + |u₀| + η / 3) (show 0 < η / 3 by linarith)
  filter_upwards [self_mem_nhdsWithin, hVm, hVp, hexp₁, hexp₂] with ε _ hVm_ε hVp_ε he₁ he₂
  intro b x hx
  rw [Real.dist_eq] at hVm_ε hVp_ε
  have hbound : ∀ {c V E E₀ : ℝ},
      |V - u₀| < η / 3 → E₀ ≤ E → E ≤ 1 →
      (1 - E₀) * (|c| / lam + |u₀| + η / 3) < η / 3 →
      |((1 - E) / lam) * c + E * V - u₀| < η := by
    intro c V E E₀ hV hE₀ hE₁ he
    have h1E_nn : 0 ≤ 1 - E := by linarith
    have hV_abs : |V| ≤ |u₀| + η / 3 := by linarith [abs_sub_abs_le_abs_sub V u₀]
    rw [show ((1 - E) / lam) * c + E * V - u₀ =
        ((1 - E) / lam) * c - (1 - E) * V + (V - u₀) by ring]
    have ht1 : |((1 - E) / lam) * c| ≤ (1 - E) * (|c| / lam) := by
      rw [abs_mul, abs_div, abs_of_nonneg h1E_nn, abs_of_pos hlam]; ring_nf; rfl
    have ht2 : |(1 - E) * V| ≤ (1 - E) * (|u₀| + η / 3) := by
      rw [abs_mul, abs_of_nonneg h1E_nn]; exact mul_le_mul_of_nonneg_left hV_abs h1E_nn
    have hsum : (1 - E) * (|c| / lam + |u₀| + η / 3) ≤
        (1 - E₀) * (|c| / lam + |u₀| + η / 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have htri1 := abs_add_le (((1 - E) / lam) * c - (1 - E) * V) (V - u₀)
    have htri2 := abs_sub (((1 - E) / lam) * c) ((1 - E) * V)
    linarith
  cases b
  · rw [twofoldBarVal_false]
    refine hbound hVp_ε (Real.exp_le_exp.mpr ?_) (Real.exp_le_one_iff.mpr ?_) he₂
    · rw [show -(lam * 2 / v₂) * ε = -lam * (2 * ε) / v₂ by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.1]) hv₂.le
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.2]) hv₂.le
  · rw [twofoldBarVal_true]
    refine hbound hVm_ε (Real.exp_le_exp.mpr ?_) (Real.exp_le_one_iff.mpr ?_) he₁
    · rw [show -(lam * 2 / v₁) * ε = -lam * (2 * ε) / v₁ by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.2]) hv₁.le
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) hv₁.le

/-- Uniform convergence of `deriv (twofoldBarVal ... b) x` on `[-ε, ε]` to the common junction
slope `p₀ = (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)` as `ε → 0⁺`. -/
theorem deriv_twofoldBarVal_tendsto_uniform {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    let p₀ := (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : Bool, ∀ x ∈ Set.Icc (-ε) ε,
      |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ b) x - p₀| < η := by
  intro p₀ η hη
  set v₁ := -f₁ 0 a₁
  set v₂ := f₂ 0 a₂
  have hv₁ : 0 < v₁ := neg_pos.mpr hf₁
  have hv₂ : 0 < v₂ := hf₂
  set μ := v₁ / (v₂ - f₁ 0 a₁)
  set u₀ := (1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁)
  have hden : f₂ 0 a₂ - f₁ 0 a₁ ≠ 0 := by linarith
  have hlu₀ : lam * u₀ = μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁ := by
    simp only [u₀]; field_simp [hlam.ne']
  have hp₀_true : (ℓ₁ 0 a₁ - lam * u₀) / v₁ = p₀ := by
    rw [hlu₀, div_eq_iff hv₁.ne']
    simp only [p₀, μ, v₁, v₂]; field_simp [hden]; ring
  have hp₀_false : (lam * u₀ - ℓ₂ 0 a₂) / v₂ = p₀ := by
    rw [hlu₀, div_eq_iff hv₂.ne']
    simp only [p₀, μ, v₁, v₂]; field_simp [hden]; ring
  have hVm := (Metric.tendsto_nhds.mp (tendsto_twofoldBarVal_neg_eps hlam ℓ₁ ℓ₂ hf₁ hf₂))
    (η * v₁ / (2 * lam)) (by positivity)
  have hVp := (Metric.tendsto_nhds.mp (tendsto_twofoldBarVal_pos_eps hlam ℓ₁ ℓ₂ hf₁ hf₂))
    (η * v₂ / (2 * lam)) (by positivity)
  have hexp₁ := eventually_one_sub_exp_mul_lt (k := lam * 2 / v₁) (C := |p₀|)
    (show 0 < η / 2 by linarith)
  have hexp₂ := eventually_one_sub_exp_mul_lt (k := lam * 2 / v₂) (C := |p₀|)
    (show 0 < η / 2 by linarith)
  filter_upwards [self_mem_nhdsWithin, hVm, hVp, hexp₁, hexp₂] with ε _ hVm_ε hVp_ε he₁ he₂
  intro b x hx
  rw [Real.dist_eq] at hVm_ε hVp_ε
  have hbound : ∀ {s v V E E₀ : ℝ}, 0 < v → |s| = 1 →
      |V - u₀| < η * v / (2 * lam) → 0 ≤ E → E₀ ≤ E → E ≤ 1 → (1 - E₀) * |p₀| < η / 2 →
      |(s * (lam / v * (V - u₀))) * E - (1 - E) * p₀| < η := by
    intro s v V E E₀ hv hs hV hE0 hE₀ hE1 he
    have ht1 : |(s * (lam / v * (V - u₀))) * E| < η / 2 := by
      rw [abs_mul, abs_mul, hs, one_mul, abs_mul, abs_of_pos (div_pos hlam hv),
        abs_of_nonneg hE0]
      have h1 : lam / v * |V - u₀| < η / 2 := by
        have := mul_lt_mul_of_pos_left hV (div_pos hlam hv)
        have hval : lam / v * (η * v / (2 * lam)) = η / 2 := by field_simp [hlam.ne', hv.ne']
        linarith
      calc lam / v * |V - u₀| * E ≤ lam / v * |V - u₀| * 1 :=
            mul_le_mul_of_nonneg_left hE1 (by positivity)
        _ < η / 2 := by linarith
    have ht2 : |(1 - E) * p₀| < η / 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 - E ≤ 1 - E₀) (abs_nonneg _)).trans_lt he
    linarith [abs_sub ((s * (lam / v * (V - u₀))) * E) ((1 - E) * p₀)]
  cases b
  · rw [(hasDerivAt_twofoldBarVal_false hlam hf₂ x).deriv]
    rw [show (lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε - ℓ₂ 0 a₂) / v₂ *
        Real.exp (-lam * (ε - x) / v₂) - p₀ =
        (1 * (lam / v₂ * (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false ε - u₀))) *
          Real.exp (-lam * (ε - x) / v₂) - (1 - Real.exp (-lam * (ε - x) / v₂)) * p₀ by
      rw [← hp₀_false]; ring]
    refine hbound hv₂ (by norm_num) hVp_ε (Real.exp_nonneg _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_le_one_iff.mpr ?_) he₂
    · rw [show -(lam * 2 / v₂) * ε = -lam * (2 * ε) / v₂ by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.1]) hv₂.le
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.2]) hv₂.le
  · rw [(hasDerivAt_twofoldBarVal_true hlam hf₁ x).deriv]
    rw [show (ℓ₁ 0 a₁ - lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε)) / v₁ *
        Real.exp (-lam * (x + ε) / v₁) - p₀ =
        ((-1) * (lam / v₁ * (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true (-ε) - u₀))) *
          Real.exp (-lam * (x + ε) / v₁) - (1 - Real.exp (-lam * (x + ε) / v₁)) * p₀ by
      rw [← hp₀_true]; ring]
    refine hbound hv₁ (by norm_num) hVm_ε (Real.exp_nonneg _) (Real.exp_le_exp.mpr ?_)
      (Real.exp_le_one_iff.mpr ?_) he₁
    · rw [show -(lam * 2 / v₁) * ε = -lam * (2 * ε) / v₁ by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.2]) hv₁.le
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hx.1]) hv₁.le

/-- **Lemma 3.3** (`\label{lem:vbarra}`, `\label{DifferenzaNulla}`): the derivatives of the two
branches of `twofoldBarVal` converge uniformly to each other on `[-ε, ε]` as `ε → 0⁺`. -/
theorem lemma_3_4_deriv_diff_tendsto {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {a₁ a₂ : A}
    (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x -
        deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x| < η := by
  intro η hη
  filter_upwards [deriv_twofoldBarVal_tendsto_uniform hlam ℓ₁ ℓ₂ hf₁ hf₂ (η / 2)
    (by linarith)] with ε hε
  intro x hx
  set p₀ := (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)
  calc |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x -
          deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x|
      = |(deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x - p₀) -
          (deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x - p₀)| := by ring_nf
    _ ≤ |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x - p₀| +
          |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x - p₀| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add (hε true x hx) (hε false x hx)
    _ = η := add_halves η

/-- **Lemma 3.3** parameterized directly by a triple `(μ, a₂, a₁) ∈ twofoldA0 f₁ f₂` with
`f₁ 0 a₁ < 0` and `0 < f₂ 0 a₂`: gives both uniform value convergence to
`(1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁)` and uniform vanishing of the derivative difference
on `[-ε, ε]`. -/
theorem lemma_3_4_of_mem_twofoldA0 {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) {μ : ℝ} {a₂ a₁ : A}
    (hz : (μ, a₂, a₁) ∈ twofoldA0 f₁ f₂) (hf₁ : f₁ 0 a₁ < 0) (hf₂ : 0 < f₂ 0 a₂) :
    (∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b : Bool, ∀ x ∈ Set.Icc (-ε) ε,
      |twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ b x -
        (1 / lam) * (μ * ℓ₂ 0 a₂ + (1 - μ) * ℓ₁ 0 a₁)| < η) ∧
    (∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      |deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x -
        deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x| < η) := by
  have hbal : μ * f₂ 0 a₂ + (1 - μ) * f₁ 0 a₁ = 0 := (mem_twofoldA0_iff.mp hz).2.1
  have hμ : μ = (-f₁ 0 a₁) / (f₂ 0 a₂ - f₁ 0 a₁) :=
    eq_div_of_mul_eq (by linarith) (by linarith)
  rw [hμ]
  exact ⟨twofoldBarVal_tendsto_uniform hlam ℓ₁ ℓ₂ hf₁ hf₂,
    lemma_3_4_deriv_diff_tendsto hlam ℓ₁ ℓ₂ hf₁ hf₂⟩

/-- Exact ODE identity at `0` for `twofoldBarVal ... true`:
`lam * V(x) - f₁ 0 a₁ * V'(x) - ℓ₁ 0 a₁ = 0` for all `x : ℝ`. -/
theorem twofoldBarVal_ode_eq_zero_true {lam ε : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₁ : f₁ 0 a₁ < 0) (x : ℝ) :
    lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x -
      f₁ 0 a₁ * deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x - ℓ₁ 0 a₁ = 0 := by
  rw [(hasDerivAt_twofoldBarVal_true hlam hf₁ x).deriv, twofoldBarVal_true]
  field_simp [hlam.ne', hf₁.ne]; ring

/-- Exact ODE identity at `0` for `twofoldBarVal ... false`:
`lam * V(x) - f₂ 0 a₂ * V'(x) - ℓ₂ 0 a₂ = 0` for all `x : ℝ`. -/
theorem twofoldBarVal_ode_eq_zero_false {lam ε : ℝ} (hlam : 0 < lam)
    {f₁ f₂ ℓ₁ ℓ₂ : ℝ → A → ℝ} {a₁ a₂ : A} (hf₂ : 0 < f₂ 0 a₂) (x : ℝ) :
    lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x -
      f₂ 0 a₂ * deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x - ℓ₂ 0 a₂ = 0 := by
  rw [(hasDerivAt_twofoldBarVal_false hlam hf₂ x).deriv, twofoldBarVal_false]
  field_simp [hlam.ne', hf₂.ne']; ring

private lemma eventually_mul_id_lt {c η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε < η := by
  have ht : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ c * ε) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ht.eventually (gt_mem_nhds hη)

/-- Approximate supersolution bound `(23)` (`\label{Hamiltonianatrovata}`) for the `+1` (`true`)
branch of `twofoldBarVal` with constancy-extended Hamiltonian and one-sided subgradient
`p ≥ V'(x)`: eventually as `ε → 0⁺`, for every `x ∈ [-ε, ε]` and every
`p ≥ deriv (twofoldBarVal ... true) x`,
`lam * twofoldBarVal ... true x + branchHamiltonian (extendRight0 f₁) (extendRight0 ℓ₁) x p ≥ -η`.
-/
theorem twofoldBarVal_supersol_subgrad_true [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) (hf₁ : IsBranchDynamics f₁) (hℓ₁ : IsBranchCost ℓ₁)
    {a₁ a₂ : A} (h1 : f₁ 0 a₁ < 0) (h2 : 0 < f₂ 0 a₂) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      ∀ p : ℝ, deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x ≤ p →
        -η ≤ lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x +
          branchHamiltonian (extendRight0 f₁) (extendRight0 ℓ₁) x p := by
  intro η hη
  set p₀ := (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)
  rcases hℓ₁.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  have hderiv := deriv_twofoldBarVal_tendsto_uniform hlam ℓ₁ ℓ₂ h1 h2 1 zero_lt_one
  have hlip_sm := eventually_mul_id_lt (c := hf₁.lip * (|p₀| + 1)) (show 0 < η / 2 by linarith)
  have hω_sm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ω ε ≤ η / 2 := by
    have h0 : Tendsto ω (𝓝[Ici 0] 0) (𝓝 (ω 0)) := hωc.continuousWithinAt le_rfl
    rw [hω0] at h0
    exact ((h0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually
      (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hf_neg := eventually_mul_id_lt (c := hf₁.lip) (neg_pos.mpr h1)
  filter_upwards [self_mem_nhdsWithin, hderiv, hlip_sm, hω_sm, hf_neg] with
    ε (hε : 0 < ε) hder hlip hωε hf_n
  intro x hx p hp
  set V := twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true
  have hmax_le : |max x 0 - 0| ≤ ε := by
    rw [sub_zero, abs_of_nonneg (le_max_right x 0)]; exact max_le hx.2 hε.le
  have hf_diff : |extendRight0 f₁ x a₁ - f₁ 0 a₁| ≤ hf₁.lip * ε := by
    rw [extendRight0_apply]
    exact (hf₁.abs_sub_le_lip (max x 0) 0 a₁).trans
      (mul_le_mul_of_nonneg_left hmax_le hf₁.lip_pos.le)
  have hℓ_diff : |extendRight0 ℓ₁ x a₁ - ℓ₁ 0 a₁| ≤ ω ε := by
    rw [extendRight0_apply]
    exact (hω (max x 0) 0 a₁).trans (hωm (abs_nonneg _) hε.le hmax_le)
  have hf_x_neg : extendRight0 f₁ x a₁ ≤ 0 := by linarith [(abs_le.mp hf_diff).2]
  have hder_abs : |deriv V x| ≤ |p₀| + 1 := by
    linarith [hder true x hx, abs_sub_abs_le_abs_sub (deriv V x) p₀]
  have hham := le_branchHamiltonian hf₁.extendRight0 hℓ₁.extendRight0 x p a₁
  have hsubgrad : -extendRight0 f₁ x a₁ * deriv V x ≤ -extendRight0 f₁ x a₁ * p :=
    mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hf_x_neg)
  have hode : lam * V x - f₁ 0 a₁ * deriv V x - ℓ₁ 0 a₁ = 0 :=
    twofoldBarVal_ode_eq_zero_true (ε := ε) (f₂ := f₂) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (a₂ := a₂) hlam h1 x
  have hterm_f : |(extendRight0 f₁ x a₁ - f₁ 0 a₁) * deriv V x| ≤ η / 2 := by
    rw [abs_mul]
    calc |extendRight0 f₁ x a₁ - f₁ 0 a₁| * |deriv V x|
        ≤ (hf₁.lip * ε) * (|p₀| + 1) :=
          mul_le_mul hf_diff hder_abs (abs_nonneg _) (mul_nonneg hf₁.lip_pos.le hε.le)
      _ ≤ η / 2 := by linarith
  have herr_f : -(extendRight0 f₁ x a₁ - f₁ 0 a₁) * deriv V x ≥ -(η / 2) := by
    linarith [(abs_le.mp hterm_f).2]
  have herr_ℓ : -(extendRight0 ℓ₁ x a₁ - ℓ₁ 0 a₁) ≥ -(η / 2) := by
    linarith [(abs_le.mp hℓ_diff).2]
  have hrew : lam * V x + (-extendRight0 f₁ x a₁ * deriv V x - extendRight0 ℓ₁ x a₁) =
      (lam * V x - f₁ 0 a₁ * deriv V x - ℓ₁ 0 a₁) -
        (extendRight0 f₁ x a₁ - f₁ 0 a₁) * deriv V x - (extendRight0 ℓ₁ x a₁ - ℓ₁ 0 a₁) := by
    ring
  linarith

/-- Approximate supersolution bound `(23)` (`\label{Hamiltonianatrovata}`) for the `-1` (`false`)
branch of `twofoldBarVal` with constancy-extended Hamiltonian and one-sided subgradient
`p ≤ V'(x)`: eventually as `ε → 0⁺`, for every `x ∈ [-ε, ε]` and every
`p ≤ deriv (twofoldBarVal ... false) x`,
`lam * twofoldBarVal ... false x + branchHamiltonian (extendLeft0 f₂) (extendLeft0 ℓ₂) x p ≥ -η`.
-/
theorem twofoldBarVal_supersol_subgrad_false [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) (hf₂ : IsBranchDynamics f₂) (hℓ₂ : IsBranchCost ℓ₂)
    {a₁ a₂ : A} (h1 : f₁ 0 a₁ < 0) (h2 : 0 < f₂ 0 a₂) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      ∀ p : ℝ, p ≤ deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x →
        -η ≤ lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x +
          branchHamiltonian (extendLeft0 f₂) (extendLeft0 ℓ₂) x p := by
  intro η hη
  set p₀ := (ℓ₁ 0 a₁ - ℓ₂ 0 a₂) / (f₂ 0 a₂ - f₁ 0 a₁)
  rcases hℓ₂.exists_modulus with ⟨ω, hωc, hωm, hω0, hω⟩
  have hderiv := deriv_twofoldBarVal_tendsto_uniform hlam ℓ₁ ℓ₂ h1 h2 1 zero_lt_one
  have hlip_sm := eventually_mul_id_lt (c := hf₂.lip * (|p₀| + 1)) (show 0 < η / 2 by linarith)
  have hω_sm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ω ε ≤ η / 2 := by
    have h0 : Tendsto ω (𝓝[Ici 0] 0) (𝓝 (ω 0)) := hωc.continuousWithinAt le_rfl
    rw [hω0] at h0
    exact ((h0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually
      (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  have hf_pos := eventually_mul_id_lt (c := hf₂.lip) h2
  filter_upwards [self_mem_nhdsWithin, hderiv, hlip_sm, hω_sm, hf_pos] with
    ε (hε : 0 < ε) hder hlip hωε hf_p
  intro x hx p hp
  set V := twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false
  have hmin_le : |min x 0 - 0| ≤ ε := by
    rw [sub_zero, abs_of_nonpos (min_le_right x 0)]
    linarith [le_min hx.1 (neg_nonpos.mpr hε.le)]
  have hf_diff : |extendLeft0 f₂ x a₂ - f₂ 0 a₂| ≤ hf₂.lip * ε := by
    rw [extendLeft0_apply]
    exact (hf₂.abs_sub_le_lip (min x 0) 0 a₂).trans
      (mul_le_mul_of_nonneg_left hmin_le hf₂.lip_pos.le)
  have hℓ_diff : |extendLeft0 ℓ₂ x a₂ - ℓ₂ 0 a₂| ≤ ω ε := by
    rw [extendLeft0_apply]
    exact (hω (min x 0) 0 a₂).trans (hωm (abs_nonneg _) hε.le hmin_le)
  have hf_x_pos : 0 ≤ extendLeft0 f₂ x a₂ := by linarith [(abs_le.mp hf_diff).1]
  have hder_abs : |deriv V x| ≤ |p₀| + 1 := by
    linarith [hder false x hx, abs_sub_abs_le_abs_sub (deriv V x) p₀]
  have hham := le_branchHamiltonian hf₂.extendLeft0 hℓ₂.extendLeft0 x p a₂
  have hsubgrad : -extendLeft0 f₂ x a₂ * deriv V x ≤ -extendLeft0 f₂ x a₂ * p := by nlinarith
  have hode : lam * V x - f₂ 0 a₂ * deriv V x - ℓ₂ 0 a₂ = 0 :=
    twofoldBarVal_ode_eq_zero_false (ε := ε) (f₁ := f₁) (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (a₁ := a₁) hlam h2 x
  have hterm_f : |(extendLeft0 f₂ x a₂ - f₂ 0 a₂) * deriv V x| ≤ η / 2 := by
    rw [abs_mul]
    calc |extendLeft0 f₂ x a₂ - f₂ 0 a₂| * |deriv V x|
        ≤ (hf₂.lip * ε) * (|p₀| + 1) :=
          mul_le_mul hf_diff hder_abs (abs_nonneg _) (mul_nonneg hf₂.lip_pos.le hε.le)
      _ ≤ η / 2 := by linarith
  have herr_f : -(extendLeft0 f₂ x a₂ - f₂ 0 a₂) * deriv V x ≥ -(η / 2) := by
    linarith [(abs_le.mp hterm_f).2]
  have herr_ℓ : -(extendLeft0 ℓ₂ x a₂ - ℓ₂ 0 a₂) ≥ -(η / 2) := by
    linarith [(abs_le.mp hℓ_diff).2]
  have hrew : lam * V x + (-extendLeft0 f₂ x a₂ * deriv V x - extendLeft0 ℓ₂ x a₂) =
      (lam * V x - f₂ 0 a₂ * deriv V x - ℓ₂ 0 a₂) -
        (extendLeft0 f₂ x a₂ - f₂ 0 a₂) * deriv V x - (extendLeft0 ℓ₂ x a₂ - ℓ₂ 0 a₂) := by
    ring
  linarith

/-- Approximate supersolution bound `(23)` (`\label{Hamiltonianatrovata}`) at the exact
derivative `deriv (twofoldBarVal ... true) x` on `[-ε, ε]`. -/
theorem twofoldBarVal_supersol_approx_true [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) (hf₁ : IsBranchDynamics f₁) (hℓ₁ : IsBranchCost ℓ₁)
    {a₁ a₂ : A} (h1 : f₁ 0 a₁ < 0) (h2 : 0 < f₂ 0 a₂) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      -η ≤ lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true x +
        branchHamiltonian (extendRight0 f₁) (extendRight0 ℓ₁) x
          (deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ true) x) := by
  intro η hη
  filter_upwards [twofoldBarVal_supersol_subgrad_true hlam ℓ₁ ℓ₂ hf₁ hℓ₁ h1 h2 η hη] with ε hε
  exact fun x hx ↦ hε x hx _ le_rfl

/-- Approximate supersolution bound `(23)` (`\label{Hamiltonianatrovata}`) at the exact
derivative `deriv (twofoldBarVal ... false) x` on `[-ε, ε]`. -/
theorem twofoldBarVal_supersol_approx_false [TopologicalSpace A] {lam : ℝ} (hlam : 0 < lam)
    {f₁ f₂ : ℝ → A → ℝ} (ℓ₁ ℓ₂ : ℝ → A → ℝ) (hf₂ : IsBranchDynamics f₂) (hℓ₂ : IsBranchCost ℓ₂)
    {a₁ a₂ : A} (h1 : f₁ 0 a₁ < 0) (h2 : 0 < f₂ 0 a₂) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Set.Icc (-ε) ε,
      -η ≤ lam * twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false x +
        branchHamiltonian (extendLeft0 f₂) (extendLeft0 ℓ₂) x
          (deriv (twofoldBarVal lam ε f₁ f₂ ℓ₁ ℓ₂ a₁ a₂ false) x) := by
  intro η hη
  filter_upwards [twofoldBarVal_supersol_subgrad_false hlam ℓ₁ ℓ₂ hf₂ hℓ₂ h1 h2 η hη] with ε hε
  exact fun x hx ↦ hε x hx _ le_rfl

end Lemma34AndSupersol

end Papers.arxiv_1710_07160
