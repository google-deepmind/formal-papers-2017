module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v1), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2017 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.Defs
public import Papers.arxiv_1710_07160.ThermostatDefs
public import Papers.arxiv_1710_07160.SingleBranchBounds
public import Papers.arxiv_1710_07160.ThreeThermostatHJB
public import Papers.arxiv_1710_07160.ThreefoldSwitching
public import Papers.arxiv_1710_07160.ThreefoldUniform
public import Papers.arxiv_1710_07160.ThreefoldNonUniform
public import Papers.arxiv_1710_07160.JunctionViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4.2 Errata Counterexamples for Remark 4.10 and Theorem 4.13

This module provides genuine-carrier counterexamples on `A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, and
`f i x a = a.1` refuting the overstrong claims in Remark 4.10 and the unconstrained/all-pair
formulations in Definition 4.12 and Theorem 4.13 of Bagagiolo and Maggistro (`arXiv:1710.07160v3`),
proved under standard Lean axioms:

1. **Erratum 3a (`remark_4_10_four_triples_counterexample`)**: with `ℓ i x a = ![1, 3, 3] i + a.1`,
   `threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0`, whereas the four-triple speed-proportion limit
   `threefoldSpeedVal 1 f ℓ hf junctionPt = 1` is strictly larger; moreover both
   `threefoldPairLimitVal 1 f ℓ hf 0 1` and `threefoldPairLimitVal 1 f ℓ hf 0 2` attain the same
   value `threefoldSpeedVal 1 f ℓ hf` (refuting uniqueness among the four triples), while the
   linear threshold ratio `(10 * ε, ε, ε)` yields `threeThermostatExtVal 1 ![10 * ε, ε, ε] f ℓ
   hf 0 0 < 1 / 2 < 1` for all sufficiently small `ε > 0`.
2. **Erratum 3b, Part 1 (`theorem_4_13_free_supersol_counterexample`)**: on the same data
   `ℓ i x a = ![1, 3, 3] i + a.1`, `threefoldNonUnifFreeVal 1 f ℓ` fails
   `IsPairwiseKirchhoffSupersolOnPair 1 H i j` for every pair `i ≠ j` and also fails
   `IsPairwiseJunctionSupersol 1 H`.
3. **Erratum 3b, Part 2 (`theorem_4_13_speed_counterexamples`)**: with
   `ℓ i x a = ![1, 1, 4] i + a.1`, `V_speed := threefoldSpeedVal 1 f ℓ hf` coincides with
   `threefoldPairLimitVal 1 f ℓ hf 0 1` with `V_speed junctionPt = 0`, vanishes along branches `0`
   and `1`, yet fails unconstrained `IsPairwiseJunctionSubsol 1 H`, unconstrained
   `IsPairwiseJunctionSupersol 1 H`, and `IsPairwiseKirchhoffSupersolOnPair 1 H` on the
   non-optimal pairs `(0, 2)` and `(1, 2)`.

## Main declarations

* `remark_4_10_four_triples_counterexample`
* `remark_4_11_val_eq_uniform`
* `theorem_4_13_free_supersol_counterexample`
* `theorem_4_13_speed_counterexamples`

## Source correspondence

* Remark 4.10 (`paper_siam.tex:1070–1081`): `remark_4_10_four_triples_counterexample`.
* Remark 4.11 (`paper_siam.tex:1082–1085`): `remark_4_11_val_eq_uniform` (complementing
  `remark_4_11_eq_costs_of_all_branch_opt` in `ThreefoldSwitching.lean`).
* Definition 4.12 and Theorem 4.13 (`\label{eq:HJBproblem3'}`, eq. `(72)`,
  `paper_siam.tex:1087–1155`): `theorem_4_13_free_supersol_counterexample`,
  `theorem_4_13_speed_counterexamples`.

## Formalization notes

* In `arXiv:1710.07160v3`, Remark 4.10 (`paper_siam.tex:1070–1081`) claims that restricting to the
  four threshold triples `(ε, ε, ε)`, `(ε, ε, ε²)`, `(ε, ε², ε)`, `(ε², ε, ε)` yields a unique
  minimizer attaining `V^*` and that linear ratios `(c₁ ε, c₂ ε, c₃ ε)` yield no new behavior;
  `remark_4_10_four_triples_counterexample` refutes both claims.
* Definition 4.12 and Theorem 4.13 (`paper_siam.tex:1087–1155`) omit the pairwise Kirchhoff
  condition and assert the pairwise junction condition on all pairs without identifying an active
  optimal pair; `theorem_4_13_free_supersol_counterexample` and
  `theorem_4_13_speed_counterexamples` exhibit counterexamples to the literal free-weight limit,
  the unconstrained pairwise inequalities, and the non-optimal-pair Kirchhoff supersolution
  inequalities.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Shared Unit-Control Helpers, Explicit Estimates, and Test Functions -/

section SharedHelpers

private lemma unitControl_standing_dynamics :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    CompactSpace A ∧ (∀ i, IsBranchDynamics (f i)) ∧ (∀ i, IsBranchControllable (f i)) := by
  intro A f
  have hcomp : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  have hf : ∀ i : Fin 3, IsBranchDynamics (f i) := fun _ ↦ isBranchDynamics_iff.mpr
    ⟨continuous_subtype_val.comp continuous_snd,
      ⟨1, one_pos, fun _ a ↦ abs_le.mpr a.2⟩,
      ⟨1, one_pos, fun _ _ _ ↦ by simp [f]⟩⟩
  have hctrl : ∀ i : Fin 3, IsBranchControllable (f i) := fun _ ↦ isBranchControllable_iff.mpr
    ⟨⟨-1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  exact ⟨hcomp, hf, hctrl⟩

private lemma unitCost_isBranchCost (c : Fin 3 → ℝ) (hc_ge : ∀ i, 1 ≤ c i) :
    let A := Set.Icc (-1 : ℝ) 1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ c i + a.1
    ∀ i : Fin 3, IsBranchCost (ℓ i) := by
  intro A ℓ i
  set M := max (c 0) (max (c 1) (c 2)) + 1
  have hc_le : c i ≤ max (c 0) (max (c 1) (c 2)) := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := by linarith [hc_ge 0, le_max_left (c 0) (max (c 1) (c 2))]
  exact isBranchCost_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp continuous_snd),
      fun _ a ↦ by dsimp only [ℓ]; linarith [hc_ge i, a.2.1],
      ⟨M, hM0, fun _ a ↦ by dsimp only [ℓ]; linarith [hc_le, a.2.2]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ]⟩⟩

private lemma integral_exp_neg_one (T : ℝ) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
    fun t _ ↦ by simpa using (hasDerivAt_neg t).exp.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)]
  simp; ring

private lemma intervalIntegrable_exp_unitControl {α : ℝ → Set.Icc (-1 : ℝ) 1}
    (hα : Measurable α) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t ↦ Real.exp (-t) * (α t).1) volume 0 T := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ?_
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    (((Real.continuous_exp.comp continuous_neg).measurable.mul
      (continuous_subtype_val.measurable.comp hα)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have ha1 : |(α t).1| ≤ 1 := abs_le.mpr (α t).2
  nlinarith [Real.exp_pos (-t), abs_nonneg (α t).1]

private lemma unit_exp_ibp {f : ℝ → Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf_eq : ∀ x a, f x a = a.1) (hf : IsBranchDynamics f)
    {α : ℝ → Set.Icc (-1 : ℝ) 1} (hα : Measurable α) (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, Real.exp (-t) * (α t).1) =
      Real.exp (-T) * branchTraj f hf α hα x T - x +
        ∫ t in (0 : ℝ)..T, Real.exp (-t) * branchTraj f hf α hα x t := by
  let y := branchTraj f hf α hα x
  have hint_f : IntegrableOn (fun s ↦ f (y s) (α s)) (Icc 0 T) :=
    (isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip hT).integrableOn_comp
      (continuous_branchTraj hf hα x).continuousOn
  have hfull := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := y) hT hint_f).mpr fun t ht ↦ by
      rw [show y 0 = x from branchTraj_zero hf hα x]
      exact branchTraj_eq_add_intervalIntegral hf hα x ht.1
  have hg_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-t) * y t) 0 T :=
    (((contDiff_neg.exp).contDiffOn).absolutelyContinuousOnInterval).mul hfull.1
  have hibp := hg_ac.integral_deriv_eq_sub
  simp only [neg_zero, Real.exp_zero, one_mul, show y 0 = x from branchTraj_zero hf hα x] at hibp
  have hi_α := intervalIntegrable_exp_unitControl hα hT
  have hi_y : IntervalIntegrable (fun t ↦ Real.exp (-t) * y t) volume 0 T :=
    ((Real.continuous_exp.comp continuous_neg).mul
      (continuous_branchTraj hf hα x)).intervalIntegrable 0 T
  have hcongr : (∫ t in (0 : ℝ)..T, deriv (fun s ↦ Real.exp (-s) * y s) t) =
      ∫ t in (0 : ℝ)..T, (Real.exp (-t) * (α t).1 - Real.exp (-t) * y t) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Icc).mp hfull.2
    refine hae.mono fun t ht hmem ↦ ?_
    rw [uIoc_of_le hT] at hmem
    have hdy : HasDerivAt y (α t).1 t := by
      simpa [hf_eq] using ht ⟨hmem.1.le, hmem.2⟩
    have hdexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hdprod : HasDerivAt (fun s ↦ Real.exp (-s) * y s)
        (-Real.exp (-t) * y t + Real.exp (-t) * (α t).1) t := hdexp.mul hdy
    rw [hdprod.deriv]; ring
  rw [hcongr, intervalIntegral.integral_sub hi_α hi_y] at hibp
  linarith

private lemma stateConstraintValIci_ge_const {c : ℝ} (hc : 1 ≤ c) :
    let A := Set.Icc (-1 : ℝ) 1
    let f : ℝ → A → ℝ := fun _ a ↦ a.1
    let ℓ : ℝ → A → ℝ := fun _ a ↦ c + a.1
    ∀ (hf : IsBranchDynamics f), IsBranchCost ℓ →
      c ≤ stateConstraintValIci 1 f ℓ hf 0 0 := by
  intro A f ℓ hf hℓ
  let a0 : A := ⟨0, by norm_num, by norm_num⟩
  rw [stateConstraintValIci_def]
  refine le_csInf ⟨_, fun _ ↦ a0, measurable_const,
    fun t ht ↦ by rw [branchTraj_const_of_zero hf (rfl : f 0 a0 = 0) ht], rfl⟩ ?_
  rintro J ⟨α, hα, hstay, rfl⟩
  let y := branchTraj f hf α hα 0
  have hint_all : IntegrableOn (fun t ↦ Real.exp (-1 * t) * ℓ (y t) (α t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_bdd (lam := 1) (M := c + 1) one_pos
      ((hℓ.continuous_uncurry.measurable.comp
        ((continuous_branchTraj hf hα 0).measurable.prodMk hα)).aestronglyMeasurable)
      fun t _ ↦ by
        rw [abs_of_nonneg (hℓ.nonneg (y t) (α t))]
        dsimp only [ℓ]; linarith [(α t).2.2]
  have hT_le : ∀ T : ℝ, 0 ≤ T →
      c * (1 - Real.exp (-T)) ≤ discountedCost 1 (fun t ↦ ℓ (y t) (α t)) := fun T hT ↦ by
    have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-t) * c) volume 0 T :=
      ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 T
    have hi2 := intervalIntegrable_exp_unitControl hα hT
    have hrew : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * ℓ (y t) (α t)) =
        (∫ t in (0 : ℝ)..T, Real.exp (-t) * c) +
          ∫ t in (0 : ℝ)..T, Real.exp (-t) * (α t).1 := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [ℓ]; rw [show (-1 : ℝ) * t = -t by ring]; ring
    have hibp := unit_exp_ibp (fun _ _ ↦ rfl) hf hα 0 hT
    have hy_nn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-t) * y t :=
      intervalIntegral.integral_nonneg hT fun t ht ↦
        mul_nonneg (Real.exp_nonneg _) (hstay t ht.1)
    have hyT : 0 ≤ Real.exp (-T) * y T := mul_nonneg (Real.exp_nonneg _) (hstay T hT)
    have hmono : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * ℓ (y t) (α t)) ≤
        discountedCost 1 (fun t ↦ ℓ (y t) (α t)) := by
      rw [intervalIntegral.integral_of_le hT, discountedCost_def]
      exact setIntegral_mono_set hint_all
        (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_nonneg _) (hℓ.nonneg (y t) (α t)))
        (Eventually.of_forall Ioc_subset_Ioi_self)
    rw [hrew, intervalIntegral.integral_mul_const, integral_exp_neg_one T, hibp] at hmono
    linarith
  by_contra! hlt
  set T := c / (c - discountedCost 1 (fun t ↦ ℓ (y t) (α t)))
  have hT_pos : 0 < T := div_pos (by linarith) (sub_pos.mpr hlt)
  have hexp_le : Real.exp (-T) ≤ 1 / (1 + T) := by
    rw [Real.exp_neg, one_div]
    have hexp : 1 + T ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    exact inv_anti₀ (by linarith) hexp
  have h1 : c * (1 - 1 / (1 + T)) ≤ c * (1 - Real.exp (-T)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : c - discountedCost 1 (fun t ↦ ℓ (y t) (α t)) = c / T := by
    dsimp only [T]; field_simp [(sub_pos.mpr hlt).ne']
  have h3 : c / (1 + T) < c / T :=
    div_lt_div_of_pos_left (by linarith) hT_pos (by linarith)
  have h4 : c * (1 - 1 / (1 + T)) = c - c / (1 + T) := by
    field_simp [(show 1 + T ≠ 0 by linarith)]
  linarith [hT_le T hT_pos.le]

private lemma exitValIci_ge_linear_of_cost_ge {c g : ℝ} (hc : 1 ≤ c) (hg : 0 ≤ g) :
    let A := Set.Icc (-1 : ℝ) 1
    let f : ℝ → A → ℝ := fun _ a ↦ a.1
    let ℓ : ℝ → A → ℝ := fun _ a ↦ c + a.1
    ∀ (hf : IsBranchDynamics f), IsBranchCost ℓ → ∀ {x : ℝ},
      x ∈ Set.Icc 0 1 → (c - 1) * (x / 2) ≤ exitValIci 1 f ℓ hf 0 g x := by
  intro A f ℓ hf hℓ x hx
  let a0 : A := ⟨0, by norm_num, by norm_num⟩
  rw [exitValIci_def]
  refine le_csInf ⟨_, fun _ ↦ a0, measurable_const, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  let y := branchTraj f hf α hα x
  have hint_all : IntegrableOn (fun t ↦ Real.exp (-1 * t) * ℓ (y t) (α t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_bdd (lam := 1) (M := c + 1)
      (c := fun t ↦ ℓ (y t) (α t)) one_pos
      ((hℓ.continuous_uncurry.measurable.comp
        ((continuous_branchTraj hf hα x).measurable.prodMk hα)).aestronglyMeasurable)
      fun t _ ↦ by
        rw [abs_of_nonneg (hℓ.nonneg (y t) (α t))]
        dsimp only [ℓ]; linarith [(α t).2.2]
  have hi_x : IntervalIntegrable (fun t ↦ Real.exp (-1 * t) * ℓ (y t) (α t)) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr
      (hint_all.mono_set Ioc_subset_Ioi_self)
  have hbase : (c - 1) * (x / 2) ≤ ∫ t in (0 : ℝ)..x, Real.exp (-1 * t) * ℓ (y t) (α t) := by
    have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-t) * (c - 1)) volume 0 x :=
      ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 x
    have hmono := intervalIntegral.integral_mono_on hx.1 hi1 hi_x fun t _ ↦ by
      rw [show (-1 : ℝ) * t = -t by ring]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      dsimp only [ℓ]; linarith [(α t).2.1]
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_one x] at hmono
    have hexp_le : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, one_div]
      have hexp : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      exact inv_anti₀ (by linarith [hx.1]) hexp
    have hdiv : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx.1 (by linarith [hx.1]) (by linarith [hx.2])
    have heq : 1 - 1 / (1 + x) = x / (1 + x) := by
      have hne : 1 + x ≠ 0 := by linarith [hx.1]
      rw [one_sub_div hne]; ring
    have h1e : x / 2 ≤ 1 - Real.exp (-x) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1e (by linarith : 0 ≤ c - 1)
    linarith
  cases hτ : firstExitIci 0 y with
  | top =>
    rw [exitCostFunctional_top, discountedCost_def]
    have hmono : (∫ t in (0 : ℝ)..x, Real.exp (-1 * t) * ℓ (y t) (α t)) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * ℓ (y t) (α t) := by
      rw [intervalIntegral.integral_of_le hx.1]
      exact setIntegral_mono_set hint_all
        (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_nonneg _) (hℓ.nonneg (y t) (α t)))
        (Eventually.of_forall Ioc_subset_Ioi_self)
    linarith
  | coe T =>
    rcases firstExitIci_eq_coe_props (continuousOn_branchTraj hf hα x) (by simpa using hx.1) hτ
      with ⟨hT0, hyT, _⟩
    have hxT : x ≤ T := by
      have hlip := abs_branchTraj_sub_le hf hα x (fun _ a ↦ abs_le.mpr a.2) le_rfl hT0
      rw [branchTraj_zero hf hα x, hyT, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg hx.1, abs_of_nonneg hT0, one_mul] at hlip
      exact hlip
    have hi_T : IntervalIntegrable (fun t ↦ Real.exp (-1 * t) * ℓ (y t) (α t)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mpr
        (hint_all.mono_set Ioc_subset_Ioi_self)
    have hsplit : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * ℓ (y t) (α t)) =
        (∫ t in (0 : ℝ)..x, Real.exp (-1 * t) * ℓ (y t) (α t)) +
          ∫ t in x..T, Real.exp (-1 * t) * ℓ (y t) (α t) :=
      (intervalIntegral.integral_add_adjacent_intervals hi_x
        (hi_T.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hT0] using ⟨hx.1, hxT⟩)))).symm
    have htail_nn : 0 ≤ ∫ t in x..T, Real.exp (-1 * t) * ℓ (y t) (α t) :=
      intervalIntegral.integral_nonneg hxT fun t _ ↦
        mul_nonneg (Real.exp_nonneg _) (hℓ.nonneg (y t) (α t))
    rw [exitCostFunctional_coe]
    linarith [mul_nonneg (Real.exp_nonneg (-1 * T)) hg]

private lemma exitValIci_eq_zero_of_cost_one :
    let A := Set.Icc (-1 : ℝ) 1
    let f : ℝ → A → ℝ := fun _ a ↦ a.1
    let ℓ : ℝ → A → ℝ := fun _ a ↦ 1 + a.1
    ∀ (hf : IsBranchDynamics f), IsBranchCost ℓ → ∀ {x : ℝ},
      0 ≤ x → exitValIci 1 f ℓ hf 0 0 x = 0 := by
  intro A f ℓ hf hℓ x hx
  refine le_antisymm ?_ (exitValIci_nonneg hf hℓ le_rfl)
  let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
  let y := branchTraj f hf (fun _ ↦ a_neg) measurable_const x
  have hy_eq : ∀ t ≥ 0, y t = x - t := fun t ht ↦ by
    symm
    refine eq_branchTraj_of_eq_add_intervalIntegral (y := fun r ↦ x - r) hf measurable_const
      (continuousOn_const.sub continuousOn_id) (fun r _ ↦ ?_) t ht
    have hrew : (fun s : ℝ ↦ f (x - s) a_neg) = fun _ ↦ (-1 : ℝ) := rfl
    rw [hrew, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hτ_le : firstExitIci 0 y ≤ (x : WithTop ℝ) := by
    by_contra! hgt
    have hex : (∃ T : ℝ, firstExitIci 0 y = (T : WithTop ℝ) ∧ x < T) ∨
        firstExitIci 0 y = ⊤ := by
      cases hτ : firstExitIci 0 y with
      | top => exact Or.inr rfl
      | coe T => exact Or.inl ⟨T, rfl, WithTop.coe_lt_coe.mp (hτ ▸ hgt)⟩
    rcases hex with ⟨T, hτ, hlt⟩ | htop
    · have hmem : ((x + T) / 2) ∈ Ico 0 T := ⟨by linarith, by linarith⟩
      have hge := coe_le_firstExitIci_iff_Ico.mp hτ.symm.le ((x + T) / 2) hmem
      rw [hy_eq _ hmem.1] at hge
      linarith
    · have hge := firstExitIci_eq_top_iff.mp htop (x + 1) (by linarith)
      rw [hy_eq _ (by linarith)] at hge
      linarith
  have hτ_ge : (x : WithTop ℝ) ≤ firstExitIci 0 y :=
    coe_le_firstExitIci_iff_Ico.mpr fun r hr ↦ by rw [hy_eq r hr.1]; linarith [hr.2]
  have hτ_eq : firstExitIci 0 y = (x : WithTop ℝ) := le_antisymm hτ_le hτ_ge
  have hle := exitValIci_le_of_control (lam := 1) (a := 0) (g := 0) (x₀ := x)
    one_pos hf hℓ (fun _ ↦ a_neg) measurable_const
  change _ ≤ exitCostFunctional 1 (fun t ↦ ℓ (y t) a_neg) 0 (firstExitIci 0 y) at hle
  rw [hτ_eq, exitCostFunctional_coe] at hle
  have hℓ0 : (fun t ↦ Real.exp (-1 * t) * ℓ (y t) a_neg) = fun _ ↦ 0 := by
    ext t; simp [ℓ, a_neg]
  rw [hℓ0, intervalIntegral.integral_zero, mul_zero, add_zero] at hle
  exact hle

private lemma linearTestFun_spec (p : Fin 3 → ℝ) :
    let φ := mkThreeStarFun (fun m x ↦ p m * x)
    φ junctionPt = 0 ∧ IsThreefoldTestFun φ ∧ (∀ m : Fin 3, branchRightDeriv φ m 0 = p m) ∧
      ∀ (m : Fin 3) {x : ℝ}, 0 ≤ x → φ (branchPt m x) = p m * x := by
  intro φ
  have hg01 : p 0 * 0 = p 1 * 0 := by simp
  have hg12 : p 1 * 0 = p 2 * 0 := by simp
  have hcd : ∀ m, ContDiff ℝ 1 (fun x : ℝ ↦ p m * x) := fun _ ↦ contDiff_const.mul contDiff_id
  have heq : ∀ (m : Fin 3) {x : ℝ}, 0 ≤ x → φ (branchPt m x) = p m * x := fun m _ hx ↦
    mkThreeStarFun_branchPt_of_nonneg hg01 hg12 m hx
  have hj : φ junctionPt = 0 := by
    rw [← branchPt_zero 0, heq 0 le_rfl, mul_zero]
  refine ⟨hj, isThreefoldTestFun_mkThreeStarFun hg01 hg12 hcd, fun m ↦ ?_, heq⟩
  rw [branchRightDeriv_eq_deriv (hcd m) (fun _ hx ↦ heq m hx) 0 le_rfl]
  simp

private lemma isPairwiseKirchhoffSupersolOnPair_symm {lam : ℝ} {H : Fin 3 → ℝ → ℝ → ℝ}
    {i j : Fin 3} {v : ThreeStar → ℝ} :
    IsPairwiseKirchhoffSupersolOnPair lam H i j v ↔
      IsPairwiseKirchhoffSupersolOnPair lam H j i v := by
  have hset : twoBranchSet i j = twoBranchSet j i := by
    ext p; simp only [mem_twoBranchSet_iff]; exact ⟨fun h k hkj hki ↦ h k hki hkj,
      fun h k hki hkj ↦ h k hkj hki⟩
  simp only [isPairwiseKirchhoffSupersolOnPair_iff, hset, add_comm, max_comm]

private lemma unit_one_three_three_pair01 :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    (∀ i, IsBranchCost (ℓ i)) → threefoldPairVal 1 f ℓ 0 1 = 1 := by
  intro A f ℓ hℓ
  refine le_antisymm ?_ ?_
  · let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    have hp : (a_neg, a_neg) ∈ threefoldPairA0 f 0 1 :=
      mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg], by norm_num [f, a_neg],
        Or.inl (by norm_num [f, a_neg])⟩
    have hle := threefoldPairVal_le (lam := 1) one_pos hℓ hp
    have hw : threefoldPairWeight f 0 1 a_neg a_neg = 1 / 2 := by
      rw [threefoldPairWeight_def]; norm_num [f, a_neg]
    rw [hw] at hle
    norm_num [ℓ, a_neg] at hle
    exact hle
  · let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    have hne : {c : ℝ | ∃ p ∈ threefoldPairA0 f 0 1,
        c = threefoldPairWeight f 0 1 p.1 p.2 * ℓ 0 0 p.1 +
          (1 - threefoldPairWeight f 0 1 p.1 p.2) * ℓ 1 0 p.2}.Nonempty :=
      ⟨_, (a_neg, a_neg), mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg],
        by norm_num [f, a_neg], Or.inl (by norm_num [f, a_neg])⟩, rfl⟩
    rw [threefoldPairVal_def, one_div_one, one_mul]
    refine le_csInf hne ?_
    rintro _ ⟨⟨a0, a1⟩, hp, rfl⟩
    rcases mem_threefoldPairA0_iff.mp hp with ⟨h0, h1, hlt⟩
    dsimp only [f, ℓ] at h0 h1 hlt ⊢
    have hden : 0 < -a0.1 + -a1.1 := by rcases hlt with h | h <;> linarith
    rw [threefoldPairWeight_def]
    have heq : (-a1.1) / (-a0.1 + -a1.1) * (1 + a0.1) +
        (1 - (-a1.1) / (-a0.1 + -a1.1)) * (3 + a1.1) - 1 =
        (-a0.1) * (2 + 2 * a1.1) / (-a0.1 + -a1.1) := by
      field_simp [hden.ne']; ring
    have hnn : 0 ≤ (-a0.1) * (2 + 2 * a1.1) / (-a0.1 + -a1.1) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [a1.2.1])) hden.le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

private lemma unit_one_three_three_pair02 :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    (∀ i, IsBranchCost (ℓ i)) → threefoldPairVal 1 f ℓ 0 2 = 1 := by
  intro A f ℓ hℓ
  refine le_antisymm ?_ ?_
  · let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    have hp : (a_neg, a_neg) ∈ threefoldPairA0 f 0 2 :=
      mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg], by norm_num [f, a_neg],
        Or.inl (by norm_num [f, a_neg])⟩
    have hle := threefoldPairVal_le (lam := 1) one_pos hℓ hp
    have hw : threefoldPairWeight f 0 2 a_neg a_neg = 1 / 2 := by
      rw [threefoldPairWeight_def]; norm_num [f, a_neg]
    rw [hw] at hle
    norm_num [ℓ, a_neg] at hle
    exact hle
  · let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    have hne : {c : ℝ | ∃ p ∈ threefoldPairA0 f 0 2,
        c = threefoldPairWeight f 0 2 p.1 p.2 * ℓ 0 0 p.1 +
          (1 - threefoldPairWeight f 0 2 p.1 p.2) * ℓ 2 0 p.2}.Nonempty :=
      ⟨_, (a_neg, a_neg), mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg],
        by norm_num [f, a_neg], Or.inl (by norm_num [f, a_neg])⟩, rfl⟩
    rw [threefoldPairVal_def, one_div_one, one_mul]
    refine le_csInf hne ?_
    rintro _ ⟨⟨a0, a2⟩, hp, rfl⟩
    rcases mem_threefoldPairA0_iff.mp hp with ⟨h0, h2, hlt⟩
    dsimp only [f, ℓ] at h0 h2 hlt ⊢
    have hden : 0 < -a0.1 + -a2.1 := by rcases hlt with h | h <;> linarith
    rw [threefoldPairWeight_def]
    have heq : (-a2.1) / (-a0.1 + -a2.1) * (1 + a0.1) +
        (1 - (-a2.1) / (-a0.1 + -a2.1)) * (3 + a2.1) - 1 =
        (-a0.1) * (2 + 2 * a2.1) / (-a0.1 + -a2.1) := by
      field_simp [hden.ne']; ring
    have hnn : 0 ≤ (-a0.1) * (2 + 2 * a2.1) / (-a0.1 + -a2.1) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [a2.2.1])) hden.le
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    linarith

private lemma unit_one_three_three_pair12 :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    2 ≤ threefoldPairVal 1 f ℓ 1 2 := by
  intro A f ℓ
  let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
  have hne : {c : ℝ | ∃ p ∈ threefoldPairA0 f 1 2,
      c = threefoldPairWeight f 1 2 p.1 p.2 * ℓ 1 0 p.1 +
        (1 - threefoldPairWeight f 1 2 p.1 p.2) * ℓ 2 0 p.2}.Nonempty :=
    ⟨_, (a_neg, a_neg), mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg],
      by norm_num [f, a_neg], Or.inl (by norm_num [f, a_neg])⟩, rfl⟩
  rw [threefoldPairVal_def, one_div_one, one_mul]
  refine le_csInf hne ?_
  rintro _ ⟨⟨a1, a2⟩, hp, rfl⟩
  have hw0 := threefoldPairWeight_nonneg hp
  have hw1 := threefoldPairWeight_le_one hp
  have hℓ1 : 2 ≤ ℓ 1 0 a1 := by dsimp only [ℓ]; norm_num; linarith [a1.2.1]
  have hℓ2 : 2 ≤ ℓ 2 0 a2 := by dsimp only [ℓ]; norm_num; linarith [a2.2.1]
  nlinarith

private lemma unit_one_three_three_freeU0 :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    (∀ i, IsBranchCost (ℓ i)) → threefoldNonUnifFreeU0 1 f ℓ = 0 := by
  intro A f ℓ hℓ
  rw [threefoldNonUnifFreeU0_def, one_div_one, one_mul]
  refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨i, a, _, h⟩ ↦ h ▸ (hℓ i).nonneg 0 a)
  let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
  exact csInf_le ⟨0, fun _ ⟨i, a, _, h⟩ ↦ h ▸ (hℓ i).nonneg 0 a⟩
    ⟨0, a_neg, by norm_num [f, a_neg], by norm_num [ℓ, a_neg]⟩

end SharedHelpers

/-! ### Section 2: Erratum 3a Counterexample to Remark 4.10 -/

section Erratum3a

/-- **Erratum 3a (counterexample to Remark 4.10)**: on `A = Set.Icc (-1 : ℝ) 1`, `lam = 1`,
`f i x a = a.1`, and `ℓ i x a = ![1, 3, 3] i + a.1`, all standing assumptions hold simultaneously,
`threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0 < 1 = threefoldSpeedVal 1 f ℓ hf junctionPt`,
both `(ε, ε, ε²)` and `(ε, ε², ε)` attain the exact same four-triple limit
`threefoldSpeedVal 1 f ℓ hf` (refuting uniqueness), and the linear threshold ratio
`(10 * ε, ε, ε)` strictly beats all four triples (`< 1 / 2 < 1`) for all sufficiently small
`ε > 0`. -/
theorem remark_4_10_four_triples_counterexample :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    CompactSpace A ∧ ∃ (hf : ∀ i, IsBranchDynamics (f i)),
      (∀ i, IsBranchCost (ℓ i)) ∧ (∀ i, IsBranchControllable (f i)) ∧
      threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0 ∧
      threefoldSpeedVal 1 f ℓ hf junctionPt = 1 ∧
      (threefoldPairLimitVal 1 f ℓ hf 0 1 = threefoldSpeedVal 1 f ℓ hf ∧
        threefoldPairLimitVal 1 f ℓ hf 0 2 = threefoldSpeedVal 1 f ℓ hf) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
        threeThermostatExtVal 1 ![10 * ε, ε, ε] f ℓ hf 0 0 < 1 / 2 := by
  intro A f ℓ
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) :=
    unitCost_isBranchCost ![1, 3, 3] (fun i ↦ by fin_cases i <;> norm_num)
  have hfree0 : threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0 := by
    rw [threefoldNonUnifFreeVal_junctionPt one_pos hf hℓ hctrl,
      unit_one_three_three_freeU0 hℓ]
    have h0 := stateConstraintValIci_nonneg (lam := 1) (f := f 0) (ℓ := ℓ 0) (hf 0) (hℓ 0) (a := 0)
      (x₀ := 0)
    have h1 := stateConstraintValIci_nonneg (lam := 1) (f := f 1) (ℓ := ℓ 1) (hf 1) (hℓ 1) (a := 0)
      (x₀ := 0)
    have h2 := stateConstraintValIci_nonneg (lam := 1) (f := f 2) (ℓ := ℓ 2) (hf 2) (hℓ 2) (a := 0)
      (x₀ := 0)
    grind
  have hp01 := unit_one_three_three_pair01 hℓ
  have hp02 := unit_one_three_three_pair02 hℓ
  have hp12 := unit_one_three_three_pair12
  have hspU : threefoldSpeedU0 1 f ℓ = 1 := by
    rw [threefoldSpeedU0_eq_min_pairVal one_pos hℓ hctrl, hp01, hp02]
    grind
  have hsc0 : 1 ≤ stateConstraintValIci 1 (f 0) (ℓ 0) (hf 0) 0 0 :=
    stateConstraintValIci_ge_const (c := 1) le_rfl (hf 0) (hℓ 0)
  have hsc1 : 1 ≤ stateConstraintValIci 1 (f 1) (ℓ 1) (hf 1) 0 0 :=
    (by norm_num : (1 : ℝ) ≤ 3).trans
      (stateConstraintValIci_ge_const (c := 3) (by norm_num) (hf 1) (hℓ 1))
  have hsc2 : 1 ≤ stateConstraintValIci 1 (f 2) (ℓ 2) (hf 2) 0 0 :=
    (by norm_num : (1 : ℝ) ≤ 3).trans
      (stateConstraintValIci_ge_const (c := 3) (by norm_num) (hf 2) (hℓ 2))
  have hsp1 : threefoldSpeedVal 1 f ℓ hf junctionPt = 1 := by
    rw [threefoldSpeedVal_junctionPt one_pos hf hℓ hctrl, hspU]; grind
  have hlim01 : threefoldPairLimitVal 1 f ℓ hf 0 1 = threefoldSpeedVal 1 f ℓ hf := by
    rw [threefoldPairLimitVal_def, threefoldSpeedVal_def, hp01, hspU]
  have hlim02 : threefoldPairLimitVal 1 f ℓ hf 0 2 = threefoldSpeedVal 1 f ℓ hf := by
    rw [threefoldPairLimitVal_def, threefoldSpeedVal_def, hp02, hspU]
  have hlin : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      threeThermostatExtVal 1 ![10 * ε, ε, ε] f ℓ hf 0 0 < 1 / 2 := by
    let a_neg : Fin 3 → A := fun _ ↦ ⟨-1, by norm_num, by norm_num⟩
    have ha_neg : ∀ i, f i 0 (a_neg i) < 0 := fun _ ↦ by norm_num [f, a_neg]
    rcases threeThermostatExtVal_le_cyclic_asymp (lam := 1) one_pos hf hℓ hctrl a_neg ha_neg
        (by norm_num : (0 : ℝ) < 1 / 24) with ⟨r_cyc, hr_cyc, hcyc⟩
    rcases threeThermostatExtVal_junction_closeness (lam := 1) one_pos hf hℓ hctrl with
      ⟨C, hC0, r_cl, hr_cl, hcl⟩
    refine ⟨min (r_cyc / 10) (min (r_cl / 10) (1 / (240 * (C + 1)))),
      lt_min (by positivity) (lt_min (by positivity) (by positivity)), fun ε hε ↦ ?_⟩
    let δ : Fin 3 → ℝ := ![10 * ε, ε, ε]
    have hε_pos : 0 < ε := hε.1
    have hδ_cyc : ∀ i, δ i ∈ Set.Ioo 0 r_cyc := fun i ↦ by
      have h10 : 10 * ε < r_cyc := by linarith [hε.2.trans_le (min_le_left _ _)]
      fin_cases i <;> exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
    have hδ_cl : ∀ i, δ i ∈ Set.Ioo 0 r_cl := fun i ↦ by
      have h10 : 10 * ε < r_cl := by
        linarith [hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
      fin_cases i <;> exact ⟨by dsimp [δ]; positivity, by dsimp [δ]; linarith⟩
    have hcyc0 := hcyc δ hδ_cyc 0
    have hcl0 := (hcl δ hδ_cl).2.1 0
    have hmax_eq : max (δ 0) (max (δ 1) (δ 2)) = 10 * ε := by
      dsimp only [δ]; simp [max_eq_left (by linarith : ε ≤ 10 * ε)]
    have hC_bd : C * (10 * ε) ≤ 1 / 24 := by
      have hε_bd : ε ≤ 1 / (240 * (C + 1)) :=
        hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : ε * (240 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hε_bd
      nlinarith
    have havg : ((2 * δ 0 / (-f 0 0 (a_neg 0)) * ℓ 0 0 (a_neg 0) +
        2 * δ 1 / (-f 1 0 (a_neg 1)) * ℓ 1 0 (a_neg 1) +
        2 * δ 2 / (-f 2 0 (a_neg 2)) * ℓ 2 0 (a_neg 2)) /
        (2 * δ 0 / (-f 0 0 (a_neg 0)) + 2 * δ 1 / (-f 1 0 (a_neg 1)) +
          2 * δ 2 / (-f 2 0 (a_neg 2)))) / 1 = 1 / 3 := by
      dsimp only [δ, f, ℓ, a_neg]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hε_pos.ne']
      ring
    rw [havg] at hcyc0
    rw [hmax_eq] at hcl0
    have h0_le : threeThermostatExtVal 1 δ f ℓ hf 0 0 ≤
        threeThermostatExtVal 1 δ f ℓ hf 0 (δ 0) + C * (10 * ε) := by
      linarith [(abs_le.mp hcl0).2]
    dsimp only [δ] at h0_le hcyc0
    linarith
  exact ⟨hcomp, hf, hℓ, hctrl, hfree0, hsp1, ⟨hlim01, hlim02⟩, hlin⟩

end Erratum3a

/-! ### Section 3: Erratum 3b Counterexamples to Definition 4.12 and Theorem 4.13 -/

section Erratum3b

/-- **Erratum 3b, Part 1 (counterexample to Theorem 4.13 for the literal free-weight limit)**:
on `A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, `f i x a = a.1`, and `ℓ i x a = ![1, 3, 3] i + a.1`,
`V_free := threefoldNonUnifFreeVal 1 f ℓ` satisfies `V_free junctionPt = 0`, yet fails
`IsPairwiseKirchhoffSupersolOnPair 1 H i j V_free` for every distinct pair `i ≠ j : Fin 3` and
also fails unconstrained `IsPairwiseJunctionSupersol 1 H V_free`. -/
theorem theorem_4_13_free_supersol_counterexample :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 3, 3] i + a.1
    let H : Fin 3 → ℝ → ℝ → ℝ := fun i ↦ branchHamiltonian (f i) (ℓ i)
    let V_free := threefoldNonUnifFreeVal 1 f ℓ
    CompactSpace A ∧ (∀ i, IsBranchDynamics (f i)) ∧ (∀ i, IsBranchCost (ℓ i)) ∧
      (∀ i, IsBranchControllable (f i)) ∧
      V_free junctionPt = 0 ∧
      (∀ i j : Fin 3, i ≠ j → ¬ IsPairwiseKirchhoffSupersolOnPair 1 H i j V_free) ∧
      ¬ IsPairwiseJunctionSupersol 1 H V_free := by
  intro A f ℓ H V_free
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) :=
    unitCost_isBranchCost ![1, 3, 3] (fun i ↦ by fin_cases i <;> norm_num)
  have hfree0 : V_free junctionPt = 0 := by
    change threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0
    rw [threefoldNonUnifFreeVal_junctionPt one_pos hf hℓ hctrl,
      unit_one_three_three_freeU0 hℓ]
    have h0 := stateConstraintValIci_nonneg (lam := 1) (f := f 0) (ℓ := ℓ 0) (hf 0) (hℓ 0) (a := 0)
      (x₀ := 0)
    have h1 := stateConstraintValIci_nonneg (lam := 1) (f := f 1) (ℓ := ℓ 1) (hf 1) (hℓ 1) (a := 0)
      (x₀ := 0)
    have h2 := stateConstraintValIci_nonneg (lam := 1) (f := f 2) (ℓ := ℓ 2) (hf 2) (hℓ 2) (a := 0)
      (x₀ := 0)
    grind
  have hV_nn : ∀ (i : Fin 3) {x : ℝ}, 0 ≤ x → 0 ≤ V_free (branchPt i x) := fun i x hx ↦ by
    change 0 ≤ threefoldNonUnifFreeVal 1 f ℓ (branchPt i x)
    rw [threefoldNonUnifFreeVal_branchPt one_pos hf hℓ hctrl i hx]
    exact exitValIci_nonneg (hf i) (hℓ i) (by linarith)
  have hV12_ge : ∀ m ∈ ({1, 2} : Set (Fin 3)), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x / 2 ≤ V_free (branchPt m x) := by
    intro m hm x hx
    have hcm : ℓ m = fun _ a ↦ 3 + a.1 := by
      rcases hm with rfl | rfl <;> ext y a <;> simp [ℓ]
    change x / 2 ≤ threefoldNonUnifFreeVal 1 f ℓ (branchPt m x)
    rw [threefoldNonUnifFreeVal_branchPt one_pos hf hℓ hctrl m hx.1,
      show threefoldNonUnifFreeVal 1 f ℓ junctionPt = 0 from hfree0]
    have hge := exitValIci_ge_linear_of_cost_ge (c := 3) (g := 0) (by norm_num) le_rfl
      (hf m) (hcm ▸ hℓ m) hx
    rw [← hcm] at hge
    linarith [hx.1]
  have hmem01 : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  let p₁ : Fin 3 → ℝ := ![-1 / 2, 1 / 2, 1 / 2]
  rcases linearTestFun_spec p₁ with ⟨hφ₁_j, hφ₁_tf, hφ₁_d, hφ₁_eq⟩
  let φ₁ := mkThreeStarFun (fun m x ↦ p₁ m * x)
  have hloc0 : IsLocalMinOn (fun x ↦ V_free (branchPt 0 x) - φ₁ (branchPt 0 x)) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    dsimp only [φ₁]
    rw [branchPt_zero, hfree0, hφ₁_j, sub_zero, hφ₁_eq 0 hx]
    dsimp only [p₁]; simp only [Matrix.cons_val_zero]
    linarith [hV_nn 0 hx]
  have hloc1 : IsLocalMinOn (fun x ↦ V_free (branchPt 1 x) - φ₁ (branchPt 1 x)) (Set.Ici 0) 0 := by
    filter_upwards [hmem01] with x hx
    dsimp only [φ₁]
    rw [branchPt_zero, hfree0, hφ₁_j, sub_zero, hφ₁_eq 1 hx.1]
    dsimp only [p₁]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [hV12_ge 1 (by simp) x hx]
  have hloc2 : IsLocalMinOn (fun x ↦ V_free (branchPt 2 x) - φ₁ (branchPt 2 x)) (Set.Ici 0) 0 := by
    filter_upwards [hmem01] with x hx
    dsimp only [φ₁]
    rw [branchPt_zero, hfree0, hφ₁_j, sub_zero, hφ₁_eq 2 hx.1]
    dsimp only [p₁]; simp only [Matrix.cons_val]
    linarith [hV12_ge 2 (by simp) x hx]
  have hH0 : H 0 0 (-1 / 2) ≤ -1 / 2 := by
    have _ : Nonempty A := (hctrl 0).nonempty
    refine (branchHamiltonian_le_iff (hf 0) (hℓ 0)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hH1 : H 1 0 (1 / 2) ≤ -3 / 2 := by
    have _ : Nonempty A := (hctrl 1).nonempty
    refine (branchHamiltonian_le_iff (hf 1) (hℓ 1)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hH2 : H 2 0 (1 / 2) ≤ -3 / 2 := by
    have _ : Nonempty A := (hctrl 2).nonempty
    refine (branchHamiltonian_le_iff (hf 2) (hℓ 2)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hfail01 : ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 0 1 V_free := fun hsup ↦ by
    have hineq := (isPairwiseKirchhoffSupersolOnPair_iff.mp hsup).2.2 φ₁ hφ₁_tf
      (by rw [hφ₁_d 0, hφ₁_d 1]; norm_num [p₁])
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hloc0, hloc1⟩)
    rw [hfree0, hφ₁_d 0, hφ₁_d 1] at hineq
    norm_num [p₁] at hineq
    rcases hineq with h | h <;> linarith
  have hfail02 : ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 0 2 V_free := fun hsup ↦ by
    have hineq := (isPairwiseKirchhoffSupersolOnPair_iff.mp hsup).2.2 φ₁ hφ₁_tf
      (by rw [hφ₁_d 0, hφ₁_d 2]; norm_num [p₁])
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hloc0, hloc2⟩)
    rw [hfree0, hφ₁_d 0, hφ₁_d 2] at hineq
    norm_num [p₁] at hineq
    rcases hineq with h | h <;> linarith
  have hfail12 : ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 1 2 V_free := fun hsup ↦ by
    rcases linearTestFun_spec (0 : Fin 3 → ℝ) with ⟨hφ₀_j, hφ₀_tf, hφ₀_d, hφ₀_eq⟩
    let φ₀ := mkThreeStarFun (fun m x ↦ (0 : Fin 3 → ℝ) m * x)
    have hloc1' : IsLocalMinOn (fun x ↦ V_free (branchPt 1 x) - φ₀ (branchPt 1 x))
        (Set.Ici 0) 0 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
      dsimp only [φ₀]
      rw [branchPt_zero, hfree0, hφ₀_j, hφ₀_eq 1 hx]; simp [hV_nn 1 hx]
    have hloc2' : IsLocalMinOn (fun x ↦ V_free (branchPt 2 x) - φ₀ (branchPt 2 x))
        (Set.Ici 0) 0 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
      dsimp only [φ₀]
      rw [branchPt_zero, hfree0, hφ₀_j, hφ₀_eq 2 hx]; simp [hV_nn 2 hx]
    have hH10 : H 1 0 0 ≤ -2 := by
      have _ : Nonempty A := (hctrl 1).nonempty
      refine (branchHamiltonian_le_iff (hf 1) (hℓ 1)).mpr fun a ↦ ?_
      dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
    have hH20 : H 2 0 0 ≤ -2 := by
      have _ : Nonempty A := (hctrl 2).nonempty
      refine (branchHamiltonian_le_iff (hf 2) (hℓ 2)).mpr fun a ↦ ?_
      dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
    have hineq := (isPairwiseKirchhoffSupersolOnPair_iff.mp hsup).2.2 φ₀ hφ₀_tf
      (by rw [hφ₀_d 1, hφ₀_d 2]; simp)
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hloc1', hloc2'⟩)
    rw [hfree0, hφ₀_d 1, hφ₀_d 2] at hineq
    norm_num at hineq
    rcases hineq with h | h <;> linarith
  have hfail_uncon : ¬ IsPairwiseJunctionSupersol 1 H V_free := fun hsup ↦ by
    have hineq := (isPairwiseJunctionSupersol_iff.mp hsup).2.2 0 1 (by decide) φ₁ hφ₁_tf
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hloc0, hloc1⟩)
    rw [hfree0, hφ₁_d 0, hφ₁_d 1, hφ₁_d 2] at hineq
    norm_num [p₁] at hineq
    rcases hineq with h | h | h <;> linarith
  refine ⟨hcomp, hf, hℓ, hctrl, hfree0, fun i j hij ↦ ?_, hfail_uncon⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hfail01
  · exact hfail02
  · exact fun h ↦ hfail01 (isPairwiseKirchhoffSupersolOnPair_symm.mp h)
  · exact (hij rfl).elim
  · exact hfail12
  · exact fun h ↦ hfail02 (isPairwiseKirchhoffSupersolOnPair_symm.mp h)
  · exact fun h ↦ hfail12 (isPairwiseKirchhoffSupersolOnPair_symm.mp h)
  · exact (hij rfl).elim

/-- **Erratum 3b, Part 2 (counterexamples to unconstrained and non-optimal-pair Theorem 4.13)**:
on `A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, `f i x a = a.1`, and `ℓ i x a = ![1, 1, 4] i + a.1`, all
standing assumptions hold simultaneously, `V_speed := threefoldSpeedVal 1 f ℓ hf` coincides with
`threefoldPairLimitVal 1 f ℓ hf 0 1`, satisfies `V_speed junctionPt = 0`, vanishes on branches `0`
and `1`, yet fails unconstrained `IsPairwiseJunctionSubsol 1 H V_speed`, unconstrained
`IsPairwiseJunctionSupersol 1 H V_speed`, and `IsPairwiseKirchhoffSupersolOnPair 1 H` on both
non-optimal pairs `(0, 2)` and `(1, 2)`. -/
theorem theorem_4_13_speed_counterexamples :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 1, 4] i + a.1
    let H : Fin 3 → ℝ → ℝ → ℝ := fun i ↦ branchHamiltonian (f i) (ℓ i)
    CompactSpace A ∧ ∃ (hf : ∀ i, IsBranchDynamics (f i)),
      (∀ i, IsBranchCost (ℓ i)) ∧ (∀ i, IsBranchControllable (f i)) ∧
      let V_speed := threefoldSpeedVal 1 f ℓ hf
      V_speed = threefoldPairLimitVal 1 f ℓ hf 0 1 ∧
      V_speed junctionPt = 0 ∧
      (∀ x ≥ 0, V_speed (branchPt 0 x) = 0 ∧ V_speed (branchPt 1 x) = 0) ∧
      ¬ IsPairwiseJunctionSubsol 1 H V_speed ∧
      ¬ IsPairwiseJunctionSupersol 1 H V_speed ∧
      ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 0 2 V_speed ∧
      ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 1 2 V_speed := by
  intro A f ℓ H
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) :=
    unitCost_isBranchCost ![1, 1, 4] (fun i ↦ by fin_cases i <;> norm_num)
  let V_speed := threefoldSpeedVal 1 f ℓ hf
  have hp01 : threefoldPairVal 1 f ℓ 0 1 = 0 := by
    refine le_antisymm ?_ ?_
    · let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
      have hp : (a_neg, a_neg) ∈ threefoldPairA0 f 0 1 :=
        mem_threefoldPairA0_iff.mpr ⟨by norm_num [f, a_neg], by norm_num [f, a_neg],
          Or.inl (by norm_num [f, a_neg])⟩
      have hle := threefoldPairVal_le (lam := 1) one_pos hℓ hp
      norm_num [ℓ, a_neg] at hle
      exact hle
    · rw [threefoldPairVal_def, one_div_one, one_mul]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨⟨a0, a1⟩, hp, rfl⟩
      exact add_nonneg (mul_nonneg (threefoldPairWeight_nonneg hp) ((hℓ 0).nonneg 0 a0))
        (mul_nonneg (sub_nonneg.mpr (threefoldPairWeight_le_one hp)) ((hℓ 1).nonneg 0 a1))
  have hp02 : 0 ≤ threefoldPairVal 1 f ℓ 0 2 := by
    rw [threefoldPairVal_def, one_div_one, one_mul]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨⟨a0, a2⟩, hp, rfl⟩
    exact add_nonneg (mul_nonneg (threefoldPairWeight_nonneg hp) ((hℓ 0).nonneg 0 a0))
      (mul_nonneg (sub_nonneg.mpr (threefoldPairWeight_le_one hp)) ((hℓ 2).nonneg 0 a2))
  have hp12 : 0 ≤ threefoldPairVal 1 f ℓ 1 2 := by
    rw [threefoldPairVal_def, one_div_one, one_mul]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨⟨a1, a2⟩, hp, rfl⟩
    exact add_nonneg (mul_nonneg (threefoldPairWeight_nonneg hp) ((hℓ 1).nonneg 0 a1))
      (mul_nonneg (sub_nonneg.mpr (threefoldPairWeight_le_one hp)) ((hℓ 2).nonneg 0 a2))
  have hspU : threefoldSpeedU0 1 f ℓ = 0 := by
    rw [threefoldSpeedU0_eq_min_pairVal one_pos hℓ hctrl, hp01]
    grind
  have hV_eq : V_speed = threefoldPairLimitVal 1 f ℓ hf 0 1 := by
    dsimp only [V_speed]
    rw [threefoldSpeedVal_def, threefoldPairLimitVal_def, hspU, hp01]
  have hVj : V_speed junctionPt = 0 := by
    dsimp only [V_speed]
    rw [threefoldSpeedVal_junctionPt one_pos hf hℓ hctrl, hspU]
    have h0 := stateConstraintValIci_nonneg (lam := 1) (f := f 0) (ℓ := ℓ 0) (hf 0) (hℓ 0) (a := 0)
      (x₀ := 0)
    have h1 := stateConstraintValIci_nonneg (lam := 1) (f := f 1) (ℓ := ℓ 1) (hf 1) (hℓ 1) (a := 0)
      (x₀ := 0)
    have h2 := stateConstraintValIci_nonneg (lam := 1) (f := f 2) (ℓ := ℓ 2) (hf 2) (hℓ 2) (a := 0)
      (x₀ := 0)
    grind
  have hbr0 : ∀ x ≥ 0, V_speed (branchPt 0 x) = 0 := fun x hx ↦ by
    dsimp only [V_speed]
    rw [threefoldSpeedVal_branchPt one_pos hf hℓ hctrl 0 hx,
      show threefoldSpeedVal 1 f ℓ hf junctionPt = 0 from hVj]
    have hc0 : ℓ 0 = fun _ a ↦ 1 + a.1 := by ext y a; simp [ℓ]
    rw [hc0]
    exact exitValIci_eq_zero_of_cost_one (hf 0) (hc0 ▸ hℓ 0) hx
  have hbr1 : ∀ x ≥ 0, V_speed (branchPt 1 x) = 0 := fun x hx ↦ by
    dsimp only [V_speed]
    rw [threefoldSpeedVal_branchPt one_pos hf hℓ hctrl 1 hx,
      show threefoldSpeedVal 1 f ℓ hf junctionPt = 0 from hVj]
    have hc1 : ℓ 1 = fun _ a ↦ 1 + a.1 := by ext y a; simp [ℓ]
    rw [hc1]
    exact exitValIci_eq_zero_of_cost_one (hf 1) (hc1 ▸ hℓ 1) hx
  have hsub : ¬ IsPairwiseJunctionSubsol 1 H V_speed := fun hsub ↦ by
    let p_sub : Fin 3 → ℝ := ![2, 2, 6]
    rcases linearTestFun_spec p_sub with ⟨hφ_j, hφ_tf, hφ_d, hφ_eq⟩
    let φ := mkThreeStarFun (fun m x ↦ p_sub m * x)
    have hloc0 : IsLocalMaxOn (fun x ↦ V_speed (branchPt 0 x) - φ (branchPt 0 x))
        (Set.Ici 0) 0 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
      dsimp only [φ]
      rw [branchPt_zero, hVj, hbr0 x hx, hφ_j, hφ_eq 0 hx]
      dsimp only [p_sub]; simp only [Matrix.cons_val_zero]
      linarith
    have hloc1 : IsLocalMaxOn (fun x ↦ V_speed (branchPt 1 x) - φ (branchPt 1 x))
        (Set.Ici 0) 0 := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
      dsimp only [φ]
      rw [branchPt_zero, hVj, hbr1 x hx, hφ_j, hφ_eq 1 hx]
      dsimp only [p_sub]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    have hineq := (isPairwiseJunctionSubsol_iff.mp hsub).2.2 0 1 (by decide) φ hφ_tf
      (isLocalMaxOn_twoBranchSet_junctionPt_iff.mpr ⟨hloc0, hloc1⟩)
    let a_neg : A := ⟨-1, by norm_num, by norm_num⟩
    have hH0 : 2 ≤ H 0 0 2 := by
      have h := le_branchHamiltonian (hf 0) (hℓ 0) 0 2 a_neg
      dsimp only [f, ℓ, a_neg] at h; norm_num at h; exact h
    have hH1 : 2 ≤ H 1 0 2 := by
      have h := le_branchHamiltonian (hf 1) (hℓ 1) 0 2 a_neg
      dsimp only [f, ℓ, a_neg] at h; norm_num at h; exact h
    have hH2 : 3 ≤ H 2 0 6 := by
      have h := le_branchHamiltonian (hf 2) (hℓ 2) 0 6 a_neg
      dsimp only [f, ℓ, a_neg] at h; norm_num at h; exact h
    rw [hVj, hφ_d 0, hφ_d 1, hφ_d 2] at hineq
    norm_num [p_sub] at hineq
    rcases hineq with h | h | h <;> linarith
  have hbr2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, x / 2 ≤ V_speed (branchPt 2 x) := fun x hx ↦ by
    dsimp only [V_speed]
    rw [threefoldSpeedVal_branchPt one_pos hf hℓ hctrl 2 hx.1,
      show threefoldSpeedVal 1 f ℓ hf junctionPt = 0 from hVj]
    have hc2 : ℓ 2 = fun _ a ↦ 4 + a.1 := by ext y a; simp [ℓ]
    have hge := exitValIci_ge_linear_of_cost_ge (c := 4) (g := 0) (by norm_num) le_rfl
      (hf 2) (hc2 ▸ hℓ 2) hx
    rw [← hc2] at hge
    linarith [hx.1]
  let p_sup : Fin 3 → ℝ := ![-1 / 2, -1 / 2, 1 / 2]
  rcases linearTestFun_spec p_sup with ⟨hψ_j, hψ_tf, hψ_d, hψ_eq⟩
  let ψ := mkThreeStarFun (fun m x ↦ p_sup m * x)
  have hmem01 : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  have hmin0 : IsLocalMinOn (fun x ↦ V_speed (branchPt 0 x) - ψ (branchPt 0 x)) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    dsimp only [ψ]
    rw [branchPt_zero, hVj, hbr0 x hx, hψ_j, hψ_eq 0 hx]
    dsimp only [p_sup]; simp only [Matrix.cons_val_zero]
    linarith
  have hmin1 : IsLocalMinOn (fun x ↦ V_speed (branchPt 1 x) - ψ (branchPt 1 x)) (Set.Ici 0) 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
    dsimp only [ψ]
    rw [branchPt_zero, hVj, hbr1 x hx, hψ_j, hψ_eq 1 hx]
    dsimp only [p_sup]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  have hmin2 : IsLocalMinOn (fun x ↦ V_speed (branchPt 2 x) - ψ (branchPt 2 x)) (Set.Ici 0) 0 := by
    filter_upwards [hmem01] with x hx
    dsimp only [ψ]
    rw [branchPt_zero, hVj, hψ_j, hψ_eq 2 hx.1]
    dsimp only [p_sup]; simp only [Matrix.cons_val]
    linarith [hbr2 x hx]
  have hH0_sup : H 0 0 (-1 / 2) ≤ -1 / 2 := by
    have _ : Nonempty A := (hctrl 0).nonempty
    refine (branchHamiltonian_le_iff (hf 0) (hℓ 0)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hH1_sup : H 1 0 (-1 / 2) ≤ -1 / 2 := by
    have _ : Nonempty A := (hctrl 1).nonempty
    refine (branchHamiltonian_le_iff (hf 1) (hℓ 1)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hH2_sup : H 2 0 (1 / 2) ≤ -5 / 2 := by
    have _ : Nonempty A := (hctrl 2).nonempty
    refine (branchHamiltonian_le_iff (hf 2) (hℓ 2)).mpr fun a ↦ ?_
    dsimp only [f, ℓ]; norm_num; linarith [a.2.1]
  have hsup_uncon : ¬ IsPairwiseJunctionSupersol 1 H V_speed := fun hsup ↦ by
    have hineq := (isPairwiseJunctionSupersol_iff.mp hsup).2.2 0 2 (by decide) ψ hψ_tf
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hmin0, hmin2⟩)
    rw [hVj, hψ_d 0, hψ_d 1, hψ_d 2] at hineq
    norm_num [p_sup] at hineq
    rcases hineq with h | h | h <;> linarith
  have hsup02 : ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 0 2 V_speed := fun hsup ↦ by
    have hineq := (isPairwiseKirchhoffSupersolOnPair_iff.mp hsup).2.2 ψ hψ_tf
      (by rw [hψ_d 0, hψ_d 2]; norm_num [p_sup])
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hmin0, hmin2⟩)
    rw [hVj, hψ_d 0, hψ_d 2] at hineq
    norm_num [p_sup] at hineq
    rcases hineq with h | h <;> linarith
  have hsup12 : ¬ IsPairwiseKirchhoffSupersolOnPair 1 H 1 2 V_speed := fun hsup ↦ by
    have hineq := (isPairwiseKirchhoffSupersolOnPair_iff.mp hsup).2.2 ψ hψ_tf
      (by rw [hψ_d 1, hψ_d 2]; norm_num [p_sup])
      (isLocalMinOn_twoBranchSet_junctionPt_iff.mpr ⟨hmin1, hmin2⟩)
    rw [hVj, hψ_d 1, hψ_d 2] at hineq
    norm_num [p_sup] at hineq
    rcases hineq with h | h <;> linarith
  exact ⟨hcomp, hf, hℓ, hctrl, hV_eq, hVj, fun x hx ↦ ⟨hbr0 x hx, hbr1 x hx⟩,
    hsub, hsup_uncon, hsup02, hsup12⟩

end Erratum3b

/-! ### Section 4: Remark 4.11 Value-Function Identity (`V^* = V`) -/

section Remark411

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- **Remark 4.11 (`paper_siam.tex:1082–1085`) — Value-function coincidence `V^* = V`**:
when a strictly negative velocity triple `a : Fin 3 → A` has threefold weighted cost no greater
than the pairwise speed-proportion minimum (the optimal all-branch switching regime of Remark
4.11), all three branch costs coincide (`remark_4_11_eq_costs_of_all_branch_opt`) and the
speed-proportion value function equals the uniform threefold junction value function
`threefoldSpeedVal lam f ℓ hf = threefoldJunctionVal lam f ℓ`. If in addition the threefold
weighted cost is no greater than the free-weight infimum `threefoldNonUnifFreeU0 lam f ℓ`, then
the free-weight value function also coincides:
`threefoldNonUnifFreeVal lam f ℓ = threefoldJunctionVal lam f ℓ`. -/
theorem remark_4_11_val_eq_uniform {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) {a : Fin 3 → A} (hneg : ∀ i, f i 0 (a i) < 0)
    (hopt : (1 / lam) * (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) ≤
      min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2))) :
    (∀ i j : Fin 3, ℓ i 0 (a i) = ℓ j 0 (a j)) ∧
      threefoldSpeedVal lam f ℓ hf = threefoldJunctionVal lam f ℓ ∧
      ((1 / lam) * (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) ≤
        threefoldNonUnifFreeU0 lam f ℓ →
          threefoldNonUnifFreeVal lam f ℓ = threefoldJunctionVal lam f ℓ) := by
  have heq_cost := remark_4_11_eq_costs_of_all_branch_opt hlam hℓ hneg hopt
  have ha0 : a ∈ threefoldA0 f := mem_threefoldA0_iff.mpr
    ⟨fun i ↦ (hneg i).le, fun i _ _ ↦ Or.inl (hneg i)⟩
  have hu123_le : threefoldU123 lam f ℓ ≤
      (1 / lam) * (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) :=
    threefoldU123_le hlam hℓ ha0
  have hspeed_u0 : threefoldSpeedU0 lam f ℓ = threefoldU123 lam f ℓ := by
    rw [threefoldSpeedU0_eq_min_pairVal hlam hℓ hctrl]
    exact le_antisymm (threefoldU123_ge_min_pairVal hlam hℓ hctrl) (hu123_le.trans hopt)
  have hspeed_j : threefoldSpeedVal lam f ℓ hf junctionPt =
      threefoldJunctionVal lam f ℓ junctionPt := by
    rw [threefoldSpeedVal_junctionPt hlam hf hℓ hctrl,
      threefoldJunctionVal_junctionPt hlam hf hℓ hctrl, hspeed_u0]
  have hspeed_eq : threefoldSpeedVal lam f ℓ hf = threefoldJunctionVal lam f ℓ := by
    ext p
    rcases exists_branchPt_eq p with ⟨i, hp⟩
    rw [← hp, threefoldSpeedVal_branchPt hlam hf hℓ hctrl i (coord_nonneg p),
      threefoldJunctionVal_branchPt hlam hf hℓ hctrl i (coord_nonneg p), hspeed_j]
  refine ⟨heq_cost, hspeed_eq, fun hfree ↦ ?_⟩
  have hfree_u0 : threefoldNonUnifFreeU0 lam f ℓ = threefoldU123 lam f ℓ := by
    refine le_antisymm
      ((threefoldNonUnifFreeU0_le_threefoldSpeedU0 hlam hℓ hctrl).trans hspeed_u0.le)
      (hu123_le.trans hfree)
  have hfree_j : threefoldNonUnifFreeVal lam f ℓ junctionPt =
      threefoldJunctionVal lam f ℓ junctionPt := by
    rw [threefoldNonUnifFreeVal_junctionPt hlam hf hℓ hctrl,
      threefoldJunctionVal_junctionPt hlam hf hℓ hctrl, hfree_u0]
  ext p
  rcases exists_branchPt_eq p with ⟨i, hp⟩
  rw [← hp, threefoldNonUnifFreeVal_branchPt hlam hf hℓ hctrl i (coord_nonneg p),
    threefoldJunctionVal_branchPt hlam hf hℓ hctrl i (coord_nonneg p), hfree_j]

end Remark411

end Papers.arxiv_1710_07160
