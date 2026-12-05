module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Rosario Maggistro, "Hybrid
   Thermostatic Approximations of Junctions for some Optimal Control Problems on Networks",
   arXiv:1710.07160 (v3), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2019
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.Defs
public import Papers.arxiv_1710_07160.ThreefoldUniform
public import Papers.arxiv_1710_07160.JunctionViscosity

import Papers.arxiv_1710_07160.SingleBranchBounds
import Papers.arxiv_1710_07160.SingleBranchDPP
import Papers.arxiv_1710_07160.SingleBranchHJB
import Papers.arxiv_1710_07160.ThreeThermostatHJB
import Papers.arxiv_1710_07160.ThreefoldSwitching
import Papers.arxiv_1710_07160.ViscosityHJB
import Papers.arxiv_1710_07160.ViscosityComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threefold Junction Kirchhoff HJB Characterization, Counterexamples, and Maximality

This module formalizes the Section 4.1 Hamilton–Jacobi–Bellman (HJB) viscosity theory and
maximal subsolution characterization for the uniform-threshold threefold junction value function
`threefoldJunctionVal` on `ThreeStar` from Bagagiolo and Maggistro (`arXiv:1710.07160v3`), proved
under standard Lean axioms:

1. **Unconstrained Theorem 4.7 counterexamples**: genuine-carrier refutations showing that under
   all standing hypotheses (`CompactSpace A`, `0 < lam`, `IsBranchDynamics`, `IsBranchCost`,
   `IsBranchControllable`), `threefoldJunctionVal` fails both the unconstrained subsolution and
   unconstrained supersolution inequalities at `junctionPt` when no Kirchhoff derivative-sum
   condition is imposed on test functions (`theorem_4_7_unconstrained_subsol_counterexample`,
   `theorem_4_7_unconstrained_supersol_counterexample`).
2. **Repaired Theorem 4.7 (`\label{thm:ishiitre}`, `\label{eq:HJBproblem3}`)**:
   `threefoldJunctionVal` is a Kirchhoff-compatible viscosity solution (`IsKirchhoffJunctionSol`)
   of the threefold junction HJB problem on `ThreeStar` (`theorem_4_7_kirchhoff_sol`).
3. **Theorem 4.8 (unlabeled, `paper_siam_revised__3_.tex:900–945`)**:
   `theorem_4_8_maximal_kirchhoff_subsol` proves the sharp Kirchhoff-repaired maximality theorem
   on `ThreeStar`, while `not_isThreefoldJunctionSubsol` and
   `theorem_4_8_unconstrained_subsol_empty` prove that the literal unconstrained
   `IsThreefoldJunctionSubsol` hypothesis class is empty under standing assumptions `(4)`, `(5)`,
   `(8)`, so the literal unconstrained statement holds solely vacuously and is omitted.
4. **Intended-domain witness**: `threefold_hjb_intended_domain_witness` instantiates all standing
   hypotheses simultaneously on `A = Set.Icc (-1 : ℝ) 1` and verifies that `threefoldJunctionVal`
   inhabits both `IsBoundedThreeStar` and `IsKirchhoffJunctionSol`.

## Source correspondence

* Defs 4.5–4.6 & Theorem 4.7 (`\label{def_giromondo}`, `\label{defsubsup}`,
  `\label{thm:ishiitre}`, `\label{eq:HJBproblem3}`, `paper_siam_revised__3_.tex:650–857`):
  `theorem_4_7_unconstrained_subsol_counterexample`,
  `theorem_4_7_unconstrained_supersol_counterexample`, `theorem_4_7_kirchhoff_sol`.
* Theorem 4.8 (unlabeled, `paper_siam_revised__3_.tex:900–945`):
  `theorem_4_8_maximal_kirchhoff_subsol`, `not_isThreefoldJunctionSubsol`,
  `theorem_4_8_unconstrained_subsol_empty`.

## Formalization notes

* In `arXiv:1710.07160v3`, Definitions 4.5–4.6 & Theorem 4.7
  (`paper_siam_revised__3_.tex:650–857`) impose no Kirchhoff condition
  `∑ i, branchRightDeriv φ i 0 = 0` on test functions at `junctionPt`, and the proof of
  Theorem 4.7 (`paper_siam_revised__3_.tex:807, 846`) drops the chain-rule minus sign for
  `x ↦ φ_{i_s}(-x)` at `0⁻`. Both unconstrained statements fail under the standing assumptions
  (proved by `theorem_4_7_unconstrained_subsol_counterexample` and
  `theorem_4_7_unconstrained_supersol_counterexample`); restricting junction test functions to
  `IsKirchhoffTestFun` repairs Theorem 4.7 (`theorem_4_7_kirchhoff_sol`).
* Similarly, in Theorem 4.8 (`paper_siam_revised__3_.tex:900–945`), no continuous
  `IsThreefoldJunctionSubsol` exists under standing assumptions `(4)`, `(5)`, `(8)`
  (`not_isThreefoldJunctionSubsol`, `theorem_4_8_unconstrained_subsol_empty`), so the literal
  unconstrained statement would hold vacuously and is replaced by
  `theorem_4_8_maximal_kirchhoff_subsol`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Unconstrained Theorem 4.7 Counterexamples -/

section UnconstrainedCounterexamples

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

private lemma isThreefoldTestFun_const_mul_coord (c : ℝ) :
    IsThreefoldTestFun (fun p : ThreeStar ↦ c * coord p) ∧
      ∀ i : Fin 3, branchRightDeriv (fun p : ThreeStar ↦ c * coord p) i 0 = c := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ c * x) := contDiff_const.mul contDiff_id
  have heq : ∀ i : Fin 3, Set.EqOn (fun x ↦ c * coord (branchPt i x)) (fun x ↦ c * x) (Ici 0) :=
    fun i x hx ↦ by change c * coord (branchPt i x) = c * x; rw [coord_branchPt_of_nonneg hx]
  refine ⟨isThreefoldTestFun_iff.mpr ⟨continuous_const.mul continuous_coord,
    fun i ↦ ⟨fun x ↦ c * x, hcd, heq i⟩⟩, fun i ↦ ?_⟩
  rw [branchRightDeriv_eq_deriv hcd (heq i) 0 le_rfl]
  simp

/-- **Note 2 (subsolution counterexample to unconstrained Theorem 4.7)**: on
`A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, `f i x a = a.1`, and `ℓ i x a = 1`, all standing assumptions
hold simultaneously, `threefoldJunctionVal 1 f ℓ` is identically `1`, yet the unconstrained test
function `φ p = 2 * coord p` attains a global maximum of `V - φ` at `junctionPt` while
`1 * V junctionPt + H_i(0, 2) = 2 > 0` for all `i : Fin 3`. Hence `V` is not an
`IsThreefoldJunctionSubsol`. -/
theorem theorem_4_7_unconstrained_subsol_counterexample :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun _ _ _ ↦ 1
    CompactSpace A ∧ (∀ i, IsBranchDynamics (f i)) ∧ (∀ i, IsBranchCost (ℓ i)) ∧
      (∀ i, IsBranchControllable (f i)) ∧
      ¬ IsThreefoldJunctionSubsol 1 (fun i ↦ branchHamiltonian (f i) (ℓ i))
        (threefoldJunctionVal 1 f ℓ) := by
  intro A f ℓ
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) := fun _ ↦ isBranchCost_iff.mpr
    ⟨continuous_const, fun _ _ ↦ by norm_num, ⟨1, by norm_num, fun _ _ ↦ le_rfl⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ]⟩⟩
  refine ⟨hcomp, hf, hℓ, hctrl, fun hsub ↦ ?_⟩
  let V := threefoldJunctionVal 1 f ℓ
  have hU_eq : threefoldU123 1 f ℓ = 1 := by
    refine le_antisymm ?_ ?_
    · let a_neg : Fin 3 → A := fun _ ↦ ⟨-1, by norm_num, by norm_num⟩
      have ha : a_neg ∈ threefoldA0 f := mem_threefoldA0_iff.mpr
        ⟨fun _ ↦ by norm_num [f, a_neg], fun _ _ _ ↦ Or.inl (by norm_num [f, a_neg])⟩
      have hle := threefoldU123_le (lam := 1) one_pos hℓ ha
      rw [Fin.sum_univ_three] at hle
      dsimp only [ℓ] at hle
      simp only [mul_one, div_one, one_mul] at hle
      rwa [sum_threefoldWeight_eq_one ha] at hle
    · refine le_threefoldU123 (lam := 1) one_pos (nonempty_threefoldA0 hctrl) fun a ha ↦ ?_
      rw [Fin.sum_univ_three]
      dsimp only [ℓ]
      simp only [mul_one, div_one, one_mul]
      rw [sum_threefoldWeight_eq_one ha]
  have hsc_eq : ∀ i : Fin 3, stateConstraintValIci 1 (f i) (ℓ i) (hf i) 0 0 = 1 := fun i ↦ by
    let a0 : A := ⟨0, by norm_num, by norm_num⟩
    have h0 : f i 0 a0 = 0 := rfl
    refine le_antisymm ?_ ?_
    · simpa [ℓ] using stateConstraintValIci_le_of_zero_vel (lam := 1) one_pos (hf i) (hℓ i) h0
    · rw [stateConstraintValIci_def]
      refine le_csInf ⟨_, fun _ ↦ a0, measurable_const,
          fun t ht ↦ by rw [branchTraj_const_of_zero (hf i) h0 ht], rfl⟩ ?_
      rintro _ ⟨_, _, _, rfl⟩
      simp [ℓ, discountedCost_const one_pos]
  have hVj : V junctionPt = 1 := by
    change threefoldJunctionVal 1 f ℓ junctionPt = 1
    rw [threefoldJunctionVal_junctionPt one_pos hf hℓ hctrl, hU_eq, hsc_eq 0]; norm_num
  have hV_le : ∀ p : ThreeStar, V p ≤ 1 := fun p ↦ by
    rcases exists_branchPt_eq p with ⟨i, hi⟩
    rw [← hi]
    change threefoldJunctionVal 1 f ℓ (branchPt i (coord p)) ≤ 1
    rw [threefoldJunctionVal_branchPt one_pos hf hℓ hctrl i (coord_nonneg p)]
    have hVj' : threefoldJunctionVal 1 f ℓ junctionPt = 1 := hVj
    rw [hVj']
    simpa using exitValIci_le_max (lam := 1) (M := 1) (a := 0) (g := 1) (x₀ := coord p)
      one_pos (hf i) (hℓ i) zero_le_one (fun _ _ ↦ le_rfl)
  let φ : ThreeStar → ℝ := fun p ↦ 2 * coord p
  rcases isThreefoldTestFun_const_mul_coord 2 with ⟨hφ_tf, hφ_d⟩
  have hmax : IsLocalMax (fun p ↦ V p - φ p) junctionPt :=
    Eventually.of_forall fun p ↦ by
      dsimp only [φ]
      rw [hVj, coord_junctionPt]
      linarith [hV_le p, coord_nonneg p]
  have hineq := (isThreefoldJunctionSubsol_iff.mp hsub).2.2 φ hφ_tf hmax
  have hH_ge : ∀ i : Fin 3, 1 ≤ branchHamiltonian (f i) (ℓ i) 0 (branchRightDeriv φ i 0) :=
    fun i ↦ by
      rw [hφ_d i]
      have h := le_branchHamiltonian (hf i) (hℓ i) 0 2 ⟨-1, by norm_num, by norm_num⟩
      dsimp only [f, ℓ] at h
      linarith
  have h0 := hH_ge 0; have h1 := hH_ge 1; have h2 := hH_ge 2
  rw [show threefoldJunctionVal 1 f ℓ junctionPt = 1 from hVj] at hineq
  rcases min_le_iff.mp hineq with h | h
  · linarith
  · rcases min_le_iff.mp h with h' | h' <;> linarith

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

/-- **Note 2 (supersolution counterexample to unconstrained Theorem 4.7)**: on
`A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, `f i x a = a.1`, and `ℓ i x a = ![1, 2, 2] i + a.1`, all
standing assumptions hold simultaneously, `V junctionPt ≤ 2 / 3`, and
`V (branchPt i x) ≥ V junctionPt - x` for all `x ≥ 0` and `i : Fin 3`. Thus the unconstrained test
function `φ p = -coord p` attains a global minimum of `V - φ` at `junctionPt` while
`1 * V junctionPt + H_i(0, -1) ≤ -1 / 3 < 0` for all `i : Fin 3`. Hence `V` is not an
`IsThreefoldJunctionSupersol`. -/
theorem theorem_4_7_unconstrained_supersol_counterexample :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 2, 2] i + a.1
    CompactSpace A ∧ (∀ i, IsBranchDynamics (f i)) ∧ (∀ i, IsBranchCost (ℓ i)) ∧
      (∀ i, IsBranchControllable (f i)) ∧
      ¬ IsThreefoldJunctionSupersol 1 (fun i ↦ branchHamiltonian (f i) (ℓ i))
        (threefoldJunctionVal 1 f ℓ) := by
  intro A f ℓ
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  let k : Fin 3 → ℝ := ![1, 2, 2]
  have hk_ge : ∀ i : Fin 3, 1 ≤ k i := fun i ↦ by fin_cases i <;> norm_num [k]
  have hk_le : ∀ i : Fin 3, k i ≤ 2 := fun i ↦ by fin_cases i <;> norm_num [k]
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) := fun i ↦ isBranchCost_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp continuous_snd),
      fun _ a ↦ by dsimp only [ℓ]; linarith [hk_ge i, a.2.1],
      ⟨3, by norm_num, fun _ a ↦ by dsimp only [ℓ]; linarith [hk_le i, a.2.2]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ]⟩⟩
  refine ⟨hcomp, hf, hℓ, hctrl, fun hsup ↦ ?_⟩
  let V := threefoldJunctionVal 1 f ℓ
  have hVj_le : V junctionPt ≤ 2 / 3 := by
    let a_neg : Fin 3 → A := fun _ ↦ ⟨-1, by norm_num, by norm_num⟩
    have ha : a_neg ∈ threefoldA0 f := mem_threefoldA0_iff.mpr
      ⟨fun _ ↦ by norm_num [f, a_neg], fun _ _ _ ↦ Or.inl (by norm_num [f, a_neg])⟩
    have hU_le := threefoldU123_le (lam := 1) one_pos hℓ ha
    rw [Fin.sum_univ_three] at hU_le
    norm_num [f, ℓ, a_neg] at hU_le
    have hVj_le_U : V junctionPt ≤ threefoldU123 1 f ℓ := by
      change threefoldJunctionVal 1 f ℓ junctionPt ≤ _
      rw [threefoldJunctionVal_junctionPt one_pos hf hℓ hctrl]
      exact min_le_left _ _
    exact hVj_le_U.trans hU_le
  have hexp_int : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, Real.exp (-t)) = 1 - Real.exp (-T) := fun T ↦ by
    have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
      fun t _ ↦ by simpa using (hasDerivAt_neg t).exp.fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)]
    simp; ring
  have hbranch_ge : ∀ (i : Fin 3) {x : ℝ}, 0 ≤ x → V junctionPt - x ≤ V (branchPt i x) := by
    intro i x hx
    change V junctionPt - x ≤ threefoldJunctionVal 1 f ℓ (branchPt i x)
    rw [threefoldJunctionVal_branchPt one_pos hf hℓ hctrl i hx, exitValIci_def]
    refine le_csInf ⟨_, fun _ ↦ ⟨0, by norm_num, by norm_num⟩, measurable_const, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    let y := branchTraj (f i) (hf i) α hα x
    have hfin_ge : ∀ T : ℝ, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 ≤ y t) →
        k i * (1 - Real.exp (-T)) + Real.exp (-T) * y T - x ≤
          ∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * ℓ i (y t) (α t) := fun T hT hstay ↦ by
      have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-t) * k i) volume 0 T :=
        ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable 0 T
      have hi2 := intervalIntegrable_exp_unitControl hα hT
      have hrew : (∫ t in (0 : ℝ)..T, Real.exp (-1 * t) * ℓ i (y t) (α t)) =
          (∫ t in (0 : ℝ)..T, Real.exp (-t) * k i) +
            ∫ t in (0 : ℝ)..T, Real.exp (-t) * (α t).1 := by
        rw [← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have hneg1 : (-1 : ℝ) * t = -t := by ring
        dsimp only [ℓ, k]; rw [hneg1]; ring
      rw [hrew, intervalIntegral.integral_mul_const, hexp_int T,
        unit_exp_ibp (fun _ _ ↦ rfl) (hf i) hα x hT]
      have hy_nn : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-t) * y t :=
        intervalIntegral.integral_nonneg hT fun t ht ↦
          mul_nonneg (Real.exp_nonneg _) (hstay t ht)
      linarith
    cases hτ : firstExitIci 0 y with
    | top =>
      rw [exitCostFunctional_top, discountedCost_def]
      have hstay_all : ∀ t ≥ 0, 0 ≤ y t := firstExitIci_eq_top_iff.mp hτ
      have hint_all : IntegrableOn (fun t ↦ Real.exp (-1 * t) * ℓ i (y t) (α t)) (Ioi 0) :=
        integrableOn_exp_neg_mul_of_bdd (lam := 1) (M := 3) (c := fun t ↦ ℓ i (y t) (α t)) one_pos
          (((hℓ i).continuous_uncurry.measurable.comp
            ((continuous_branchTraj (hf i) hα x).measurable.prodMk hα)).aestronglyMeasurable)
          fun t _ ↦ by
            rw [abs_of_nonneg ((hℓ i).nonneg (y t) (α t))]
            dsimp only [ℓ]; linarith [hk_le i, (α t).2.2]
      have hmono : (∫ t in (0 : ℝ)..(2 : ℝ), Real.exp (-1 * t) * ℓ i (y t) (α t)) ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) * ℓ i (y t) (α t) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
        exact setIntegral_mono_set hint_all
          (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_nonneg _) ((hℓ i).nonneg (y t) (α t)))
          (Eventually.of_forall Ioc_subset_Ioi_self)
      have hfin2 := hfin_ge 2 (by norm_num) fun t ht ↦ hstay_all t ht.1
      have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num : (0 : ℝ) < 3) (by linarith [Real.add_one_le_exp (2 : ℝ)])
      have h1e : 2 / 3 ≤ 1 - Real.exp (-2 : ℝ) := by linarith
      have hki : 2 / 3 ≤ k i * (1 - Real.exp (-2 : ℝ)) := by nlinarith [hk_ge i, h1e]
      have hy2 : 0 ≤ Real.exp (-2 : ℝ) * y 2 :=
        mul_nonneg (Real.exp_nonneg _) (hstay_all 2 (by norm_num))
      linarith
    | coe T =>
      rcases firstExitIci_eq_coe_props (continuousOn_branchTraj (hf i) hα x) (by simpa using hx) hτ
        with ⟨hT0, hyT, hstay⟩
      rw [exitCostFunctional_coe]
      have hfin := hfin_ge T hT0 hstay
      dsimp only [y] at hfin
      rw [hyT, mul_zero, add_zero] at hfin
      have h1e_nn : 0 ≤ 1 - Real.exp (-T) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
      have hmul : V junctionPt * (1 - Real.exp (-T)) ≤ k i * (1 - Real.exp (-T)) :=
        mul_le_mul_of_nonneg_right (by linarith [hk_ge i]) h1e_nn
      have hexp_eq : Real.exp (-1 * T) = Real.exp (-T) := by congr 1; ring
      rw [hexp_eq]
      linarith
  let φ : ThreeStar → ℝ := fun p ↦ -1 * coord p
  rcases isThreefoldTestFun_const_mul_coord (-1) with ⟨hφ_tf, hφ_d⟩
  have hmin : IsLocalMin (fun p ↦ V p - φ p) junctionPt :=
    Eventually.of_forall fun p ↦ by
      rcases exists_branchPt_eq p with ⟨i, hi⟩
      dsimp only [φ]
      rw [coord_junctionPt, mul_zero, sub_zero, ← hi]
      have hge := hbranch_ge i (coord_nonneg p)
      rw [coord_branchPt_of_nonneg (coord_nonneg p)]
      linarith
  have hineq := (isThreefoldJunctionSupersol_iff.mp hsup).2.2 φ hφ_tf hmin
  have hH_le : ∀ i : Fin 3, branchHamiltonian (f i) (ℓ i) 0 (branchRightDeriv φ i 0) ≤ -1 :=
    fun i ↦ by
      have : Nonempty A := (hctrl i).nonempty
      rw [hφ_d i, branchHamiltonian_le_iff (hf i) (hℓ i)]
      intro a
      dsimp only [f, ℓ]
      linarith [hk_ge i]
  have h0 := hH_le 0; have h1 := hH_le 1; have h2 := hH_le 2
  rcases le_max_iff.mp hineq with h | h
  · linarith
  · rcases le_max_iff.mp h with h' | h' <;> linarith

end UnconstrainedCounterexamples

/-! ### Section 2: Repaired Theorem 4.7 (Kirchhoff Viscosity Solution) -/

section Theorem45

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma sum_kirchhoff_slopes_eq {lam c : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (hneg : ∀ i, f i 0 (a i) < 0) :
    (ℓ 0 0 (a 0) - lam * c) / (-f 0 0 (a 0)) +
        (ℓ 1 0 (a 1) - lam * c) / (-f 1 0 (a 1)) +
        (ℓ 2 0 (a 2) - lam * c) / (-f 2 0 (a 2)) =
      (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) *
        ((∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) - lam * c) := by
  set v0 := -f 0 0 (a 0); set v1 := -f 1 0 (a 1); set v2 := -f 2 0 (a 2)
  have hv0 : 0 < v0 := neg_pos.mpr (hneg 0)
  have hv1 : 0 < v1 := neg_pos.mpr (hneg 1)
  have hv2 : 0 < v2 := neg_pos.mpr (hneg 2)
  have hD : 0 < 1 / v0 + 1 / v1 + 1 / v2 := by positivity
  rw [Fin.sum_univ_three, threefoldWeight_eq_inv_ratio hneg 0, threefoldWeight_eq_inv_ratio hneg 1,
    threefoldWeight_eq_inv_ratio hneg 2]
  change (ℓ 0 0 (a 0) - lam * c) / v0 + (ℓ 1 0 (a 1) - lam * c) / v1 +
      (ℓ 2 0 (a 2) - lam * c) / v2 =
    (1 / v0 + 1 / v1 + 1 / v2) *
      ((1 / v0 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 0 0 (a 0) +
        (1 / v1 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 1 0 (a 1) +
        (1 / v2 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 2 0 (a 2) - lam * c)
  field_simp [hv0.ne', hv1.ne', hv2.ne', hD.ne']
  ring

private lemma isViscositySolOn_threefoldJunctionVal_branch' {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) :
    IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0)
      (fun x ↦ threefoldJunctionVal lam f ℓ (branchPt i x)) := by
  have hex := isExitViscositySolIci_exitValIci (a := 0)
    (g := threefoldJunctionVal lam f ℓ junctionPt) hlam (hf i) (hℓ i)
    (isControllableAt_zero_iff.mpr (hctrl i))
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at hex
  exact (isViscositySolOn_iff.mpr ⟨hex.1.2.1, hex.2.2.1⟩).congr
    fun _ hx ↦ (threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx.le).symm

/-- **Repaired Theorem 4.7 (`\label{thm:ishiitre}`, `\label{eq:HJBproblem3}`)**: under `0 < lam`,
standing branch dynamics and running costs, and controllability at `0` on all three branches,
`threefoldJunctionVal lam f ℓ` is a Kirchhoff-compatible viscosity solution
(`IsKirchhoffJunctionSol`) of the threefold junction HJB problem on `ThreeStar`. -/
theorem theorem_4_7_kirchhoff_sol {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    IsKirchhoffJunctionSol lam (fun i ↦ branchHamiltonian (f i) (ℓ i))
      (threefoldJunctionVal lam f ℓ) := by
  let V := threefoldJunctionVal lam f ℓ
  let H : Fin 3 → ℝ → ℝ → ℝ := fun i ↦ branchHamiltonian (f i) (ℓ i)
  have hVc : Continuous V := continuous_threefoldJunctionVal hlam hf hℓ hctrl
  have hVsol : ∀ i, IsViscositySolOn lam (H i) (Set.Ioi 0) (fun x ↦ V (branchPt i x)) :=
    fun i ↦ isViscositySolOn_threefoldJunctionVal_branch' hlam hf hℓ hctrl i
  have hVj := threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  have hV0_le_u : V junctionPt ≤ threefoldU123 lam f ℓ := by
    change threefoldJunctionVal lam f ℓ junctionPt ≤ _
    rw [hVj]; exact min_le_left _ _
  have hV0_le_sc : ∀ i : Fin 3, V junctionPt ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
    fun i ↦ by
      change threefoldJunctionVal lam f ℓ junctionPt ≤ _
      rw [hVj]; refine (min_le_right _ _).trans ?_
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
  rw [isKirchhoffJunctionSol_iff, isKirchhoffJunctionSubsol_iff, isKirchhoffJunctionSupersol_iff]
  refine ⟨⟨hVc, fun i ↦ (isViscositySolOn_iff.mp (hVsol i)).1, fun φ hφ hmax ↦ ?_⟩,
    ⟨hVc, fun i ↦ (isViscositySolOn_iff.mp (hVsol i)).2, fun φ hφ hmin ↦ ?_⟩⟩
  · -- Kirchhoff subsolution inequality at `junctionPt`
    rcases isKirchhoffTestFun_iff.mp hφ with ⟨hφ_tf, hkir⟩
    set p : Fin 3 → ℝ := fun i ↦ branchRightDeriv φ i 0
    by_contra! hpos
    have hpos_i : ∀ i : Fin 3, 0 < lam * V junctionPt + H i 0 (p i) := fun i ↦ by
      fin_cases i
      · exact lt_of_lt_of_le hpos (min_le_left _ _)
      · exact lt_of_lt_of_le hpos ((min_le_right _ _).trans (min_le_left _ _))
      · exact lt_of_lt_of_le hpos ((min_le_right _ _).trans (min_le_right _ _))
    have hinward : ∀ (i : Fin 3) (a₀ : A), 0 ≤ f i 0 a₀ →
        lam * V junctionPt - f i 0 a₀ * p i - ℓ i 0 a₀ ≤ 0 := fun i a₀ ha₀ ↦ by
      rcases (isThreefoldTestFun_iff.mp hφ_tf).2 i with ⟨ψ, hψ, heq⟩
      have hmax_i : IsLocalMaxOn (fun x ↦ V (branchPt i x) - ψ x) (Set.Ici 0) 0 := by
        filter_upwards [isLocalMax_junctionPt_iff.mp hmax i, self_mem_nhdsWithin] with x hx hx0
        have h1 : φ (branchPt i x) = ψ x := heq hx0
        have h2 : φ (branchPt i 0) = ψ 0 := heq le_rfl
        change V (branchPt i x) - φ (branchPt i x) ≤ V (branchPt i 0) - φ (branchPt i 0) at hx
        linarith
      have hdpp : ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
          V (branchPt i 0) ≤ (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) *
            ℓ i (branchTraj (f i) (hf i) (fun _ ↦ a₀) measurable_const 0 s) a₀) +
            Real.exp (-lam * t) * V (branchPt i
              (branchTraj (f i) (hf i) (fun _ ↦ a₀) measurable_const 0 t)) := by
        refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
        have htop := firstExitIci_eq_top_of_nonneg_control (hf i) (α := fun _ ↦ a₀)
          measurable_const (fun _ _ ↦ ha₀) le_rfl
        have hy_nn : 0 ≤ branchTraj (f i) (hf i) (fun _ ↦ a₀) measurable_const 0 t :=
          firstExitIci_eq_top_iff.mp htop t ht.1.le
        have hd := exitValIci_le_dpp (lam := lam) (a := 0) (g := V junctionPt) (x₀ := 0)
          hlam (hf i) (hℓ i) ht.1.le (fun _ ↦ a₀) measurable_const
        dsimp only at hd
        rw [htop] at hd
        simp only [le_top, ↓reduceIte] at hd
        dsimp only [V] at hd ⊢
        rw [threefoldJunctionVal_branchPt hlam hf hℓ hctrl i le_rfl,
          threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hy_nn]
        exact hd
      have hineq := inward_subsol_at_zero_of_dpp (hf i) (hℓ i) hψ hmax_i ha₀ hdpp
      rwa [branchPt_zero, ← branchRightDeriv_eq_deriv hψ heq 0 le_rfl] at hineq
    have hex_a : ∀ i : Fin 3, ∃ a₀ : A, f i 0 a₀ < 0 ∧
        0 < lam * V junctionPt - f i 0 a₀ * p i - ℓ i 0 a₀ := fun i ↦ by
      have : Nonempty A := (hctrl i).nonempty
      have hnot : ¬ branchHamiltonian (f i) (ℓ i) 0 (p i) ≤ -(lam * V junctionPt) := by
        linarith [hpos_i i]
      rw [branchHamiltonian_le_iff (hf i) (hℓ i)] at hnot
      push Not at hnot
      rcases hnot with ⟨a₀, ha₀⟩
      have hneg : f i 0 a₀ < 0 := by
        by_contra! hge
        linarith [hinward i a₀ hge]
      exact ⟨a₀, hneg, by linarith⟩
    choose a hneg hstrict using hex_a
    have hlt_p : ∀ i : Fin 3, (ℓ i 0 (a i) - lam * V junctionPt) / (-f i 0 (a i)) < p i :=
      fun i ↦ by
        rw [div_lt_iff₀ (neg_pos.mpr (hneg i))]
        linarith [hstrict i]
    have hsum_lt : (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) *
        ((∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) - lam * V junctionPt) < 0 := by
      rw [← sum_kirchhoff_slopes_eq hneg]
      linarith [hlt_p 0, hlt_p 1, hlt_p 2, hkir]
    have hD_pos : 0 < 1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2)) := by
      have := neg_pos.mpr (hneg 0); have := neg_pos.mpr (hneg 1); have := neg_pos.mpr (hneg 2)
      positivity
    have hcost_lt : (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) < lam * V junctionPt := by
      nlinarith
    have ha_mem : a ∈ threefoldA0 f :=
      mem_threefoldA0_iff.mpr ⟨fun i ↦ (hneg i).le, fun i _ _ ↦ Or.inl (hneg i)⟩
    have hU_le := threefoldU123_le hlam hℓ ha_mem
    have hmul := mul_le_mul_of_nonneg_left (hV0_le_u.trans hU_le) hlam.le
    rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
    linarith
  · -- Kirchhoff supersolution inequality at `junctionPt`
    rcases isKirchhoffTestFun_iff.mp hφ with ⟨hφ_tf, hkir⟩
    set p : Fin 3 → ℝ := fun i ↦ branchRightDeriv φ i 0
    by_contra! hneg_all
    have hneg_i : ∀ i : Fin 3, lam * V junctionPt + H i 0 (p i) < 0 := fun i ↦ by
      fin_cases i
      · exact lt_of_le_of_lt (le_max_left _ _) hneg_all
      · exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hneg_all
      · exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hneg_all
    by_cases hsc_eq : ∃ i : Fin 3,
        V junctionPt = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0
    · rcases hsc_eq with ⟨i, hi_eq⟩
      rcases isBranchControllable_iff.mp (hctrl i) with ⟨_, a_pos, _, hpos⟩
      have hV_eq_sc : ∀ x ≥ 0, V (branchPt i x) =
          stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 x := fun x hx ↦ by
        change threefoldJunctionVal lam f ℓ (branchPt i x) = _
        rw [threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx, show
          threefoldJunctionVal lam f ℓ junctionPt = _ from hi_eq]
        exact exitValIci_eq_stateConstraintValIci_of_ge hlam (hf i) (hℓ i) ⟨a_pos, hpos.le⟩ le_rfl
          x hx
      rcases (isThreefoldTestFun_iff.mp hφ_tf).2 i with ⟨ψ, hψ, heq⟩
      have hmin_i : IsLocalMinOn (fun x ↦ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 x - ψ x)
          (Set.Ici 0) 0 := by
        filter_upwards [isLocalMin_junctionPt_iff.mp hmin i, self_mem_nhdsWithin] with x hx hx0
        have h1 : φ (branchPt i x) = ψ x := heq hx0
        have h2 : φ (branchPt i 0) = ψ 0 := heq le_rfl
        change V (branchPt i 0) - φ (branchPt i 0) ≤ V (branchPt i x) - φ (branchPt i x) at hx
        rw [hV_eq_sc 0 le_rfl, hV_eq_sc x hx0] at hx
        linarith
      have hsup_sc := (isViscositySupersolOn_stateConstraintValIci hlam (hf i) (hℓ i)
        ⟨a_pos, hpos⟩).supersol_ineq (le_refl (0 : ℝ)) hψ hmin_i
      rw [← hi_eq, ← branchRightDeriv_eq_deriv hψ heq 0 le_rfl] at hsup_sc
      linarith [hneg_i i]
    · push Not at hsc_eq
      have hlt_sc : ∀ i : Fin 3,
          V junctionPt < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
        fun i ↦ lt_of_le_of_ne (hV0_le_sc i) (hsc_eq i)
      have hV_eq_u : V junctionPt = threefoldU123 lam f ℓ := by
        rcases min_cases (threefoldU123 lam f ℓ)
            (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
              (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
                (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) with ⟨h, _⟩ | ⟨h, _⟩
        · exact hVj.trans h
        · linarith [hVj.trans h, lt_min (hlt_sc 0) (lt_min (hlt_sc 1) (hlt_sc 2))]
      set η₁ := min (-(lam * V junctionPt + H 0 0 (p 0)))
        (min (-(lam * V junctionPt + H 1 0 (p 1))) (-(lam * V junctionPt + H 2 0 (p 2))))
      set η₂ := min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0 - V junctionPt)
        (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0 - V junctionPt)
          (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0 - V junctionPt))
      have hη₁ : 0 < η₁ := lt_min (by linarith [hneg_i 0])
        (lt_min (by linarith [hneg_i 1]) (by linarith [hneg_i 2]))
      have hη₂ : 0 < η₂ := lt_min (by linarith [hlt_sc 0])
        (lt_min (by linarith [hlt_sc 1]) (by linarith [hlt_sc 2]))
      set δ := min (η₁ / (2 * lam)) (η₂ / 2)
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      set c' := V junctionPt + δ
      have hc'_H : ∀ i : Fin 3, lam * c' + H i 0 (p i) ≤ 0 := fun i ↦ by
        have hδ1 : lam * δ ≤ η₁ / 2 := by
          have h := mul_le_mul_of_nonneg_left (min_le_left (η₁ / (2 * lam)) (η₂ / 2)) hlam.le
          have heq : lam * (η₁ / (2 * lam)) = η₁ / 2 := by field_simp [hlam.ne']
          linarith
        have hi_le : η₁ ≤ -(lam * V junctionPt + H i 0 (p i)) := by
          fin_cases i
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · exact (min_le_right _ _).trans (min_le_right _ _)
        dsimp only [c']; linarith
      have hc'_sc : ∀ i : Fin 3, c' ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
        fun i ↦ by
          have hi_le : η₂ ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 - V junctionPt := by
            fin_cases i
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans (min_le_right _ _)
          have hδ2 : δ ≤ η₂ / 2 := min_le_right _ _
          dsimp only [c']; linarith
      have hc'_le_u : c' ≤ threefoldU123 lam f ℓ := by
        refine le_threefoldU123 hlam (nonempty_threefoldA0 hctrl) fun a ha ↦ ?_
        by_cases hneg : ∀ i : Fin 3, f i 0 (a i) < 0
        · have hge_p : ∀ i : Fin 3, p i ≤ (ℓ i 0 (a i) - lam * c') / (-f i 0 (a i)) := fun i ↦ by
            rw [le_div_iff₀ (neg_pos.mpr (hneg i))]
            linarith [hc'_H i, le_branchHamiltonian (hf i) (hℓ i) 0 (p i) (a i)]
          have hsum_nn : 0 ≤ (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) *
              ((∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) - lam * c') := by
            rw [← sum_kirchhoff_slopes_eq hneg]
            linarith [hge_p 0, hge_p 1, hge_p 2, hkir]
          have hD_pos : 0 < 1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2)) := by
            have := neg_pos.mpr (hneg 0); have := neg_pos.mpr (hneg 1)
            have := neg_pos.mpr (hneg 2); positivity
          have hcost_ge : lam * c' ≤ ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hcost_ge (by positivity : 0 ≤ 1 / lam)
          rwa [← mul_assoc, one_div_mul_cancel hlam.ne', one_mul] at hmul
        · push Not at hneg
          rcases hneg with ⟨k, hk_ge⟩
          have hk0 : f k 0 (a k) = 0 := le_antisymm ((mem_threefoldA0_iff.mp ha).1 k) hk_ge
          exact (hc'_sc k).trans
            (threefoldWeight_cost_ge_stateConstraint_of_zero hlam hf hℓ ha hk0).2
      linarith

end Theorem45

/-! ### Section 3: Theorem 4.8 (Maximal Subsolution and Unconstrained Emptiness) -/

section Theorem48

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

/-- **Theorem 4.8 (unlabeled, `paper_siam_revised__3_.tex:900–945`)**: under `0 < lam`, standing
branch dynamics and running costs, and controllability at `0` on all three branches,
`threefoldJunctionVal lam f ℓ` is the maximal bounded continuous Kirchhoff viscosity subsolution on
`ThreeStar`. -/
theorem theorem_4_8_maximal_kirchhoff_subsol {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) {u : ThreeStar → ℝ}
    (hu_bdd : IsBoundedThreeStar u)
    (hu : IsKirchhoffJunctionSubsol lam (fun i ↦ branchHamiltonian (f i) (ℓ i)) u) :
    ∀ p : ThreeStar, u p ≤ threefoldJunctionVal lam f ℓ p := by
  let V := threefoldJunctionVal lam f ℓ
  let H : Fin 3 → ℝ → ℝ → ℝ := fun i ↦ branchHamiltonian (f i) (ℓ i)
  have hVc : Continuous V := continuous_threefoldJunctionVal hlam hf hℓ hctrl
  have hVb : IsBoundedThreeStar V := isBoundedThreeStar_threefoldJunctionVal hlam hf hℓ hctrl
  have hVsol : ∀ i, IsViscositySolOn lam (H i) (Set.Ioi 0) (fun x ↦ V (branchPt i x)) :=
    fun i ↦ isViscositySolOn_threefoldJunctionVal_branch' hlam hf hℓ hctrl i
  rcases isKirchhoffJunctionSubsol_iff.mp hu with ⟨huc, hu_int, hu_junc⟩
  have hle_of_junc : u junctionPt ≤ V junctionPt → ∀ p : ThreeStar, u p ≤ V p := fun h0 p ↦ by
    rcases exists_branchPt_eq p with ⟨i, hi⟩
    rw [← hi]
    exact comparison_Ici_of_le hlam (isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i))
      (continuous_threeStar_iff.mp huc i) (continuous_threeStar_iff.mp hVc i)
      (isBoundedThreeStar_iff_forall_branch.mp hu_bdd i)
      (isBoundedThreeStar_iff_forall_branch.mp hVb i)
      (hu_int i) (isViscositySolOn_iff.mp (hVsol i)).2 (by simpa [branchPt_zero] using h0)
      (coord p) (coord_nonneg p)
  apply hle_of_junc
  have hVj := threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  have hV0_le_sc : ∀ i : Fin 3, V junctionPt ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
    fun i ↦ by
      change threefoldJunctionVal lam f ℓ junctionPt ≤ _
      rw [hVj]; refine (min_le_right _ _).trans ?_
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
  by_cases hsc_eq : ∃ i : Fin 3,
      V junctionPt = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0
  · -- Case 1: `V junctionPt = V_{sc(i)}(0)` — Soner state-constraint comparison on branch `i`
    rcases hsc_eq with ⟨i, hi_eq⟩
    rcases isBranchControllable_iff.mp (hctrl i) with ⟨_, a_pos, _, hpos⟩
    have hcomp := stateConstraint_comparison_Ici hlam
      (isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i))
      (continuous_threeStar_iff.mp huc i)
      (isBoundedThreeStar_iff_forall_branch.mp hu_bdd i)
      (isBoundedOn_stateConstraintValIci hlam (hf i) (hℓ i) ⟨a_pos, hpos.le⟩)
      (hu_int i) (isViscositySupersolOn_stateConstraintValIci hlam (hf i) (hℓ i) ⟨a_pos, hpos⟩)
      0 le_rfl
    simpa [branchPt_zero, hi_eq] using hcomp
  · -- Case 2: `V junctionPt = threefoldU123 < min_i V_{sc(i)}(0)` — near-minimizer Kirchhoff test
    push Not at hsc_eq
    have hlt_sc : ∀ i : Fin 3,
        V junctionPt < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
      fun i ↦ lt_of_le_of_ne (hV0_le_sc i) (hsc_eq i)
    have hV_eq_u : V junctionPt = threefoldU123 lam f ℓ := by
      rcases min_cases (threefoldU123 lam f ℓ)
          (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
            (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
              (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact hVj.trans h
      · linarith [hVj.trans h, lt_min (hlt_sc 0) (lt_min (hlt_sc 1) (hlt_sc 2))]
    by_contra! hgt
    set δ := u junctionPt - V junctionPt
    have hδ : 0 < δ := sub_pos.mpr hgt
    set η₂ := min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0 - V junctionPt)
      (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0 - V junctionPt)
        (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0 - V junctionPt))
    have hη₂ : 0 < η₂ := lt_min (by linarith [hlt_sc 0])
      (lt_min (by linarith [hlt_sc 1]) (by linarith [hlt_sc 2]))
    set η := min (δ / 2) (η₂ / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos hη₂)
    rcases nonempty_threefoldA0 hctrl with ⟨a_init, ha_init⟩
    have hneS : {c : ℝ | ∃ a ∈ threefoldA0 f,
        c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)}.Nonempty :=
      ⟨_, a_init, ha_init, rfl⟩
    have hltS : sInf {c : ℝ | ∃ a ∈ threefoldA0 f,
        c = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)} <
        lam * (threefoldU123 lam f ℓ + η) := by
      rw [threefoldU123_def]; field_simp [hlam.ne']; linarith [mul_pos hlam hη]
    rcases exists_lt_of_csInf_lt hneS hltS with ⟨_, ⟨a, ha, rfl⟩, ha_cost⟩
    set c_a := (1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)
    have hca_lt : c_a < V junctionPt + η := by
      rw [hV_eq_u]; dsimp only [c_a]
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ hlam]; linarith
    have hneg : ∀ i : Fin 3, f i 0 (a i) < 0 := fun i ↦ by
      refine lt_of_le_of_ne ((mem_threefoldA0_iff.mp ha).1 i) fun hi0 ↦ ?_
      have hsc_le := (threefoldWeight_cost_ge_stateConstraint_of_zero hlam hf hℓ ha hi0).2
      have hi_le : η₂ ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 - V junctionPt := by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      linarith [min_le_right (δ / 2) (η₂ / 2)]
    have hca_lt_u : c_a < u junctionPt := by linarith [min_le_left (δ / 2) (η₂ / 2)]
    set p : Fin 3 → ℝ := fun i ↦ (ℓ i 0 (a i) - lam * c_a) / (-f i 0 (a i))
    have hlam_ca : lam * c_a = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
      dsimp only [c_a]; rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul]
    have hsum_p : p 0 + p 1 + p 2 = 0 := by
      dsimp only [p]; rw [sum_kirchhoff_slopes_eq hneg, hlam_ca, sub_self, mul_zero]
    have hid : ∀ i : Fin 3, lam * c_a - f i 0 (a i) * p i - ℓ i 0 (a i) = 0 := fun i ↦ by
      have hvi : f i 0 (a i) ≠ 0 := (hneg i).ne
      dsimp only [p]; field_simp [hvi]; ring
    let g : Fin 3 → ℝ → ℝ := fun i x ↦ c_a + p i * x
    have hg01 : g 0 0 = g 1 0 := by simp [g]
    have hg12 : g 1 0 = g 2 0 := by simp [g]
    have hg_cd : ∀ i : Fin 3, ContDiff ℝ 1 (g i) :=
      fun i ↦ contDiff_const.add (contDiff_const.mul contDiff_id)
    have hdg : ∀ (i : Fin 3) (x : ℝ), HasDerivAt (g i) (p i) x := fun i x ↦ by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (p i)).const_add c_a
    let φ : ThreeStar → ℝ := mkThreeStarFun g
    have hφ_eq : ∀ (i : Fin 3), Set.EqOn (fun x ↦ φ (branchPt i x)) (g i) (Set.Ici 0) :=
      fun i _ hx ↦ mkThreeStarFun_branchPt_of_nonneg hg01 hg12 i hx
    have hφ_d : ∀ i : Fin 3, branchRightDeriv φ i 0 = p i := fun i ↦ by
      rw [branchRightDeriv_eq_deriv (hg_cd i) (hφ_eq i) 0 le_rfl, (hdg i 0).deriv]
    have hφ_kir : IsKirchhoffTestFun φ := isKirchhoffTestFun_iff.mpr
      ⟨isThreefoldTestFun_mkThreeStarFun hg01 hg12 hg_cd, by simp only [hφ_d]; exact hsum_p⟩
    have hloc_branch : ∀ i : Fin 3,
        IsLocalMaxOn (fun x ↦ u (branchPt i x) - φ (branchPt i x)) (Set.Ici 0) 0 := fun i ↦ by
      have hf_c : Continuous (fun x ↦ f i x (a i)) :=
        (hf i).continuous_uncurry.comp (continuous_id.prodMk continuous_const)
      have hF_c : Continuous (fun x ↦ lam * u (branchPt i x) - f i x (a i) * p i - ℓ i x (a i)) :=
        ((continuous_const.mul (huc.comp (continuous_branchPt i))).sub
          (hf_c.mul continuous_const)).sub
          ((hℓ i).continuous_uncurry.comp (continuous_id.prodMk continuous_const))
      have hF0 : 0 < lam * u (branchPt i 0) - f i 0 (a i) * p i - ℓ i 0 (a i) := by
        rw [branchPt_zero]
        have : lam * u junctionPt - f i 0 (a i) * p i - ℓ i 0 (a i) =
            lam * (u junctionPt - c_a) := by linarith [hid i]
        rw [this]; exact mul_pos hlam (sub_pos.mpr hca_lt_u)
      have hev := (hf_c.continuousAt.eventually (Iio_mem_nhds (hneg i))).and
        (hF_c.continuousAt.eventually (Ioi_mem_nhds hF0))
      rcases Metric.eventually_nhds_iff.mp hev with ⟨r', hr', hball⟩
      set r := r' / 2
      have hr : 0 < r := by positivity
      have hprops : ∀ x ∈ Icc 0 r, f i x (a i) < 0 ∧
          0 < lam * u (branchPt i x) - f i x (a i) * p i - ℓ i x (a i) := fun x hx ↦
        hball (show dist x 0 < r' by
          have hx2 : x ≤ r' / 2 := hx.2
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith)
      let w : ℝ → ℝ := fun x ↦ u (branchPt i x) - g i x
      have hw_cont : Continuous w := (huc.comp (continuous_branchPt i)).sub (hg_cd i).continuous
      have hw_anti : AntitoneOn w (Set.Icc 0 r) := by
        refine antitoneOn_Icc_of_visc_deriv_nonpos hr.le hw_cont.continuousOn
          fun z hz ψ hψ hmax ↦ ?_
        have hloc : IsLocalMaxOn (fun x ↦ u (branchPt i x) - (g i x + ψ x)) (Set.Ioi 0) z := by
          filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hmax),
            nhdsWithin_le_nhds (Ioo_mem_nhds hz.1 hz.2)] with x hx hxIoo
          have h1 := hx hxIoo; dsimp only [w] at h1; linarith
        have hineq := (hu_int i).subsol_ineq hz.1 ((hg_cd i).add hψ) hloc
        have hderiv : deriv (fun x ↦ g i x + ψ x) z = p i + deriv ψ z :=
          ((hdg i z).add (hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).deriv
        rw [hderiv] at hineq
        have hH_ge := le_branchHamiltonian (hf i) (hℓ i) z (p i + deriv ψ z) (a i)
        have hp := hprops z ⟨hz.1.le, hz.2.le⟩
        by_contra h
        have hpos_d : 0 < deriv ψ z := lt_of_not_ge h
        nlinarith [hp.1, hp.2, hpos_d]
      have hmem : Set.Icc 0 r ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Set.Iio r, isOpen_Iio, hr, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
      filter_upwards [hmem] with x hx
      have hle := hw_anti ⟨le_rfl, hr.le⟩ hx hx.1
      dsimp only [w] at hle
      have h1 : φ (branchPt i x) = g i x := hφ_eq i hx.1
      have h2 : φ (branchPt i 0) = g i 0 := hφ_eq i le_rfl
      change u (branchPt i x) - φ (branchPt i x) ≤ u (branchPt i 0) - φ (branchPt i 0)
      linarith
    have hbd0 := hu_junc φ hφ_kir (isLocalMax_junctionPt_iff.mpr hloc_branch)
    simp only [hφ_d] at hbd0
    have hcontra : ∀ i : Fin 3, ¬ (lam * u junctionPt + H i 0 (p i) ≤ 0) := fun i hle ↦ by
      have hH_ge := le_branchHamiltonian (hf i) (hℓ i) 0 (p i) (a i)
      have hpos_gap : 0 < lam * (u junctionPt - c_a) := mul_pos hlam (sub_pos.mpr hca_lt_u)
      linarith [hid i]
    rcases min_le_iff.mp hbd0 with h0 | h12
    · exact hcontra 0 h0
    · rcases min_le_iff.mp h12 with h1 | h2
      · exact hcontra 1 h1
      · exact hcontra 2 h2

end Theorem48

section UnconstrainedSubsolEmpty

variable {A : Type*} [TopologicalSpace A]

/-- **Emptiness of the unconstrained threefold subsolution class (Theorem 4.8)**: under `0 < lam`,
standing branch dynamics `(4)` and running costs `(8)`, and controllability `(5)` at `0` on all
three branches, no function `u : ThreeStar → ℝ` satisfies `IsThreefoldJunctionSubsol`. -/
theorem not_isThreefoldJunctionSubsol {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (u : ThreeStar → ℝ) :
    ¬ IsThreefoldJunctionSubsol lam (fun i ↦ branchHamiltonian (f i) (ℓ i)) u := by
  intro hu
  rcases isThreefoldJunctionSubsol_iff.mp hu with ⟨huc, hu_int, hu_junc⟩
  let a_neg : Fin 3 → A := fun i ↦ (isBranchControllable_iff.mp (hctrl i)).choose
  have hf_neg : ∀ i : Fin 3, f i 0 (a_neg i) < 0 :=
    fun i ↦ (isBranchControllable_iff.mp (hctrl i)).choose_spec.choose_spec.1
  choose M hM_nn hM_le using fun i ↦ (hℓ i).exists_bound
  set M_all := max (M 0) (max (M 1) (M 2))
  have hM_all_nn : 0 ≤ M_all := le_trans (hM_nn 0) (le_max_left _ _)
  have hM_all_le : ∀ i x a, ℓ i x a ≤ M_all := fun i x a ↦ by
    fin_cases i
    · exact (hM_le 0 x a).trans (le_max_left _ _)
    · exact (hM_le 1 x a).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hM_le 2 x a).trans ((le_max_right _ _).trans (le_max_right _ _))
  set c := (1 / 2 : ℝ) * min (-f 0 0 (a_neg 0)) (min (-f 1 0 (a_neg 1)) (-f 2 0 (a_neg 2)))
  have hc_pos : 0 < c := by
    have h0 : 0 < -f 0 0 (a_neg 0) := neg_pos.mpr (hf_neg 0)
    have h1 : 0 < -f 1 0 (a_neg 1) := neg_pos.mpr (hf_neg 1)
    have h2 : 0 < -f 2 0 (a_neg 2) := neg_pos.mpr (hf_neg 2)
    positivity
  have hc_lt : ∀ i : Fin 3, c < -f i 0 (a_neg i) := fun i ↦ by
    have hmin : 2 * c ≤ -f i 0 (a_neg i) := by
      have hc2 : 2 * c =
          min (-f 0 0 (a_neg 0)) (min (-f 1 0 (a_neg 1)) (-f 2 0 (a_neg 2))) := by
        dsimp only [c]; ring
      rw [hc2]
      fin_cases i
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  set B := |u junctionPt| + 1
  have hev_i : ∀ i : Fin 3, ∀ᶠ x in 𝓝 (0 : ℝ),
      c < -f i x (a_neg i) ∧ |u (branchPt i x)| < B := fun i ↦ by
    have hf_cont : Continuous (fun x : ℝ ↦ -f i x (a_neg i)) :=
      ((hf i).continuous_uncurry.comp (continuous_id.prodMk continuous_const)).neg
    have hu_cont : Continuous (fun x : ℝ ↦ |u (branchPt i x)|) :=
      (huc.comp (continuous_branchPt i)).abs
    refine (hf_cont.continuousAt.eventually (Ioi_mem_nhds (hc_lt i))).and
      (hu_cont.continuousAt.eventually (Iio_mem_nhds ?_))
    dsimp only; rw [branchPt_zero]; dsimp only [B]; linarith
  rcases Metric.eventually_nhds_iff.mp (eventually_all.mpr hev_i) with ⟨δ', hδ', hball⟩
  set δ := δ' / 2
  have hδ : 0 < δ := by positivity
  have hprops : ∀ i : Fin 3, ∀ x ∈ Icc 0 δ,
      c ≤ -f i x (a_neg i) ∧ |u (branchPt i x)| ≤ B := fun i x hx ↦ by
    have hx2 : x ≤ δ' / 2 := hx.2
    have h := hball (show dist x 0 < δ' by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith) i
    exact ⟨h.1.le, h.2.le⟩
  set L₀ := (lam * B + M_all) / c + 1
  have hL₀_pos : 0 < L₀ := by positivity
  have hcL₀ : c * L₀ = lam * B + M_all + c := by
    dsimp only [L₀]; rw [mul_add, mul_div_cancel₀ _ hc_pos.ne', mul_one]
  have hbranch_le : ∀ i : Fin 3, ∀ x ∈ Icc 0 δ,
      u (branchPt i x) ≤ u junctionPt + L₀ * x := fun i ↦ by
    let w : ℝ → ℝ := fun x ↦ u (branchPt i x) - L₀ * x
    have hw_cont : Continuous w :=
      (huc.comp (continuous_branchPt i)).sub (continuous_const.mul continuous_id)
    have hw_anti : AntitoneOn w (Set.Icc 0 δ) := by
      refine antitoneOn_Icc_of_visc_deriv_nonpos hδ.le hw_cont.continuousOn
        fun z hz ψ hψ hmax ↦ ?_
      have hloc : IsLocalMaxOn (fun x ↦ u (branchPt i x) - (L₀ * x + ψ x)) (Set.Ioi 0) z := by
        filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp hmax),
          nhdsWithin_le_nhds (Ioo_mem_nhds hz.1 hz.2)] with x hx hxIoo
        have h1 := hx hxIoo; dsimp only [w] at h1; linarith
      have hineq := (hu_int i).subsol_ineq hz.1
        ((contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun x : ℝ ↦ L₀ * x)).add hψ) hloc
      have hderiv : deriv (fun x ↦ L₀ * x + ψ x) z = L₀ + deriv ψ z := by
        have hd := (((hasDerivAt_id' z).const_mul L₀).add
          (hψ.differentiable one_ne_zero).differentiableAt.hasDerivAt).deriv
        rwa [mul_one] at hd
      rw [hderiv] at hineq
      have hH_ge := le_branchHamiltonian (hf i) (hℓ i) z (L₀ + deriv ψ z) (a_neg i)
      have hp := hprops i z ⟨hz.1.le, hz.2.le⟩
      have hu_ge : -B ≤ u (branchPt i z) := (abs_le.mp hp.2).1
      have hlam_u : -(lam * B) ≤ lam * u (branchPt i z) :=
        (mul_neg lam B) ▸ mul_le_mul_of_nonneg_left hu_ge hlam.le
      have hM_z : ℓ i z (a_neg i) ≤ M_all := hM_all_le i z (a_neg i)
      by_contra! hpos_d
      have hprod : c * (L₀ + deriv ψ z) ≤ (-f i z (a_neg i)) * (L₀ + deriv ψ z) :=
        mul_le_mul_of_nonneg_right hp.1 (by linarith)
      have hstrict : c * L₀ < c * (L₀ + deriv ψ z) :=
        mul_lt_mul_of_pos_left (by linarith) hc_pos
      linarith
    intro x hx
    have hle := hw_anti ⟨le_rfl, hδ.le⟩ hx hx.1
    dsimp only [w] at hle
    rw [branchPt_zero, mul_zero, sub_zero] at hle
    linarith
  let φ : ThreeStar → ℝ := fun p ↦ (L₀ + 1) * coord p
  rcases isThreefoldTestFun_const_mul_coord (L₀ + 1) with ⟨hφ_tf, hφ_d⟩
  have hmax : IsLocalMax (fun p ↦ u p - φ p) junctionPt := by
    refine isLocalMax_junctionPt_iff.mpr fun i ↦ ?_
    have hmem : Set.Icc 0 δ ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio δ, isOpen_Iio, hδ, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
    filter_upwards [hmem] with x hx
    dsimp only [φ]
    rw [branchPt_zero, coord_junctionPt, mul_zero, sub_zero, coord_branchPt_of_nonneg hx.1,
      add_mul, one_mul]
    linarith [hbranch_le i x hx, hx.1]
  have hineq := hu_junc φ hφ_tf hmax
  have hcL₁ : c * (L₀ + 1) = lam * B + M_all + 2 * c := by
    rw [mul_add, mul_one, hcL₀]; ring
  have hge_all : ∀ i : Fin 3,
      c ≤ lam * u junctionPt + branchHamiltonian (f i) (ℓ i) 0 (branchRightDeriv φ i 0) :=
    fun i ↦ by
      rw [hφ_d i]
      have hH_ge := le_branchHamiltonian (hf i) (hℓ i) 0 (L₀ + 1) (a_neg i)
      have hp0 := hprops i 0 ⟨le_rfl, hδ.le⟩
      rw [branchPt_zero] at hp0
      have hu_ge : -B ≤ u junctionPt := (abs_le.mp hp0.2).1
      have hlam_u : -(lam * B) ≤ lam * u junctionPt :=
        (mul_neg lam B) ▸ mul_le_mul_of_nonneg_left hu_ge hlam.le
      have hM_0 : ℓ i 0 (a_neg i) ≤ M_all := hM_all_le i 0 (a_neg i)
      have hprod : c * (L₀ + 1) ≤ (-f i 0 (a_neg i)) * (L₀ + 1) :=
        mul_le_mul_of_nonneg_right hp0.1 (by linarith)
      linarith [hcL₁]
  have h0 := hge_all 0; have h1 := hge_all 1; have h2 := hge_all 2
  rcases min_le_iff.mp hineq with h | h
  · linarith
  · rcases min_le_iff.mp h with h' | h' <;> linarith

/-- **Vacuity of unconstrained Theorem 4.8**: under `0 < lam`, standing branch dynamics `(4)`,
running costs `(8)`, and controllability `(5)` at `0` on all three branches, there exists no
bounded unconstrained `IsThreefoldJunctionSubsol` on `ThreeStar`. -/
theorem theorem_4_8_unconstrained_subsol_empty {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    ¬ ∃ u : ThreeStar → ℝ, IsBoundedThreeStar u ∧
      IsThreefoldJunctionSubsol lam (fun i ↦ branchHamiltonian (f i) (ℓ i)) u :=
  fun ⟨u, _, hu⟩ ↦ not_isThreefoldJunctionSubsol hlam hf hℓ hctrl u hu

end UnconstrainedSubsolEmpty

/-! ### Section 4: Intended-Domain Non-Vacuity Witness -/

section IntendedDomainWitness

/-- Genuine nontrivial Section 4.1 witness on `A = Set.Icc (-1 : ℝ) 1` with `lam = 1`,
`f i x a = a.1`, and `ℓ i x a = ![1, 2, 2] i + a.1`: all standing hypotheses hold simultaneously,
`threefoldJunctionVal 1 f ℓ` satisfies `IsBoundedThreeStar`, Theorems 4.7
(`theorem_4_7_kirchhoff_sol`) and 4.8 (`theorem_4_8_maximal_kirchhoff_subsol`) apply, and
`threefoldJunctionVal 1 f ℓ junctionPt ≤ 2 / 3`. -/
theorem threefold_hjb_intended_domain_witness :
    let A := Set.Icc (-1 : ℝ) 1
    let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ ![1, 2, 2] i + a.1
    CompactSpace A ∧ (∀ i, IsBranchDynamics (f i)) ∧ (∀ i, IsBranchCost (ℓ i)) ∧
      (∀ i, IsBranchControllable (f i)) ∧
      IsBoundedThreeStar (threefoldJunctionVal 1 f ℓ) ∧
      IsKirchhoffJunctionSol 1 (fun i ↦ branchHamiltonian (f i) (ℓ i))
        (threefoldJunctionVal 1 f ℓ) ∧
      (∀ u : ThreeStar → ℝ, IsBoundedThreeStar u →
        IsKirchhoffJunctionSubsol 1 (fun i ↦ branchHamiltonian (f i) (ℓ i)) u →
        ∀ p : ThreeStar, u p ≤ threefoldJunctionVal 1 f ℓ p) ∧
      threefoldJunctionVal 1 f ℓ junctionPt ≤ 2 / 3 := by
  intro A f ℓ
  rcases unitControl_standing_dynamics with ⟨hcomp, hf, hctrl⟩
  let k : Fin 3 → ℝ := ![1, 2, 2]
  have hk_ge : ∀ i : Fin 3, 1 ≤ k i := fun i ↦ by fin_cases i <;> norm_num [k]
  have hk_le : ∀ i : Fin 3, k i ≤ 2 := fun i ↦ by fin_cases i <;> norm_num [k]
  have hℓ : ∀ i : Fin 3, IsBranchCost (ℓ i) := fun i ↦ isBranchCost_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp continuous_snd),
      fun _ a ↦ by dsimp only [ℓ]; linarith [hk_ge i, a.2.1],
      ⟨3, by norm_num, fun _ a ↦ by dsimp only [ℓ]; linarith [hk_le i, a.2.2]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ]⟩⟩
  have hVj_le : threefoldJunctionVal 1 f ℓ junctionPt ≤ 2 / 3 := by
    let a_neg : Fin 3 → A := fun _ ↦ ⟨-1, by norm_num, by norm_num⟩
    have ha : a_neg ∈ threefoldA0 f := mem_threefoldA0_iff.mpr
      ⟨fun _ ↦ by norm_num [f, a_neg], fun _ _ _ ↦ Or.inl (by norm_num [f, a_neg])⟩
    have hU_le := threefoldU123_le (lam := 1) one_pos hℓ ha
    rw [Fin.sum_univ_three] at hU_le
    norm_num [f, ℓ, a_neg] at hU_le
    rw [threefoldJunctionVal_junctionPt one_pos hf hℓ hctrl]
    exact (min_le_left _ _).trans hU_le
  exact ⟨hcomp, hf, hℓ, hctrl,
    isBoundedThreeStar_threefoldJunctionVal one_pos hf hℓ hctrl,
    theorem_4_7_kirchhoff_sol one_pos hf hℓ hctrl,
    fun _ hu_bdd hu ↦ theorem_4_8_maximal_kirchhoff_subsol one_pos hf hℓ hctrl hu_bdd hu,
    hVj_le⟩

end IntendedDomainWitness

end Papers.arxiv_1710_07160
