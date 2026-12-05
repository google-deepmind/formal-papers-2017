module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Gil, Anton Petrunin, "Walks on
   chains", arXiv:1701.00827 (v1), https://arxiv.org/abs/1701.00827v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.RandomWalk.GamblerRuin.GeneratingFunction
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_1701_00827.ShortTableAndCity

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Direct Counting and Renewal for Cheburator on a Short Table

This module formalizes the section "Solutions by Direct Counting" ("Решения прямым подсчётом")
from Gil and Petrunin's *Walks on chains* (`arXiv:1701.00827v1`), giving an independent direct
series verification of the short-table absorption probabilities and mean exit time as well as the
resetting-walk thought experiment.

First, we compute the exact timed exit probabilities `hitBeforeAtProb` for `cheburatorKernel 3`
from the interior table positions `1` and `2` at every step `n`: starting from `1`, right-edge
absorption occurs only on even steps `2 * k + 2` with probability `(1 / 2) ^ (2 * k + 2)`;
starting from `2`, right-edge absorption occurs only on odd steps `2 * k + 1` with probability
`(1 / 2) ^ (2 * k + 1)`; and falling off either edge `{0, 3}` on step `n + 1` occurs with
probability `(1 / 2) ^ (n + 1)`.

Second, we evaluate the resulting geometric and arithmetico-geometric infinite series directly
(`1 / 3`, `2 / 3`, and `2`) and connect them to `hitBeforeProb` and `meanSetHittingTime` via the
evaluation of `hitBeforeGenFun` at `1` and the series representation of finite mean hitting times.

Third, we formalize the renewal thought experiment in which whenever Cheburator falls off either
edge of the short table he is immediately placed back on `{1, 2}` according to an arbitrary reset
rule `resetPos : Bool → Fin 2` (`cheburatorResetKernel resetPos` on `Fin 2 × Bool`). We prove that
for every reset policy and every initial state, the fall indicators on steps `n + 1` form an i.i.d.
`Bernoulli(1 / 2)` sequence and the first fall time has geometric `(1 / 2) ^ (n + 1)` point and
tail probabilities and mean `2`.

## Main declarations

* `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_left_step`,
  `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_right_one`,
  `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_right_two`,
  `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_left_one`,
  `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_left_two`,
  `Papers.arxiv_1701_00827.shortTable_hitBeforeAtProb_any_step`: step-by-step timed absorption
  probabilities on the short table (`cheburatorKernel 3`).
* `Papers.arxiv_1701_00827.toReal_meanSetHittingTime_eq_tsum_hitBeforeAtProb`,
  `Papers.arxiv_1701_00827.directCount_rightFallProb_one_tsum`,
  `Papers.arxiv_1701_00827.directCount_rightFallProb_two_tsum`,
  `Papers.arxiv_1701_00827.directCount_expectedSteps_tsum`,
  `Papers.arxiv_1701_00827.shortTable_tsum_rightFallProb_one`,
  `Papers.arxiv_1701_00827.shortTable_tsum_rightFallProb_two`,
  `Papers.arxiv_1701_00827.shortTable_tsum_expectedSteps_eq_two`: infinite series evaluations
  (`1 / 3`, `2 / 3`, and `2`) and agreement with `hitBeforeProb` and `meanSetHittingTime`.
* `Papers.arxiv_1701_00827.cheburatorResetPMF`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_def`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_apply_left`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_apply_right`: resetting Markov chain on
  `Fin 2 × Bool` parameterized by an arbitrary table-reset policy `resetPos : Bool → Fin 2`.
* `Papers.arxiv_1701_00827.cheburatorResetKernel_fall_prob_step`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_fall_hasLaw`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_fall_iIndepFun`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_firstFall_tail_prob`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_firstFall_point_prob`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_firstFall_mean`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_fall_prob_every_step`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_fixedLeft_witness`,
  `Papers.arxiv_1701_00827.cheburatorResetKernel_sameEdge_witness`: constant `1 / 2`
  stepwise fall probability, i.i.d. `Bernoulli(1 / 2)` fall indicators, geometric first-fall law,
  and mean `2` inter-fall time for any reset rule and initial state.

## Source correspondence

* Section "Solutions by Direct Counting" ("Решения прямым подсчётом"):
  `shortTable_hitBeforeAtProb_left_step`, `shortTable_hitBeforeAtProb_right_one`,
  `shortTable_hitBeforeAtProb_right_two`, `shortTable_hitBeforeAtProb_left_one`,
  `shortTable_hitBeforeAtProb_left_two`, `shortTable_hitBeforeAtProb_any_step`,
  `directCount_rightFallProb_one_tsum`, `directCount_rightFallProb_two_tsum`,
  `directCount_expectedSteps_tsum`, `shortTable_tsum_rightFallProb_one`,
  `shortTable_tsum_rightFallProb_two`, `shortTable_tsum_expectedSteps_eq_two`,
  `cheburatorResetPMF`, `cheburatorResetKernel`, `cheburatorResetKernel_apply_left`,
  `cheburatorResetKernel_apply_right`, `cheburatorResetKernel_fall_prob_step`,
  `cheburatorResetKernel_fall_hasLaw`, `cheburatorResetKernel_fall_iIndepFun`,
  `cheburatorResetKernel_firstFall_tail_prob`, `cheburatorResetKernel_firstFall_point_prob`,
  `cheburatorResetKernel_firstFall_mean`, `cheburatorResetKernel_fall_prob_every_step`,
  `cheburatorResetKernel_fixedLeft_witness`, `cheburatorResetKernel_sameEdge_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal BigOperators

namespace Papers.arxiv_1701_00827

/-! ### Section 1: Exact Timed Absorption Probabilities on the Short Table -/

private lemma integral_cheburatorKernel_three_one (f : Fin 4 → ℝ) :
    ∫ y, f y ∂(cheburatorKernel 3 1) = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 2 := by
  rw [cheburatorKernel_def, integral_ofPMF_eq_sum]
  have hval : ∀ y : Fin 4, (cheburatorPMF 3 1 y).toReal = (cheburatorKernel 3 1 {y}).toReal :=
    fun y ↦ by rw [cheburatorKernel_def, Kernel.ofPMF_apply_singleton]
  simp_rw [hval]
  have h0 : cheburatorKernel 3 1 {0} = 2⁻¹ :=
    cheburatorKernel_apply_interior_pred (m := 3) (k := 1) (by decide) (by decide)
  have h2 : cheburatorKernel 3 1 {2} = 2⁻¹ :=
    cheburatorKernel_apply_interior_succ (m := 3) (k := 1) (by decide) (by decide)
  have h1 : cheburatorKernel 3 1 {1} = 0 :=
    cheburatorKernel_apply_interior_other (m := 3) (k := 1) (y := 1)
      (by decide) (by decide) (by decide) (by decide)
  have h3 : cheburatorKernel 3 1 {3} = 0 :=
    cheburatorKernel_apply_interior_other (m := 3) (k := 1) (y := 3)
      (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

private lemma integral_cheburatorKernel_three_two (f : Fin 4 → ℝ) :
    ∫ y, f y ∂(cheburatorKernel 3 2) = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f 3 := by
  rw [cheburatorKernel_def, integral_ofPMF_eq_sum]
  have hval : ∀ y : Fin 4, (cheburatorPMF 3 2 y).toReal = (cheburatorKernel 3 2 {y}).toReal :=
    fun y ↦ by rw [cheburatorKernel_def, Kernel.ofPMF_apply_singleton]
  simp_rw [hval]
  have h3 : cheburatorKernel 3 2 {3} = 2⁻¹ :=
    cheburatorKernel_apply_interior_succ (m := 3) (k := 2) (by decide) (by decide)
  have h1 : cheburatorKernel 3 2 {1} = 2⁻¹ :=
    cheburatorKernel_apply_interior_pred (m := 3) (k := 2) (by decide) (by decide)
  have h0 : cheburatorKernel 3 2 {0} = 0 :=
    cheburatorKernel_apply_interior_other (m := 3) (k := 2) (y := 0)
      (by decide) (by decide) (by decide) (by decide)
  have h2 : cheburatorKernel 3 2 {2} = 0 :=
    cheburatorKernel_apply_interior_other (m := 3) (k := 2) (y := 2)
      (by decide) (by decide) (by decide) (by decide)
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

private lemma shortTable_hitBeforeAtProb_one_succ {B C : Set (Fin 4)}
    (h1 : (1 : Fin 4) ∉ B ∪ C) (n : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb B C 1 (n + 1) =
      (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb B C 0 n +
      (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb B C 2 n := by
  rw [(cheburatorKernel 3).hitBeforeAtProb_succ_eq_integral
    MeasurableSet.of_discrete MeasurableSet.of_discrete h1,
    integral_cheburatorKernel_three_one]

private lemma shortTable_hitBeforeAtProb_two_succ {B C : Set (Fin 4)}
    (h2 : (2 : Fin 4) ∉ B ∪ C) (n : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb B C 2 (n + 1) =
      (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb B C 1 n +
      (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb B C 3 n := by
  rw [(cheburatorKernel 3).hitBeforeAtProb_succ_eq_integral
    MeasurableSet.of_discrete MeasurableSet.of_discrete h2,
    integral_cheburatorKernel_three_two]

/-- First-step values (`n = 1`) and positive-step alternating recurrences (`n + 2` in terms of
`n + 1`) for the timed left-exit and right-exit absorption probabilities `hitBeforeAtProb` from
interior positions `1` and `2` on the short table (`cheburatorKernel 3`). -/
theorem shortTable_hitBeforeAtProb_left_step :
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 1 = 1 / 2 ∧
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 1 = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 1 = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 1 = 1 / 2 ∧
    (∀ n : ℕ,
      (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (n + 2) =
        (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (n + 1)) ∧
    (∀ n : ℕ,
      (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (n + 2) =
        (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (n + 1)) ∧
    (∀ n : ℕ,
      (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (n + 2) =
        (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (n + 1)) ∧
    (∀ n : ℕ,
      (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (n + 2) =
        (1 / 2 : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (n + 1)) := by
  have hL10 : (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 1 = 1 / 2 := by
    rw [shortTable_hitBeforeAtProb_one_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_mem MeasurableSet.of_discrete (by simp),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide)]
    norm_num
  have hL20 : (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 1 = 0 := by
    rw [shortTable_hitBeforeAtProb_two_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide)]
    norm_num
  have hR10 : (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 1 = 0 := by
    rw [shortTable_hitBeforeAtProb_one_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide)]
    norm_num
  have hR20 : (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 1 = 1 / 2 := by
    rw [shortTable_hitBeforeAtProb_two_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_mem MeasurableSet.of_discrete rfl]
    norm_num
  refine ⟨hL10, hL20, hR10, hR20, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [shortTable_hitBeforeAtProb_one_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
        MeasurableSet.of_discrete MeasurableSet.of_discrete (Or.inr rfl) n]
    ring
  · rw [shortTable_hitBeforeAtProb_two_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
        MeasurableSet.of_discrete MeasurableSet.of_discrete
        (Or.inl rfl : (3 : Fin 4) ∈ ({Fin.last 3} : Set (Fin 4)) ∪ {0}) n]
    ring
  · rw [shortTable_hitBeforeAtProb_one_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
        MeasurableSet.of_discrete MeasurableSet.of_discrete (Or.inl rfl) n]
    ring
  · rw [shortTable_hitBeforeAtProb_two_succ (by decide),
      (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
        MeasurableSet.of_discrete MeasurableSet.of_discrete
        (Or.inr rfl : (3 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {Fin.last 3}) n]
    ring

private lemma shortTable_hitBeforeAtProb_right_mutual (k : ℕ) :
    ((cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * k + 1) = 0 ∧
      (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * k + 2) =
        (1 / 2 : ℝ) ^ (2 * k + 2)) ∧
    ((cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * k) = 0 ∧
      (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * k + 1) =
        (1 / 2 : ℝ) ^ (2 * k + 1)) := by
  obtain ⟨_, _, hR11, hR21, hrec1, hrec2, _, _⟩ := shortTable_hitBeforeAtProb_left_step
  induction k with
  | zero =>
    refine ⟨⟨hR11, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [show 2 * 0 + 2 = 0 + 2 from rfl, hrec1 0, hR21]
      norm_num
    · exact (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem
        MeasurableSet.of_discrete (by decide)
    · simpa using hR21
  | succ k ih =>
    rcases ih with ⟨⟨ih1_odd, ih1_even⟩, ⟨_, ih2_odd⟩⟩
    have h2_even : (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * (k + 1)) = 0 := by
      rw [show 2 * (k + 1) = 2 * k + 2 from by omega, hrec2 (2 * k), ih1_odd, mul_zero]
    have h2_odd : (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * (k + 1) + 1) =
        (1 / 2 : ℝ) ^ (2 * (k + 1) + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, hrec2 (2 * k + 1), ih1_even]
      ring
    have h1_odd :
        (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * (k + 1) + 1) = 0 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, hrec1 (2 * k + 1)]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega, h2_even, mul_zero]
    have h1_even : (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * (k + 1) + 2) =
        (1 / 2 : ℝ) ^ (2 * (k + 1) + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 from by omega, hrec1 (2 * k + 2)]
      rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega, h2_odd]
      ring
    exact ⟨⟨h1_odd, h1_even⟩, h2_even, h2_odd⟩

/-- Starting from position `1` on the short table (`cheburatorKernel 3`), Cheburator can fall off
the right edge `3` before `0` only on even steps: the probability is `0` at step `2 * k + 1` and
`(1 / 2) ^ (2 * k + 2)` at step `2 * k + 2`. -/
theorem shortTable_hitBeforeAtProb_right_one (k : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * k + 1) = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 (2 * k + 2) =
      (1 / 2 : ℝ) ^ (2 * k + 2) :=
  (shortTable_hitBeforeAtProb_right_mutual k).1

/-- Starting from position `2` on the short table (`cheburatorKernel 3`), Cheburator can fall off
the right edge `3` before `0` only on odd steps: the probability is `0` at step `2 * k` and
`(1 / 2) ^ (2 * k + 1)` at step `2 * k + 1`. -/
theorem shortTable_hitBeforeAtProb_right_two (k : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * k) = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 (2 * k + 1) =
      (1 / 2 : ℝ) ^ (2 * k + 1) :=
  (shortTable_hitBeforeAtProb_right_mutual k).2

private lemma shortTable_hitBeforeAtProb_left_mutual (k : ℕ) :
    ((cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * k) = 0 ∧
      (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * k + 1) =
        (1 / 2 : ℝ) ^ (2 * k + 1)) ∧
    ((cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * k + 1) = 0 ∧
      (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * k + 2) =
        (1 / 2 : ℝ) ^ (2 * k + 2)) := by
  obtain ⟨hL11, hL21, _, _, _, _, hrec1, hrec2⟩ := shortTable_hitBeforeAtProb_left_step
  induction k with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨hL21, ?_⟩⟩
    · exact (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem
        MeasurableSet.of_discrete (by decide)
    · simpa using hL11
    · rw [show 2 * 0 + 2 = 0 + 2 from rfl, hrec2 0, hL11]
      norm_num
  | succ k ih =>
    rcases ih with ⟨⟨_, ih1_odd⟩, ⟨ih2_odd, ih2_even⟩⟩
    have h1_even : (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * (k + 1)) = 0 := by
      rw [show 2 * (k + 1) = 2 * k + 2 from by omega, hrec1 (2 * k), ih2_odd, mul_zero]
    have h1_odd : (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * (k + 1) + 1) =
        (1 / 2 : ℝ) ^ (2 * (k + 1) + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, hrec1 (2 * k + 1), ih2_even]
      ring
    have h2_odd :
        (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * (k + 1) + 1) = 0 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by omega, hrec2 (2 * k + 1)]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) from by omega, h1_even, mul_zero]
    have h2_even : (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * (k + 1) + 2) =
        (1 / 2 : ℝ) ^ (2 * (k + 1) + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 from by omega, hrec2 (2 * k + 2)]
      rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 from by omega, h1_odd]
      ring
    exact ⟨⟨h1_even, h1_odd⟩, h2_odd, h2_even⟩

/-- Starting from position `1` on the short table (`cheburatorKernel 3`), Cheburator can fall off
the left edge `0` before `3` only on odd steps: the probability is `0` at step `2 * k` and
`(1 / 2) ^ (2 * k + 1)` at step `2 * k + 1`. -/
theorem shortTable_hitBeforeAtProb_left_one (k : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * k) = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 1 (2 * k + 1) =
      (1 / 2 : ℝ) ^ (2 * k + 1) :=
  (shortTable_hitBeforeAtProb_left_mutual k).1

/-- Starting from position `2` on the short table (`cheburatorKernel 3`), Cheburator can fall off
the left edge `0` before `3` only on even steps: the probability is `0` at step `2 * k + 1` and
`(1 / 2) ^ (2 * k + 2)` at step `2 * k + 2`. -/
theorem shortTable_hitBeforeAtProb_left_two (k : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * k + 1) = 0 ∧
    (cheburatorKernel 3).hitBeforeAtProb {0} {Fin.last 3} 2 (2 * k + 2) =
      (1 / 2 : ℝ) ^ (2 * k + 2) :=
  (shortTable_hitBeforeAtProb_left_mutual k).2

/-- Starting from either interior position `x ∈ {1, 2}` on the short table (`cheburatorKernel 3`),
the probability of falling off either edge `{0, Fin.last 3}` on step `n + 1` equals
`(1 / 2) ^ (n + 1)`. -/
theorem shortTable_hitBeforeAtProb_any_step {x : Fin 4} (hx : x ∈ ({1, 2} : Set (Fin 4)))
    (n : ℕ) :
    (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
  induction n generalizing x with
  | zero =>
    rcases hx with rfl | rfl
    · rw [shortTable_hitBeforeAtProb_one_succ (by decide),
        (cheburatorKernel 3).hitBeforeAtProb_zero_of_mem MeasurableSet.of_discrete (Or.inl rfl),
        (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide)]
      norm_num
    · rw [shortTable_hitBeforeAtProb_two_succ (by decide),
        (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide),
        (cheburatorKernel 3).hitBeforeAtProb_zero_of_mem MeasurableSet.of_discrete (Or.inr rfl)]
      norm_num
  | succ n ih =>
    rcases hx with rfl | rfl
    · rw [shortTable_hitBeforeAtProb_one_succ (by decide),
        (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
          MeasurableSet.of_discrete MeasurableSet.empty
          (Or.inl (Or.inl rfl) : (0 : Fin 4) ∈ ({0, Fin.last 3} : Set (Fin 4)) ∪ ∅) n,
        ih (Or.inr rfl)]
      ring
    · rw [shortTable_hitBeforeAtProb_two_succ (by decide),
        (cheburatorKernel 3).hitBeforeAtProb_succ_of_mem_union
          MeasurableSet.of_discrete MeasurableSet.empty
          (Or.inl (Or.inr rfl) : (3 : Fin 4) ∈ ({0, Fin.last 3} : Set (Fin 4)) ∪ ∅) n,
        ih (Or.inl rfl)]
      ring

/-! ### Section 2: Direct Infinite Series Identities and Comparison -/

private lemma tsum_half_pow_eq_two :
    (∑' n : ℕ, (1 / 2 : ℝ) ^ n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma tsum_nat_succ_mul_half_pow :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 2 := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
  change (∑' n : ℕ, a n) = 2
  have ha_le : ∀ n : ℕ, a n ≤ (3 / 4 : ℝ) ^ n := fun n ↦ by
    have hbern : 1 + (n : ℝ) * (1 / 2 : ℝ) ≤ (1 + 1 / 2 : ℝ) ^ n :=
      one_add_mul_le_pow (by norm_num) n
    have hnat : ((n + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
      push_cast
      nlinarith
    calc a n
        = ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := rfl
      _ ≤ (2 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
      _ = ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = (3 / 4 : ℝ) ^ n := by norm_num
  have ha_sum : Summable a :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) ha_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hgeom_sum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)
  have hstep : ∀ n : ℕ, a (n + 1) = (1 / 2 : ℝ) * a n + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
    fun n ↦ by
      dsimp only [a]
      push_cast
      ring
  have htail : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
    simp_rw [pow_succ', tsum_mul_left, tsum_half_pow_eq_two]
    norm_num
  have htsum_eq : (∑' n : ℕ, a n) =
      1 / 2 + ((1 / 2 : ℝ) * (∑' n : ℕ, a n) + (1 / 2 : ℝ) * 1) := by
    calc (∑' n : ℕ, a n)
        = a 0 + ∑' n : ℕ, a (n + 1) := ha_sum.tsum_eq_zero_add
      _ = 1 / 2 + ∑' n : ℕ, ((1 / 2 : ℝ) * a n + (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
          have ha0 : a 0 = 1 / 2 := by simp [a]
          rw [ha0]
          simp_rw [hstep]
      _ = 1 / 2 + ((1 / 2 : ℝ) * (∑' n : ℕ, a n) +
            (1 / 2 : ℝ) * (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1))) := by
          rw [Summable.tsum_add (Summable.mul_left _ ha_sum) (Summable.mul_left _ hgeom_sum),
            tsum_mul_left, tsum_mul_left]
      _ = 1 / 2 + ((1 / 2 : ℝ) * (∑' n : ℕ, a n) + (1 / 2 : ℝ) * 1) := by
          rw [htail]
  linarith

private lemma hitBeforeAtEvent_empty_right_iff {S : Type*} (A : Set S) (n : ℕ) (ω : ℕ → S) :
    ω ∈ hitBeforeAtEvent A ∅ n ↔
      hittingAfter (fun k w ↦ w k) A 0 ω = (n : WithTop ℕ) := by
  rw [hitBeforeAtEvent_def, Set.mem_ofPred_eq, Set.union_empty]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  have hmem := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → S) ↦ w k)
    (s := A) (n := 0) (ω := ω) (by simp [h])
  rwa [h] at hmem

/-- **Series representation of finite mean entrance times:** whenever `κ.meanSetHittingTime A x` is
finite (`≠ ⊤`) for a measurable target set `A`, its real value equals the first-moment series
`∑' n : ℕ, (n : ℝ) * κ.hitBeforeAtProb A ∅ x n`. -/
theorem toReal_meanSetHittingTime_eq_tsum_hitBeforeAtProb {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) {x : S} (hfin : κ.meanSetHittingTime A x ≠ ⊤) :
    (κ.meanSetHittingTime A x).toReal = ∑' n : ℕ, (n : ℝ) * κ.hitBeforeAtProb A ∅ x n := by
  let P := markovChainLaw (Measure.dirac x) κ
  let τ : (ℕ → S) → WithTop ℕ := hittingAfter (fun k w ↦ w k) A 0
  have hae_ne : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := by
    rw [ae_iff]
    have hprob := κ.hittingAfter_ne_top_of_meanSetHittingTime_ne_top hA hfin
    rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hA 0)] at hprob
    exact hprob
  have hae_eq : ∀ᵐ ω ∂P, ENat.toENNReal (τ ω) =
      ∑' n : ℕ, (hitBeforeAtEvent A ∅ n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω := by
    filter_upwards [hae_ne] with ω hω
    induction hτ : τ ω using WithTop.recTopCoe with
    | top => exact absurd hτ hω
    | coe m =>
      have hterm : ∀ n : ℕ,
          (hitBeforeAtEvent A ∅ n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω =
            if n = m then (m : ℝ≥0∞) else 0 := fun n ↦ by
        by_cases hnm : n = m
        · subst hnm
          have hmem : ω ∈ hitBeforeAtEvent A ∅ n :=
            (hitBeforeAtEvent_empty_right_iff A n ω).mpr hτ
          rw [Set.indicator_of_mem hmem]
          simp
        · have hnot : ω ∉ hitBeforeAtEvent A ∅ n := by
            rw [hitBeforeAtEvent_empty_right_iff]
            change τ ω ≠ (n : WithTop ℕ)
            rw [hτ]
            exact fun h ↦ hnm (WithTop.coe_inj.mp h).symm
          rw [Set.indicator_of_notMem hnot]
          simp [hnm]
      simp_rw [hterm, tsum_ite_eq]
      exact ENat.toENNReal_coe m
  have hmeas : ∀ n : ℕ, Measurable
      ((hitBeforeAtEvent A ∅ n).indicator (fun _ ↦ (n : ℝ≥0∞))) := fun n ↦
    measurable_const.indicator (measurableSet_hitBeforeAtEvent hA MeasurableSet.empty n)
  have henn : κ.meanSetHittingTime A x =
      ∑' n : ℕ, (n : ℝ≥0∞) * P (hitBeforeAtEvent A ∅ n) := by
    rw [κ.meanSetHittingTime_def]
    calc ∫⁻ ω, ENat.toENNReal (τ ω) ∂P
        = ∫⁻ ω, ∑' n : ℕ, (hitBeforeAtEvent A ∅ n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω ∂P :=
          lintegral_congr_ae hae_eq
      _ = ∑' n : ℕ, ∫⁻ ω, (hitBeforeAtEvent A ∅ n).indicator (fun _ ↦ (n : ℝ≥0∞)) ω ∂P :=
          lintegral_tsum fun n ↦ (hmeas n).aemeasurable
      _ = ∑' n : ℕ, (n : ℝ≥0∞) * P (hitBeforeAtEvent A ∅ n) := by
          refine tsum_congr fun n ↦ ?_
          exact lintegral_indicator_const
            (measurableSet_hitBeforeAtEvent hA MeasurableSet.empty n) n
  have hne_top : ∀ n : ℕ, (n : ℝ≥0∞) * P (hitBeforeAtEvent A ∅ n) ≠ ⊤ := fun n ↦
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ne_top P _)
  rw [henn, ENNReal.tsum_toReal_eq hne_top]
  refine tsum_congr fun n ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Kernel.hitBeforeAtProb_def, measureReal_def]

/-- Direct-counting geometric series for starting at position `1` on the short table:
`∑' k : ℕ, (1 / 2) ^ (2 * k + 2) = 1 / 3`, and the timed right-exit series
`∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 n` agrees with
`(cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 1`. -/
theorem directCount_rightFallProb_one_tsum :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2)) = 1 / 3 ∧
    (∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 n) =
      (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 1 := by
  constructor
  · have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      rw [pow_add, pow_mul]
      norm_num
      ring
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have hgf := (cheburatorKernel 3).hitBeforeGenFun_one_eq_hitBeforeProb
      MeasurableSet.of_discrete MeasurableSet.of_discrete
      (Set.disjoint_singleton.mpr (by decide : Fin.last 3 ≠ 0)) 1
    simpa [Kernel.hitBeforeGenFun_def] using hgf

/-- Direct evaluation of the timed right-exit series from position `1` on the short table:
summing `(cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 n` over `n : ℕ` yields `1 / 3`. -/
theorem shortTable_tsum_rightFallProb_one :
    (∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 n) = 1 / 3 := by
  let f : ℕ → ℝ := fun n ↦ (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 1 n
  change (∑' n : ℕ, f n) = 1 / 3
  have hf_le : ∀ n : ℕ, f n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases k with _ | k
      · dsimp [f]
        rw [(cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem
          MeasurableSet.of_discrete (by decide)]
        norm_num
      · have h := (shortTable_hitBeforeAtProb_right_one k).2
        rw [show Fin.last 3 = (3 : Fin 4) from rfl] at h
        dsimp [f]
        rw [show (k + 1) + (k + 1) = 2 * k + 2 from by omega]
        exact h.le
    · have h := (shortTable_hitBeforeAtProb_right_one k).1
      rw [show Fin.last 3 = (3 : Fin 4) from rfl] at h
      dsimp [f]
      rw [h]
      positivity
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le
      (fun n ↦ (cheburatorKernel 3).hitBeforeAtProb_nonneg {Fin.last 3} {0} 1 n)
      hf_le (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have heven_sum : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  have hodd_sum : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  rw [← tsum_even_add_odd heven_sum hodd_sum]
  have hodd_zero : ∀ k : ℕ, f (2 * k + 1) = 0 := fun k ↦
    (shortTable_hitBeforeAtProb_right_one k).1
  have hodd : (∑' k : ℕ, f (2 * k + 1)) = 0 := by
    simp_rw [hodd_zero, tsum_zero]
  have heven : (∑' k : ℕ, f (2 * k)) = ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 2) := by
    rw [heven_sum.tsum_eq_zero_add]
    have hf0 : f (2 * 0) = 0 :=
      (cheburatorKernel 3).hitBeforeAtProb_zero_of_notMem MeasurableSet.of_discrete (by decide)
    rw [hf0, zero_add]
    refine tsum_congr fun k ↦ ?_
    dsimp [f]
    rw [show 2 * (k + 1) = 2 * k + 2 from by omega]
    exact (shortTable_hitBeforeAtProb_right_one k).2
  rw [hodd, add_zero, heven]
  exact directCount_rightFallProb_one_tsum.1

/-- Direct-counting geometric series for starting at position `2` on the short table:
`∑' k : ℕ, (1 / 2) ^ (2 * k + 1) = 2 / 3`, and the timed right-exit series
`∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 n` agrees with
`(cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 2`. -/
theorem directCount_rightFallProb_two_tsum :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1)) = 2 / 3 ∧
    (∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 n) =
      (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 2 := by
  constructor
  · have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      rw [pow_add, pow_mul]
      norm_num
      ring
    simp_rw [hterm, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have hgf := (cheburatorKernel 3).hitBeforeGenFun_one_eq_hitBeforeProb
      MeasurableSet.of_discrete MeasurableSet.of_discrete
      (Set.disjoint_singleton.mpr (by decide : Fin.last 3 ≠ 0)) 2
    simpa [Kernel.hitBeforeGenFun_def] using hgf

/-- Direct evaluation of the timed right-exit series from position `2` on the short table:
summing `(cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 n` over `n : ℕ` yields `2 / 3`. -/
theorem shortTable_tsum_rightFallProb_two :
    (∑' n : ℕ, (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 n) = 2 / 3 := by
  let f : ℕ → ℝ := fun n ↦ (cheburatorKernel 3).hitBeforeAtProb {Fin.last 3} {0} 2 n
  change (∑' n : ℕ, f n) = 2 / 3
  have hf_le : ∀ n : ℕ, f n ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := (shortTable_hitBeforeAtProb_right_two k).1
      rw [show Fin.last 3 = (3 : Fin 4) from rfl] at h
      dsimp [f]
      rw [show k + k = 2 * k from by omega, h]
      positivity
    · have h := (shortTable_hitBeforeAtProb_right_two k).2
      rw [show Fin.last 3 = (3 : Fin 4) from rfl] at h
      exact h.le
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le
      (fun n ↦ (cheburatorKernel 3).hitBeforeAtProb_nonneg {Fin.last 3} {0} 2 n)
      hf_le (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have heven_sum : Summable (fun k : ℕ ↦ f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  have hodd_sum : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h ↦ by omega)
  rw [← tsum_even_add_odd heven_sum hodd_sum]
  have heven_zero : ∀ k : ℕ, f (2 * k) = 0 := fun k ↦
    (shortTable_hitBeforeAtProb_right_two k).1
  have heven : (∑' k : ℕ, f (2 * k)) = 0 := by
    simp_rw [heven_zero, tsum_zero]
  have hodd : (∑' k : ℕ, f (2 * k + 1)) = ∑' k : ℕ, (1 / 2 : ℝ) ^ (2 * k + 1) :=
    tsum_congr fun k ↦ (shortTable_hitBeforeAtProb_right_two k).2
  rw [heven, zero_add, hodd]
  exact directCount_rightFallProb_two_tsum.1

/-- Direct evaluation of the expected-step series from either interior position `x ∈ {1, 2}` on
the short table: `∑' n : ℕ, (n : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x n`
equals `2`. -/
theorem shortTable_tsum_expectedSteps_eq_two {x : Fin 4} (hx : x ∈ ({1, 2} : Set (Fin 4))) :
    (∑' n : ℕ, (n : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x n) = 2 := by
  let g : ℕ → ℝ := fun n ↦ (n : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x n
  change (∑' n : ℕ, g n) = 2
  have hg_succ : ∀ n : ℕ, g (n + 1) = ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    dsimp only [g]
    rw [shortTable_hitBeforeAtProb_any_step hx n]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    simp_rw [hg_succ]
    have ha_le : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ (3 / 4 : ℝ) ^ n :=
      fun n ↦ by
        have hbern : 1 + (n : ℝ) * (1 / 2 : ℝ) ≤ (1 + 1 / 2 : ℝ) ^ n :=
          one_add_mul_le_pow (by norm_num) n
        have hnat : ((n + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ n := by
          push_cast
          nlinarith
        calc ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
            ≤ (2 * (3 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
          _ = ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = (3 / 4 : ℝ) ^ n := by norm_num
    exact Summable.of_nonneg_of_le (fun n ↦ by positivity) ha_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [hg_sum.tsum_eq_zero_add]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, zero_add]
  simp_rw [hg_succ]
  exact tsum_nat_succ_mul_half_pow

/-- Direct-counting expected-step series identity on the short table:
`∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1) = 2`, and for every `x ∈ {1, 2}`,
`∑' n : ℕ, (n : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x n` equals
`((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} x).toReal` (both equal to `2`). -/
theorem directCount_expectedSteps_tsum :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) = 2 ∧
    ∀ x ∈ ({1, 2} : Set (Fin 4)),
      (∑' n : ℕ, (n : ℝ) * (cheburatorKernel 3).hitBeforeAtProb {0, Fin.last 3} ∅ x n) =
        ((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} x).toReal := by
  refine ⟨tsum_nat_succ_mul_half_pow, fun x hx ↦ ?_⟩
  have hfin : (cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} x ≠ ⊤ := by
    intro htop
    rcases hx with rfl | rfl
    · have h := shortTable_expectedSteps_one
      rw [htop, ENNReal.toReal_top] at h
      norm_num at h
    · have h := shortTable_expectedSteps_two
      rw [htop, ENNReal.toReal_top] at h
      norm_num at h
  exact (toReal_meanSetHittingTime_eq_tsum_hitBeforeAtProb (cheburatorKernel 3)
    MeasurableSet.of_discrete hfin).symm

/-! ### Section 3: Resetting / Renewal Thought Experiment -/

private def resetCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])

@[simp]
private lemma resetCoinPMF_apply (b : Bool) : resetCoinPMF b = (2⁻¹ : ℝ≥0∞) := by
  simp [resetCoinPMF]

private lemma resetCoinPMF_toMeasure_eq_bernoulli :
    resetCoinPMF.toMeasure =
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), resetCoinPMF_apply]
  refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr two_ne_zero)
    (measure_ne_top _ _)).mp ?_
  rw [← measureReal_def]
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by decide) rfl]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by decide)]
    norm_num

private def resetStepTarget (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) (b : Bool) :
    Fin 2 × Bool :=
  if b then (resetPos (decide (s.1 = 1)), true) else (Fin.rev s.1, false)

/-- One-step transition probability mass function for the resetting Cheburator chain on
`Fin 2 × Bool`: from `(pos, fell)`, with probability `1 / 2` Cheburator steps to the other table
position `(Fin.rev pos, false)` without falling, and with probability `1 / 2` falls off the
corresponding edge (`decide (pos = 1)`) and is placed back on the table at
`(resetPos (decide (pos = 1)), true)`. -/
def cheburatorResetPMF (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) : PMF (Fin 2 × Bool) :=
  resetCoinPMF.map (resetStepTarget resetPos s)

/-- Homogeneous Markov transition kernel on `Fin 2 × Bool` for the resetting Cheburator chain
under an arbitrary table-reset policy `resetPos : Bool → Fin 2`. -/
@[expose]
def cheburatorResetKernel (resetPos : Bool → Fin 2) :
    ProbabilityTheory.Kernel (Fin 2 × Bool) (Fin 2 × Bool) :=
  ProbabilityTheory.Kernel.ofPMF (cheburatorResetPMF resetPos)

/-- `cheburatorResetKernel resetPos` is a Markov transition kernel on `Fin 2 × Bool`. -/
instance instIsMarkovKernelCheburatorResetKernel (resetPos : Bool → Fin 2) :
    ProbabilityTheory.IsMarkovKernel (cheburatorResetKernel resetPos) := by
  rw [cheburatorResetKernel]
  infer_instance

/-- Definitional expansion of `cheburatorResetKernel`. -/
theorem cheburatorResetKernel_def (resetPos : Bool → Fin 2) :
    cheburatorResetKernel resetPos =
      ProbabilityTheory.Kernel.ofPMF (cheburatorResetPMF resetPos) :=
  rfl

private lemma resetCoinPMF_map_toMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : Bool → α) :
    (resetCoinPMF.map f).toMeasure =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (f false) +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (f true) := by
  have hf : Measurable f := measurable_of_countable f
  have hcoin : resetCoinPMF.toMeasure =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac false +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac true := by
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    cases b <;> simp [resetCoinPMF_apply]
  rw [← PMF.toMeasure_map f resetCoinPMF hf, hcoin, Measure.map_add, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac (f := f) false, Measure.map_dirac (f := f) true]
  <;> first | exact hf.aemeasurable | exact hf

/-- From any left-edge state `(0, fell)`, `cheburatorResetKernel resetPos` transitions with
probability `1 / 2` to `(1, false)` (staying on the table) and with probability `1 / 2` to
`(resetPos false, true)` (falling off the left edge and resetting via `resetPos false`). -/
theorem cheburatorResetKernel_apply_left (resetPos : Bool → Fin 2) (fell : Bool) :
    cheburatorResetKernel resetPos (0, fell) =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (1, false) +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (resetPos false, true) := by
  rw [cheburatorResetKernel_def, Kernel.ofPMF_apply, cheburatorResetPMF,
    resetCoinPMF_map_toMeasure]
  rfl

/-- From any right-edge state `(1, fell)`, `cheburatorResetKernel resetPos` transitions with
probability `1 / 2` to `(0, false)` (staying on the table) and with probability `1 / 2` to
`(resetPos true, true)` (falling off the right edge and resetting via `resetPos true`). -/
theorem cheburatorResetKernel_apply_right (resetPos : Bool → Fin 2) (fell : Bool) :
    cheburatorResetKernel resetPos (1, fell) =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (0, false) +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (resetPos true, true) := by
  rw [cheburatorResetKernel_def, Kernel.ofPMF_apply, cheburatorResetPMF,
    resetCoinPMF_map_toMeasure]
  rfl

private lemma cheburatorResetPMF_map_snd (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) :
    (cheburatorResetPMF resetPos s).map Prod.snd = resetCoinPMF := by
  rw [cheburatorResetPMF, PMF.map_comp]
  have hcomp : Prod.snd ∘ resetStepTarget resetPos s = id :=
    funext fun b ↦ by cases b <;> rfl
  rw [hcomp, PMF.map_id]

private lemma cheburatorResetKernel_preimage_snd (resetPos : Bool → Fin 2) (s : Fin 2 × Bool)
    {C : Set Bool} (hC : MeasurableSet C) :
    cheburatorResetKernel resetPos s (Prod.snd ⁻¹' C) = resetCoinPMF.toMeasure C := by
  rw [← Measure.map_apply measurable_snd hC, cheburatorResetKernel_def, Kernel.ofPMF_apply,
    PMF.toMeasure_map Prod.snd _ measurable_snd, cheburatorResetPMF_map_snd]

private lemma resetChain_inter_eval_succ (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) (n : ℕ)
    {B : Set (ℕ → Fin 2 × Bool)} (hB : MeasurableSet[Filtration.piLE n] B) (C : Set Bool) :
    markovChainLaw (Measure.dirac s) (cheburatorResetKernel resetPos)
        (B ∩ (fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) ⁻¹' C) =
      markovChainLaw (Measure.dirac s) (cheburatorResetKernel resetPos) B *
        resetCoinPMF.toMeasure C := by
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hpre : ((fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) ⁻¹' C) =
      (fun ω : ℕ → Fin 2 × Bool ↦ ω (n + 1)) ⁻¹' (Prod.snd ⁻¹' C) := rfl
  rw [hpre, Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s)
    (cheburatorResetKernel resetPos) n hB (measurable_snd hC)]
  have hconst : ∀ u : Fin 2 × Bool,
      cheburatorResetKernel resetPos u (Prod.snd ⁻¹' C) = resetCoinPMF.toMeasure C :=
    fun u ↦ cheburatorResetKernel_preimage_snd resetPos u hC
  simp_rw [hconst, setLIntegral_const, mul_comm]

private lemma resetChain_eval_succ (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) (n : ℕ)
    (C : Set Bool) :
    markovChainLaw (Measure.dirac s) (cheburatorResetKernel resetPos)
        ((fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) ⁻¹' C) =
      resetCoinPMF.toMeasure C := by
  have huniv := resetChain_inter_eval_succ resetPos s n (B := Set.univ) MeasurableSet.univ C
  rw [Set.univ_inter, measure_univ, one_mul] at huniv
  exact huniv

private lemma resetChain_iInter_eval_succ (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) :
    ∀ (k : ℕ) (S : Finset ℕ) (_hS : ∀ i ∈ S, i < k) (sets : ℕ → Set Bool),
      markovChainLaw (Measure.dirac s) (cheburatorResetKernel resetPos)
          (⋂ i ∈ S, (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' sets i) =
        ∏ i ∈ S, resetCoinPMF.toMeasure (sets i)
  | 0, S, hS, sets => by
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero i (hS i hi)
    subst hSe
    simp
  | k + 1, S, hS, sets => by
    by_cases hk : k ∈ S
    · let S' : Finset ℕ := S.erase k
      have hS' : ∀ i ∈ S', i < k := fun i hi ↦ by
        have hmem := Finset.mem_erase.mp hi
        have hlt := hS i hmem.2
        omega
      let B : Set (ℕ → Fin 2 × Bool) :=
        ⋂ i ∈ S', (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' sets i
      have hB : MeasurableSet[Filtration.piLE k] B := by
        refine MeasurableSet.biInter S'.countable_toSet fun i hi ↦ ?_
        have hle : i + 1 ≤ k := hS' i hi
        have hcoord : Measurable[Filtration.piLE k] (fun ω : ℕ → Fin 2 × Bool ↦ ω (i + 1)) :=
          (Filtration.adapted_piLE (i + 1)).mono (Filtration.piLE.mono hle) le_rfl
        exact (measurable_snd.comp hcoord) MeasurableSet.of_discrete
      have hinter : (⋂ i ∈ S, (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' sets i) =
          B ∩ (fun ω : ℕ → Fin 2 × Bool ↦ (ω (k + 1)).2) ⁻¹' sets k := by
        ext ω
        simp only [B, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · intro h
          exact ⟨fun i hi ↦ h i (Finset.erase_subset k S hi), h k hk⟩
        · rintro ⟨h1, h2⟩ i hi
          by_cases hik : i = k
          · subst hik; exact h2
          · exact h1 i (Finset.mem_erase.mpr ⟨hik, hi⟩)
      rw [hinter, resetChain_inter_eval_succ resetPos s k hB (sets k),
        resetChain_iInter_eval_succ resetPos s k S' hS' sets,
        ← Finset.prod_erase_mul S (fun i ↦ resetCoinPMF.toMeasure (sets i)) hk]
    · have hS' : ∀ i ∈ S, i < k := fun i hi ↦ by
        have hlt := hS i hi
        have hne : i ≠ k := fun heq ↦ hk (heq ▸ hi)
        omega
      exact resetChain_iInter_eval_succ resetPos s k S hS' sets

/-- For any reset rule `resetPos : Bool → Fin 2`, any initial state `s : Fin 2 × Bool`, and any
step `n : ℕ`, the probability of falling off the table on step `n + 1` (`(ω (n + 1)).2 = true`)
equals `2⁻¹`. -/
theorem cheburatorResetKernel_fall_prob_step (resetPos : Bool → Fin 2) (s : Fin 2 × Bool)
    (n : ℕ) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos) {ω | (ω (n + 1)).2 = true} = (2⁻¹ : ℝ≥0∞) := by
  have hev : {ω : ℕ → Fin 2 × Bool | (ω (n + 1)).2 = true} =
      (fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) ⁻¹' ({true} : Set Bool) := rfl
  rw [hev, resetChain_eval_succ resetPos s n {true},
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), resetCoinPMF_apply]

/-- For any reset rule `resetPos : Bool → Fin 2`, any initial state `s : Fin 2 × Bool`, and any
step `n : ℕ`, the fall indicator `ω ↦ (ω (n + 1)).2` has law `Bernoulli(1 / 2)`. -/
theorem cheburatorResetKernel_fall_hasLaw (resetPos : Bool → Fin 2) (s : Fin 2 × Bool)
    (n : ℕ) :
    ProbabilityTheory.HasLaw (fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos)) := by
  have hmeas : Measurable (fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) :=
    measurable_snd.comp (measurable_pi_apply (n + 1))
  refine ⟨hmeas.aemeasurable, ?_⟩
  ext C hC
  rw [Measure.map_apply hmeas hC, resetChain_eval_succ resetPos s n C,
    resetCoinPMF_toMeasure_eq_bernoulli]

/-- For any reset rule `resetPos : Bool → Fin 2` and any initial state `s : Fin 2 × Bool`, the
sequence of fall indicators `fun n ω ↦ (ω (n + 1)).2` is mutually independent (`iIndepFun`). -/
theorem cheburatorResetKernel_fall_iIndepFun (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) :
    ProbabilityTheory.iIndepFun (fun n (ω : ℕ → Fin 2 × Bool) ↦ (ω (n + 1)).2)
      (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos)) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let k : ℕ := S.sup id + 1
  have hS : ∀ i ∈ S, i < k := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [resetChain_iInter_eval_succ resetPos s k S hS sets]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (resetChain_eval_succ resetPos s i (sets i)).symm

private lemma cheburatorResetKernel_firstFall_gt_all (resetPos : Bool → Fin 2)
    (s : Fin 2 × Bool) (k : ℕ) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos)
        {ω | (k : WithTop ℕ) < hittingAfter (fun j (w : ℕ → Fin 2 × Bool) ↦ w j)
          {u : Fin 2 × Bool | u.2 = true} 1 ω} =
      (2⁻¹ : ℝ≥0∞) ^ k := by
  let F : Set (Fin 2 × Bool) := {u : Fin 2 × Bool | u.2 = true}
  cases k with
  | zero =>
    have huniv : {ω : ℕ → Fin 2 × Bool |
        ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun j w ↦ w j) F 1 ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Nat.cast_zero]
      exact lt_of_lt_of_le (by decide : (0 : WithTop ℕ) < 1) (le_hittingAfter ω)
    rw [huniv, measure_univ, pow_zero]
  | succ n =>
    have hev : {ω : ℕ → Fin 2 × Bool |
        ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun j w ↦ w j) F 1 ω} =
        ⋂ i ∈ Finset.range (n + 1),
          (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' ({false} : Set Bool) := by
      ext ω
      rw [Set.mem_ofPred_eq, ← not_le]
      change ¬ hittingAfter (fun j w ↦ w j) F 1 ω ≤ WithTop.some (n + 1) ↔
        ω ∈ ⋂ i ∈ Finset.range (n + 1),
          (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' ({false} : Set Bool)
      rw [hittingAfter_le_iff (i := n + 1)]
      push Not
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h i hi
        have hmem := h (i + 1) ⟨by omega, by omega⟩
        change ¬ (ω (i + 1)).2 = true at hmem
        exact Bool.eq_false_iff.mpr hmem
      · intro h j ⟨hj1, hj2⟩
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hi : (ω (i + 1)).2 = false := h i (by omega)
        change ¬ (ω (i + 1)).2 = true
        simp [hi]
    rw [hev, resetChain_iInter_eval_succ resetPos s (n + 1) (Finset.range (n + 1))
      (fun _ hi ↦ Finset.mem_range.mp hi)]
    have hfalse : resetCoinPMF.toMeasure ({false} : Set Bool) = (2⁻¹ : ℝ≥0∞) := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), resetCoinPMF_apply]
    simp [hfalse]

/-- For any reset rule `resetPos : Bool → Fin 2`, any initial state `s : Fin 2 × Bool`, and any
`n : ℕ`, the tail probability that the first fall occurs strictly after step `n + 1` equals
`(2⁻¹) ^ (n + 1)`. -/
theorem cheburatorResetKernel_firstFall_tail_prob (resetPos : Bool → Fin 2)
    (s : Fin 2 × Bool) (n : ℕ) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos)
        {ω | ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun k (w : ℕ → Fin 2 × Bool) ↦ w k)
          {u : Fin 2 × Bool | u.2 = true} 1 ω} =
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) :=
  cheburatorResetKernel_firstFall_gt_all resetPos s (n + 1)

/-- For any reset rule `resetPos : Bool → Fin 2`, any initial state `s : Fin 2 × Bool`, and any
`n : ℕ`, the point probability that the first fall occurs at exact step `n + 1` equals
`(2⁻¹) ^ (n + 1)`. -/
theorem cheburatorResetKernel_firstFall_point_prob (resetPos : Bool → Fin 2)
    (s : Fin 2 × Bool) (n : ℕ) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (cheburatorResetKernel resetPos)
        {ω | hittingAfter (fun k (w : ℕ → Fin 2 × Bool) ↦ w k)
          {u : Fin 2 × Bool | u.2 = true} 1 ω = ((n + 1 : ℕ) : WithTop ℕ)} =
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
  let F : Set (Fin 2 × Bool) := {u : Fin 2 × Bool | u.2 = true}
  let B : Set (ℕ → Fin 2 × Bool) :=
    ⋂ i ∈ Finset.range n, (fun ω : ℕ → Fin 2 × Bool ↦ (ω (i + 1)).2) ⁻¹' ({false} : Set Bool)
  have hB : MeasurableSet[Filtration.piLE n] B := by
    refine MeasurableSet.biInter (Finset.range n).countable_toSet fun i hi ↦ ?_
    have hle : i + 1 ≤ n := Finset.mem_range.mp hi
    have hcoord : Measurable[Filtration.piLE n] (fun ω : ℕ → Fin 2 × Bool ↦ ω (i + 1)) :=
      (Filtration.adapted_piLE (i + 1)).mono (Filtration.piLE.mono hle) le_rfl
    exact (measurable_snd.comp hcoord) MeasurableSet.of_discrete
  have hev : {ω : ℕ → Fin 2 × Bool |
      hittingAfter (fun k w ↦ w k) F 1 ω = ((n + 1 : ℕ) : WithTop ℕ)} =
      B ∩ (fun ω : ℕ → Fin 2 × Bool ↦ (ω (n + 1)).2) ⁻¹' ({true} : Set Bool) := by
    ext ω
    simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hhit
      have hmem : ω (n + 1) ∈ F := by
        have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → Fin 2 × Bool) ↦ w k)
          (s := F) (n := 1) (ω := ω) (by simp [hhit])
        rwa [hhit] at hm
      refine ⟨fun i hi ↦ ?_, hmem⟩
      by_contra hne
      have hti : ω (i + 1) ∈ F := by
        change (ω (i + 1)).2 = true
        cases h : (ω (i + 1)).2 <;> simp_all
      have hle : hittingAfter (fun k w ↦ w k) F 1 ω ≤ WithTop.some (i + 1) :=
        hittingAfter_le_of_mem (by omega) hti
      have hhit' : hittingAfter (fun k w ↦ w k) F 1 ω = WithTop.some (n + 1) := hhit
      rw [hhit', WithTop.coe_le_coe] at hle
      omega
    · rintro ⟨havoid, hfall⟩
      have hle : hittingAfter (fun k w ↦ w k) F 1 ω ≤ WithTop.some (n + 1) :=
        hittingAfter_le_of_mem (by omega) hfall
      refine le_antisymm hle ?_
      by_contra! hlt
      induction h : hittingAfter (fun k w ↦ w k) F 1 ω using WithTop.recTopCoe with
      | top => rw [h] at hlt; exact not_top_lt hlt
      | coe m =>
        have hlt' : WithTop.some m < WithTop.some (n + 1) := h ▸ hlt
        have hmn : m < n + 1 := WithTop.coe_lt_coe.mp hlt'
        have hm1 : WithTop.some 1 ≤ hittingAfter (fun k w ↦ w k) F 1 ω := le_hittingAfter ω
        rw [h, WithTop.coe_le_coe] at hm1
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hmem : ω (i + 1) ∈ F := by
          have hm := hittingAfter_mem_set_of_ne_top (u := fun k (w : ℕ → Fin 2 × Bool) ↦ w k)
            (s := F) (n := 1) (ω := ω) (by simp [h])
          rwa [h] at hm
        have hfalse := havoid i (by omega)
        change (ω (i + 1)).2 = true at hmem
        simp [hfalse] at hmem
  rw [hev, resetChain_inter_eval_succ resetPos s n hB {true},
    resetChain_iInter_eval_succ resetPos s n (Finset.range n)
      (fun _ hi ↦ Finset.mem_range.mp hi)]
  have hfalse : resetCoinPMF.toMeasure ({false} : Set Bool) = (2⁻¹ : ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), resetCoinPMF_apply]
  have htrue : resetCoinPMF.toMeasure ({true} : Set Bool) = (2⁻¹ : ℝ≥0∞) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), resetCoinPMF_apply]
  rw [htrue, Finset.prod_const, Finset.card_range, hfalse, ← pow_succ]

/-- For any reset rule `resetPos : Bool → Fin 2` and any initial state `s : Fin 2 × Bool`, the
expected number of steps until the first fall equals `2` (in both `ℝ≥0∞` and `ℝ`). -/
theorem cheburatorResetKernel_firstFall_mean (resetPos : Bool → Fin 2) (s : Fin 2 × Bool) :
    let P := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
      (cheburatorResetKernel resetPos)
    let fallTime := hittingAfter (fun k (w : ℕ → Fin 2 × Bool) ↦ w k)
      {u : Fin 2 × Bool | u.2 = true} 1
    (∫⁻ ω, ENat.toENNReal (fallTime ω) ∂P) = 2 ∧
    (∫⁻ ω, ENat.toENNReal (fallTime ω) ∂P).toReal = 2 := by
  intro P fallTime
  have hτ : Measurable fallTime :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1)
      MeasurableSet.of_discrete).measurable'
  have henn : (∫⁻ ω, ENat.toENNReal (fallTime ω) ∂P) = 2 := by
    rw [lintegral_toENNReal_eq_tsum_measure_gt P hτ]
    have htsum : (∑' k : ℕ, P {ω | (k : WithTop ℕ) < fallTime ω}) =
        ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
      tsum_congr fun k ↦ cheburatorResetKernel_firstFall_gt_all resetPos s k
    rw [htsum, ENNReal.tsum_geometric (2⁻¹ : ℝ≥0∞)]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
        ENNReal.inv_two_add_inv_two.symm
    rw [hsub, inv_inv]
  refine ⟨henn, ?_⟩
  rw [henn]
  norm_num

/-- **Renewal thought experiment theorem:** for any table-reset policy `resetPos : Bool → Fin 2`
and any initial state `s : Fin 2 × Bool`, the resetting chain `cheburatorResetKernel resetPos`
falls off the table on every step `n + 1` with probability `2⁻¹`, its sequence of fall indicators
`fun n ω ↦ (ω (n + 1)).2` is i.i.d. `Bernoulli(1 / 2)`, and the first fall time has geometric
`(2⁻¹) ^ (n + 1)` tail and point probabilities and mean `2`. -/
theorem cheburatorResetKernel_fall_prob_every_step (resetPos : Bool → Fin 2)
    (s : Fin 2 × Bool) :
    let P := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
      (cheburatorResetKernel resetPos)
    let fallTime := hittingAfter (fun k (ω : ℕ → Fin 2 × Bool) ↦ ω k)
      {u : Fin 2 × Bool | u.2 = true} 1
    (∀ n : ℕ, P {ω | (ω (n + 1)).2 = true} = (2⁻¹ : ℝ≥0∞)) ∧
    (∀ n : ℕ, ProbabilityTheory.HasLaw (fun ω ↦ (ω (n + 1)).2)
      (ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) P) ∧
    ProbabilityTheory.iIndepFun (fun n (ω : ℕ → Fin 2 × Bool) ↦ (ω (n + 1)).2) P ∧
    (∀ n : ℕ, P {ω | ((n + 1 : ℕ) : WithTop ℕ) < fallTime ω} = (2⁻¹ : ℝ≥0∞) ^ (n + 1)) ∧
    (∀ n : ℕ, P {ω | fallTime ω = ((n + 1 : ℕ) : WithTop ℕ)} = (2⁻¹ : ℝ≥0∞) ^ (n + 1)) ∧
    (∫⁻ ω, ENat.toENNReal (fallTime ω) ∂P) = 2 := by
  refine ⟨fun n ↦ cheburatorResetKernel_fall_prob_step resetPos s n,
    fun n ↦ cheburatorResetKernel_fall_hasLaw resetPos s n,
    cheburatorResetKernel_fall_iIndepFun resetPos s,
    fun n ↦ cheburatorResetKernel_firstFall_tail_prob resetPos s n,
    fun n ↦ cheburatorResetKernel_firstFall_point_prob resetPos s n,
    (cheburatorResetKernel_firstFall_mean resetPos s).1⟩

/-- Concrete instantiation of the resetting chain for the fixed-left reset rule (`fun _ ↦ 0`),
verifying that from `(0, false)` the one-step transition puts mass `2⁻¹` on `(1, false)` and
`(0, true)`, each step falls with probability `2⁻¹`, and the expected first fall time is `2`. -/
theorem cheburatorResetKernel_fixedLeft_witness :
    let resetLeft : Bool → Fin 2 := fun _ ↦ 0
    let P := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac ((0 : Fin 2), false))
      (cheburatorResetKernel resetLeft)
    cheburatorResetKernel resetLeft (0, false) =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (1, false) +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (0, true) ∧
    (∀ n : ℕ, P {ω | (ω (n + 1)).2 = true} = (2⁻¹ : ℝ≥0∞)) ∧
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k (ω : ℕ → Fin 2 × Bool) ↦ ω k)
      {u : Fin 2 × Bool | u.2 = true} 1 ω) ∂P) = 2 := by
  intro resetLeft P
  obtain ⟨hstep, _, _, _, _, hmean⟩ :=
    cheburatorResetKernel_fall_prob_every_step resetLeft (0, false)
  exact ⟨cheburatorResetKernel_apply_left resetLeft false, hstep, hmean⟩

/-- Concrete instantiation of the resetting chain for the same-edge reset rule
(`fun b ↦ if b then 1 else 0`, placing Cheburator back at the edge from which he fell),
verifying that from `(1, false)` the one-step transition puts mass `2⁻¹` on `(0, false)` and
`(1, true)`, each step falls with probability `2⁻¹`, and the expected first fall time is `2`. -/
theorem cheburatorResetKernel_sameEdge_witness :
    let resetSame : Bool → Fin 2 := fun b ↦ if b then 1 else 0
    let P := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac ((1 : Fin 2), false))
      (cheburatorResetKernel resetSame)
    cheburatorResetKernel resetSame (1, false) =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (0, false) +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac (1, true) ∧
    (∀ n : ℕ, P {ω | (ω (n + 1)).2 = true} = (2⁻¹ : ℝ≥0∞)) ∧
    (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k (ω : ℕ → Fin 2 × Bool) ↦ ω k)
      {u : Fin 2 × Bool | u.2 = true} 1 ω) ∂P) = 2 := by
  intro resetSame P
  obtain ⟨hstep, _, _, _, _, hmean⟩ :=
    cheburatorResetKernel_fall_prob_every_step resetSame (1, false)
  exact ⟨cheburatorResetKernel_apply_right resetSame false, hstep, hmean⟩

end Papers.arxiv_1701_00827

end
