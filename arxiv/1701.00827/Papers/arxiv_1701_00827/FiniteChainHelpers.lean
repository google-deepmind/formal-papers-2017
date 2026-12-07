module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Gil, Anton Petrunin, "Walks on
   chains", arXiv:1701.00827 (v4), https://arxiv.org/abs/1701.00827v4. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
public import TauCeti.Probability.Kernel.PMF

import TauCeti.Probability.MarkovChain.FiniteEntrance

/-!
# Finite-State Markov Chain Helpers and Introductory Expectation Examples

This module provides the foundational discrete probability calculations and finite-state Markov
chain uniqueness theorems supporting the formalization of Gil and Petrunin's *Walks on chains*
(`arXiv:1701.00827v4`).

First, we formalize the two introductory expectation examples from the opening discussion: the
expected face value `7 / 2` of a uniform six-sided die and the divergence of the St. Petersburg
lottery expectation to `+∞` (both via partial sums in `ℝ` and as an infinite series in `ℝ≥0∞`).

Second, we connect finite `PMF`-induced transition kernels `Kernel.ofPMF` to finite sums for both
Bochner (`ℝ`-valued) and Lebesgue (`ℝ≥0∞`-valued) integrals, and define the expected number of
visits `meanVisitsBefore κ B A x` to a subset `B` strictly prior to hitting a target set `A`,
establishing its domination by `κ.meanSetHittingTime A x`, boundary vanishing on `A`, and
first-step transition equation outside `A`.

Third, we establish finite-state uniqueness theorems when a target set is accessible with positive
multi-step probability from every state: uniqueness of harmonic Dirichlet functions for
`κ.hitBeforeProb`, finiteness and uniqueness of solutions to the inhomogeneous Poisson equation
for `(κ.meanSetHittingTime A ·).toReal`, and finiteness and uniqueness for
`(meanVisitsBefore κ B A ·).toReal`.

## Main declarations

* `Papers.arxiv_1701_00827.fairDiePMF`, `Papers.arxiv_1701_00827.fairDieValue`,
  `Papers.arxiv_1701_00827.fairDiePMF_apply`, `Papers.arxiv_1701_00827.fairDie_expectation`:
  uniform distribution, face values, and expected value `7 / 2` for a fair six-sided die.
* `Papers.arxiv_1701_00827.stPetersburgPayout`, `Papers.arxiv_1701_00827.stPetersburgTerm`,
  `Papers.arxiv_1701_00827.stPetersburgTerm_eq`,
  `Papers.arxiv_1701_00827.stPetersburg_partial_expectation`,
  `Papers.arxiv_1701_00827.stPetersburg_partial_expectation_tendsto`,
  `Papers.arxiv_1701_00827.stPetersburg_ennreal_expectation_top`: St. Petersburg lottery
  payouts, constant `1 / 2` weighted terms, divergence of partial expectations to `+∞`, and `ℝ≥0∞`
  series evaluation `⊤`.
* `Papers.arxiv_1701_00827.integral_ofPMF_eq_sum`,
  `Papers.arxiv_1701_00827.lintegral_ofPMF_eq_sum`: finite-sum integration formulas for
  `Kernel.ofPMF`.
* `Papers.arxiv_1701_00827.visitsBeforeIntegrand`, `Papers.arxiv_1701_00827.meanVisitsBefore`,
  `Papers.arxiv_1701_00827.meanVisitsBefore_le_meanSetHittingTime`,
  `Papers.arxiv_1701_00827.meanVisitsBefore_eq_zero_of_mem`,
  `Papers.arxiv_1701_00827.meanVisitsBefore_eq_add_lintegral`: expected pre-hitting visit
  count to `B` before `A` and its first-step recurrence.
* `Papers.arxiv_1701_00827.reaches_set_of_exists_mem`,
  `Papers.arxiv_1701_00827.eq_hitBeforeProb_of_finite`,
  `Papers.arxiv_1701_00827.eq_toReal_meanSetHittingTime_of_finite`,
  `Papers.arxiv_1701_00827.eq_toReal_meanVisitsBefore_of_finite`: finite-state accessibility
  and uniqueness theorems for hitting probabilities, mean hitting times, and expected pre-hitting
  visit counts.

## Source correspondence

* Section "Probability and Expectation" ("Вероятность и математическое ожидание"):
  `fairDiePMF`, `fairDieValue`, `fairDiePMF_apply`, `fairDie_expectation`, `stPetersburgPayout`,
  `stPetersburgTerm`, `stPetersburgTerm_eq`, `stPetersburg_partial_expectation`,
  `stPetersburg_partial_expectation_tendsto`, `stPetersburg_ennreal_expectation_top`.
* Sections "Cheburator the Robot on a Short Table", "Cheburator the Robot on a Long Table",
  "Bacteria in a Test Tube", and "What Were We Talking About?":
  `integral_ofPMF_eq_sum`, `lintegral_ofPMF_eq_sum`, `visitsBeforeIntegrand`, `meanVisitsBefore`,
  `meanVisitsBefore_le_meanSetHittingTime`, `meanVisitsBefore_eq_zero_of_mem`,
  `meanVisitsBefore_eq_add_lintegral`, `reaches_set_of_exists_mem`, `eq_hitBeforeProb_of_finite`,
  `eq_toReal_meanSetHittingTime_of_finite`, `eq_toReal_meanVisitsBefore_of_finite`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_1701_00827

/-! ### Section 1: Fair Die and St. Petersburg Lottery -/

/-- The uniform probability mass function on the six faces `0, 1, 2, 3, 4, 5 : Fin 6` of a fair
six-sided die. -/
def fairDiePMF : PMF (Fin 6) :=
  PMF.ofFintype (fun _ : Fin 6 ↦ (6 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- The face value `(k : ℝ) + 1` (ranging from `1` to `6`) of outcome `k : Fin 6` on a standard
six-sided die. -/
def fairDieValue (k : Fin 6) : ℝ := (k.1 : ℝ) + 1

/-- Each outcome `k : Fin 6` of a fair six-sided die has probability `6⁻¹`. -/
@[simp]
theorem fairDiePMF_apply (k : Fin 6) : fairDiePMF k = (6 : ℝ≥0∞)⁻¹ := by
  simp [fairDiePMF]

/-- The expected face value of a single roll of a fair six-sided die equals `7 / 2`. -/
theorem fairDie_expectation :
    (∑ k : Fin 6, (fairDiePMF k).toReal * fairDieValue k) = 7 / 2 := by
  simp_rw [fairDiePMF_apply, fairDieValue, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [Fin.sum_univ_six]
  norm_num

/-- The payout `2 ^ n` in the St. Petersburg lottery when the first head occurs on toss `n + 1`. -/
def stPetersburgPayout (n : ℕ) : ℝ := (2 : ℝ) ^ n

/-- The `n`-th probability-weighted payout term `(1 / 2) ^ (n + 1) * 2 ^ n` in the St. Petersburg
lottery expectation series. -/
def stPetersburgTerm (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1) * stPetersburgPayout n

/-- Every probability-weighted term in the St. Petersburg lottery expectation series equals
`1 / 2`. -/
@[simp]
theorem stPetersburgTerm_eq (n : ℕ) : stPetersburgTerm n = 1 / 2 := by
  rw [stPetersburgTerm, stPetersburgPayout, pow_succ', mul_assoc, ← mul_pow]
  norm_num

/-- The `n`-th partial sum of the St. Petersburg lottery expectation equals `n / 2`. -/
theorem stPetersburg_partial_expectation (n : ℕ) :
    (∑ k ∈ Finset.range n, stPetersburgTerm k) = (n : ℝ) / 2 := by
  simp [div_eq_mul_inv]

/-- The partial expectations of the St. Petersburg lottery diverge to `+∞` as `n → ∞`. -/
theorem stPetersburg_partial_expectation_tendsto :
    Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, stPetersburgTerm k)
      Filter.atTop Filter.atTop := by
  simp_rw [stPetersburg_partial_expectation]
  exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)

/-- In `ℝ≥0∞`, the full expected payout series `∑' n : ℕ, 2⁻¹ ^ (n + 1) * 2 ^ n` of the
St. Petersburg lottery equals `⊤`. -/
theorem stPetersburg_ennreal_expectation_top :
    (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 : ℝ≥0∞) ^ n) = ⊤ := by
  have hterm : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (2 : ℝ≥0∞) ^ n = 2⁻¹ := fun n ↦ by
    rw [pow_succ', mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
  simp_rw [hterm, ENNReal.tsum_const, ENat.card_eq_top_of_infinite, ENat.toENNReal_top]
  exact ENNReal.top_mul (by norm_num)

/-! ### Finite PMF Kernel Integrals and Pre-Hitting Visit Counts -/

/-- On a finite measurable state space with measurable singletons, the Bochner integral of
`f : S → ℝ` against the one-step transition measure `Kernel.ofPMF p x` equals the finite
probability-weighted sum `∑ y : S, (p x y).toReal * f y`. -/
theorem integral_ofPMF_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : S → PMF S) (f : S → ℝ) (x : S) :
    ∫ y, f y ∂(ProbabilityTheory.Kernel.ofPMF p x) = ∑ y : S, (p x y).toReal * f y := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [measureReal_def, ProbabilityTheory.Kernel.ofPMF_apply_singleton, smul_eq_mul, mul_comm]

/-- On a finite measurable state space with measurable singletons, the Lebesgue integral of
`f : S → ℝ≥0∞` against the one-step transition measure `Kernel.ofPMF p x` equals the finite
sum `∑ y : S, p x y * f y`. -/
theorem lintegral_ofPMF_eq_sum {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (p : S → PMF S) (f : S → ℝ≥0∞) (x : S) :
    ∫⁻ y, f y ∂(ProbabilityTheory.Kernel.ofPMF p x) = ∑ y : S, p x y * f y := by
  rw [lintegral_countable', tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ProbabilityTheory.Kernel.ofPMF_apply_singleton, mul_comm]

/-- Along a sample trajectory `ω : ℕ → S`, `visitsBeforeIntegrand B A ω` counts in `ℝ≥0∞` the
number of time steps `t : ℕ` strictly prior to the first entrance into `A` (from time `0`) at
which `ω t ∈ B`. -/
def visitsBeforeIntegrand {S : Type*} (B A : Set S) [DecidablePred (· ∈ B)]
    (ω : ℕ → S) : ℝ≥0∞ :=
  ∑' t : ℕ, if (t : WithTop ℕ) < hittingAfter (fun k w ↦ w k) A 0 ω ∧ ω t ∈ B then 1 else 0

/-- Unfolding equation for `visitsBeforeIntegrand`. -/
theorem visitsBeforeIntegrand_def {S : Type*} (B A : Set S) [DecidablePred (· ∈ B)]
    (ω : ℕ → S) :
    visitsBeforeIntegrand B A ω =
      ∑' t : ℕ, if (t : WithTop ℕ) < hittingAfter (fun k w ↦ w k) A 0 ω ∧ ω t ∈ B
        then 1 else 0 := (rfl)

/-- The expected number of visits to a set `B : Set S` strictly before entering `A : Set S` (from
time `0`) for a Markov kernel `κ` started at `x : S`, valued in `ℝ≥0∞`. -/
def meanVisitsBefore {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (B A : Set S) [DecidablePred (· ∈ B)] (x : S) : ℝ≥0∞ :=
  ∫⁻ ω, visitsBeforeIntegrand B A ω
    ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x) κ

/-- Unfolding equation for `meanVisitsBefore`. -/
theorem meanVisitsBefore_def {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (B A : Set S) [DecidablePred (· ∈ B)] (x : S) :
    meanVisitsBefore κ B A x =
      ∫⁻ ω, visitsBeforeIntegrand B A ω
        ∂TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x) κ := (rfl)

/-- The expected number of pre-hitting visits to `B` before entering `A` is bounded above by the
mean entrance time `κ.meanSetHittingTime A x`. -/
theorem meanVisitsBefore_le_meanSetHittingTime {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    (B A : Set S) [DecidablePred (· ∈ B)] (x : S) :
    meanVisitsBefore κ B A x ≤ κ.meanSetHittingTime A x := by
  rw [meanVisitsBefore_def, κ.meanSetHittingTime_def]
  refine lintegral_mono fun ω ↦ ?_
  calc visitsBeforeIntegrand B A ω
      ≤ ∑' t : ℕ, {k : ℕ | (k : WithTop ℕ) < hittingAfter (fun j w ↦ w j) A 0 ω}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) t := by
        refine tsum_le_tsum fun t ↦ ?_
        by_cases ht : (t : WithTop ℕ) < hittingAfter (fun j w ↦ w j) A 0 ω <;>
          by_cases hB : ω t ∈ B <;> simp [ht, hB]
    _ = ({k : ℕ | (k : WithTop ℕ) < hittingAfter (fun j w ↦ w j) A 0 ω}.encard : ℝ≥0∞) :=
        ENNReal.tsum_indicator_one _
    _ = ENat.toENNReal (hittingAfter (fun j w ↦ w j) A 0 ω) :=
        (enat_toENNReal_eq_encard_Iio _).symm

/-- Starting inside a measurable target set `A`, the expected number of visits to `B` strictly
before entering `A` is zero. -/
theorem meanVisitsBefore_eq_zero_of_mem {S : Type*} [MeasurableSpace S]
    (κ : ProbabilityTheory.Kernel S S) [ProbabilityTheory.IsMarkovKernel κ]
    {B A : Set S} (hA : MeasurableSet A) [DecidablePred (· ∈ B)] {x : S} (hx : x ∈ A) :
    meanVisitsBefore κ B A x = 0 :=
  le_antisymm
    ((meanVisitsBefore_le_meanSetHittingTime κ B A x).trans_eq
      (κ.meanSetHittingTime_eq_zero_of_mem hA hx))
    zero_le

private lemma measurable_visitsBeforeIntegrand {S : Type*} [MeasurableSpace S] {B A : Set S}
    (hB : MeasurableSet B) (hA : MeasurableSet A) [DecidablePred (· ∈ B)] :
    Measurable (visitsBeforeIntegrand B A) := by
  have hτ : Measurable (hittingAfter (fun k (w : ℕ → S) ↦ w k) A 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  have heq : visitsBeforeIntegrand B A = fun ω ↦ ⨆ n : ℕ, ∑ t ∈ Finset.range n,
      ({w : ℕ → S | (t : WithTop ℕ) < hittingAfter (fun k u ↦ u k) A 0 w} ∩
        (fun w : ℕ → S ↦ w t) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    ext ω
    rw [visitsBeforeIntegrand_def, ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun n ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Set.indicator, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [heq]
  refine Measurable.iSup fun n ↦ Finset.measurable_sum (Finset.range n) fun t _ ↦ ?_
  have hEt : MeasurableSet
      ({w : ℕ → S | (t : WithTop ℕ) < hittingAfter (fun k u ↦ u k) A 0 w} ∩
        (fun w : ℕ → S ↦ w t) ⁻¹' B) :=
    ((measurableSet_Ioi : MeasurableSet (Set.Ioi (t : WithTop ℕ))).preimage hτ).inter
      (hB.preimage (measurable_pi_apply t))
  exact measurable_const.indicator hEt

private lemma measurable_meanVisitsBefore {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {B A : Set S} (hB : MeasurableSet B)
    (hA : MeasurableSet A) [DecidablePred (· ∈ B)] :
    Measurable (meanVisitsBefore κ B A) := by
  have heq : meanVisitsBefore κ B A =
      fun x ↦ ∫⁻ ω, visitsBeforeIntegrand B A ω ∂κ.markovChainKernel x :=
    funext fun x ↦ by rw [meanVisitsBefore_def, Kernel.markovChainKernel_apply]
  exact heq ▸ Measurable.lintegral_kernel (measurable_visitsBeforeIntegrand hB hA)

private lemma hittingAfter_pos_of_notMem_zero_aux {S : Type*} {A : Set S} {ω : ℕ → S}
    (h0 : ω 0 ∉ A) :
    (0 : WithTop ℕ) < hittingAfter (fun k w ↦ w k) A 0 ω := by
  by_contra! hle
  have h0' : hittingAfter (fun k w ↦ w k) A 0 ω ≤ WithTop.some 0 := hle
  rw [hittingAfter_le_iff (i := 0)] at h0'
  obtain ⟨j, ⟨_, hj0⟩, hjA⟩ := h0'
  exact h0 ((by omega : j = 0) ▸ hjA)

private lemma hittingAfter_zero_eq_one_add_shift_aux {S : Type*} {A : Set S} {ω : ℕ → S}
    (h0 : ω 0 ∉ A) :
    hittingAfter (fun k w ↦ w k) A 0 ω =
      1 + hittingAfter (fun k w ↦ w k) A 0 (shift S ω) := by
  set s : WithTop ℕ := hittingAfter (fun k w ↦ w k) A 0 (shift S ω)
  apply WithTop.eq_of_forall_le_coe_iff
  rintro (_ | k)
  · refine iff_of_false (not_le_of_gt (hittingAfter_pos_of_notMem_zero_aux h0)) ?_
    induction s using WithTop.recTopCoe with
    | top => simp
    | coe j =>
      intro hj
      have hj' : 1 + j ≤ 0 := WithTop.coe_le_coe.mp hj
      omega
  · have hsucc : 1 + s ≤ ((k + 1 : ℕ) : WithTop ℕ) ↔ s ≤ (k : WithTop ℕ) := by
      induction s using WithTop.recTopCoe with
      | top => simp
      | coe j =>
        change WithTop.some (1 + j) ≤ WithTop.some (k + 1) ↔ WithTop.some j ≤ WithTop.some k
        rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
        omega
    refine Iff.trans ?_ hsucc.symm
    change hittingAfter (fun j w ↦ w j) A 0 ω ≤ WithTop.some (k + 1) ↔
      hittingAfter (fun j w ↦ w j) A 0 (shift S ω) ≤ WithTop.some k
    rw [hittingAfter_le_iff (i := k + 1), hittingAfter_le_iff (i := k)]
    refine ⟨fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦ ?_, fun ⟨j, ⟨_, hjk⟩, hjA⟩ ↦
      ⟨j + 1, ⟨Nat.zero_le _, by omega⟩, by simpa [shift_apply] using hjA⟩⟩
    rcases eq_or_ne j 0 with rfl | hj0
    · exact absurd hjA h0
    · exact ⟨j - 1, ⟨Nat.zero_le _, by omega⟩,
        by simpa [shift_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using hjA⟩

private lemma withTop_succ_lt_one_add_iff_aux (t : ℕ) (s : WithTop ℕ) :
    (t : WithTop ℕ) + 1 < 1 + s ↔ (t : WithTop ℕ) < s := by
  induction s using WithTop.recTopCoe with
  | top => simp
  | coe j =>
    change WithTop.some (t + 1) < WithTop.some (1 + j) ↔ WithTop.some t < WithTop.some j
    rw [WithTop.coe_lt_coe, WithTop.coe_lt_coe]
    omega

private lemma ennreal_tsum_nat_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' t : ℕ, f t) = f 0 + ∑' t : ℕ, f (t + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ ?_)
  · cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun k ↦ f 0 + ∑ t ∈ Finset.range k, f (t + 1)) m
  · rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun k ↦ ∑ t ∈ Finset.range k, f t) (n + 1)

private lemma visitsBeforeIntegrand_eq_add_shift {S : Type*} {B A : Set S}
    [DecidablePred (· ∈ B)] {ω : ℕ → S} (h0 : ω 0 ∉ A) :
    visitsBeforeIntegrand B A ω =
      (if ω 0 ∈ B then 1 else 0) + visitsBeforeIntegrand B A (shift S ω) := by
  have hpos := hittingAfter_pos_of_notMem_zero_aux h0
  have hshift := hittingAfter_zero_eq_one_add_shift_aux h0
  rw [visitsBeforeIntegrand_def, ennreal_tsum_nat_eq_zero_add, visitsBeforeIntegrand_def]
  generalize hittingAfter (fun k w ↦ w k) A 0 ω = t₀ at hpos hshift ⊢
  generalize hittingAfter (fun k w ↦ w k) A 0 (shift S ω) = t₁ at hshift ⊢
  subst t₀
  congr 1
  · by_cases hB : ω 0 ∈ B <;> simp [hpos, hB]
  · refine tsum_congr fun t ↦ ?_
    have hlt : (t : WithTop ℕ) + 1 < 1 + t₁ ↔ (t : WithTop ℕ) < t₁ :=
      withTop_succ_lt_one_add_iff_aux t t₁
    by_cases h1 : (t : WithTop ℕ) < t₁
    · simp [hlt, h1, shift_apply]
    · simp [hlt, h1]

/-- **First-step equation for expected pre-hitting visit counts.** For measurable sets `B` and
`A`, starting from any state `x ∉ A`, `meanVisitsBefore κ B A x` equals the indicator
`(if x ∈ B then 1 else 0)` plus the one-step transition expectation
`∫⁻ y, meanVisitsBefore κ B A y ∂(κ x)`. -/
theorem meanVisitsBefore_eq_add_lintegral {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel κ] {B A : Set S} (hB : MeasurableSet B)
    (hA : MeasurableSet A) [DecidablePred (· ∈ B)] {x : S} (hx : x ∉ A) :
    meanVisitsBefore κ B A x =
      (if x ∈ B then 1 else 0) + ∫⁻ y, meanVisitsBefore κ B A y ∂(κ x) := by
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ,
      visitsBeforeIntegrand B A ω =
        (if x ∈ B then 1 else 0) + visitsBeforeIntegrand B A ((shift S)^[1] ω) := by
    filter_upwards [κ.ae_eval_zero_eq_self x] with ω hω
    rw [Function.iterate_one, visitsBeforeIntegrand_eq_add_shift (hω ▸ hx), hω]
  rw [meanVisitsBefore_def, lintegral_congr_ae hae, lintegral_add_left measurable_const,
    MeasureTheory.lintegral_const, measure_univ, mul_one,
    ← MeasureTheory.lintegral_map (measurable_visitsBeforeIntegrand hB hA)
      (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind κ.measurable,
    Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable
      (measurable_visitsBeforeIntegrand hB hA).aemeasurable]
  refine congrArg ((if x ∈ B then (1 : ℝ≥0∞) else 0) + ·) (lintegral_congr fun y ↦ ?_)
  rw [Kernel.markovChainKernel_apply, meanVisitsBefore_def]

/-! ### Finite-State Absorbing and Hitting Uniqueness Theorems -/

/-- If every state `x : S` reaches some element of `A : Set S` with positive multi-step
probability, then from every state `x` there is a time `n : ℕ` with `0 < (κ ^ n) x A`. -/
theorem reaches_set_of_exists_mem {S : Type*} [MeasurableSpace S]
    {κ : ProbabilityTheory.Kernel S S} {A : Set S}
    (hreach : ∀ x : S, ∃ y ∈ A, κ.Reaches x y) (x : S) :
    ∃ n : ℕ, 0 < (κ ^ n) x A := by
  obtain ⟨y, hyA, hxy⟩ := hreach x
  rw [ProbabilityTheory.Kernel.reaches_def] at hxy
  obtain ⟨n, hn⟩ := hxy
  exact ⟨n, lt_of_lt_of_le hn (measure_mono (Set.singleton_subset_iff.mpr hyA))⟩

/-- **Finite-state harmonic Dirichlet uniqueness.** On a finite state space with measurable
singletons, let `B` and `C` be disjoint sets such that every state can reach `B ∪ C` with positive
multi-step probability. Any real function `u : S → ℝ` equal to `1` on `B`, `0` on `C`, and
`κ`-harmonic outside `B ∪ C` coincides identically with `κ.hitBeforeProb B C`. -/
theorem eq_hitBeforeProb_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel κ] {B C : Set S} (hBC : Disjoint B C)
    (hreach : ∀ x : S, ∃ y ∈ B ∪ C, κ.Reaches x y) {u : S → ℝ} (huB : ∀ x ∈ B, u x = 1)
    (huC : ∀ x ∈ C, u x = 0) (hharm : ∀ x ∉ B ∪ C, u x = ∫ y, u y ∂(κ x)) (x : S) :
    u x = κ.hitBeforeProb B C x := by
  have hB : MeasurableSet B := B.toFinite.measurableSet
  have hC : MeasurableSet C := C.toFinite.measurableSet
  have hhit : ∀ z : S, markovChainLaw (Measure.dirac z) κ
      {ω | hittingAfter (fun k ω ↦ ω k) (B ∪ C) 0 ω ≠ ⊤} = 1 := fun z ↦ by
    rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top (hB.union hC) 0)]
    exact ae_iff.mp
      (κ.ae_hittingAfter_ne_top_of_finite (hB.union hC) (reaches_set_of_exists_mem hreach)
        (Measure.dirac z))
  have : Nonempty S := ⟨x⟩
  obtain ⟨z₀, hz₀⟩ := Finite.exists_max (fun z ↦ |u z|)
  exact κ.eq_hitBeforeProb_of_bounded hB hC hBC hhit (measurable_of_finite u)
    ⟨|u z₀|, hz₀⟩ huB huC hharm x

private lemma meanSetHittingTime_ne_top_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel κ] {A : Set S} (hA : MeasurableSet A)
    (hreach : ∀ z : S, ∃ y ∈ A, κ.Reaches z y) (x : S) :
    κ.meanSetHittingTime A x ≠ ⊤ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have : Nonempty S := ⟨x⟩
  let d : S → ℕ := fun z ↦ Nat.find (reaches_set_of_exists_mem hreach z)
  have hd_pos : ∀ z : S, 0 < (κ ^ (d z)) z A :=
    fun z ↦ Nat.find_spec (reaches_set_of_exists_mem hreach z)
  have hstep_ex : ∀ z : S, z ∉ A → ∃ y : S, 0 < κ z {y} ∧ d y < d z := by
    intro z hzA
    have hd_ne : d z ≠ 0 := by
      intro hd0
      have h0 := hd_pos z
      rw [hd0, pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' z hA,
        Set.indicator_of_notMem hzA] at h0
      exact lt_irrefl 0 h0
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d z = k + 1 :=
      ⟨d z - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_ne)).symm⟩
    have hpow : 0 < (κ ^ (1 + k)) z A := by simpa [hk, Nat.add_comm] using hd_pos z
    rw [Kernel.pow_add_apply_eq_lintegral _ _ _ _ hA, pow_one, lintegral_countable',
      tsum_fintype] at hpow
    have hex : ∃ y : S, 0 < (κ ^ k) y A * κ z {y} := by
      by_contra! hall
      have hzero : (∑ y : S, (κ ^ k) y A * κ z {y}) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ le_antisymm (hall y) zero_le
      exact hpow.ne' hzero
    obtain ⟨y, hy⟩ := hex
    have hy1 : 0 < (κ ^ k) y A := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hy.ne')
    have hy2 : 0 < κ z {y} := pos_iff_ne_zero.mpr (right_ne_zero_of_mul hy.ne')
    exact ⟨y, hy2, Nat.lt_of_le_of_lt (Nat.find_min' _ hy1) (by omega)⟩
  let good : S → S := fun z ↦ if hz : z ∉ A then Classical.choose (hstep_ex z hz) else z
  have hgood_pos : ∀ z : S, z ∉ A → 0 < κ z {good z} := fun z hz ↦ by
    simp only [good, dite_eq_left hz]
    exact (Classical.choose_spec (hstep_ex z hz)).1
  have hgood_lt : ∀ z : S, z ∉ A → d (good z) < d z := fun z hz ↦ by
    simp only [good, dite_eq_left hz]
    exact (Classical.choose_spec (hstep_ex z hz)).2
  let c : ℝ≥0∞ := ∏ z : S, if hz : z ∉ A then κ z {good z} else 1
  have hc_pos : 0 < c := pos_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun z _ ↦ by
    by_cases hz : z ∉ A
    · rw [dite_eq_left hz]; exact (hgood_pos z hz).ne'
    · rw [dite_eq_right hz]; exact one_ne_zero
  have hc_le_one : c ≤ 1 := Finset.prod_le_one fun z _ ↦ by
    by_cases hz : z ∉ A
    · rw [dite_eq_left hz]; exact prob_le_one
    · rw [dite_eq_right hz]
  have hc_le : ∀ z : S, z ∉ A → c ≤ κ z {good z} := fun z hz ↦ by
    calc c = (if hz' : z ∉ A then κ z {good z} else 1) *
          ∏ u ∈ Finset.univ.erase z, (if hu : u ∉ A then κ u {good u} else 1) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)).symm
      _ ≤ κ z {good z} * 1 := mul_le_mul' (by rw [dite_eq_left hz])
          (Finset.prod_le_one fun u _ ↦ by
            by_cases hu : u ∉ A
            · rw [dite_eq_left hu]; exact prob_le_one
            · rw [dite_eq_right hu])
      _ = κ z {good z} := mul_one _
  have hc_ne_zero : c ≠ 0 := hc_pos.ne'
  have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_le_one
  let C : ℝ≥0∞ := 3 * c⁻¹
  have hC_ne_top : C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.inv_ne_top.mpr hc_ne_zero)
  have hcC : c * C = 3 := by
    calc c * (3 * c⁻¹) = 3 * (c * c⁻¹) := by ring
      _ = 3 * 1 := by rw [ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top]
      _ = 3 := mul_one 3
  have hgeom : ∀ m : ℕ, 1 + ∑ i ∈ Finset.range m, C ^ (i + 1) ≤ c * C ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, pow_one, hcC]
      norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc (1 + ∑ i ∈ Finset.range m, C ^ (i + 1)) + C ^ (m + 1)
          ≤ c * C ^ (m + 1) + C ^ (m + 1) := by gcongr
        _ = (c + 1) * C ^ (m + 1) := by ring
        _ ≤ (1 + 1) * C ^ (m + 1) := by gcongr
        _ ≤ 3 * C ^ (m + 1) := by gcongr; norm_num
        _ = (c * C) * C ^ (m + 1) := by rw [hcC]
        _ = c * C ^ (m + 1 + 1) := by ring
  let D : ℕ := Finset.univ.sup d
  let f : ℕ → ℝ≥0∞ := fun k ↦ ∑ j ∈ Finset.range k, C ^ (D - j)
  have hf_mono : Monotone f := fun a b hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let g : S → ℝ≥0∞ := fun z ↦ f (d z)
  have hg_ne_top : ∀ z : S, g z ≠ ⊤ := fun z ↦
    ENNReal.sum_ne_top.mpr fun j _ ↦ ENNReal.pow_ne_top hC_ne_top
  have hsuper : ∀ z ∉ A, 1 + ∫⁻ y, g y ∂(κ z) ≤ g z := by
    intro z hz
    have hlt := hgood_lt z hz
    have hle_D : d z ≤ D := Finset.le_sup (Finset.mem_univ z)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d z = k + 1 := ⟨d z - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hgy0 : g (good z) ≤ f k := hf_mono (by omega)
    have hk_lt_D : k < D := by omega
    let m : ℕ := D - (k + 1)
    have hDm : D - k = m + 1 := by omega
    let Sm : ℝ≥0∞ := ∑ i ∈ Finset.range m, C ^ (i + 1)
    have hIco : ∑ j ∈ Finset.Ico (k + 1) D, C ^ (D - j) = Sm := by
      refine Finset.sum_bij (fun j _ ↦ D - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨D - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        congr 1
        omega
    have hfD : f D = f k + (C ^ (m + 1) + Sm) := by
      dsimp [f]
      rw [← Finset.sum_range_add_sum_Ico _ hk_lt_D.le,
        Finset.sum_eq_sum_Ico_succ_bot hk_lt_D, hDm, hIco]
    have hfk1 : g z = f k + C ^ (m + 1) := by
      dsimp [g, f]
      rw [hk, Finset.sum_range_succ, hDm]
    let y₀ : S := good z
    let q : ℝ≥0∞ := κ z {y₀}
    let s : ℝ≥0∞ := ∑ y ∈ Finset.univ.erase y₀, κ z {y}
    have hqs : q + s = 1 := by
      have hbi := measure_biUnion_finset (μ := κ z) (s := Finset.univ)
        (f := fun y : S ↦ ({y} : Set S))
        (fun y _ w _ h ↦ Set.disjoint_singleton.mpr h) (fun y _ ↦ measurableSet_singleton y)
      have hu : (⋃ y ∈ (Finset.univ : Finset S), ({y} : Set S)) = Set.univ := by
        ext y; simp
      rw [hu, measure_univ] at hbi
      rw [hbi]
      exact Finset.add_sum_erase Finset.univ (fun y ↦ κ z {y}) (Finset.mem_univ y₀)
    have hs_le_one : s ≤ 1 := le_add_self.trans_eq hqs
    have hcq : c ≤ q := hc_le z hz
    have hlint : ∫⁻ y, g y ∂(κ z) = ∑ y : S, κ z {y} * g y := by
      rw [lintegral_countable', tsum_fintype]
      exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    calc 1 + ∫⁻ y, g y ∂(κ z)
        = 1 + (q * g y₀ + ∑ y ∈ Finset.univ.erase y₀, κ z {y} * g y) := by
          rw [hlint, ← Finset.add_sum_erase Finset.univ (fun y ↦ κ z {y} * g y)
            (Finset.mem_univ y₀)]
      _ ≤ 1 + (q * f k + ∑ y ∈ Finset.univ.erase y₀, κ z {y} * f D) := by
          gcongr
          exact hf_mono (Finset.le_sup (Finset.mem_univ _))
      _ = 1 + (q * f k + s * (f k + (C ^ (m + 1) + Sm))) := by
          rw [← Finset.sum_mul, hfD]
      _ = (q + s) * f k + ((1 + s * Sm) + s * C ^ (m + 1)) := by ring
      _ ≤ 1 * f k + ((1 + 1 * Sm) + s * C ^ (m + 1)) := by
          rw [hqs]
          gcongr
      _ ≤ f k + (c * C ^ (m + 1) + s * C ^ (m + 1)) := by
          rw [one_mul, one_mul]
          gcongr
          exact hgeom m
      _ ≤ f k + (q * C ^ (m + 1) + s * C ^ (m + 1)) := by gcongr
      _ = f k + (q + s) * C ^ (m + 1) := by ring
      _ = g z := by rw [hqs, one_mul, hfk1]
  exact ne_top_of_le_ne_top (hg_ne_top x)
    (κ.meanSetHittingTime_le_of_superharmonic hA (measurable_of_finite g) hsuper x)

/-- **Finite-state signed Poisson uniqueness.** On a finite state space with measurable
singletons, if every state can reach `A : Set S` with positive multi-step probability, then
`κ.meanSetHittingTime A x` is finite for every `x : S`, and any function `v : S → ℝ` vanishing on
`A` and satisfying `v x = 1 + ∫ y, v y ∂(κ x)` outside `A` equals
`(κ.meanSetHittingTime A x).toReal`. -/
theorem eq_toReal_meanSetHittingTime_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel κ] {A : Set S} (hreach : ∀ x : S, ∃ y ∈ A, κ.Reaches x y)
    {v : S → ℝ} (hvA : ∀ x ∈ A, v x = 0) (hpoiss : ∀ x ∉ A, v x = 1 + ∫ y, v y ∂(κ x))
    (x : S) :
    κ.meanSetHittingTime A x ≠ ⊤ ∧ v x = (κ.meanSetHittingTime A x).toReal := by
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have hne : ∀ z : S, κ.meanSetHittingTime A z ≠ ⊤ :=
    meanSetHittingTime_ne_top_of_finite κ hA hreach
  have : Nonempty S := ⟨x⟩
  obtain ⟨z₀, hz₀⟩ := Finite.exists_max (fun z ↦ |v z|)
  exact ⟨hne x, κ.eq_toReal_meanSetHittingTime_of_bounded hA hne (measurable_of_finite v)
    ⟨|v z₀|, hz₀⟩ hvA hpoiss x⟩

/-- **Finite-state uniqueness for expected pre-hitting visit counts.** On a finite state space
with measurable singletons, if every state can reach `A : Set S` with positive multi-step
probability, then `meanVisitsBefore κ B A x` is finite for every `x : S`, and any function
`v : S → ℝ` vanishing on `A` and satisfying
`v x = (if x ∈ B then 1 else 0) + ∫ y, v y ∂(κ x)` outside `A` equals
`(meanVisitsBefore κ B A x).toReal`. -/
theorem eq_toReal_meanVisitsBefore_of_finite {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : ProbabilityTheory.Kernel S S)
    [ProbabilityTheory.IsMarkovKernel κ] (B : Set S) [DecidablePred (· ∈ B)] {A : Set S}
    (hreach : ∀ x : S, ∃ y ∈ A, κ.Reaches x y) {v : S → ℝ} (hvA : ∀ x ∈ A, v x = 0)
    (hstep : ∀ x ∉ A, v x = (if x ∈ B then 1 else 0) + ∫ y, v y ∂(κ x)) (x : S) :
    meanVisitsBefore κ B A x ≠ ⊤ ∧ v x = (meanVisitsBefore κ B A x).toReal := by
  have hB : MeasurableSet B := B.toFinite.measurableSet
  have hA : MeasurableSet A := A.toFinite.measurableSet
  have hne : ∀ z : S, meanVisitsBefore κ B A z ≠ ⊤ := fun z ↦
    ne_top_of_le_ne_top (meanSetHittingTime_ne_top_of_finite κ hA hreach z)
      (meanVisitsBefore_le_meanSetHittingTime κ B A z)
  let m : S → ℝ := fun z ↦ (meanVisitsBefore κ B A z).toReal
  have hm_step : ∀ z ∉ A, m z = (if z ∈ B then 1 else 0) + ∫ y, m y ∂(κ z) := fun z hzA ↦ by
    have hlint_ne : ∫⁻ y, meanVisitsBefore κ B A y ∂(κ z) ≠ ⊤ := fun htop ↦
      hne z (by rw [meanVisitsBefore_eq_add_lintegral κ hB hA hzA, htop, add_top])
    have hind_ne : (if z ∈ B then (1 : ℝ≥0∞) else 0) ≠ ⊤ := by
      split_ifs <;> simp
    have hind_real : (if z ∈ B then (1 : ℝ≥0∞) else 0).toReal = if z ∈ B then 1 else 0 := by
      split_ifs <;> simp
    dsimp only [m]
    rw [meanVisitsBefore_eq_add_lintegral κ hB hA hzA,
      ENNReal.toReal_add hind_ne hlint_ne, hind_real,
      integral_toReal (measurable_meanVisitsBefore κ hB hA).aemeasurable
        (Filter.Eventually.of_forall fun y ↦ (hne y).lt_top)]
  have hreach' : ∀ z : S, ∃ y ∈ ∅ ∪ A, κ.Reaches z y := fun z ↦ by simpa using hreach z
  have hu := eq_hitBeforeProb_of_finite κ (Set.empty_disjoint A) hreach'
    (u := fun z ↦ v z - m z) (fun _ hx ↦ absurd hx (Set.notMem_empty _))
    (fun z hz ↦ by
      dsimp only [m]
      rw [hvA z hz, meanVisitsBefore_eq_zero_of_mem κ hA hz, ENNReal.toReal_zero, sub_self])
    (fun z hz ↦ by
      have hzA : z ∉ A := fun h ↦ hz (Or.inr h)
      rw [integral_sub Integrable.of_finite Integrable.of_finite, hstep z hzA, hm_step z hzA]
      ring)
    x
  rw [κ.hitBeforeProb_empty_left A x] at hu
  exact ⟨hne x, sub_eq_zero.mp hu⟩

end Papers.arxiv_1701_00827

end
