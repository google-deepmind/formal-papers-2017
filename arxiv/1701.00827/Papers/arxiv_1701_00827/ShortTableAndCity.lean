module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Gil, Anton Petrunin, "Walks on
   chains", arXiv:1701.00827 (v1), https://arxiv.org/abs/1701.00827v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_1701_00827.FiniteChainHelpers

import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime

/-!
# Cheburator on a Short Table and the City Graph Problem

This module formalizes the absorbing random walk for Cheburator the Robot on a finite table,
solves the two short-table problems (`m = 3`), establishes mirror reflection symmetry and survival
decay on the short table, proves agreement with the symmetric integer random walk on `{0, 1, 2, 3}`,
and solves the city graph dog-versus-forgetful-owner expected arrival problem from
`arXiv:1701.00827v1`.

## Main declarations

* `Papers.arxiv_1701_00827.cheburatorPMF`, `Papers.arxiv_1701_00827.cheburatorKernel`:
  one-step transition mass function and Markov kernel for Cheburator on `Fin (m + 1)` with
  absorbing endpoints `0` and `Fin.last m` and symmetric `1 / 2` interior steps.
* `Papers.arxiv_1701_00827.cheburatorKernel_def`,
  `Papers.arxiv_1701_00827.cheburatorKernel_apply_zero`,
  `Papers.arxiv_1701_00827.cheburatorKernel_apply_last`,
  `Papers.arxiv_1701_00827.cheburatorKernel_apply_interior_succ`,
  `Papers.arxiv_1701_00827.cheburatorKernel_apply_interior_pred`,
  `Papers.arxiv_1701_00827.cheburatorKernel_apply_interior_other`,
  `Papers.arxiv_1701_00827.cheburatorKernel_reaches_boundary`: transition evaluations and boundary
  reachability for `cheburatorKernel`.
* `Papers.arxiv_1701_00827.cheburatorKernel_map_rev`,
  `Papers.arxiv_1701_00827.cheburatorKernel_hitBeforeProb_rev`,
  `Papers.arxiv_1701_00827.cheburatorKernel_meanSetHittingTime_rev`: spatial reflection symmetry
  under `Fin.rev` for one-step transitions, exit-before-set probabilities, and mean boundary
  hitting times.
* `Papers.arxiv_1701_00827.shortTable_rightFallProb_one`,
  `Papers.arxiv_1701_00827.shortTable_rightFallProb_two`,
  `Papers.arxiv_1701_00827.shortTable_arithmetic_progression`,
  `Papers.arxiv_1701_00827.shortTable_leftFallProb_one`,
  `Papers.arxiv_1701_00827.shortTable_leftFallProb_two`,
  `Papers.arxiv_1701_00827.shortTable_fallProb_add_eq_one`: short-table (`m = 3`) left and
  right exit probabilities (`1 / 3` and `2 / 3`), arithmetic progression property, and unit sum.
* `Papers.arxiv_1701_00827.shortTable_survival_prob_pow`,
  `Papers.arxiv_1701_00827.shortTable_survival_prob_tendsto_zero`: geometric `(2⁻¹) ^ n` decay
  and vanishing limit of the probability of remaining on the short table after `n` steps.
* `Papers.arxiv_1701_00827.shortTable_expectedSteps_one`,
  `Papers.arxiv_1701_00827.shortTable_expectedSteps_two`,
  `Papers.arxiv_1701_00827.shortTable_integerWalk_agreement`: expected number of steps `2` before
  falling off the short table and agreement with `TauCeti.Probability.integerWalk` on `{0, 3}`.
* `Papers.arxiv_1701_00827.IsCityCutout`, `Papers.arxiv_1701_00827.IsFullFiveVertexCutout`,
  `Papers.arxiv_1701_00827.IsFullFiveVertexCutout.isCityCutout`,
  `Papers.arxiv_1701_00827.city_man_dog_expected_steps_rel`,
  `Papers.arxiv_1701_00827.city_man_dog_expected_arrival_diff`,
  `Papers.arxiv_1701_00827.exists_connected_cityGraph_with_cutout`: city cutout predicates,
  first-step hitting-time relations, `1 / 3` step (`20` second) expected arrival advantage of the
  dog over its forgetful owner independent of the rest of the city graph, and an explicit
  connected 7-vertex graph witness matching the 5-vertex cutout in `pics/gorod(1)`.

## Source correspondence

* Section "Cheburator the Robot on a Short Table" ("Робот Чебуратор на коротком столе"),
  Section "Solutions by Direct Counting" ("Решения прямым подсчётом"), Section "Cheburator the Robot
  on a Long Table" ("Робот Чебуратор на длинном столе"), and the 4-state Markov chain diagram in
  Section "Well, What Were We Talking About?" ("Да, а о чём мы говорили?"):
  `cheburatorPMF`, `cheburatorKernel`, `cheburatorKernel_def`, `cheburatorKernel_apply_zero`,
  `cheburatorKernel_apply_last`, `cheburatorKernel_apply_interior_succ`,
  `cheburatorKernel_apply_interior_pred`, `cheburatorKernel_apply_interior_other`,
  `cheburatorKernel_reaches_boundary`, `cheburatorKernel_map_rev`,
  `cheburatorKernel_hitBeforeProb_rev`, `cheburatorKernel_meanSetHittingTime_rev`,
  `shortTable_rightFallProb_one`, `shortTable_rightFallProb_two`,
  `shortTable_arithmetic_progression`, `shortTable_leftFallProb_one`,
  `shortTable_leftFallProb_two`, `shortTable_fallProb_add_eq_one`, `shortTable_survival_prob_pow`,
  `shortTable_survival_prob_tendsto_zero`, `shortTable_expectedSteps_one`,
  `shortTable_expectedSteps_two`, `shortTable_integerWalk_agreement`.
* City graph problem and figure `pics/gorod(1)` in Section "Cheburator the Robot on a Short Table":
  `IsCityCutout`, `IsFullFiveVertexCutout`, `IsFullFiveVertexCutout.isCityCutout`,
  `city_man_dog_expected_steps_rel`, `city_man_dog_expected_arrival_diff`,
  `exists_connected_cityGraph_with_cutout`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_1701_00827

/-! ### Absorbing Table Markov Chain and Mirror Symmetry -/

private def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
    simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])

/-- One-step transition probability mass function for Cheburator the Robot on `Fin (m + 1)`.
The endpoint states `0` and `Fin.last m` are absorbing (`PMF.pure k`), while every interior state
`0 < k.1 < m` steps to `k + 1` or `k - 1` with equal probability `1 / 2`. -/
@[expose]
def cheburatorPMF (m : ℕ) (k : Fin (m + 1)) : PMF (Fin (m + 1)) :=
  if _hbd : k.1 = 0 ∨ k.1 = m then
    PMF.pure k
  else
    (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
      simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map (fun b ↦
      if b then ⟨k.1 + 1, by have := k.isLt; omega⟩
      else ⟨k.1 - 1, by have := k.isLt; omega⟩)

/-- Homogeneous Markov transition kernel on `Fin (m + 1)` induced by `cheburatorPMF m`. -/
@[expose]
def cheburatorKernel (m : ℕ) : ProbabilityTheory.Kernel (Fin (m + 1)) (Fin (m + 1)) :=
  ProbabilityTheory.Kernel.ofPMF (cheburatorPMF m)

/-- `cheburatorKernel m` is a Markov transition kernel on `Fin (m + 1)`. -/
instance instIsMarkovKernelCheburatorKernel (m : ℕ) :
    ProbabilityTheory.IsMarkovKernel (cheburatorKernel m) := by
  rw [cheburatorKernel]
  infer_instance

/-- Definitional expansion of `cheburatorKernel`. -/
theorem cheburatorKernel_def (m : ℕ) :
    cheburatorKernel m = ProbabilityTheory.Kernel.ofPMF (cheburatorPMF m) :=
  rfl

@[simp]
private lemma cheburatorPMF_zero (m : ℕ) :
    cheburatorPMF m 0 = PMF.pure 0 := by
  simp [cheburatorPMF]

@[simp]
private lemma cheburatorPMF_last (m : ℕ) :
    cheburatorPMF m (Fin.last m) = PMF.pure (Fin.last m) := by
  simp [cheburatorPMF]

private lemma cheburatorPMF_interior {m : ℕ} {k : Fin (m + 1)} (hk0 : 0 < k.1) (hkm : k.1 < m) :
    cheburatorPMF m k =
      fairCoinPMF.map (fun b ↦
        if b then ⟨k.1 + 1, by have := k.isLt; omega⟩
        else ⟨k.1 - 1, by have := k.isLt; omega⟩) := by
  have hnot : ¬ (k.1 = 0 ∨ k.1 = m) := by omega
  rw [cheburatorPMF, dite_eq_right_of_eq_false (eq_false hnot)]
  rfl

@[simp]
private lemma cheburatorPMF_apply_interior_succ {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) :
    cheburatorPMF m k ⟨k.1 + 1, by have := k.isLt; omega⟩ = 2⁻¹ := by
  rw [cheburatorPMF_interior hk0 hkm, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (⟨k.1 + 1, by have := k.isLt; omega⟩ : Fin (m + 1)) ≠
      ⟨k.1 - 1, by have := k.isLt; omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [fairCoinPMF, hne]

@[simp]
private lemma cheburatorPMF_apply_interior_pred {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) :
    cheburatorPMF m k ⟨k.1 - 1, by have := k.isLt; omega⟩ = 2⁻¹ := by
  rw [cheburatorPMF_interior hk0 hkm, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin (m + 1)) ≠
      ⟨k.1 + 1, by have := k.isLt; omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [fairCoinPMF, hne]

private lemma cheburatorPMF_apply_interior_other {m : ℕ} {k y : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) (hsucc : y.1 ≠ k.1 + 1) (hpred : y.1 ≠ k.1 - 1) :
    cheburatorPMF m k y = 0 := by
  rw [cheburatorPMF_interior hk0 hkm, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : y ≠ ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦ hsucc (congrArg Fin.val h)
  have h2 : y ≠ ⟨k.1 - 1, by have := k.isLt; omega⟩ := fun h ↦ hpred (congrArg Fin.val h)
  simp [h1, h2]

/-- State `0` is an absorbing state of `cheburatorKernel m`. -/
@[simp]
theorem cheburatorKernel_apply_zero (m : ℕ) :
    cheburatorKernel m 0 = MeasureTheory.Measure.dirac 0 := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply, cheburatorPMF_zero, PMF.toMeasure_pure]

/-- State `Fin.last m` is an absorbing state of `cheburatorKernel m`. -/
@[simp]
theorem cheburatorKernel_apply_last (m : ℕ) :
    cheburatorKernel m (Fin.last m) = MeasureTheory.Measure.dirac (Fin.last m) := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply, cheburatorPMF_last, PMF.toMeasure_pure]

/-- From any interior state `k` (`0 < k.1 < m`), the one-step transition mass to `k + 1` is
`2⁻¹`. -/
@[simp]
theorem cheburatorKernel_apply_interior_succ {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) :
    cheburatorKernel m k {⟨k.1 + 1, by have := k.isLt; omega⟩} = 2⁻¹ := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply_singleton,
    cheburatorPMF_apply_interior_succ hk0 hkm]

/-- From any interior state `k` (`0 < k.1 < m`), the one-step transition mass to `k - 1` is
`2⁻¹`. -/
@[simp]
theorem cheburatorKernel_apply_interior_pred {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) :
    cheburatorKernel m k {⟨k.1 - 1, by have := k.isLt; omega⟩} = 2⁻¹ := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply_singleton,
    cheburatorPMF_apply_interior_pred hk0 hkm]

/-- From any interior state `k` (`0 < k.1 < m`), all states other than `k + 1` and `k - 1` have
zero one-step transition mass. -/
theorem cheburatorKernel_apply_interior_other {m : ℕ} {k y : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) (hsucc : y.1 ≠ k.1 + 1) (hpred : y.1 ≠ k.1 - 1) :
    cheburatorKernel m k {y} = 0 := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply_singleton,
    cheburatorPMF_apply_interior_other hk0 hkm hsucc hpred]

/-- For `0 < m`, every state `k : Fin (m + 1)` reaches at least one absorbing boundary endpoint in
`{0, Fin.last m}` with positive multi-step probability. -/
theorem cheburatorKernel_reaches_boundary {m : ℕ} (_hm : 0 < m) (k : Fin (m + 1)) :
    ∃ y ∈ ({0, Fin.last m} : Set (Fin (m + 1))), (cheburatorKernel m).Reaches k y := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, m - k.1 = d := ⟨_, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkm : k.1 = m := by have := k.isLt; omega
    have hkeq : k = Fin.last m := Fin.ext hkm
    refine ⟨Fin.last m, Or.inr rfl, ?_⟩
    rw [hkeq]
    exact Kernel.Reaches.refl _
  | succ d ih =>
    by_cases hk0 : k.1 = 0
    · have hkeq : k = 0 := Fin.ext hk0
      refine ⟨0, Or.inl rfl, ?_⟩
      rw [hkeq]
      exact Kernel.Reaches.refl _
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hk_lt : k.1 < m := by have := k.isLt; omega
      let k' : Fin (m + 1) := ⟨k.1 + 1, by have := k.isLt; omega⟩
      have hpos : 0 < cheburatorKernel m k {k'} := by
        rw [cheburatorKernel_apply_interior_succ hk_pos hk_lt]
        exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
      obtain ⟨y, hy, hreach⟩ := ih k' (by dsimp [k']; omega)
      exact ⟨y, hy, (Kernel.reaches_of_pos hpos).trans hreach⟩

private lemma fairCoinPMF_map_not :
    fairCoinPMF.map Bool.not = fairCoinPMF := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [fairCoinPMF]

private lemma cheburatorPMF_map_rev (m : ℕ) (k : Fin (m + 1)) :
    (cheburatorPMF m k).map Fin.rev = cheburatorPMF m (Fin.rev k) := by
  by_cases hbd : k.1 = 0 ∨ k.1 = m
  · have hrev_bd : (Fin.rev k).1 = 0 ∨ (Fin.rev k).1 = m := by
      rw [Fin.val_rev]
      rcases hbd with h0 | hm
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have h1 : cheburatorPMF m k = PMF.pure k := by
      rw [cheburatorPMF, dite_eq_left_of_eq_true (eq_true hbd)]
    have h2 : cheburatorPMF m (Fin.rev k) = PMF.pure (Fin.rev k) := by
      rw [cheburatorPMF, dite_eq_left_of_eq_true (eq_true hrev_bd)]
    rw [h1, h2, PMF.pure_map]
  · have hk0 : 0 < k.1 := by omega
    have hkm : k.1 < m := by have := k.isLt; omega
    have hr0 : 0 < (Fin.rev k).1 := by rw [Fin.val_rev]; omega
    have hrm : (Fin.rev k).1 < m := by rw [Fin.val_rev]; omega
    rw [cheburatorPMF_interior hk0 hkm, cheburatorPMF_interior hr0 hrm, PMF.map_comp]
    nth_rw 2 [← fairCoinPMF_map_not]
    rw [PMF.map_comp]
    refine congrArg (fun f ↦ fairCoinPMF.map f) (funext fun b ↦ ?_)
    cases b <;> ext <;> simp [Fin.val_rev] <;> omega

/-- Mirror reflection `Fin.rev` commutes with the one-step transition distribution of
`cheburatorKernel m`: pushing forward `cheburatorKernel m k` by `Fin.rev` yields
`cheburatorKernel m (Fin.rev k)`. -/
theorem cheburatorKernel_map_rev (m : ℕ) (k : Fin (m + 1)) :
    (cheburatorKernel m k).map Fin.rev = cheburatorKernel m (Fin.rev k) := by
  rw [cheburatorKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply,
    PMF.toMeasure_map Fin.rev (cheburatorPMF m k) (measurable_of_countable Fin.rev),
    cheburatorPMF_map_rev]

private lemma markovChainLaw_map_rev (m : ℕ) (k : Fin (m + 1)) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac k) (cheburatorKernel m)).map
        (fun ω : ℕ → Fin (m + 1) ↦ fun n ↦ Fin.rev (ω n)) =
      TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (Fin.rev k)) (cheburatorKernel m) := by
  set μ := TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac k) (cheburatorKernel m)
  let X : ℕ → (ℕ → Fin (m + 1)) → Fin (m + 1) := fun n ω ↦ Fin.rev (ω n)
  have hX : ∀ n, AEMeasurable (X n) μ := fun n ↦
    ((measurable_of_countable Fin.rev).comp (measurable_pi_apply n) : Measurable (X n)).aemeasurable
  have hlaw : HasLaw (fun ω n ↦ X n ω)
      (TauCeti.Probability.markovChainLaw
        (MeasureTheory.Measure.dirac (Fin.rev k)) (cheburatorKernel m)) μ := by
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (MeasureTheory.Measure.dirac (Fin.rev k)) (cheburatorKernel m) hX]
    intro n w
    let g : (Fin (n + 1) → Fin (m + 1)) → (Fin (n + 1) → Fin (m + 1)) :=
      fun u i ↦ Fin.rev (u i)
    have hg_meas : Measurable g :=
      measurable_pi_iff.mpr fun i ↦ (measurable_of_countable Fin.rev).comp (measurable_pi_apply i)
    have hpre_eq : prefixLaw μ X (n + 1) =
        (prefixLaw μ (fun i ω ↦ ω i) (n + 1)).map g := by
      rw [prefixLaw_def, blockLaw_def, prefixLaw_def, blockLaw_def,
        Measure.map_map hg_meas (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)]
      rfl
    have hpre_sing : g ⁻¹' ({w} : Set (Fin (n + 1) → Fin (m + 1))) =
        {fun i ↦ Fin.rev (w i)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, g]
      refine forall_congr' fun i ↦ ?_
      exact ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
    rw [hpre_eq, Measure.map_apply hg_meas (measurableSet_singleton w), hpre_sing,
      Measure.markovChainLaw_prefixLaw_singleton]
    have hdir : (MeasureTheory.Measure.dirac k : Measure (Fin (m + 1))) {Fin.rev (w 0)} =
        (MeasureTheory.Measure.dirac (Fin.rev k) : Measure (Fin (m + 1))) {w 0} := by
      by_cases hw0 : w 0 = Fin.rev k
      · rw [hw0, Fin.rev_rev, Measure.dirac_apply_of_mem (Set.mem_singleton k),
          Measure.dirac_apply_of_mem (Set.mem_singleton (Fin.rev k))]
      · have hw0' : Fin.rev (w 0) ≠ k := fun h ↦ hw0 (by rw [← h, Fin.rev_rev])
        rw [Measure.dirac_apply' k (measurableSet_singleton _),
          Measure.dirac_apply' (Fin.rev k) (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hw0'.symm),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hw0))]
    rw [hdir]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← cheburatorKernel_map_rev m (w i.castSucc),
      Measure.map_apply (measurable_of_countable Fin.rev) (measurableSet_singleton _)]
    have hsing : (Fin.rev ⁻¹' ({Fin.rev (w i.succ)} : Set (Fin (m + 1)))) = {w i.succ} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Fin.rev_inj.mp h, fun h ↦ congrArg Fin.rev h⟩
    rw [hsing]
  exact hlaw.map_eq

private lemma hittingAfter_image_rev {m : ℕ} (D : Set (Fin (m + 1)))
    (ω : ℕ → Fin (m + 1)) :
    hittingAfter (fun n w ↦ w n) (Fin.rev '' D) 0 (fun n ↦ Fin.rev (ω n)) =
      hittingAfter (fun n w ↦ w n) D 0 ω := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  rw [hittingAfter_le_iff (i := n), hittingAfter_le_iff (i := n)]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨x, hx, hfx⟩ ↦ (Fin.rev_inj.mp hfx) ▸ hx, fun hj ↦ ⟨ω j, hj, rfl⟩⟩

/-- Mirror symmetry for exit-before-set probabilities: reflecting target sets `B` and `C` and
starting state `k` under `Fin.rev` leaves `hitBeforeProb` unchanged. -/
theorem cheburatorKernel_hitBeforeProb_rev (m : ℕ) (B C : Set (Fin (m + 1)))
    (k : Fin (m + 1)) :
    (cheburatorKernel m).hitBeforeProb (Fin.rev '' B) (Fin.rev '' C) (Fin.rev k) =
      (cheburatorKernel m).hitBeforeProb B C k := by
  rw [Kernel.hitBeforeProb_def, Kernel.hitBeforeProb_def, ← markovChainLaw_map_rev m k,
    measureReal_def, measureReal_def]
  have hmeas : Measurable (fun ω : ℕ → Fin (m + 1) ↦ fun n ↦ Fin.rev (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_countable Fin.rev).comp (measurable_pi_apply n)
  rw [Measure.map_apply hmeas
    (measurableSet_hitBeforeEvent MeasurableSet.of_discrete MeasurableSet.of_discrete)]
  have hpre : ((fun ω : ℕ → Fin (m + 1) ↦ fun n ↦ Fin.rev (ω n)) ⁻¹'
      hitBeforeEvent (Fin.rev '' B) (Fin.rev '' C)) = hitBeforeEvent B C := by
    ext ω
    simp only [Set.mem_preimage, mem_hitBeforeEvent_iff,
      hittingAfter_image_rev B ω, hittingAfter_image_rev C ω]
  rw [hpre]

/-- Mirror symmetry for mean set hitting times: reflecting the target set `A` and starting state
`k` under `Fin.rev` preserves `(cheburatorKernel m).meanSetHittingTime`. -/
theorem cheburatorKernel_meanSetHittingTime_rev (m : ℕ) (A : Set (Fin (m + 1)))
    (k : Fin (m + 1)) :
    (cheburatorKernel m).meanSetHittingTime (Fin.rev '' A) (Fin.rev k) =
      (cheburatorKernel m).meanSetHittingTime A k := by
  rw [Kernel.meanSetHittingTime_def, Kernel.meanSetHittingTime_def, ← markovChainLaw_map_rev m k]
  have hmeas : Measurable (fun ω : ℕ → Fin (m + 1) ↦ fun n ↦ Fin.rev (ω n)) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_countable Fin.rev).comp (measurable_pi_apply n)
  have hf : Measurable (fun ω : ℕ → Fin (m + 1) ↦
      ENat.toENNReal (hittingAfter (fun n w ↦ w n) (Fin.rev '' A) 0 ω)) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        MeasurableSet.of_discrete).measurable'
  rw [lintegral_map hf hmeas]
  refine lintegral_congr fun ω ↦ ?_
  rw [hittingAfter_image_rev A ω]

/-! ### Short Table Problems (`m = 3`) -/

private lemma shortTable_rightFallProb_eq (k : Fin 4) :
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} k = (k.1 : ℝ) / 3 := by
  let u : Fin 4 → ℝ := fun z ↦ (z.1 : ℝ) / 3
  change (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} k = u k
  symm
  refine eq_hitBeforeProb_of_finite (cheburatorKernel 3) (Set.disjoint_singleton.mpr (by decide))
    (fun z ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_) k
  · obtain ⟨y, hy, hr⟩ := cheburatorKernel_reaches_boundary (by decide : 0 < 3) z
    refine ⟨y, ?_, hr⟩
    rcases hy with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rw [Set.mem_singleton_iff.mp hz]
    dsimp [u]
    norm_num
  · rw [Set.mem_singleton_iff.mp hz]
    dsimp [u]
    norm_num
  · rw [cheburatorKernel_def, integral_ofPMF_eq_sum]
    fin_cases z <;> dsimp
    · exact absurd (Or.inr rfl) hz
    · have hs1 : cheburatorPMF 3 1 2 = 2⁻¹ :=
        cheburatorPMF_apply_interior_succ (m := 3) (k := 1) (by decide) (by decide)
      have hs0 : cheburatorPMF 3 1 0 = 2⁻¹ :=
        cheburatorPMF_apply_interior_pred (m := 3) (k := 1) (by decide) (by decide)
      have hs1' : cheburatorPMF 3 1 1 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 1) (y := 1)
          (by decide) (by decide) (by decide) (by decide)
      have hs3 : cheburatorPMF 3 1 3 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 1) (y := 3)
          (by decide) (by decide) (by decide) (by decide)
      rw [Fin.sum_univ_four, hs0, hs1', hs1, hs3]
      dsimp [u]
      norm_num
    · have hs3 : cheburatorPMF 3 2 3 = 2⁻¹ :=
        cheburatorPMF_apply_interior_succ (m := 3) (k := 2) (by decide) (by decide)
      have hs1 : cheburatorPMF 3 2 1 = 2⁻¹ :=
        cheburatorPMF_apply_interior_pred (m := 3) (k := 2) (by decide) (by decide)
      have hs0 : cheburatorPMF 3 2 0 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 2) (y := 0)
          (by decide) (by decide) (by decide) (by decide)
      have hs2 : cheburatorPMF 3 2 2 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 2) (y := 2)
          (by decide) (by decide) (by decide) (by decide)
      rw [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
      dsimp [u]
      norm_num
    · exact absurd (Or.inl rfl) hz

/-- On the short table (`m = 3`), starting from the left edge (position `1`), the probability of
falling off the right edge (`3`) before the left edge (`0`) equals `1 / 3`. -/
theorem shortTable_rightFallProb_one :
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 1 = 1 / 3 := by
  rw [shortTable_rightFallProb_eq 1]
  norm_num

/-- On the short table (`m = 3`), starting from the right edge (position `2`), the probability of
falling off the right edge (`3`) before the left edge (`0`) equals `2 / 3`. -/
theorem shortTable_rightFallProb_two :
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 2 = 2 / 3 := by
  rw [shortTable_rightFallProb_eq 2]
  norm_num

/-- The four right-exit probabilities `0, p₁, p₂, 1` on the short table form an arithmetic
progression: each interior value is the arithmetic mean of its two neighbors. -/
theorem shortTable_arithmetic_progression :
    (0 : ℝ) + (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 2 =
      2 * (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 1 ∧
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 1 + 1 =
      2 * (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} 2 := by
  rw [shortTable_rightFallProb_one, shortTable_rightFallProb_two]
  constructor <;> norm_num

private lemma shortTable_leftFallProb_eq (k : Fin 4) :
    (cheburatorKernel 3).hitBeforeProb {0} {Fin.last 3} k =
      (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} (Fin.rev k) := by
  have h1 : (Fin.rev '' ({Fin.last 3} : Set (Fin 4))) = {0} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by rw [h]; rfl⟩
  have h2 : (Fin.rev '' ({0} : Set (Fin 4))) = {Fin.last 3} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by rw [h]; rfl⟩
  have hsym := cheburatorKernel_hitBeforeProb_rev 3 {Fin.last 3} {0} (Fin.rev k)
  rw [h1, h2, Fin.rev_rev] at hsym
  exact hsym

/-- On the short table (`m = 3`), starting from the left edge (position `1`), the probability of
falling off the left edge (`0`) before the right edge (`3`) equals `2 / 3`. -/
theorem shortTable_leftFallProb_one :
    (cheburatorKernel 3).hitBeforeProb {0} {Fin.last 3} 1 = 2 / 3 := by
  rw [shortTable_leftFallProb_eq 1, show Fin.rev (1 : Fin 4) = 2 from rfl,
    shortTable_rightFallProb_two]

/-- On the short table (`m = 3`), starting from the right edge (position `2`), the probability of
falling off the left edge (`0`) before the right edge (`3`) equals `1 / 3`. -/
theorem shortTable_leftFallProb_two :
    (cheburatorKernel 3).hitBeforeProb {0} {Fin.last 3} 2 = 1 / 3 := by
  rw [shortTable_leftFallProb_eq 2, show Fin.rev (2 : Fin 4) = 1 from rfl,
    shortTable_rightFallProb_one]

/-- From either interior position `k ∈ {1, 2}` on the short table, the right-exit and left-exit
probabilities sum to `1`. -/
theorem shortTable_fallProb_add_eq_one {k : Fin 4} (hk : k ∈ ({1, 2} : Set (Fin 4))) :
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} k +
      (cheburatorKernel 3).hitBeforeProb {0} {Fin.last 3} k = 1 := by
  rcases hk with rfl | rfl
  · rw [shortTable_rightFallProb_one, shortTable_leftFallProb_one]
    norm_num
  · rw [shortTable_rightFallProb_two, shortTable_leftFallProb_two]
    norm_num

private lemma shortTable_pow_absorbing_zero (n : ℕ) :
    ((cheburatorKernel 3 ^ n) 0) = MeasureTheory.Measure.dirac 0 := by
  induction n with
  | zero =>
    rw [show (cheburatorKernel 3 ^ 0 : Kernel (Fin 4) (Fin 4)) = Kernel.id from rfl,
      Kernel.id_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, Kernel.comp_apply, ih,
      Measure.dirac_bind (Kernel.measurable _), pow_one, cheburatorKernel_apply_zero]

private lemma shortTable_pow_absorbing_three (n : ℕ) :
    ((cheburatorKernel 3 ^ n) 3) = MeasureTheory.Measure.dirac 3 := by
  induction n with
  | zero =>
    rw [show (cheburatorKernel 3 ^ 0 : Kernel (Fin 4) (Fin 4)) = Kernel.id from rfl,
      Kernel.id_apply]
  | succ n ih =>
    rw [Nat.add_comm n 1, Kernel.pow_add, Kernel.comp_apply, ih,
      Measure.dirac_bind (Kernel.measurable _), pow_one,
      show (3 : Fin 4) = Fin.last 3 from rfl, cheburatorKernel_apply_last]

private lemma shortTable_pow_interior_sum (n : ℕ) :
    ∀ x ∈ ({1, 2} : Set (Fin 4)),
      ((cheburatorKernel 3 ^ n) x) {1} + ((cheburatorKernel 3 ^ n) x) {2} =
        (2⁻¹ : ℝ≥0∞) ^ n := by
  induction n with
  | zero =>
    intro x hx
    rw [show (cheburatorKernel 3 ^ 0 : Kernel (Fin 4) (Fin 4)) = Kernel.id from rfl,
      Kernel.id_apply]
    rcases hx with rfl | rfl <;> simp
  | succ n ih =>
    intro x hx
    have hstep : ∀ y : Fin 4, ((cheburatorKernel 3 ^ (1 + n)) x) {y} =
        ∑ z : Fin 4, cheburatorKernel 3 x {z} * ((cheburatorKernel 3 ^ n) z) {y} := fun y ↦ by
      rw [Kernel.pow_add_apply_singleton, tsum_fintype, pow_one]
    have h01 : ((cheburatorKernel 3 ^ n) 0) {1} = 0 := by
      rw [shortTable_pow_absorbing_zero]; simp
    have h02 : ((cheburatorKernel 3 ^ n) 0) {2} = 0 := by
      rw [shortTable_pow_absorbing_zero]; simp
    have h31 : ((cheburatorKernel 3 ^ n) 3) {1} = 0 := by
      rw [shortTable_pow_absorbing_three]; simp
    have h32 : ((cheburatorKernel 3 ^ n) 3) {2} = 0 := by
      rw [shortTable_pow_absorbing_three]; simp
    rw [Nat.add_comm n 1]
    rcases hx with rfl | rfl
    · have hk0 : cheburatorKernel 3 1 {0} = 2⁻¹ :=
        cheburatorKernel_apply_interior_pred (m := 3) (k := 1) (by decide) (by decide)
      have hk2 : cheburatorKernel 3 1 {2} = 2⁻¹ :=
        cheburatorKernel_apply_interior_succ (m := 3) (k := 1) (by decide) (by decide)
      have hk1 : cheburatorKernel 3 1 {1} = 0 :=
        cheburatorKernel_apply_interior_other (m := 3) (k := 1) (y := 1)
          (by decide) (by decide) (by decide) (by decide)
      have hk3 : cheburatorKernel 3 1 {3} = 0 :=
        cheburatorKernel_apply_interior_other (m := 3) (k := 1) (y := 3)
          (by decide) (by decide) (by decide) (by decide)
      rw [hstep 1, hstep 2, Fin.sum_univ_four, Fin.sum_univ_four,
        hk0, hk1, hk2, hk3, h01, h02, h31, h32]
      simp only [mul_zero, zero_mul, zero_add, add_zero]
      rw [← mul_add, ih 2 (Or.inr rfl), Nat.add_comm 1 n, pow_succ']
    · have hk1 : cheburatorKernel 3 2 {1} = 2⁻¹ :=
        cheburatorKernel_apply_interior_pred (m := 3) (k := 2) (by decide) (by decide)
      have hk3 : cheburatorKernel 3 2 {3} = 2⁻¹ :=
        cheburatorKernel_apply_interior_succ (m := 3) (k := 2) (by decide) (by decide)
      have hk0 : cheburatorKernel 3 2 {0} = 0 :=
        cheburatorKernel_apply_interior_other (m := 3) (k := 2) (y := 0)
          (by decide) (by decide) (by decide) (by decide)
      have hk2 : cheburatorKernel 3 2 {2} = 0 :=
        cheburatorKernel_apply_interior_other (m := 3) (k := 2) (y := 2)
          (by decide) (by decide) (by decide) (by decide)
      rw [hstep 1, hstep 2, Fin.sum_univ_four, Fin.sum_univ_four,
        hk0, hk1, hk2, hk3, h01, h02, h31, h32]
      simp only [mul_zero, zero_mul, zero_add, add_zero]
      rw [← mul_add, ih 1 (Or.inl rfl), Nat.add_comm 1 n, pow_succ']

/-- Starting from either interior state `x ∈ {1, 2}` on the short table, the probability of
remaining on the table (`ω n = 1 ∨ ω n = 2`) after `n` steps equals `(2⁻¹) ^ n`. -/
theorem shortTable_survival_prob_pow {x : Fin 4} (hx : x ∈ ({1, 2} : Set (Fin 4))) (n : ℕ) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x)
      (cheburatorKernel 3) {ω | ω n = 1 ∨ ω n = 2} = (2⁻¹ : ℝ≥0∞) ^ n := by
  have hev : {ω : ℕ → Fin 4 | ω n = 1 ∨ ω n = 2} =
      (fun ω : ℕ → Fin 4 ↦ ω n) ⁻¹' ({1, 2} : Set (Fin 4)) := by
    ext ω
    simp
  rw [hev, ← Measure.map_apply (measurable_pi_apply n) MeasurableSet.of_discrete,
    Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _),
    Set.insert_eq (1 : Fin 4) {2},
    measure_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 2)]
  exact shortTable_pow_interior_sum n x hx

/-- Starting from either interior state `x ∈ {1, 2}` on the short table, the probability of
remaining on the table after `n` steps converges to `0` as `n → ∞`. -/
theorem shortTable_survival_prob_tendsto_zero {x : Fin 4}
    (hx : x ∈ ({1, 2} : Set (Fin 4))) :
    Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac x)
        (cheburatorKernel 3) {ω | ω n = 1 ∨ ω n = 2})
      Filter.atTop (nhds 0) := by
  simp_rw [shortTable_survival_prob_pow hx]
  have hreal : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2⁻¹ : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  refine hreal.congr fun n ↦ ?_
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma shortTable_expectedSteps_eq (k : Fin 4) :
    (cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} k ≠ ⊤ ∧
      ((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} k).toReal =
        ![(0 : ℝ), 2, 2, 0] k := by
  let v : Fin 4 → ℝ := ![0, 2, 2, 0]
  have h := eq_toReal_meanSetHittingTime_of_finite (cheburatorKernel 3)
    (cheburatorKernel_reaches_boundary (by decide : 0 < 3))
    (v := v) (fun z hz ↦ ?_) (fun z hz ↦ ?_) k
  · exact ⟨h.1, h.2.symm⟩
  · rcases hz with rfl | rfl <;> rfl
  · rw [cheburatorKernel_def, integral_ofPMF_eq_sum]
    fin_cases z <;> dsimp
    · exact absurd (Or.inl rfl) hz
    · have hs2 : cheburatorPMF 3 1 2 = 2⁻¹ :=
        cheburatorPMF_apply_interior_succ (m := 3) (k := 1) (by decide) (by decide)
      have hs0 : cheburatorPMF 3 1 0 = 2⁻¹ :=
        cheburatorPMF_apply_interior_pred (m := 3) (k := 1) (by decide) (by decide)
      have hs1 : cheburatorPMF 3 1 1 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 1) (y := 1)
          (by decide) (by decide) (by decide) (by decide)
      have hs3 : cheburatorPMF 3 1 3 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 1) (y := 3)
          (by decide) (by decide) (by decide) (by decide)
      rw [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
      dsimp [v]
      norm_num
    · have hs3 : cheburatorPMF 3 2 3 = 2⁻¹ :=
        cheburatorPMF_apply_interior_succ (m := 3) (k := 2) (by decide) (by decide)
      have hs1 : cheburatorPMF 3 2 1 = 2⁻¹ :=
        cheburatorPMF_apply_interior_pred (m := 3) (k := 2) (by decide) (by decide)
      have hs0 : cheburatorPMF 3 2 0 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 2) (y := 0)
          (by decide) (by decide) (by decide) (by decide)
      have hs2 : cheburatorPMF 3 2 2 = 0 :=
        cheburatorPMF_apply_interior_other (m := 3) (k := 2) (y := 2)
          (by decide) (by decide) (by decide) (by decide)
      rw [Fin.sum_univ_four, hs0, hs1, hs2, hs3]
      dsimp [v]
      norm_num
    · exact absurd (Or.inr rfl) hz

/-- On the short table (`m = 3`), starting from position `1`, the expected number of steps until
falling off either edge equals `2`. -/
theorem shortTable_expectedSteps_one :
    ((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} 1).toReal = 2 :=
  (shortTable_expectedSteps_eq 1).2

/-- On the short table (`m = 3`), starting from position `2`, the expected number of steps until
falling off either edge equals `2`. -/
theorem shortTable_expectedSteps_two :
    ((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} 2).toReal = 2 :=
  (shortTable_expectedSteps_eq 2).2

/-- For every state `k : Fin 4`, the short-table absorbing walk `cheburatorKernel 3` agrees with
the symmetric nearest-neighbor random walk `TauCeti.Probability.integerWalk (1 / 2)` on `ℤ`
stopped at `{0, 3}` for right-exit probabilities, left-exit probabilities, and mean exit times. -/
theorem shortTable_integerWalk_agreement (k : Fin 4) :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    (cheburatorKernel 3).hitBeforeProb {Fin.last 3} {0} k =
      (TauCeti.Probability.integerWalk pHalf).hitBeforeProb {3} {0} (k.1 : ℤ) ∧
    (cheburatorKernel 3).hitBeforeProb {0} {Fin.last 3} k =
      (TauCeti.Probability.integerWalk pHalf).hitBeforeProb {0} {3} (k.1 : ℤ) ∧
    (cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} k =
      (TauCeti.Probability.integerWalk pHalf).meanSetHittingTime {0, 3} (k.1 : ℤ) ∧
    ((cheburatorKernel 3).meanSetHittingTime {0, Fin.last 3} k).toReal =
      ((TauCeti.Probability.integerWalk pHalf).meanSetHittingTime {0, 3} (k.1 : ℤ)).toReal := by
  intro pHalf
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  have hk0 : (0 : ℤ) ≤ (k.1 : ℤ) := Int.natCast_nonneg k.1
  have hk3 : (k.1 : ℤ) ≤ 3 := by have := k.isLt; omega
  have hR := integerWalk_hitBeforeProb_right_of_eq_half hp (by omega : (0 : ℤ) < 3) hk0 hk3
  have hL := integerWalk_hitBeforeProb_left_of_eq_half hp (by omega : (0 : ℤ) < 3) hk0 hk3
  have hM := integerWalk_meanSetHittingTime_pair_of_eq_half hp (by omega : (0 : ℤ) < 3) hk0 hk3
  have hMR :=
    integerWalk_toReal_meanSetHittingTime_pair_of_eq_half hp (by omega : (0 : ℤ) < 3) hk0 hk3
  fin_cases k <;> dsimp <;> dsimp at hR hL hM hMR
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR, (cheburatorKernel 3).hitBeforeProb_of_mem_right MeasurableSet.of_discrete (by simp)]
      norm_num
    · rw [hL, (cheburatorKernel 3).hitBeforeProb_of_mem_left MeasurableSet.of_discrete
        MeasurableSet.of_discrete (by simp) (by decide)]
      norm_num
    · rw [hM, show (3 : Fin 4) = Fin.last 3 from rfl,
        ← ENNReal.ofReal_toReal (shortTable_expectedSteps_eq 0).1,
        (shortTable_expectedSteps_eq 0).2]
      simp
    · rw [hMR, show (3 : Fin 4) = Fin.last 3 from rfl, (shortTable_expectedSteps_eq 0).2]
      norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_rightFallProb_one]; norm_num
    · rw [hL, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_leftFallProb_one]; norm_num
    · rw [hM, show (3 : Fin 4) = Fin.last 3 from rfl,
        ← ENNReal.ofReal_toReal (shortTable_expectedSteps_eq 1).1,
        shortTable_expectedSteps_one]
      norm_num
    · rw [hMR, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_expectedSteps_one]; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_rightFallProb_two]; norm_num
    · rw [hL, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_leftFallProb_two]; norm_num
    · rw [hM, show (3 : Fin 4) = Fin.last 3 from rfl,
        ← ENNReal.ofReal_toReal (shortTable_expectedSteps_eq 2).1,
        shortTable_expectedSteps_two]
      norm_num
    · rw [hMR, show (3 : Fin 4) = Fin.last 3 from rfl, shortTable_expectedSteps_two]; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR, (cheburatorKernel 3).hitBeforeProb_of_mem_left MeasurableSet.of_discrete
        MeasurableSet.of_discrete (by simp) (by decide)]
      norm_num
    · rw [hL, (cheburatorKernel 3).hitBeforeProb_of_mem_right MeasurableSet.of_discrete (by simp)]
      norm_num
    · rw [hM, (cheburatorKernel 3).meanSetHittingTime_eq_zero_of_mem
        MeasurableSet.of_discrete (Or.inr rfl)]
      simp
    · rw [hMR, (cheburatorKernel 3).meanSetHittingTime_eq_zero_of_mem
        MeasurableSet.of_discrete (Or.inr rfl), ENNReal.toReal_zero]
      norm_num

/-! ### City Graph Dog vs. Forgetful Owner Problem (`pics/gorod(1)`) -/

/-- Local neighborhood specification for the city graph problem: `man` is adjacent precisely to
`{home, v₁, v₂}`, `dog` is adjacent precisely to `{v₁, v₂}`, and `man, home, v₁, v₂` are distinct
as required (`man ≠ home`, `home ≠ v₁`, `home ≠ v₂`, `v₁ ≠ v₂`). -/
@[expose]
def IsCityCutout {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (home man dog v₁ v₂ : V) : Prop :=
  man ≠ home ∧ home ≠ v₁ ∧ home ≠ v₂ ∧ v₁ ≠ v₂ ∧
    G.neighborFinset man = {home, v₁, v₂} ∧ G.neighborFinset dog = {v₁, v₂}

/-- Full five-vertex cutout specification matching the diagram `pics/gorod(1)` in the city graph
problem: all five vertices `home, man, dog, v₁, v₂` are pairwise distinct, `man` has neighborhood
`{home, v₁, v₂}`, `dog` has neighborhood `{v₁, v₂}`, `home` is adjacent to `man` and `v₁` (not
`v₂`) with total degree `4`, and `v₁` and `v₂` are adjacent with total degrees `5` and `5`. -/
@[expose]
def IsFullFiveVertexCutout {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (home man dog v₁ v₂ : V) : Prop :=
  Pairwise (fun i j : Fin 5 ↦ ![home, man, dog, v₁, v₂] i ≠ ![home, man, dog, v₁, v₂] j) ∧
    G.neighborFinset man = {home, v₁, v₂} ∧
    G.neighborFinset dog = {v₁, v₂} ∧
    G.Adj home man ∧
    G.Adj home v₁ ∧
    ¬ G.Adj home v₂ ∧
    G.degree home = 4 ∧
    G.Adj v₁ v₂ ∧
    G.degree v₁ = 5 ∧
    G.degree v₂ = 5

/-- Every full five-vertex cutout `IsFullFiveVertexCutout` satisfies `IsCityCutout`. -/
theorem IsFullFiveVertexCutout.isCityCutout {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {home man dog v₁ v₂ : V}
    (h : IsFullFiveVertexCutout G home man dog v₁ v₂) :
    IsCityCutout G home man dog v₁ v₂ := by
  rcases h with ⟨hpw, hman, hdog, _⟩
  have h01 : home ≠ man := hpw (by decide : (0 : Fin 5) ≠ 1)
  have h03 : home ≠ v₁ := hpw (by decide : (0 : Fin 5) ≠ 3)
  have h04 : home ≠ v₂ := hpw (by decide : (0 : Fin 5) ≠ 4)
  have h34 : v₁ ≠ v₂ := hpw (by decide : (3 : Fin 5) ≠ 4)
  exact ⟨h01.symm, h03, h04, h34, hman, hdog⟩

private lemma city_dog_ne_home {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {home man dog v₁ v₂ : V} (hcut : IsCityCutout G home man dog v₁ v₂) :
    dog ≠ home := by
  rcases hcut with ⟨_, _, _, _, hman, hdog⟩
  have hhome_man : home ∈ G.neighborFinset man := by
    rw [hman]
    simp
  have hman_home : man ∈ G.neighborFinset home :=
    (G.mem_neighborFinset home man).mpr ((G.mem_neighborFinset man home).mp hhome_man).symm
  have hman_not_mem : man ∉ G.neighborFinset man := G.notMem_neighborFinset_self man
  rw [hman] at hman_not_mem
  have hmv1 : man ≠ v₁ := fun h ↦ hman_not_mem (by simp [h])
  have hmv2 : man ≠ v₂ := fun h ↦ hman_not_mem (by simp [h])
  intro hdh
  rw [← hdh, hdog] at hman_home
  simp [hmv1, hmv2] at hman_home

private lemma toReal_meanHittingTime_eq_one_add_avg {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {x home : V} (hx : x ≠ home) :
    (G.randomWalkKernel.meanHittingTime x home).toReal =
      1 + (∑ y ∈ G.neighborFinset x,
        (G.randomWalkKernel.meanHittingTime y home).toReal) / (G.degree x : ℝ) := by
  classical
  have hfin : ∀ z : V, G.randomWalkKernel.meanHittingTime z home ≠ ⊤ := fun z ↦ by
    have hcomm := SimpleGraph.commuteTime_randomWalkKernel_ne_top hConn z home
    rw [Kernel.commuteTime_def] at hcomm
    exact (ENNReal.add_ne_top.mp hcomm).1
  have hdeg_pos : 0 < G.degree x := by
    obtain ⟨w⟩ := hConn.preconnected x home
    cases w with
    | nil => exact absurd rfl hx
    | cons hadj _ => exact (G.degree_pos_iff_exists_adj x).mpr ⟨_, hadj⟩
  have hv_eq : vertexConductance G.unitConductance x = (G.degree x : ℝ) := by
    rw [G.vertexConductance_unitConductance, G.ncard_neighborSet]
  have hv_pos : 0 < vertexConductance G.unitConductance x := by
    rw [hv_eq]
    exact Nat.cast_pos.mpr hdeg_pos
  have hk_val : ∀ y : V, G.randomWalkKernel x {y} =
      if y ∈ G.neighborFinset x then ENNReal.ofReal (1 / (G.degree x : ℝ)) else 0 := fun y ↦ by
    rw [G.randomWalkKernel_def, conductanceKernel_apply_singleton_of_pos hv_pos, hv_eq]
    by_cases hy : y ∈ G.neighborFinset x
    · rw [ite_eq_left hy, G.unitConductance_of_adj ((G.mem_neighborFinset x y).mp hy),
        NNReal.coe_one]
    · rw [ite_eq_right hy, G.unitConductance_of_not_adj
        (mt (G.mem_neighborFinset x y).mpr hy), NNReal.coe_zero, zero_div, ENNReal.ofReal_zero]
  have hstep : G.randomWalkKernel.meanHittingTime x home =
      1 + ∑ y ∈ G.neighborFinset x,
        G.randomWalkKernel.meanHittingTime y home * ENNReal.ofReal (1 / (G.degree x : ℝ)) := by
    rw [Kernel.meanHittingTime_def,
      G.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral
        (measurableSet_singleton home) (Set.mem_singleton_iff.not.mpr hx)]
    simp_rw [← Kernel.meanHittingTime_def]
    rw [lintegral_fintype]
    congr 1
    have hterm : (fun y : V ↦ G.randomWalkKernel.meanHittingTime y home *
        G.randomWalkKernel x {y}) =
        fun y : V ↦ if y ∈ G.neighborFinset x then
          G.randomWalkKernel.meanHittingTime y home * ENNReal.ofReal (1 / (G.degree x : ℝ))
        else 0 := funext fun y ↦ by
      rw [hk_val y]
      split_ifs <;> simp
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_ne : (∑ y ∈ G.neighborFinset x,
      G.randomWalkKernel.meanHittingTime y home * ENNReal.ofReal (1 / (G.degree x : ℝ))) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun y _ ↦ ENNReal.mul_ne_top (hfin y) ENNReal.ofReal_ne_top
  rw [hstep, ENNReal.toReal_add ENNReal.one_ne_top hsum_ne, ENNReal.toReal_one,
    ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top (hfin y) ENNReal.ofReal_ne_top]
  congr 1
  simp_rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (G.degree x : ℝ))]
  rw [← Finset.sum_mul, mul_one_div]

/-- In any connected finite simple graph `G` containing a city cutout `(home, man, dog, v₁, v₂)`,
the random-walk hitting times from `man` and `dog` to `home` are finite and satisfy
`E_man[H_home] = 1 + (E_{v₁}[H_home] + E_{v₂}[H_home]) / 3` and
`E_dog[H_home] = 1 + (E_{v₁}[H_home] + E_{v₂}[H_home]) / 2`. -/
theorem city_man_dog_expected_steps_rel {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {home man dog v₁ v₂ : V}
    (hcut : IsCityCutout G home man dog v₁ v₂) :
    G.randomWalkKernel.meanHittingTime man home ≠ ⊤ ∧
    G.randomWalkKernel.meanHittingTime dog home ≠ ⊤ ∧
    (G.randomWalkKernel.meanHittingTime man home).toReal =
      1 + ((G.randomWalkKernel.meanHittingTime v₁ home).toReal +
        (G.randomWalkKernel.meanHittingTime v₂ home).toReal) / 3 ∧
    (G.randomWalkKernel.meanHittingTime dog home).toReal =
      1 + ((G.randomWalkKernel.meanHittingTime v₁ home).toReal +
        (G.randomWalkKernel.meanHittingTime v₂ home).toReal) / 2 := by
  have hman_fin : G.randomWalkKernel.meanHittingTime man home ≠ ⊤ := by
    have hcomm := SimpleGraph.commuteTime_randomWalkKernel_ne_top hConn man home
    rw [Kernel.commuteTime_def] at hcomm
    exact (ENNReal.add_ne_top.mp hcomm).1
  have hdog_fin : G.randomWalkKernel.meanHittingTime dog home ≠ ⊤ := by
    have hcomm := SimpleGraph.commuteTime_randomWalkKernel_ne_top hConn dog home
    rw [Kernel.commuteTime_def] at hcomm
    exact (ENNReal.add_ne_top.mp hcomm).1
  have hdog_ne : dog ≠ home := city_dog_ne_home hcut
  rcases hcut with ⟨hman_ne, h01, h02, h12, hman_nb, hdog_nb⟩
  have hman_eq := toReal_meanHittingTime_eq_one_add_avg hConn hman_ne
  have hdog_eq := toReal_meanHittingTime_eq_one_add_avg hConn hdog_ne
  have hdeg_man : (G.degree man : ℝ) = 3 := by
    rw [← G.card_neighborFinset_eq_degree, hman_nb,
      Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_pair h12]
    norm_num
  have hdeg_dog : (G.degree dog : ℝ) = 2 := by
    rw [← G.card_neighborFinset_eq_degree, hdog_nb, Finset.card_pair h12]
    norm_num
  have hsum_man : (∑ y ∈ G.neighborFinset man,
      (G.randomWalkKernel.meanHittingTime y home).toReal) =
      (G.randomWalkKernel.meanHittingTime v₁ home).toReal +
        (G.randomWalkKernel.meanHittingTime v₂ home).toReal := by
    rw [hman_nb, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12,
      G.randomWalkKernel.meanHittingTime_self home, ENNReal.toReal_zero, zero_add]
  have hsum_dog : (∑ y ∈ G.neighborFinset dog,
      (G.randomWalkKernel.meanHittingTime y home).toReal) =
      (G.randomWalkKernel.meanHittingTime v₁ home).toReal +
        (G.randomWalkKernel.meanHittingTime v₂ home).toReal := by
    rw [hdog_nb, Finset.sum_pair h12]
  rw [hdeg_man, hsum_man] at hman_eq
  rw [hdeg_dog, hsum_dog] at hdog_eq
  exact ⟨hman_fin, hdog_fin, hman_eq, hdog_eq⟩

/-- **City graph dog vs. forgetful owner theorem.** Regardless of the structure of the rest of the
connected city graph `G`, the dog arrives home `1 / 3` of the owner's step duration earlier on
average (`(2 / 3) * E_dog[H_home] = E_man[H_home] - 1 / 3`), which equals `20` seconds when the
owner takes `60` seconds per block and the dog runs `1.5` times faster (`40` seconds per block). -/
theorem city_man_dog_expected_arrival_diff {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {home man dog v₁ v₂ : V}
    (hcut : IsCityCutout G home man dog v₁ v₂) :
    (G.randomWalkKernel.meanHittingTime man home).toReal -
      (2 / 3 : ℝ) * (G.randomWalkKernel.meanHittingTime dog home).toReal = 1 / 3 ∧
    60 * (G.randomWalkKernel.meanHittingTime man home).toReal -
      40 * (G.randomWalkKernel.meanHittingTime dog home).toReal = 20 := by
  obtain ⟨_, _, hman, hdog⟩ := city_man_dog_expected_steps_rel hConn hcut
  rw [hman, hdog]
  constructor <;> ring

private def cityWitnessRel (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 5 || v == 6)) ||
  (u == 1 && (v == 0 || v == 2 || v == 3)) ||
  (u == 2 && (v == 0 || v == 1 || v == 3 || v == 4 || v == 5)) ||
  (u == 3 && (v == 1 || v == 2 || v == 4 || v == 5 || v == 6)) ||
  (u == 4 && (v == 2 || v == 3)) ||
  (u == 5 && (v == 0 || v == 2 || v == 3)) ||
  (u == 6 && (v == 0 || v == 3))

private def cityWitnessGraph : SimpleGraph (Fin 7) where
  Adj u v := cityWitnessRel u v = true
  symm := ⟨fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [cityWitnessRel]⟩
  loopless := ⟨fun u hu ↦ by fin_cases u <;> simp [cityWitnessRel] at hu⟩

private instance : DecidableRel cityWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cityWitnessRel u v = true))

/-- Non-vacuity witness for the city graph problem: an explicit connected 7-vertex simple graph
`G : SimpleGraph (Fin 7)` (with `DiscreteMeasurableSpace (Fin 7)`) realizing the full 5-vertex
cutout `IsFullFiveVertexCutout G 0 1 4 2 3` from `pics/gorod(1)` (and hence `IsCityCutout`). -/
theorem exists_connected_cityGraph_with_cutout :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      DiscreteMeasurableSpace (Fin 7) ∧
      G.Connected ∧
      IsFullFiveVertexCutout G 0 1 4 2 3 ∧
      IsCityCutout G 0 1 4 2 3 := by
  have hconn : cityWitnessGraph.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : cityWitnessGraph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cityWitnessGraph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  have hfull : IsFullFiveVertexCutout cityWitnessGraph 0 1 4 2 3 := by
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  exact ⟨cityWitnessGraph, inferInstance, inferInstance, hconn, hfull, hfull.isCityCutout⟩

end Papers.arxiv_1701_00827

end
