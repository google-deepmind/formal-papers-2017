module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Gil, Anton Petrunin, "Walks on
   chains", arXiv:1701.00827 (v4), https://arxiv.org/abs/1701.00827v4. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1701_00827.ShortTableAndCity

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Cheburator on a Long Table, Drunkard's Walk, and Brownian Motion

This module formalizes the sections "Cheburator the Robot on a Long Table" ("Робот Чебуратор на
длинном столе") and "Brownian Motion" ("Броуновское движение") from Gil and Petrunin's *Walks on
chains* (`arXiv:1701.00827v4`).

First, we establish the discrete harmonic progression lemma `discreteHarmonic_segment_eq` on
`{0, ..., m}` and apply it to `cheburatorKernel (i + j)` to prove that starting `i` steps from
the left edge and `j` steps from the right edge (`0 < i + j`), Cheburator falls off the right edge
with probability `i / (i + j)` and off the left edge with probability `j / (i + j)`, summing to
`1`, and agreeing with `TauCeti.Probability.integerWalk (1 / 2)` on `{0, i + j}`.

Second, we formalize the paper's quadratic forward recurrence `longTable_steps_recurrence` and
boundary solution `longTable_steps_eq_of_bdry`, prove that the expected number of steps before
falling off either edge of the long table equals `i * j` (`longTable_expectedSteps`), deduce the
`n ^ 2` expected step count from the midpoint of an even table of length `2 * n`
(`evenTable_midpoint_expectedSteps`), and formalize the inverse step-length estimation formula
`δ = L / √(E[H])` for Brownian-type random walks (`brownian_stepLength_recovery`).

Third, we formalize both the position Markov chain `drunkardKernel N` on `Fin (N + 1)` and the
direction-augmented Markov chain `drunkardDirectedKernel N` on `Fin (N + 1) × Bool` for the
drunkard walking home from the bar (`pics/bar(1)`). We prove the exact first-coordinate kernel
projection `drunkardDirectedKernel_map_fst` and path-law lumping
`drunkardDirectedKernel_map_path_fst`, establish the closed-form expected step count `N ^ 2 - k ^ 2`
and expected bar visit count `N - k` for all `1 ≤ N`, and specialize to `N = 10` (`100` blocks
walked and `9` returns to the bar) in `drunkard_ten_problem`.

## Main declarations

* `Papers.arxiv_1701_00827.discreteHarmonic_segment_eq`: arithmetic progression solution to the
  1D discrete harmonic boundary-value problem on `{0, ..., m}`.
* `Papers.arxiv_1701_00827.longTable_rightFallProb`,
  `Papers.arxiv_1701_00827.longTable_leftFallProb`,
  `Papers.arxiv_1701_00827.longTable_rightFallProb_add_leftFallProb`,
  `Papers.arxiv_1701_00827.longTable_integerWalk_agreement`: long-table exit probabilities
  `i / (i + j)` and `j / (i + j)`, unit sum, and agreement with `integerWalk (1 / 2)`.
* `Papers.arxiv_1701_00827.longTable_steps_recurrence`,
  `Papers.arxiv_1701_00827.longTable_steps_eq_of_bdry`,
  `Papers.arxiv_1701_00827.longTable_expectedSteps`: forward quadratic recurrence solution and
  `i * j` expected step count on the long table.
* `Papers.arxiv_1701_00827.evenTable_midpoint_expectedSteps`,
  `Papers.arxiv_1701_00827.brownian_stepLength_recovery`: midpoint `n ^ 2` expected steps on an
  even table of length `2 * n` and step-length estimation from mean exit time.
* `Papers.arxiv_1701_00827.drunkardPMF`, `Papers.arxiv_1701_00827.drunkardKernel`,
  `Papers.arxiv_1701_00827.drunkardKernel_def`,
  `Papers.arxiv_1701_00827.drunkardKernel_apply_last`,
  `Papers.arxiv_1701_00827.drunkardKernel_apply_zero`,
  `Papers.arxiv_1701_00827.drunkardKernel_apply_interior_succ`,
  `Papers.arxiv_1701_00827.drunkardKernel_apply_interior_pred`,
  `Papers.arxiv_1701_00827.drunkardKernel_apply_interior_other`,
  `Papers.arxiv_1701_00827.drunkardDirectedPMF`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel_def`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel_map_fst`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel_map_path_fst`: undirected and directed
  drunkard walk kernels, transition evaluations, and exact coordinate lumping.
* `Papers.arxiv_1701_00827.drunkardKernel_reaches_home`,
  `Papers.arxiv_1701_00827.drunkardKernel_expectedSteps`,
  `Papers.arxiv_1701_00827.drunkardKernel_expectedBarVisits`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel_expectedSteps`,
  `Papers.arxiv_1701_00827.drunkardDirectedKernel_expectedBarVisits`,
  `Papers.arxiv_1701_00827.drunkard_ten_problem`: general `1 ≤ N` hitting times and pre-home
  bar visit counts for both chains, and the `N = 10` specialization (`100` blocks, `9` returns).

## Source correspondence

* Section "Cheburator the Robot on a Long Table" ("Робот Чебуратор на длинном столе") and figure
  `pics/dlinnyj-stol(1)`:
  `discreteHarmonic_segment_eq`, `longTable_rightFallProb`, `longTable_leftFallProb`,
  `longTable_rightFallProb_add_leftFallProb`, `longTable_integerWalk_agreement`,
  `longTable_steps_recurrence`, `longTable_steps_eq_of_bdry`, `longTable_expectedSteps`.
* Drunkard walking home from the bar and figure `pics/bar(1)` in Section "Cheburator the Robot on a
  Long Table":
  `drunkardPMF`, `drunkardKernel`, `drunkardKernel_def`, `drunkardKernel_apply_last`,
  `drunkardKernel_apply_zero`, `drunkardKernel_apply_interior_succ`,
  `drunkardKernel_apply_interior_pred`, `drunkardKernel_apply_interior_other`,
  `drunkardDirectedPMF`, `drunkardDirectedKernel`, `drunkardDirectedKernel_def`,
  `drunkardDirectedKernel_map_fst`, `drunkardDirectedKernel_map_path_fst`,
  `drunkardKernel_reaches_home`, `drunkardKernel_expectedSteps`,
  `drunkardKernel_expectedBarVisits`, `drunkardDirectedKernel_expectedSteps`,
  `drunkardDirectedKernel_expectedBarVisits`, `drunkard_ten_problem`.
* Section "Brownian Motion" ("Броуновское движение"):
  `evenTable_midpoint_expectedSteps`, `brownian_stepLength_recovery`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_1701_00827

/-! ### Discrete Harmonic Progressions and Long-Table Exit Probabilities -/

/-- **Discrete harmonic progression on a finite segment.** If `f : ℕ → ℝ` satisfies `f 0 = a`,
`f m = b` with `0 < m`, and the discrete harmonic mean relation
`f k = (1 / 2) * f (k - 1) + (1 / 2) * f (k + 1)` at every interior index `0 < k < m`, then
`f k = a + (b - a) * k / m` for all `k ≤ m`. -/
theorem discreteHarmonic_segment_eq {m : ℕ} (hm : 0 < m) {a b : ℝ} {f : ℕ → ℝ}
    (hf0 : f 0 = a) (hfm : f m = b)
    (hharm : ∀ k : ℕ, 0 < k → k < m → f k = (1 / 2 : ℝ) * f (k - 1) + (1 / 2 : ℝ) * f (k + 1))
    (k : ℕ) (hk : k ≤ m) :
    f k = a + (b - a) * (k : ℝ) / (m : ℝ) := by
  have hlin : ∀ n : ℕ, n ≤ m → f n = a + (n : ℝ) * (f 1 - a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | n
      · simp [hf0]
      · simp
      · have hharm' := hharm (n + 1) (by omega) (by omega)
        have ih1 := ih (n + 1) (by omega) (by omega)
        have ih0 := ih n (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hharm'
        push_cast at ih1 ih0 ⊢
        linarith
  have hm_eq : b = a + (m : ℝ) * (f 1 - a) := hfm ▸ hlin m le_rfl
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hstep : f 1 - a = (b - a) / (m : ℝ) := by
    field_simp
    linarith
  rw [hlin k hk, hstep]
  ring

private lemma integral_symmStepPMF_interior {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) (p : Fin (m + 1) → PMF (Fin (m + 1)))
    (hpred : p k ⟨k.1 - 1, by omega⟩ = 2⁻¹)
    (hsucc : p k ⟨k.1 + 1, by omega⟩ = 2⁻¹)
    (hother : ∀ y : Fin (m + 1), y.1 ≠ k.1 + 1 → y.1 ≠ k.1 - 1 → p k y = 0)
    (g : Fin (m + 1) → ℝ) :
    ∫ y, g y ∂(ProbabilityTheory.Kernel.ofPMF p k) =
      (1 / 2 : ℝ) * g ⟨k.1 - 1, by omega⟩ + (1 / 2 : ℝ) * g ⟨k.1 + 1, by omega⟩ := by
  rw [integral_ofPMF_eq_sum]
  let yPred : Fin (m + 1) := ⟨k.1 - 1, by omega⟩
  let ySucc : Fin (m + 1) := ⟨k.1 + 1, by omega⟩
  have hne : ySucc ≠ yPred := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [yPred, ySucc] at hv
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ yPred),
    ← Finset.add_sum_erase (Finset.univ.erase yPred) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ySucc⟩)]
  have hzero : ∀ y ∈ (Finset.univ.erase yPred).erase ySucc, (p k y).toReal * g y = 0 :=
    fun y hy ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hy
      rw [hother y (fun h ↦ hy.1 (Fin.ext h)) (fun h ↦ hy.2.1 (Fin.ext h))]
      simp
  rw [Finset.sum_eq_zero hzero, add_zero, hpred, hsucc]
  norm_num
  rfl

private lemma integral_cheburatorKernel_interior {m : ℕ} {k : Fin (m + 1)}
    (hk0 : 0 < k.1) (hkm : k.1 < m) (g : Fin (m + 1) → ℝ) :
    ∫ y, g y ∂(cheburatorKernel m k) =
      (1 / 2 : ℝ) * g ⟨k.1 - 1, by omega⟩ + (1 / 2 : ℝ) * g ⟨k.1 + 1, by omega⟩ := by
  rw [cheburatorKernel_def]
  refine integral_symmStepPMF_interior hk0 hkm (cheburatorPMF m) ?_ ?_ (fun y hy1 hy2 ↦ ?_) g
  · rw [← Kernel.ofPMF_apply_singleton, ← cheburatorKernel_def]
    exact cheburatorKernel_apply_interior_pred hk0 hkm
  · rw [← Kernel.ofPMF_apply_singleton, ← cheburatorKernel_def]
    exact cheburatorKernel_apply_interior_succ hk0 hkm
  · rw [← Kernel.ofPMF_apply_singleton, ← cheburatorKernel_def]
    exact cheburatorKernel_apply_interior_other hk0 hkm hy1 hy2

private lemma longTable_rightFallProb_of_fin {m : ℕ} (hm : 0 < m) (k : Fin (m + 1)) :
    (cheburatorKernel m).hitBeforeProb {Fin.last m} {0} k = (k.1 : ℝ) / (m : ℝ) := by
  let f : ℕ → ℝ := fun n ↦
    if hn : n ≤ m then
      (cheburatorKernel m).hitBeforeProb {Fin.last m} {0} ⟨n, by omega⟩
    else 1
  have hf0 : f 0 = 0 := by
    simp only [f, dite_eq_left (Nat.zero_le m)]
    exact (cheburatorKernel m).hitBeforeProb_of_mem_right MeasurableSet.of_discrete rfl
  have hfm : f m = 1 := by
    simp only [f, dite_eq_left (le_refl m)]
    have hne : (Fin.last m : Fin (m + 1)) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h
      simp at hv
      omega
    exact (cheburatorKernel m).hitBeforeProb_of_mem_left
      MeasurableSet.of_discrete MeasurableSet.of_discrete rfl (Set.mem_singleton_iff.not.mpr hne)
  have hharm : ∀ n : ℕ, 0 < n → n < m →
      f n = (1 / 2 : ℝ) * f (n - 1) + (1 / 2 : ℝ) * f (n + 1) := fun n hn0 hnm ↦ by
    let zn : Fin (m + 1) := ⟨n, by omega⟩
    have hzn_not : zn ∉ ({Fin.last m} ∪ {0} : Set (Fin (m + 1))) := by
      simp only [Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last, Fin.val_zero,
        zn]
      omega
    have hint := (cheburatorKernel m).hitBeforeProb_eq_integral
      MeasurableSet.of_discrete MeasurableSet.of_discrete hzn_not
    rw [integral_cheburatorKernel_interior hn0 hnm] at hint
    have hn_le : n ≤ m := by omega
    have hpred_le : n - 1 ≤ m := by omega
    have hsucc_le : n + 1 ≤ m := by omega
    simp only [f, dite_eq_left hn_le, dite_eq_left hpred_le, dite_eq_left hsucc_le]
    exact hint
  have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.isLt
  have hseg := discreteHarmonic_segment_eq hm hf0 hfm hharm k.1 hk_le
  simp only [f, dite_eq_left hk_le] at hseg
  rw [hseg]
  ring

/-- **Long-table right-edge fall probability.** Starting `i` steps from the left edge and `j` steps
from the right edge (`0 < i + j`), the probability that Cheburator falls off the right edge
`Fin.last (i + j)` before the left edge `0` equals `i / (i + j)`. -/
theorem longTable_rightFallProb (i j : ℕ) (hij : 0 < i + j) :
    (cheburatorKernel (i + j)).hitBeforeProb {Fin.last (i + j)} {0} ⟨i, by omega⟩ =
      (i : ℝ) / ((i : ℝ) + (j : ℝ)) := by
  rw [longTable_rightFallProb_of_fin hij ⟨i, by omega⟩]
  push_cast
  rfl

/-- **Long-table left-edge fall probability.** Starting `i` steps from the left edge and `j` steps
from the right edge (`0 < i + j`), the probability that Cheburator falls off the left edge `0`
before the right edge `Fin.last (i + j)` equals `j / (i + j)`. -/
theorem longTable_leftFallProb (i j : ℕ) (hij : 0 < i + j) :
    (cheburatorKernel (i + j)).hitBeforeProb {0} {Fin.last (i + j)} ⟨i, by omega⟩ =
      (j : ℝ) / ((i : ℝ) + (j : ℝ)) := by
  have h1 : (Fin.rev '' ({Fin.last (i + j)} : Set (Fin (i + j + 1)))) = {0} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨Fin.last (i + j), rfl, ?_⟩⟩
    · rintro ⟨w, rfl, rfl⟩
      ext
      simp
    · rw [hz]
      ext
      simp
  have h2 : (Fin.rev '' ({0} : Set (Fin (i + j + 1)))) = {Fin.last (i + j)} := by
    ext z
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨0, rfl, ?_⟩⟩
    · rintro ⟨w, rfl, rfl⟩
      ext
      simp
    · rw [hz]
      ext
      simp
  have hrev_pt : Fin.rev (⟨j, by omega⟩ : Fin (i + j + 1)) = ⟨i, by omega⟩ := by
    ext
    simp only [Fin.val_rev]
    omega
  have hsym := cheburatorKernel_hitBeforeProb_rev (i + j) {Fin.last (i + j)} {0} ⟨j, by omega⟩
  rw [h1, h2, hrev_pt] at hsym
  rw [hsym, longTable_rightFallProb_of_fin hij ⟨j, by omega⟩]
  push_cast
  rfl

/-- Starting from any position `i` steps from the left edge and `j` steps from the right edge
(`0 < i + j`), the probabilities of falling off the right edge and off the left edge sum to `1`. -/
theorem longTable_rightFallProb_add_leftFallProb (i j : ℕ) (hij : 0 < i + j) :
    (cheburatorKernel (i + j)).hitBeforeProb {Fin.last (i + j)} {0} ⟨i, by omega⟩ +
      (cheburatorKernel (i + j)).hitBeforeProb {0} {Fin.last (i + j)} ⟨i, by omega⟩ = 1 := by
  rw [longTable_rightFallProb i j hij, longTable_leftFallProb i j hij]
  have hne : (i : ℝ) + (j : ℝ) ≠ 0 := by exact_mod_cast hij.ne'
  field_simp

/-! ### Long-Table Expected Steps and Brownian Motion Step-Length Estimation -/

/-- **Quadratic forward recurrence on a finite chain.** Any sequence `s : ℕ → ℝ` with `s 0 = 0`
satisfying `s (k + 1) = 2 * s k - s (k - 1) - 2` for all `0 < k < m` has closed form
`s k = k * (s 1 - k + 1)` for every `k ≤ m`. -/
theorem longTable_steps_recurrence {m : ℕ} {s : ℕ → ℝ} (hs0 : s 0 = 0)
    (hrec : ∀ k : ℕ, 0 < k → k < m → s (k + 1) = 2 * s k - s (k - 1) - 2)
    (k : ℕ) (hk : k ≤ m) :
    s k = (k : ℝ) * (s 1 - (k : ℝ) + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp [hs0]
    · simp
    · have hrec' := hrec (k + 1) (by omega) (by omega)
      have ih1 := ih (k + 1) (by omega) (by omega)
      have ih0 := ih k (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hrec'
      push_cast at ih1 ih0 ⊢
      linarith

/-- **Quadratic boundary-value solution on `{0, ..., m}`.** If `0 < m`, `s 0 = 0`, `s m = 0`, and
`s (k + 1) = 2 * s k - s (k - 1) - 2` for all `0 < k < m`, then `s k = k * (m - k)` for all
`k ≤ m`. -/
theorem longTable_steps_eq_of_bdry {m : ℕ} (hm : 0 < m) {s : ℕ → ℝ} (hs0 : s 0 = 0)
    (hsm : s m = 0)
    (hrec : ∀ k : ℕ, 0 < k → k < m → s (k + 1) = 2 * s k - s (k - 1) - 2)
    (k : ℕ) (hk : k ≤ m) :
    s k = (k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
  have hm_eq := longTable_steps_recurrence hs0 hrec m le_rfl
  rw [hsm] at hm_eq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs1 : s 1 = (m : ℝ) - 1 := by
    have hfac : s 1 - (m : ℝ) + 1 = 0 := (mul_eq_zero.mp hm_eq.symm).resolve_left hm_ne
    linarith
  rw [longTable_steps_recurrence hs0 hrec k hk, hs1]
  ring

private lemma interior_quad_poisson_step {z N : ℕ} (hz : 0 < z) :
    (z : ℝ) * ((N : ℝ) - (z : ℝ)) =
      1 + ((1 / 2 : ℝ) * (((z - 1 : ℕ) : ℝ) * ((N : ℝ) - ((z - 1 : ℕ) : ℝ))) +
        (1 / 2 : ℝ) * (((z + 1 : ℕ) : ℝ) * ((N : ℝ) - ((z + 1 : ℕ) : ℝ)))) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

private lemma interior_lin_harmonic_step {z N : ℕ} (hz : 0 < z) :
    (N : ℝ) - (z : ℝ) =
      (1 / 2 : ℝ) * ((N : ℝ) - ((z - 1 : ℕ) : ℝ)) +
        (1 / 2 : ℝ) * ((N : ℝ) - ((z + 1 : ℕ) : ℝ)) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

private lemma interior_sq_poisson_step {z N : ℕ} (hz : 0 < z) :
    (N : ℝ) ^ 2 - (z : ℝ) ^ 2 =
      1 + ((1 / 2 : ℝ) * ((N : ℝ) ^ 2 - ((z - 1 : ℕ) : ℝ) ^ 2) +
        (1 / 2 : ℝ) * ((N : ℝ) ^ 2 - ((z + 1 : ℕ) : ℝ) ^ 2)) := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

private lemma longTable_expectedSteps_of_fin (m : ℕ) (k : Fin (m + 1)) :
    ((cheburatorKernel m).meanSetHittingTime {0, Fin.last m} k).toReal =
      (k.1 : ℝ) * ((m : ℝ) - (k.1 : ℝ)) := by
  by_cases hm : 0 < m
  · let v : Fin (m + 1) → ℝ := fun z ↦ (z.1 : ℝ) * ((m : ℝ) - (z.1 : ℝ))
    have h := eq_toReal_meanSetHittingTime_of_finite (cheburatorKernel m)
      (cheburatorKernel_reaches_boundary hm) (v := v)
      (fun z hz ↦ by
        rcases hz with rfl | rfl
        · simp [v]
        · simp [v])
      (fun z hz ↦ by
        have hk0 : 0 < z.1 := Nat.pos_of_ne_zero fun h0 ↦ hz (Or.inl (Fin.ext h0))
        have hkm : z.1 < m := by
          have hlt := z.isLt
          have hlast : (Fin.last m).1 = m := Fin.val_last m
          by_contra! hge
          exact hz (Or.inr (Fin.ext (by omega)))
        rw [integral_cheburatorKernel_interior hk0 hkm]
        exact interior_quad_poisson_step hk0)
      k
    exact h.2.symm
  · have hm0 : m = 0 := by omega
    subst hm0
    have hk0 : k = 0 := Fin.ext (by have := k.isLt; omega)
    subst hk0
    have hmem : (0 : Fin 1) ∈ ({0, Fin.last 0} : Set (Fin 1)) := Or.inl rfl
    rw [(cheburatorKernel 0).meanSetHittingTime_eq_zero_of_mem MeasurableSet.of_discrete hmem,
      ENNReal.toReal_zero]
    simp

/-- **Long-table expected step count.** Starting `i` steps from the left edge and `j` steps from
the right edge of a table of length `i + j`, the expected number of steps taken by Cheburator until
falling off either edge equals `i * j`. -/
theorem longTable_expectedSteps (i j : ℕ) :
    ((cheburatorKernel (i + j)).meanSetHittingTime {0, Fin.last (i + j)} ⟨i, by omega⟩).toReal =
      (i : ℝ) * (j : ℝ) := by
  rw [longTable_expectedSteps_of_fin (i + j) ⟨i, by omega⟩]
  push_cast
  ring

/-- **Agreement with the symmetric integer random walk.** For `0 < i + j`, Cheburator's walk on
`Fin (i + j + 1)` started at `i` has the exact same right-exit probability and real expected exit
duration as `TauCeti.Probability.integerWalk (1 / 2)` on `ℤ` started at `i` with barriers `0` and
`i + j`. -/
theorem longTable_integerWalk_agreement (i j : ℕ) (hij : 0 < i + j) :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num⟩
    (cheburatorKernel (i + j)).hitBeforeProb {Fin.last (i + j)} {0} ⟨i, by omega⟩ =
      (TauCeti.Probability.integerWalk pHalf).hitBeforeProb {(i + j : ℤ)} {0} (i : ℤ) ∧
    ((cheburatorKernel (i + j)).meanSetHittingTime {0, Fin.last (i + j)} ⟨i, by omega⟩).toReal =
      ((TauCeti.Probability.integerWalk pHalf).meanSetHittingTime
        {0, (i + j : ℤ)} (i : ℤ)).toReal := by
  intro pHalf
  have hp : (pHalf : ℝ) = 1 / 2 := rfl
  have hab : (0 : ℤ) < (i + j : ℤ) := by omega
  have hax : (0 : ℤ) ≤ (i : ℤ) := by omega
  have hxb : (i : ℤ) ≤ (i + j : ℤ) := by omega
  refine ⟨?_, ?_⟩
  · rw [longTable_rightFallProb i j hij,
      integerWalk_hitBeforeProb_right_of_eq_half hp hab hax hxb]
    simp
  · rw [longTable_expectedSteps i j,
      integerWalk_toReal_meanSetHittingTime_pair_of_eq_half hp hab hax hxb]
    push_cast
    ring

/-- **Even-table midpoint `n ^ 2` expected steps.** Starting from the exact midpoint `n` of a long
table of even length `2 * n`, the expected number of steps taken before falling off either edge
equals `n ^ 2`. -/
theorem evenTable_midpoint_expectedSteps (n : ℕ) :
    ((cheburatorKernel (2 * n)).meanSetHittingTime {0, Fin.last (2 * n)} ⟨n, by omega⟩).toReal =
      (n : ℝ) ^ 2 := by
  rw [longTable_expectedSteps_of_fin (2 * n) ⟨n, by omega⟩]
  push_cast
  ring

/-- **Brownian motion step-length estimation.** If the midpoint-to-edge distance `L` of an even
table of length `2 * n` (`0 < n`) satisfies `L = n * δ` for step length `δ > 0`, then `δ` is
recovered from the mean exit time `E[H]` as `δ = L / √(E[H])`. -/
theorem brownian_stepLength_recovery {n : ℕ} (hn : 0 < n) {L δ : ℝ} (hδ : 0 < δ)
    (hL : L = (n : ℝ) * δ) :
    δ = L / Real.sqrt
      (((cheburatorKernel (2 * n)).meanSetHittingTime {0, Fin.last (2 * n)}
        ⟨n, by omega⟩).toReal) := by
  have hL_pos : 0 < L := hL ▸ mul_pos (Nat.cast_pos.mpr hn) hδ
  rw [evenTable_midpoint_expectedSteps n, Real.sqrt_sq (Nat.cast_nonneg n),
    ← Real.sqrt_sq hL_pos.le, hL, mul_pow, Real.sqrt_mul (sq_nonneg (n : ℝ)),
    Real.sqrt_sq (Nat.cast_nonneg n), Real.sqrt_sq hδ.le]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-! ### Drunkard Walking Home from the Bar (`pics/bar(1)`) -/

/-- One-step transition probability mass function on `Fin (N + 1)` for the drunkard walking home
from the bar (`0`) to home (`Fin.last N`): state `N` is absorbing, state `0` steps deterministically
to `min 1 N`, and every interior state `0 < k < N` steps to `k + 1` or `k - 1` with probability
`2⁻¹` each. -/
@[expose]
def drunkardPMF (N : ℕ) (k : Fin (N + 1)) : PMF (Fin (N + 1)) :=
  if _hN : k.1 = N then
    PMF.pure k
  else if _h0 : k.1 = 0 then
    PMF.pure ⟨min 1 N, by omega⟩
  else
    (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
      simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map (fun b ↦
      if b then ⟨k.1 + 1, by have := k.isLt; omega⟩
      else ⟨k.1 - 1, by have := k.isLt; omega⟩)

/-- Homogeneous Markov transition kernel on `Fin (N + 1)` for the drunkard's position walk. -/
@[expose]
def drunkardKernel (N : ℕ) : ProbabilityTheory.Kernel (Fin (N + 1)) (Fin (N + 1)) :=
  ProbabilityTheory.Kernel.ofPMF (drunkardPMF N)

/-- `drunkardKernel N` is a Markov transition kernel on `Fin (N + 1)`. -/
instance instIsMarkovKernelDrunkardKernel (N : ℕ) :
    ProbabilityTheory.IsMarkovKernel (drunkardKernel N) := by
  rw [drunkardKernel]
  infer_instance

/-- Definitional expansion of `drunkardKernel`. -/
theorem drunkardKernel_def (N : ℕ) :
    drunkardKernel N = ProbabilityTheory.Kernel.ofPMF (drunkardPMF N) :=
  rfl

@[simp]
private lemma drunkardPMF_last (N : ℕ) :
    drunkardPMF N (Fin.last N) = PMF.pure (Fin.last N) := by
  simp [drunkardPMF]

private lemma drunkardPMF_zero {N : ℕ} (hN : 1 ≤ N) :
    drunkardPMF N 0 = PMF.pure ⟨1, by omega⟩ := by
  have h0N : (0 : Fin (N + 1)).1 ≠ N := by simp; omega
  have h00 : (0 : Fin (N + 1)).1 = 0 := rfl
  rw [drunkardPMF, dite_eq_right h0N, dite_eq_left h00]
  congr 1
  ext
  simp [min_eq_left hN]

private lemma drunkardPMF_interior {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    drunkardPMF N k =
      (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
        simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map (fun b ↦
        if b then ⟨k.1 + 1, by have := k.isLt; omega⟩
        else ⟨k.1 - 1, by have := k.isLt; omega⟩) := by
  have hkN' : k.1 ≠ N := by omega
  have hk0' : k.1 ≠ 0 := by omega
  rw [drunkardPMF, dite_eq_right hkN', dite_eq_right hk0']

private lemma drunkardPMF_apply_interior_succ {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    drunkardPMF N k ⟨k.1 + 1, by have := k.isLt; omega⟩ = 2⁻¹ := by
  rw [drunkardPMF_interior hk0 hkN, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (⟨k.1 + 1, by have := k.isLt; omega⟩ : Fin (N + 1)) ≠
      ⟨k.1 - 1, by have := k.isLt; omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [hne]

private lemma drunkardPMF_apply_interior_pred {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    drunkardPMF N k ⟨k.1 - 1, by have := k.isLt; omega⟩ = 2⁻¹ := by
  rw [drunkardPMF_interior hk0 hkN, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (⟨k.1 - 1, by have := k.isLt; omega⟩ : Fin (N + 1)) ≠
      ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  simp [hne]

private lemma drunkardPMF_apply_interior_other {N : ℕ} {k y : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) (hsucc : y.1 ≠ k.1 + 1) (hpred : y.1 ≠ k.1 - 1) :
    drunkardPMF N k y = 0 := by
  rw [drunkardPMF_interior hk0 hkN, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : y ≠ ⟨k.1 + 1, by have := k.isLt; omega⟩ := fun h ↦ hsucc (congrArg Fin.val h)
  have h2 : y ≠ ⟨k.1 - 1, by have := k.isLt; omega⟩ := fun h ↦ hpred (congrArg Fin.val h)
  simp [h1, h2]

/-- Home state `Fin.last N` is an absorbing state of `drunkardKernel N`. -/
@[simp]
theorem drunkardKernel_apply_last (N : ℕ) :
    drunkardKernel N (Fin.last N) = MeasureTheory.Measure.dirac (Fin.last N) := by
  rw [drunkardKernel_def, Kernel.ofPMF_apply, drunkardPMF_last, PMF.toMeasure_pure]

/-- For `1 ≤ N`, starting at the bar `0`, `drunkardKernel N` steps deterministically to `1`. -/
theorem drunkardKernel_apply_zero {N : ℕ} (hN : 1 ≤ N) :
    drunkardKernel N 0 = MeasureTheory.Measure.dirac ⟨1, by omega⟩ := by
  rw [drunkardKernel_def, Kernel.ofPMF_apply, drunkardPMF_zero hN, PMF.toMeasure_pure]

/-- From any interior intersection `k` (`0 < k.1 < N`), `drunkardKernel N` steps to `k + 1` with
probability `2⁻¹`. -/
@[simp]
theorem drunkardKernel_apply_interior_succ {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    drunkardKernel N k {⟨k.1 + 1, by have := k.isLt; omega⟩} = 2⁻¹ := by
  rw [drunkardKernel_def, Kernel.ofPMF_apply_singleton,
    drunkardPMF_apply_interior_succ hk0 hkN]

/-- From any interior intersection `k` (`0 < k.1 < N`), `drunkardKernel N` steps to `k - 1` with
probability `2⁻¹`. -/
@[simp]
theorem drunkardKernel_apply_interior_pred {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    drunkardKernel N k {⟨k.1 - 1, by have := k.isLt; omega⟩} = 2⁻¹ := by
  rw [drunkardKernel_def, Kernel.ofPMF_apply_singleton,
    drunkardPMF_apply_interior_pred hk0 hkN]

/-- From any interior intersection `k` (`0 < k.1 < N`), all states other than `k + 1` and `k - 1`
have zero one-step transition probability under `drunkardKernel N`. -/
theorem drunkardKernel_apply_interior_other {N : ℕ} {k y : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) (hsucc : y.1 ≠ k.1 + 1) (hpred : y.1 ≠ k.1 - 1) :
    drunkardKernel N k {y} = 0 := by
  rw [drunkardKernel_def, Kernel.ofPMF_apply_singleton,
    drunkardPMF_apply_interior_other hk0 hkN hsucc hpred]

private lemma integral_drunkardKernel_zero {N : ℕ} (hN : 1 ≤ N) (g : Fin (N + 1) → ℝ) :
    ∫ y, g y ∂(drunkardKernel N 0) = g ⟨1, by omega⟩ := by
  rw [drunkardKernel_apply_zero hN, integral_dirac]

private lemma integral_drunkardKernel_interior {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 0 < k.1) (hkN : k.1 < N) (g : Fin (N + 1) → ℝ) :
    ∫ y, g y ∂(drunkardKernel N k) =
      (1 / 2 : ℝ) * g ⟨k.1 - 1, by omega⟩ + (1 / 2 : ℝ) * g ⟨k.1 + 1, by omega⟩ := by
  rw [drunkardKernel_def]
  exact integral_symmStepPMF_interior hk0 hkN (drunkardPMF N)
    (drunkardPMF_apply_interior_pred hk0 hkN)
    (drunkardPMF_apply_interior_succ hk0 hkN)
    (fun y hy1 hy2 ↦ drunkardPMF_apply_interior_other hk0 hkN hy1 hy2) g

/-- One-step transition probability mass function on `Fin (N + 1) × Bool` for the direction-aware
drunkard walk: state `(N, dir)` is absorbing; at `(0, dir)` the drunkard turns toward home (`true`)
and steps to `(min 1 N, true)`; at `(k, dir)` with `0 < k < N`, a fair coin keeps `dir` (heads) or
reverses to `!dir` (tails) and moves `+1` if the resulting direction is `true` else `-1`. -/
@[expose]
def drunkardDirectedPMF (N : ℕ) (s : Fin (N + 1) × Bool) : PMF (Fin (N + 1) × Bool) :=
  if _hN : s.1.1 = N then
    PMF.pure s
  else if _h0 : s.1.1 = 0 then
    PMF.pure (⟨min 1 N, by omega⟩, true)
  else
    (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
      simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map (fun b ↦
      let dir' : Bool := if b then s.2 else !s.2
      let pos' : Fin (N + 1) :=
        if dir' then ⟨s.1.1 + 1, by have := s.1.isLt; omega⟩
        else ⟨s.1.1 - 1, by have := s.1.isLt; omega⟩
      (pos', dir'))

/-- Homogeneous Markov transition kernel on `Fin (N + 1) × Bool` for the direction-aware drunkard
walk. -/
@[expose]
def drunkardDirectedKernel (N : ℕ) :
    ProbabilityTheory.Kernel (Fin (N + 1) × Bool) (Fin (N + 1) × Bool) :=
  ProbabilityTheory.Kernel.ofPMF (drunkardDirectedPMF N)

/-- `drunkardDirectedKernel N` is a Markov transition kernel on `Fin (N + 1) × Bool`. -/
instance instIsMarkovKernelDrunkardDirectedKernel (N : ℕ) :
    ProbabilityTheory.IsMarkovKernel (drunkardDirectedKernel N) := by
  rw [drunkardDirectedKernel]
  infer_instance

/-- Definitional expansion of `drunkardDirectedKernel`. -/
theorem drunkardDirectedKernel_def (N : ℕ) :
    drunkardDirectedKernel N = ProbabilityTheory.Kernel.ofPMF (drunkardDirectedPMF N) :=
  rfl

private lemma drunkardCoin_map_not :
    (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
      simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map Bool.not =
      PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
        simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]) := by
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp

private lemma drunkardDirectedPMF_map_fst (N : ℕ) (hN_le : 1 ≤ N)
    (s : Fin (N + 1) × Bool) :
    (drunkardDirectedPMF N s).map Prod.fst = drunkardPMF N s.1 := by
  by_cases hN : s.1.1 = N
  · rw [drunkardDirectedPMF, dite_eq_left hN, drunkardPMF, dite_eq_left hN, PMF.pure_map]
  · by_cases h0 : s.1.1 = 0
    · have hmin : min 1 N = 1 := min_eq_left hN_le
      rw [drunkardDirectedPMF, dite_eq_right hN, dite_eq_left h0,
        drunkardPMF, dite_eq_right hN, dite_eq_left h0]
      simp_rw [hmin]
      rw [PMF.pure_map]
    · rw [drunkardDirectedPMF, dite_eq_right hN, dite_eq_right h0,
        drunkardPMF, dite_eq_right hN, dite_eq_right h0, PMF.map_comp]
      cases hs2 : s.2
      · nth_rw 2 [← drunkardCoin_map_not]
        rw [PMF.map_comp]
        refine congrArg (fun f ↦
          (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
            simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map f)
          (funext fun b ↦ ?_)
        cases b <;> simp
      · refine congrArg (fun f ↦
          (PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞)) (by
            simp [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top])).map f)
          (funext fun b ↦ ?_)
        cases b <;> simp

/-- **First-coordinate kernel projection.** Pushing `drunkardDirectedKernel N` forward along
`Prod.fst` yields the position transition distribution `drunkardPMF N s.1` at every state
`s : Fin (N + 1) × Bool`. -/
theorem drunkardDirectedKernel_map_fst (N : ℕ) (hN : 1 ≤ N) :
    (drunkardDirectedKernel N).map Prod.fst =
      ProbabilityTheory.Kernel.ofPMF (fun s : Fin (N + 1) × Bool ↦ drunkardPMF N s.1) := by
  rw [drunkardDirectedKernel_def, Kernel.map_ofPMF _ (measurable_of_finite Prod.fst)]
  congr 1
  funext s
  exact drunkardDirectedPMF_map_fst N hN s

/-- **Path-law lumping for the directed drunkard walk.** For every initial state
`s : Fin (N + 1) × Bool`, pushing the Markov chain path law of `drunkardDirectedKernel N` forward
along `ω ↦ (fun n ↦ (ω n).1)` yields the Markov chain path law of `drunkardKernel N` started at
`s.1`. -/
theorem drunkardDirectedKernel_map_path_fst (N : ℕ) (hN : 1 ≤ N)
    (s : Fin (N + 1) × Bool) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s)
        (drunkardDirectedKernel N)).map (fun ω n ↦ (ω n).1) =
      TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac s.1)
        (drunkardKernel N) := by
  have hmeas : Measurable (Prod.fst : Fin (N + 1) × Bool → Fin (N + 1)) :=
    measurable_of_finite _
  have hdir : (Measure.dirac s).map Prod.fst = Measure.dirac s.1 := by
    rw [Measure.map_dirac s]
  rw [← hdir]
  refine Measure.markovChainLaw_map_comp (Measure.dirac s) (drunkardDirectedKernel N)
    (drunkardKernel N) hmeas fun u ↦ ?_
  rw [← Kernel.map_apply _ hmeas, drunkardDirectedKernel_map_fst N hN,
    drunkardKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply]

/-- **Reachability of home.** Whenever `1 ≤ N`, every intersection `k : Fin (N + 1)` reaches
home `Fin.last N` with positive multi-step probability under `drunkardKernel N`. -/
theorem drunkardKernel_reaches_home {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    (drunkardKernel N).Reaches k (Fin.last N) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, N - k.1 = d := ⟨_, rfl⟩
  induction d generalizing k with
  | zero =>
    have hkN : k.1 = N := by have := k.isLt; omega
    have hkeq : k = Fin.last N := Fin.ext hkN
    rw [hkeq]
    exact Kernel.Reaches.refl _
  | succ d ih =>
    by_cases hk0 : k.1 = 0
    · have hkeq : k = 0 := Fin.ext hk0
      rw [hkeq]
      let k1 : Fin (N + 1) := ⟨1, by omega⟩
      have hpos : 0 < drunkardKernel N 0 {k1} := by
        rw [drunkardKernel_apply_zero hN]
        simp [k1]
      exact (Kernel.reaches_of_pos hpos).trans (ih k1 (by dsimp [k1]; omega))
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
      have hk_lt : k.1 < N := by have := k.isLt; omega
      let k' : Fin (N + 1) := ⟨k.1 + 1, by have := k.isLt; omega⟩
      have hpos : 0 < drunkardKernel N k {k'} := by
        rw [drunkardKernel_apply_interior_succ hk_pos hk_lt]
        exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
      exact (Kernel.reaches_of_pos hpos).trans (ih k' (by dsimp [k']; omega))

/-- **Expected walk length for the drunkard.** For `1 ≤ N` and any starting intersection
`k : Fin (N + 1)`, the expected number of blocks walked before reaching home `Fin.last N` equals
`N ^ 2 - k ^ 2`. -/
theorem drunkardKernel_expectedSteps {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    ((drunkardKernel N).meanHittingTime k (Fin.last N)).toReal =
      (N : ℝ) ^ 2 - (k.1 : ℝ) ^ 2 := by
  let v : Fin (N + 1) → ℝ := fun z ↦ (N : ℝ) ^ 2 - (z.1 : ℝ) ^ 2
  have hreach : ∀ z : Fin (N + 1), ∃ y ∈ ({Fin.last N} : Set (Fin (N + 1))),
      (drunkardKernel N).Reaches z y :=
    fun z ↦ ⟨Fin.last N, rfl, drunkardKernel_reaches_home hN z⟩
  have h := eq_toReal_meanSetHittingTime_of_finite (drunkardKernel N) hreach (v := v)
    (fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      simp [v])
    (fun z hz ↦ by
      have hzN : z.1 < N := by
        have hlt := z.isLt
        have hlast : (Fin.last N).1 = N := Fin.val_last N
        by_contra! hge
        exact hz (Set.mem_singleton_iff.mpr (Fin.ext (by omega)))
      by_cases hz0 : z.1 = 0
      · have hzeq : z = 0 := Fin.ext hz0
        rw [hzeq, integral_drunkardKernel_zero hN]
        dsimp [v]
        norm_num
      · have hz_pos : 0 < z.1 := Nat.pos_of_ne_zero hz0
        rw [integral_drunkardKernel_interior hz_pos hzN]
        dsimp [v]
        exact interior_sq_poisson_step hz_pos)
    k
  rw [Kernel.meanHittingTime_def, ← h.2]

/-- **Expected bar visits before reaching home.** For `1 ≤ N` and any starting intersection
`k : Fin (N + 1)`, the expected number of visits to the bar `{0}` strictly prior to reaching home
`Fin.last N` equals `N - k`. -/
theorem drunkardKernel_expectedBarVisits {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    (meanVisitsBefore (drunkardKernel N) {0} {Fin.last N} k).toReal =
      (N : ℝ) - (k.1 : ℝ) := by
  let w : Fin (N + 1) → ℝ := fun z ↦ (N : ℝ) - (z.1 : ℝ)
  have hreach : ∀ z : Fin (N + 1), ∃ y ∈ ({Fin.last N} : Set (Fin (N + 1))),
      (drunkardKernel N).Reaches z y :=
    fun z ↦ ⟨Fin.last N, rfl, drunkardKernel_reaches_home hN z⟩
  have h := eq_toReal_meanVisitsBefore_of_finite (drunkardKernel N) {0} hreach (v := w)
    (fun z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz]
      simp [w])
    (fun z hz ↦ by
      have hzN : z.1 < N := by
        have hlt := z.isLt
        have hlast : (Fin.last N).1 = N := Fin.val_last N
        by_contra! hge
        exact hz (Set.mem_singleton_iff.mpr (Fin.ext (by omega)))
      by_cases hz0 : z.1 = 0
      · have hzeq : z = 0 := Fin.ext hz0
        rw [hzeq, integral_drunkardKernel_zero hN]
        dsimp [w]
        simp
      · have hz_pos : 0 < z.1 := Nat.pos_of_ne_zero hz0
        have hnotB : z ∉ ({0} : Set (Fin (N + 1))) := fun hmem ↦ hz0 (congrArg Fin.val hmem)
        rw [ite_eq_right hnotB, integral_drunkardKernel_interior hz_pos hzN, zero_add]
        exact interior_lin_harmonic_step hz_pos)
    k
  exact h.2.symm

private lemma hittingAfter_fst_home_eq {N : ℕ} (ω : ℕ → Fin (N + 1) × Bool) :
    hittingAfter (fun n u ↦ u n) ({s : Fin (N + 1) × Bool | s.1 = Fin.last N}) 0 ω =
      hittingAfter (fun n u ↦ u n) ({Fin.last N} : Set (Fin (N + 1))) 0 (fun n ↦ (ω n).1) := by
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  simp only [hittingAfter_le_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]

private lemma visitsBeforeIntegrand_fst_bar_eq {N : ℕ} (ω : ℕ → Fin (N + 1) × Bool) :
    visitsBeforeIntegrand ({s : Fin (N + 1) × Bool | s.1 = 0})
        ({s : Fin (N + 1) × Bool | s.1 = Fin.last N}) ω =
      visitsBeforeIntegrand ({0} : Set (Fin (N + 1))) ({Fin.last N} : Set (Fin (N + 1)))
        (fun n ↦ (ω n).1) := by
  simp only [visitsBeforeIntegrand_def, hittingAfter_fst_home_eq ω, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]

private lemma measurable_visitsBeforeIntegrand_aux {S : Type*} [MeasurableSpace S] {B A : Set S}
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

/-- **Expected walk length for the direction-aware drunkard.** For `1 ≤ N` and any initial state
`(k, d) : Fin (N + 1) × Bool`, the expected number of blocks walked before reaching home
`{s | s.1 = Fin.last N}` equals `N ^ 2 - k ^ 2`, independent of `d`. -/
theorem drunkardDirectedKernel_expectedSteps {N : ℕ} (hN : 1 ≤ N)
    (k : Fin (N + 1)) (d : Bool) :
    ((drunkardDirectedKernel N).meanSetHittingTime {s | s.1 = Fin.last N} (k, d)).toReal =
      (N : ℝ) ^ 2 - (k.1 : ℝ) ^ 2 := by
  have hpath : Measurable (fun (ω : ℕ → Fin (N + 1) × Bool) n ↦ (ω n).1) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_finite Prod.fst).comp (measurable_pi_apply n)
  have hf : Measurable (fun ω' : ℕ → Fin (N + 1) ↦
      ENat.toENNReal (hittingAfter (fun n u ↦ u n) ({Fin.last N} : Set (Fin (N + 1))) 0 ω')) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        MeasurableSet.of_discrete).measurable'
  have hmean :
      (drunkardDirectedKernel N).meanSetHittingTime {s | s.1 = Fin.last N} (k, d) =
        (drunkardKernel N).meanHittingTime k (Fin.last N) := by
    rw [Kernel.meanSetHittingTime_def, Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def,
      ← drunkardDirectedKernel_map_path_fst N hN (k, d), lintegral_map hf hpath]
    refine lintegral_congr fun ω ↦ ?_
    rw [hittingAfter_fst_home_eq ω]
  rw [hmean, drunkardKernel_expectedSteps hN k]

/-- **Expected bar visits for the direction-aware drunkard.** For `1 ≤ N` and any initial state
`(k, d) : Fin (N + 1) × Bool`, the expected number of visits to the bar `{s | s.1 = 0}` strictly
prior to reaching home `{s | s.1 = Fin.last N}` equals `N - k`, independent of `d`. -/
theorem drunkardDirectedKernel_expectedBarVisits {N : ℕ} (hN : 1 ≤ N)
    (k : Fin (N + 1)) (d : Bool) :
    (meanVisitsBefore (drunkardDirectedKernel N) {s | s.1 = 0} {s | s.1 = Fin.last N}
      (k, d)).toReal = (N : ℝ) - (k.1 : ℝ) := by
  have hpath : Measurable (fun (ω : ℕ → Fin (N + 1) × Bool) n ↦ (ω n).1) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_of_finite Prod.fst).comp (measurable_pi_apply n)
  have hf : Measurable (visitsBeforeIntegrand ({0} : Set (Fin (N + 1)))
      ({Fin.last N} : Set (Fin (N + 1)))) :=
    measurable_visitsBeforeIntegrand_aux MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hmean :
      meanVisitsBefore (drunkardDirectedKernel N) {s | s.1 = 0} {s | s.1 = Fin.last N} (k, d) =
        meanVisitsBefore (drunkardKernel N) {0} {Fin.last N} k := by
    rw [meanVisitsBefore_def, meanVisitsBefore_def,
      ← drunkardDirectedKernel_map_path_fst N hN (k, d), lintegral_map hf hpath]
    refine lintegral_congr fun ω ↦ ?_
    exact visitsBeforeIntegrand_fst_bar_eq ω
  rw [hmean, drunkardKernel_expectedBarVisits hN k]

/-- **Ten-block drunkard problem (`pics/bar(1)`).** When the bar (`0`) and home (`10`) are `10`
blocks apart, the drunkard walks an average of `100` blocks and returns to the bar an average of
`9` times before reaching home, verified for both the position chain and the direction-aware
chain. -/
theorem drunkard_ten_problem :
    ((drunkardKernel 10).meanHittingTime 0 (Fin.last 10)).toReal = 100 ∧
    1 + ((drunkardKernel 10).meanHittingTime ⟨1, by omega⟩ (Fin.last 10)).toReal = 100 ∧
    (meanVisitsBefore (drunkardKernel 10) {0} {Fin.last 10} ⟨1, by omega⟩).toReal = 9 ∧
    (meanVisitsBefore (drunkardKernel 10) {0} {Fin.last 10} 0).toReal - 1 = 9 ∧
    ((drunkardDirectedKernel 10).meanSetHittingTime {s | s.1 = Fin.last 10}
      (0, true)).toReal = 100 ∧
    (meanVisitsBefore (drunkardDirectedKernel 10) {s | s.1 = 0} {s | s.1 = Fin.last 10}
      (⟨1, by omega⟩, true)).toReal = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [drunkardKernel_expectedSteps (N := 10) (by omega) 0]
    norm_num
  · rw [drunkardKernel_expectedSteps (N := 10) (by omega) ⟨1, by omega⟩]
    norm_num
  · rw [drunkardKernel_expectedBarVisits (N := 10) (by omega) ⟨1, by omega⟩]
    norm_num
  · rw [drunkardKernel_expectedBarVisits (N := 10) (by omega) 0]
    norm_num
  · rw [drunkardDirectedKernel_expectedSteps (N := 10) (by omega) 0 true]
    norm_num
  · rw [drunkardDirectedKernel_expectedBarVisits (N := 10) (by omega) ⟨1, by omega⟩ true]
    norm_num

end Papers.arxiv_1701_00827

end
