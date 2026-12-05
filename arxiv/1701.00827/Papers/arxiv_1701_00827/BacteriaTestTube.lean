module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Gil, Anton Petrunin, "Walks on
   chains", arXiv:1701.00827 (v1), https://arxiv.org/abs/1701.00827v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1701_00827.FiniteChainHelpers

import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Bacteria in a Test Tube: Two Proofs of Moran Fixation Probabilities

This module formalizes the section "Bacteria in a Test Tube" ("Бактерии в пробирке") from Gil and
Petrunin's *Walks on chains* (`arXiv:1701.00827v1`), establishing both the `3 / 10` green-fixation
and `7 / 10` yellow-fixation probabilities for `10` bacteria (`3` green, `7` yellow) as well as the
general `N ≥ 2` formulas and the exact projection bridge connecting both stochastic models.

First, we construct the uniform distribution `uniformDistinctPairPMF N hN` on ordered pairs of
distinct bacteria `(a, b) : Fin N × Fin N` (`a ≠ b`), each selected with probability
`(N * (N - 1))⁻¹`.

Second, we formalise the first proof via the green-count Moran Markov chain `moranCountKernel N hN`
on `Fin (N + 1)`: boundary states `0` and `Fin.last N` are absorbing, each interior state `k`
(`0 < k < N`) transitions to `k + 1` and `k - 1` with equal positive probability
`k * (N - k) / (N * (N - 1))` (and stays at `k` otherwise), every state reaches `{0, Fin.last N}`
with positive multi-step probability, and harmonic Dirichlet uniqueness yields
`(moranCountKernel N hN).hitBeforeProb {Fin.last N} {0} k = k / N` (`3 / 10` for `N = 10, k = 3`).

Third, we formalise the second proof via the ancestral labeling coalescent chain
`moranAncestryKernel N hN` on `Fin N → Fin N`: monochromatic labelings are absorbing, every state
coalesces into `monoSet N` within `N` steps with probability at least `((N * (N - 1))⁻¹) ^ N > 0`,
geometric decay `(1 - pMin) ^ n → 0` over consecutive `N`-minute blocks proves almost-sure
eventual single-ancestor fixation, and permutation equivariance under `Equiv.Perm (Fin N)` implies
that each initial bacterium `c : Fin N` becomes the sole ancestor with probability `1 / N`, giving
fixation probability `green.card / N` for any initial green subset `green : Finset (Fin N)`.

Fourth, we establish the exact Markov kernel lumping identity `moranAncestryKernel_map_countGreen`
pushing `moranAncestryKernel N hN` forward along `countGreen green` to the green-count transition
law, and prove that the induced path law matches `moranCountKernel N hN` started at
`countGreen green id`.

## Main declarations

* `Papers.arxiv_1701_00827.distinctPairWeight`,
  `Papers.arxiv_1701_00827.uniformDistinctPairPMF`,
  `Papers.arxiv_1701_00827.uniformDistinctPairPMF_apply`: uniform probability mass function on
  ordered distinct pairs in `Fin N × Fin N`.
* `Papers.arxiv_1701_00827.moranStepCount`,
  `Papers.arxiv_1701_00827.moranCountKernel`,
  `Papers.arxiv_1701_00827.moranCountKernel_zero`,
  `Papers.arxiv_1701_00827.moranCountKernel_last`,
  `Papers.arxiv_1701_00827.moranCountKernel_interior_succ`,
  `Papers.arxiv_1701_00827.moranCountKernel_interior_pred`,
  `Papers.arxiv_1701_00827.moranCountKernel_reaches_boundary`,
  `Papers.arxiv_1701_00827.moranCountKernel_allGreenProb`,
  `Papers.arxiv_1701_00827.bacteria_ten_three_green_prob_method1`: green-count Moran Markov chain
  and its harmonic hitting probability solution.
* `Papers.arxiv_1701_00827.moranAncestryKernel`,
  `Papers.arxiv_1701_00827.IsMonochromatic`,
  `Papers.arxiv_1701_00827.monoSet`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_of_isMonochromatic`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_N_step_mono_pos`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_ae_eventually_monochromatic`,
  `Papers.arxiv_1701_00827.eventuallyFixedTo`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_map_perm`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_ancestor_prob_eq_inv`,
  `Papers.arxiv_1701_00827.bacteria_ten_three_green_prob_method2`: ancestral labeling coalescent
  chain, almost-sure fixation via `N`-step geometric decay, and permutation symmetry proof.
* `Papers.arxiv_1701_00827.countGreen`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_map_countGreen`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_map_path_countGreen`,
  `Papers.arxiv_1701_00827.moranAncestryKernel_green_fixation_prob_eq_hitBeforeProb`: exact
  kernel lumping and path-law equivalence between the ancestral chain and the green-count chain.

## Source correspondence

* Section "Bacteria in a Test Tube" ("Бактерии в пробирке"):
  `distinctPairWeight`, `uniformDistinctPairPMF`, `uniformDistinctPairPMF_apply`, `moranStepCount`,
  `moranCountKernel`, `moranCountKernel_zero`, `moranCountKernel_last`,
  `moranCountKernel_interior_succ`, `moranCountKernel_interior_pred`,
  `moranCountKernel_reaches_boundary`, `moranCountKernel_allGreenProb`,
  `bacteria_ten_three_green_prob_method1`, `moranAncestryKernel`, `IsMonochromatic`, `monoSet`,
  `moranAncestryKernel_of_isMonochromatic`, `moranAncestryKernel_N_step_mono_pos`,
  `moranAncestryKernel_ae_eventually_monochromatic`, `eventuallyFixedTo`,
  `moranAncestryKernel_map_perm`, `moranAncestryKernel_ancestor_prob_eq_inv`,
  `bacteria_ten_three_green_prob_method2`, `countGreen`, `moranAncestryKernel_map_countGreen`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_1701_00827

/-! ### Section 1: Uniform Ordered Distinct Pair Selection -/

/-- The uniform weight assigned to ordered distinct pairs `(a, b) : Fin N × Fin N`, equal to
`(N * (N - 1))⁻¹` when `a ≠ b` and `0` on the diagonal `a = b`. -/
def distinctPairWeight (N : ℕ) (p : Fin N × Fin N) : ℝ≥0∞ :=
  if p.1 ≠ p.2 then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0

/-- Unfolding equation for `distinctPairWeight`. -/
theorem distinctPairWeight_def (N : ℕ) (p : Fin N × Fin N) :
    distinctPairWeight N p = if p.1 ≠ p.2 then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0 := (rfl)

/-- On distinct coordinates `a ≠ b`, `distinctPairWeight N (a, b)` equals `(N * (N - 1))⁻¹`. -/
@[simp]
theorem distinctPairWeight_of_ne {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    distinctPairWeight N (a, b) = (N * (N - 1) : ℝ≥0∞)⁻¹ :=
  ite_eq_left hab

/-- On equal coordinates `(a, a)`, `distinctPairWeight N (a, a)` equals `0`. -/
@[simp]
theorem distinctPairWeight_self {N : ℕ} (a : Fin N) :
    distinctPairWeight N (a, a) = 0 := by
  simp [distinctPairWeight_def]

/-- Swapping the two coordinates preserves `distinctPairWeight`. -/
theorem distinctPairWeight_swap (N : ℕ) (p : Fin N × Fin N) :
    distinctPairWeight N (Prod.swap p) = distinctPairWeight N p := by
  simp only [distinctPairWeight_def, Prod.fst_swap, Prod.snd_swap, ne_comm]

private lemma distinctPairDenom_ne_zero (N : ℕ) (hN : 2 ≤ N) :
    (N * (N - 1) : ℝ≥0∞) ≠ 0 := by
  have h1 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (N : ℝ≥0∞) - 1 ≠ 0 :=
    (tsub_pos_of_lt (by exact_mod_cast (by omega : 1 < N))).ne'
  exact mul_ne_zero h1 h2

private lemma distinctPairDenom_ne_top (N : ℕ) :
    (N * (N - 1) : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.sub_ne_top (ENNReal.natCast_ne_top N))

private lemma distinctPairWeight_pos (N : ℕ) :
    (0 : ℝ≥0∞) < (N * (N - 1) : ℝ≥0∞)⁻¹ :=
  ENNReal.inv_pos.mpr (distinctPairDenom_ne_top N)

private lemma toReal_distinctPairWeight_inv (N : ℕ) (hN : 2 ≤ N) :
    ((N * (N - 1) : ℝ≥0∞)⁻¹).toReal = ((N : ℝ) * (N - 1 : ℝ))⁻¹ := by
  have hle : (1 : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N)
  simp [ENNReal.toReal_sub_of_le hle]

private lemma sum_distinctPairWeight_eq_one (N : ℕ) (hN : 2 ≤ N) :
    (∑ p : Fin N × Fin N, distinctPairWeight N p) = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ a : Fin N,
      (∑ b : Fin N, distinctPairWeight N (a, b)) =
        ((N - 1 : ℕ) : ℝ≥0∞) * (N * (N - 1) : ℝ≥0∞)⁻¹ := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun b ↦ distinctPairWeight N (a, b))
      (Finset.mem_univ a), distinctPairWeight_self, zero_add]
    have hcongr : (∑ b ∈ Finset.univ.erase a, distinctPairWeight N (a, b)) =
        ∑ _b ∈ Finset.univ.erase a, (N * (N - 1) : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun b hb ↦
        distinctPairWeight_of_ne (Finset.mem_erase.mp hb).1.symm
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin,
      nsmul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hadd : (N : ℝ≥0∞) = ((N - 1 : ℕ) : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  rw [Nat.cast_one] at hadd
  have hsub : ((N - 1 : ℕ) : ℝ≥0∞) = (N : ℝ≥0∞) - 1 :=
    (ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top hadd).symm
  rw [hsub]
  exact ENNReal.mul_inv_cancel (distinctPairDenom_ne_zero N hN) (distinctPairDenom_ne_top N)

/-- The uniform probability mass function on ordered distinct pairs `(a, b) : Fin N × Fin N`
(`a ≠ b`) for a test tube of `N ≥ 2` bacteria. -/
def uniformDistinctPairPMF (N : ℕ) (hN : 2 ≤ N) : PMF (Fin N × Fin N) :=
  PMF.ofFintype (distinctPairWeight N) (sum_distinctPairWeight_eq_one N hN)

/-- Each pair `(a, b) : Fin N × Fin N` has probability `(N * (N - 1))⁻¹` under
`uniformDistinctPairPMF N hN` if `a ≠ b`, and `0` if `a = b`. -/
@[simp]
theorem uniformDistinctPairPMF_apply (N : ℕ) (hN : 2 ≤ N) (a b : Fin N) :
    uniformDistinctPairPMF N hN (a, b) = if a ≠ b then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformDistinctPairPMF, distinctPairWeight_def]

/-- Permuting both coordinates by a bijection `σ : Equiv.Perm (Fin N)` preserves
`uniformDistinctPairPMF N hN`. -/
theorem uniformDistinctPairPMF_map_perm (N : ℕ) (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N)) :
    (uniformDistinctPairPMF N hN).map (fun p ↦ (σ p.1, σ p.2)) =
      uniformDistinctPairPMF N hN := by
  ext ⟨a, b⟩
  rw [PMF.map_apply]
  trans (∑' p : Fin N × Fin N,
      if p = (σ.symm a, σ.symm b) then uniformDistinctPairPMF N hN p else 0)
  · refine tsum_congr fun p ↦ ?_
    have hiff : (a, b) = (σ p.1, σ p.2) ↔ p = (σ.symm a, σ.symm b) := by
      rcases p with ⟨x, y⟩
      simp [Equiv.eq_symm_apply, eq_comm]
    by_cases h : (a, b) = (σ p.1, σ p.2)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  · rw [tsum_ite_eq]
    simp only [uniformDistinctPairPMF_apply, σ.symm.injective.ne_iff]

/-! ### Section 2: Green-Count Moran Markov Chain and Absorbing States -/

/-- One-step update of the green bacterium count `k : Fin (N + 1)` (identifying indices `< k.1`
with green bacteria and indices `≥ k.1` with yellow bacteria) when ordered pair `p : Fin N × Fin N`
is selected: `p.1` dies and `p.2` divides into two exact copies. -/
def moranStepCount (N : ℕ) (k : Fin (N + 1)) (p : Fin N × Fin N) : Fin (N + 1) :=
  if p.1.1 < k.1 ∧ ¬(p.2.1 < k.1) then ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
  else if h : ¬(p.1.1 < k.1) ∧ p.2.1 < k.1 then
    ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (not_lt.mp h.1) p.1.isLt)⟩
  else k

/-- Unfolding equation for `moranStepCount`. -/
theorem moranStepCount_def (N : ℕ) (k : Fin (N + 1)) (p : Fin N × Fin N) :
    moranStepCount N k p =
      if p.1.1 < k.1 ∧ ¬(p.2.1 < k.1) then ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      else if h : ¬(p.1.1 < k.1) ∧ p.2.1 < k.1 then
        ⟨k.1 + 1, Nat.succ_lt_succ (Nat.lt_of_le_of_lt (not_lt.mp h.1) p.1.isLt)⟩
      else k := (rfl)

private lemma moranStepCount_val (N : ℕ) (k : Fin (N + 1)) (p : Fin N × Fin N) :
    (moranStepCount N k p).1 =
      if p.1.1 < k.1 ∧ ¬(p.2.1 < k.1) then k.1 - 1
      else if ¬(p.1.1 < k.1) ∧ p.2.1 < k.1 then k.1 + 1
      else k.1 := by
  rw [moranStepCount_def]
  split_ifs <;> rfl

/-- The one-step transition kernel on `Fin (N + 1)` tracking the number of green bacteria in a
test tube of `N ≥ 2` bacteria under the Moran replacement rule. -/
def moranCountKernel (N : ℕ) (hN : 2 ≤ N) : ProbabilityTheory.Kernel (Fin (N + 1)) (Fin (N + 1)) :=
  ProbabilityTheory.Kernel.ofPMF fun k ↦ (uniformDistinctPairPMF N hN).map (moranStepCount N k)

/-- Unfolding equation for `moranCountKernel`. -/
theorem moranCountKernel_def (N : ℕ) (hN : 2 ≤ N) :
    moranCountKernel N hN =
      ProbabilityTheory.Kernel.ofPMF
        fun k ↦ (uniformDistinctPairPMF N hN).map (moranStepCount N k) := (rfl)

instance (N : ℕ) (hN : 2 ≤ N) : ProbabilityTheory.IsMarkovKernel (moranCountKernel N hN) := by
  rw [moranCountKernel_def]
  infer_instance

private lemma moranStepCount_zero (N : ℕ) (p : Fin N × Fin N) :
    moranStepCount N 0 p = 0 := by
  simp [moranStepCount_def]

private lemma moranStepCount_last (N : ℕ) (p : Fin N × Fin N) :
    moranStepCount N (Fin.last N) p = Fin.last N := by
  simp [moranStepCount_def, p.1.isLt, p.2.isLt]

/-- State `0` (all yellow bacteria) is absorbing for `moranCountKernel N hN`. -/
@[simp]
theorem moranCountKernel_zero (N : ℕ) (hN : 2 ≤ N) :
    moranCountKernel N hN 0 = MeasureTheory.Measure.dirac 0 := by
  rw [moranCountKernel_def, Kernel.ofPMF_apply]
  have hmap : (uniformDistinctPairPMF N hN).map (moranStepCount N 0) = PMF.pure 0 := by
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    simp_rw [moranStepCount_zero]
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [hy]
  rw [hmap, PMF.toMeasure_pure]

/-- State `Fin.last N` (all green bacteria) is absorbing for `moranCountKernel N hN`. -/
@[simp]
theorem moranCountKernel_last (N : ℕ) (hN : 2 ≤ N) :
    moranCountKernel N hN (Fin.last N) = MeasureTheory.Measure.dirac (Fin.last N) := by
  rw [moranCountKernel_def, Kernel.ofPMF_apply]
  have hmap : (uniformDistinctPairPMF N hN).map (moranStepCount N (Fin.last N)) =
      PMF.pure (Fin.last N) := by
    ext y
    rw [PMF.map_apply, PMF.pure_apply]
    simp_rw [moranStepCount_last]
    by_cases hy : y = Fin.last N
    · subst hy
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [hy]
  rw [hmap, PMF.toMeasure_pure]

/-! ### Section 3: Transition Probabilities, Accessibility, and Harmonic Solution -/

private def prefixGreenFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ i.1 < k)

private lemma mem_prefixGreenFinset_iff {N k : ℕ} {i : Fin N} :
    i ∈ prefixGreenFinset N k ↔ i.1 < k := by
  simp [prefixGreenFinset]

private lemma card_prefixGreenFinset {N k : ℕ} (hk : k ≤ N) :
    (prefixGreenFinset N k).card = k := by
  have heq : prefixGreenFinset N k = Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [mem_prefixGreenFinset_iff, Finset.mem_map, Finset.mem_univ,
      Fin.coe_castLEEmb, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_compl_prefixGreenFinset {N k : ℕ} (hk : k ≤ N) :
    (prefixGreenFinset N k)ᶜ.card = N - k := by
  rw [Finset.card_compl, Fintype.card_fin, card_prefixGreenFinset hk]

/-- In `ℝ≥0∞`, from an interior green count `0 < k.1 < N`, the one-step probability of increasing
to `k.1 + 1` equals `(k.1 * (N - k.1) : ℕ) * (N * (N - 1))⁻¹`. -/
theorem moranCountKernel_interior_succ_ennreal (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1))
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    moranCountKernel N hN k {⟨k.1 + 1, by omega⟩} =
      ((k.1 * (N - k.1) : ℕ) : ℝ≥0∞) * (N * (N - 1) : ℝ≥0∞)⁻¹ := by
  rw [moranCountKernel_def, Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype]
  let G := prefixGreenFinset N k.1
  have hterm : ∀ p : Fin N × Fin N,
      (if (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) = moranStepCount N k p
        then uniformDistinctPairPMF N hN p else 0) =
      if p ∈ Gᶜ ×ˢ G then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0 := fun p ↦ by
    have hmem : p ∈ Gᶜ ×ˢ G ↔ ¬(p.1.1 < k.1) ∧ p.2.1 < k.1 := by
      simp [G, Finset.mem_product, Finset.mem_compl, mem_prefixGreenFinset_iff]
    by_cases hp : ¬(p.1.1 < k.1) ∧ p.2.1 < k.1
    · have hstep : moranStepCount N k p = ⟨k.1 + 1, by omega⟩ := by
        rw [moranStepCount_def, ite_eq_right (fun h ↦ hp.1 h.1), dite_eq_left hp]
      have hne : p.1 ≠ p.2 := fun h ↦ hp.1 (h ▸ hp.2)
      rw [ite_eq_left hstep.symm, ite_eq_left (hmem.mpr hp), uniformDistinctPairPMF_apply,
        ite_eq_left hne]
    · have hstep : (⟨k.1 + 1, by omega⟩ : Fin (N + 1)) ≠ moranStepCount N k p := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        rw [moranStepCount_val] at hv
        by_cases h1 : p.1.1 < k.1 ∧ ¬(p.2.1 < k.1)
        · rw [ite_eq_left h1] at hv; omega
        · rw [ite_eq_right h1] at hv
          by_cases h2 : ¬(p.1.1 < k.1) ∧ p.2.1 < k.1
          · exact hp h2
          · rw [ite_eq_right h2] at hv; omega
      rw [ite_eq_right hstep, ite_eq_right (mt hmem.mp hp)]
  trans ∑ p : Fin N × Fin N, if p ∈ Gᶜ ×ˢ G then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0
  · exact Finset.sum_congr rfl fun p _ ↦ by convert hterm p
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_product, card_prefixGreenFinset hkN.le, card_compl_prefixGreenFinset hkN.le,
      Nat.mul_comm (N - k.1) k.1]

/-- In `ℝ≥0∞`, from an interior green count `0 < k.1 < N`, the one-step probability of decreasing
to `k.1 - 1` equals `(k.1 * (N - k.1) : ℕ) * (N * (N - 1))⁻¹`. -/
theorem moranCountKernel_interior_pred_ennreal (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1))
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    moranCountKernel N hN k {⟨k.1 - 1, by omega⟩} =
      ((k.1 * (N - k.1) : ℕ) : ℝ≥0∞) * (N * (N - 1) : ℝ≥0∞)⁻¹ := by
  rw [moranCountKernel_def, Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype]
  let G := prefixGreenFinset N k.1
  have hterm : ∀ p : Fin N × Fin N,
      (if (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) = moranStepCount N k p
        then uniformDistinctPairPMF N hN p else 0) =
      if p ∈ G ×ˢ Gᶜ then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0 := fun p ↦ by
    have hmem : p ∈ G ×ˢ Gᶜ ↔ p.1.1 < k.1 ∧ ¬(p.2.1 < k.1) := by
      simp [G, Finset.mem_product, Finset.mem_compl, mem_prefixGreenFinset_iff]
    by_cases hp : p.1.1 < k.1 ∧ ¬(p.2.1 < k.1)
    · have hstep : moranStepCount N k p = ⟨k.1 - 1, by omega⟩ := by
        rw [moranStepCount_def, ite_eq_left hp]
      have hne : p.1 ≠ p.2 := fun h ↦ hp.2 (h ▸ hp.1)
      rw [ite_eq_left hstep.symm, ite_eq_left (hmem.mpr hp), uniformDistinctPairPMF_apply,
        ite_eq_left hne]
    · have hstep : (⟨k.1 - 1, by omega⟩ : Fin (N + 1)) ≠ moranStepCount N k p := by
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        rw [moranStepCount_val] at hv
        by_cases h1 : p.1.1 < k.1 ∧ ¬(p.2.1 < k.1)
        · exact hp h1
        · rw [ite_eq_right h1] at hv
          by_cases h2 : ¬(p.1.1 < k.1) ∧ p.2.1 < k.1
          · rw [ite_eq_left h2] at hv; omega
          · rw [ite_eq_right h2] at hv; omega
      rw [ite_eq_right hstep, ite_eq_right (mt hmem.mp hp)]
  trans ∑ p : Fin N × Fin N, if p ∈ G ×ˢ Gᶜ then (N * (N - 1) : ℝ≥0∞)⁻¹ else 0
  · exact Finset.sum_congr rfl fun p _ ↦ by convert hterm p
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_product, card_prefixGreenFinset hkN.le, card_compl_prefixGreenFinset hkN.le]

/-- From any interior green count `0 < k.1 < N`, the one-step probability of moving up to `k.1 + 1`
equals `k.1 * (N - k.1) / (N * (N - 1))`. -/
theorem moranCountKernel_interior_succ (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1))
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    (moranCountKernel N hN k {⟨k.1 + 1, by omega⟩}).toReal =
      (k.1 : ℝ) * (N - k.1 : ℝ) / ((N : ℝ) * (N - 1 : ℝ)) := by
  rw [moranCountKernel_interior_succ_ennreal N hN k hk0 hkN, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sub hkN.le, toReal_distinctPairWeight_inv N hN,
    div_eq_mul_inv]

/-- From any interior green count `0 < k.1 < N`, the one-step probability of moving down to
`k.1 - 1` equals `k.1 * (N - k.1) / (N * (N - 1))`. -/
theorem moranCountKernel_interior_pred (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1))
    (hk0 : 0 < k.1) (hkN : k.1 < N) :
    (moranCountKernel N hN k {⟨k.1 - 1, by omega⟩}).toReal =
      (k.1 : ℝ) * (N - k.1 : ℝ) / ((N : ℝ) * (N - 1 : ℝ)) := by
  rw [moranCountKernel_interior_pred_ennreal N hN k hk0 hkN, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_sub hkN.le, toReal_distinctPairWeight_inv N hN,
    div_eq_mul_inv]

private lemma moranCountKernel_reaches_last_of_pos (N : ℕ) (hN : 2 ≤ N) :
    ∀ (d : ℕ) (k : Fin (N + 1)), 0 < k.1 → N - k.1 = d →
      (moranCountKernel N hN).Reaches k (Fin.last N) := by
  intro d
  induction d with
  | zero =>
    intro k _ hd
    have hk : k = Fin.last N := Fin.ext (by simp; omega)
    subst hk
    exact Kernel.Reaches.refl _
  | succ d ih =>
    intro k hk0 hd
    have hkN : k.1 < N := by omega
    let k' : Fin (N + 1) := ⟨k.1 + 1, by omega⟩
    have hpos : 0 < moranCountKernel N hN k {k'} := by
      rw [moranCountKernel_interior_succ_ennreal N hN k hk0 hkN]
      exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr (Nat.mul_pos hk0 (by omega)).ne')
        (distinctPairWeight_pos N).ne'
    exact (Kernel.reaches_of_pos hpos).trans (ih k' (by simp [k']) (by simp [k']; omega))

/-- Every green-count state `k : Fin (N + 1)` reaches the absorbing boundary `{0, Fin.last N}`
with positive multi-step probability under `moranCountKernel N hN`. -/
theorem moranCountKernel_reaches_boundary (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1)) :
    ∃ y ∈ ({0, Fin.last N} : Set (Fin (N + 1))), (moranCountKernel N hN).Reaches k y := by
  rcases Nat.eq_zero_or_pos k.1 with hk0 | hk0
  · have h0 : k = 0 := Fin.ext hk0
    subst h0
    exact ⟨0, by simp, Kernel.Reaches.refl 0⟩
  · exact ⟨Fin.last N, by simp, moranCountKernel_reaches_last_of_pos N hN (N - k.1) k hk0 rfl⟩

private lemma moranCountKernel_harmonic (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1))
    (hk0 : 0 < k.1) :
    (k.1 : ℝ) / (N : ℝ) = ∫ y, (y.1 : ℝ) / (N : ℝ) ∂(moranCountKernel N hN k) := by
  let u : Fin (N + 1) → ℝ := fun y ↦ (y.1 : ℝ) / (N : ℝ)
  have hmeas : Measurable (moranStepCount N k) := measurable_of_finite _
  rw [moranCountKernel_def, Kernel.ofPMF_apply,
    ← PMF.toMeasure_map (moranStepCount N k) (uniformDistinctPairPMF N hN) hmeas,
    integral_map hmeas.aemeasurable (measurable_of_finite u).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  let w : Fin N × Fin N → ℝ := fun p ↦ (uniformDistinctPairPMF N hN p).toReal
  let Δ : Fin N × Fin N → ℝ := fun p ↦ u (moranStepCount N k p) - u k
  have hsum_w : (∑ p : Fin N × Fin N, w p) = 1 := by
    have hsum_enn : (∑ p : Fin N × Fin N, uniformDistinctPairPMF N hN p) = 1 := by
      simpa [uniformDistinctPairPMF] using sum_distinctPairWeight_eq_one N hN
    have hne : ∀ p ∈ (Finset.univ : Finset (Fin N × Fin N)),
        uniformDistinctPairPMF N hN p ≠ ⊤ :=
      fun p _ ↦ PMF.apply_ne_top _ p
    rw [← ENNReal.toReal_sum hne, hsum_enn, ENNReal.toReal_one]
  have hw_swap : ∀ p : Fin N × Fin N, w (Prod.swap p) = w p := fun ⟨a, b⟩ ↦ by
    simp only [w, Prod.swap, uniformDistinctPairPMF_apply, ne_comm]
  have hΔ_swap : ∀ p : Fin N × Fin N, Δ p + Δ (Prod.swap p) = 0 := fun ⟨a, b⟩ ↦ by
    simp only [Δ, u, moranStepCount_val, Prod.swap]
    by_cases ha : a.1 < k.1 <;> by_cases hb : b.1 < k.1
    · simp [ha, hb]
    · simp [ha, hb, Nat.cast_sub hk0]
      ring
    · simp [ha, hb, Nat.cast_sub hk0]
      ring
    · simp [ha, hb]
  have hsum_Δ : (∑ p : Fin N × Fin N, w p * Δ p) = 0 := by
    have hbij : (∑ p : Fin N × Fin N, w p * Δ p) =
        ∑ p : Fin N × Fin N, w (Prod.swap p) * Δ (Prod.swap p) :=
      (Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun _ ↦ rfl).symm
    have htwo : 2 * (∑ p : Fin N × Fin N, w p * Δ p) = 0 := by
      calc 2 * (∑ p : Fin N × Fin N, w p * Δ p)
          = (∑ p : Fin N × Fin N, w p * Δ p) +
              (∑ p : Fin N × Fin N, w p * Δ p) := two_mul _
        _ = (∑ p : Fin N × Fin N, w p * Δ p) +
              (∑ p : Fin N × Fin N, w (Prod.swap p) * Δ (Prod.swap p)) := by
            rw [← hbij]
        _ = ∑ p : Fin N × Fin N, (w p * Δ p + w (Prod.swap p) * Δ (Prod.swap p)) :=
            (Finset.sum_add_distrib).symm
        _ = ∑ p : Fin N × Fin N, w p * (Δ p + Δ (Prod.swap p)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [hw_swap p]; ring
        _ = 0 := by simp [hΔ_swap]
    linarith
  have hrewrite : (∑ p : Fin N × Fin N,
      ((uniformDistinctPairPMF N hN).toMeasure {p}).toReal • u (moranStepCount N k p)) =
      (∑ p : Fin N × Fin N, w p * u k) + ∑ p : Fin N × Fin N, w p * Δ p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), smul_eq_mul]
    dsimp only [w, Δ]
    ring
  simp_rw [measureReal_def]
  rw [hrewrite, ← Finset.sum_mul, hsum_w, one_mul, hsum_Δ, add_zero]

/-- **Method 1 (General `N`):** Starting with `k` green bacteria out of `N ≥ 2`, the probability
that all bacteria eventually become green before all become yellow equals `k / N`. -/
theorem moranCountKernel_allGreenProb (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1)) :
    (moranCountKernel N hN).hitBeforeProb {Fin.last N} {0} k = (k.1 : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdisj : Disjoint ({Fin.last N} : Set (Fin (N + 1))) {0} := by
    rw [Set.disjoint_singleton]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hreach : ∀ x : Fin (N + 1),
      ∃ y ∈ ({Fin.last N} : Set (Fin (N + 1))) ∪ {0}, (moranCountKernel N hN).Reaches x y := by
    intro x
    obtain ⟨y, hy, hxy⟩ := moranCountKernel_reaches_boundary N hN x
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr rfl, hxy⟩
    · exact ⟨Fin.last N, Or.inl rfl, hxy⟩
  symm
  refine eq_hitBeforeProb_of_finite (moranCountKernel N hN) hdisj hreach
    (u := fun y : Fin (N + 1) ↦ (y.1 : ℝ) / (N : ℝ)) ?_ ?_ ?_ k
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Fin.val_last, div_self hN_ne]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Fin.val_zero, Nat.cast_zero, zero_div]
  · intro x hx
    have hx_zero : x ≠ 0 := fun h ↦ hx (Or.inr (Set.mem_singleton_iff.mpr h))
    have hx0 : 0 < x.1 := Nat.pos_of_ne_zero (fun h ↦ hx_zero (Fin.ext h))
    exact moranCountKernel_harmonic N hN x hx0

/-- **Method 1 (Yellow Fixation, General `N`):** Starting with `k` green bacteria out of `N ≥ 2`,
the probability that all bacteria eventually become yellow before all become green equals
`(N - k) / N`. -/
theorem moranCountKernel_allYellowProb (N : ℕ) (hN : 2 ≤ N) (k : Fin (N + 1)) :
    (moranCountKernel N hN).hitBeforeProb {0} {Fin.last N} k =
      ((N - k.1 : ℕ) : ℝ) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdisj : Disjoint ({Fin.last N} : Set (Fin (N + 1))) {0} := by
    rw [Set.disjoint_singleton]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hreach : ∀ x : Fin (N + 1),
      ∃ n : ℕ, 0 < (moranCountKernel N hN ^ n) x
        (({Fin.last N} : Set (Fin (N + 1))) ∪ {0}) := by
    refine reaches_set_of_exists_mem fun x ↦ ?_
    obtain ⟨y, hy, hxy⟩ := moranCountKernel_reaches_boundary N hN x
    rcases hy with rfl | rfl
    · exact ⟨0, Or.inr rfl, hxy⟩
    · exact ⟨Fin.last N, Or.inl rfl, hxy⟩
  have hhit : markovChainLaw (Measure.dirac k) (moranCountKernel N hN)
      {ω | hittingAfter (fun j ω ↦ ω j)
        (({Fin.last N} : Set (Fin (N + 1))) ∪ {0}) 0 ω ≠ ⊤} = 1 := by
    have hmeas : MeasurableSet (({Fin.last N} : Set (Fin (N + 1))) ∪ {0}) :=
      MeasurableSet.of_discrete
    rw [← prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top hmeas 0)]
    exact ae_iff.mp ((moranCountKernel N hN).ae_hittingAfter_ne_top_of_finite hmeas hreach
      (Measure.dirac k))
  have hsum := (moranCountKernel N hN).hitBeforeProb_add_symm_eq_one MeasurableSet.of_discrete
    MeasurableSet.of_discrete hdisj hhit
  rw [moranCountKernel_allGreenProb N hN k] at hsum
  have hle : k.1 ≤ N := Nat.lt_succ_iff.mp k.isLt
  have hp : (moranCountKernel N hN).hitBeforeProb {0} {Fin.last N} k = 1 - (k.1 : ℝ) / (N : ℝ) :=
    by linarith
  rw [hp, Nat.cast_sub hle]
  field_simp [hN_ne]

/-- **Method 1 (Test Tube with 10 Bacteria):** With `3` green and `7` yellow bacteria, the green
bacteria take over with probability `3 / 10` and the yellow bacteria take over with probability
`7 / 10`. -/
theorem bacteria_ten_three_green_prob_method1 :
    (moranCountKernel 10 (by omega)).hitBeforeProb {Fin.last 10} {0} ⟨3, by omega⟩ = 3 / 10 ∧
    (moranCountKernel 10 (by omega)).hitBeforeProb {0} {Fin.last 10} ⟨3, by omega⟩ = 7 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [moranCountKernel_allGreenProb 10 (by omega) ⟨3, by omega⟩]
    norm_num
  · rw [moranCountKernel_allYellowProb 10 (by omega) ⟨3, by omega⟩]
    norm_num

/-! ### Section 4: Ancestral Labeling Coalescent Process and Almost-Sure Fixation -/

/-- The one-step transition kernel on ancestral labelings `Fin N → Fin N`: an ordered distinct pair
`p : Fin N × Fin N` is chosen uniformly, bacterium `p.1` dies, and bacterium `p.2` divides,
passing its ancestral tag `f p.2` to position `p.1`. -/
def moranAncestryKernel (N : ℕ) (hN : 2 ≤ N) :
    ProbabilityTheory.Kernel (Fin N → Fin N) (Fin N → Fin N) :=
  ProbabilityTheory.Kernel.ofPMF fun f ↦
    (uniformDistinctPairPMF N hN).map (fun p ↦ Function.update f p.1 (f p.2))

/-- Unfolding equation for `moranAncestryKernel`. -/
theorem moranAncestryKernel_def (N : ℕ) (hN : 2 ≤ N) :
    moranAncestryKernel N hN =
      ProbabilityTheory.Kernel.ofPMF
        fun f ↦ (uniformDistinctPairPMF N hN).map (fun p ↦ Function.update f p.1 (f p.2)) := (rfl)

instance (N : ℕ) (hN : 2 ≤ N) : ProbabilityTheory.IsMarkovKernel (moranAncestryKernel N hN) := by
  rw [moranAncestryKernel_def]
  infer_instance

/-- Predicate stating that an ancestral labeling `f : Fin N → Fin N` is monochromatic (all `N`
bacteria share a single ancestor `c : Fin N`). -/
def IsMonochromatic {N : ℕ} (f : Fin N → Fin N) : Prop :=
  ∃ c : Fin N, ∀ x : Fin N, f x = c

/-- Unfolding equation for `IsMonochromatic`. -/
theorem isMonochromatic_def {N : ℕ} (f : Fin N → Fin N) :
    IsMonochromatic f ↔ ∃ c : Fin N, ∀ x : Fin N, f x = c := Iff.rfl

/-- The set of monochromatic ancestral labelings in `Fin N → Fin N`. -/
def monoSet (N : ℕ) : Set (Fin N → Fin N) :=
  {f | IsMonochromatic f}

/-- Unfolding equation for `monoSet`. -/
theorem monoSet_def (N : ℕ) : monoSet N = {f | IsMonochromatic f} := (rfl)

/-- Membership in `monoSet N` unfolds to `IsMonochromatic f`. -/
@[simp]
theorem mem_monoSet_iff {N : ℕ} {f : Fin N → Fin N} :
    f ∈ monoSet N ↔ IsMonochromatic f := Iff.rfl

/-- `monoSet N` is measurable in the discrete `σ`-algebra on `Fin N → Fin N`. -/
@[measurability]
theorem measurableSet_monoSet (N : ℕ) : MeasurableSet (monoSet N) :=
  MeasurableSet.of_discrete

/-- Every monochromatic state `f ∈ monoSet N` is absorbing under `moranAncestryKernel N hN`. -/
theorem moranAncestryKernel_of_isMonochromatic {N : ℕ} (hN : 2 ≤ N) {f : Fin N → Fin N}
    (hf : f ∈ monoSet N) :
    moranAncestryKernel N hN f = MeasureTheory.Measure.dirac f := by
  obtain ⟨c, hc⟩ := hf
  have hupd : ∀ p : Fin N × Fin N, Function.update f p.1 (f p.2) = f := fun p ↦ by
    ext x
    by_cases hx : x = p.1
    · subst hx
      rw [Function.update_self, hc p.2, hc p.1]
    · rw [Function.update_of_ne hx]
  rw [moranAncestryKernel_def, Kernel.ofPMF_apply]
  have hmap : (uniformDistinctPairPMF N hN).map (fun p ↦ Function.update f p.1 (f p.2)) =
      PMF.pure f := by
    ext g
    rw [PMF.map_apply, PMF.pure_apply]
    simp_rw [hupd]
    by_cases hg : g = f
    · subst hg
      simp only [↓reduceIte, PMF.tsum_coe]
    · simp [hg]
  rw [hmap, PMF.toMeasure_pure]

/-- Every `n`-th iterate `(moranAncestryKernel N hN ^ n) f` starting from a monochromatic state
`f ∈ monoSet N` is `Measure.dirac f`. -/
theorem moranAncestryKernel_pow_of_isMonochromatic {N : ℕ} (hN : 2 ≤ N) {f : Fin N → Fin N}
    (hf : f ∈ monoSet N) (n : ℕ) :
    (moranAncestryKernel N hN ^ n) f = MeasureTheory.Measure.dirac f := by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ n ih =>
    change ((moranAncestryKernel N hN ^ n) ∘ₖ moranAncestryKernel N hN) f = Measure.dirac f
    rw [Kernel.comp_apply, moranAncestryKernel_of_isMonochromatic hN hf,
      Measure.dirac_bind (moranAncestryKernel N hN ^ n).measurable, ih]

private lemma moranAncestryKernel_update_ge (N : ℕ) (hN : 2 ≤ N) (g : Fin N → Fin N)
    {a b : Fin N} (hab : a ≠ b) :
    (N * (N - 1) : ℝ≥0∞)⁻¹ ≤ moranAncestryKernel N hN g {Function.update g a (g b)} := by
  rw [moranAncestryKernel_def, Kernel.ofPMF_apply_singleton, PMF.map_apply]
  refine le_trans ?_ (le_tsum _ (a, b))
  simp [hab]

private def agreePrefixSet (N : ℕ) (c : Fin N) (m : ℕ) : Set (Fin N → Fin N) :=
  {g | ∀ i : Fin N, i.1 < m → g i = c}

private lemma agreePrefixSet_step (N : ℕ) (hN : 2 ≤ N) (c : Fin N) (m : ℕ) (hm : 1 ≤ m)
    {g : Fin N → Fin N} (hg : g ∈ agreePrefixSet N c m) :
    (N * (N - 1) : ℝ≥0∞)⁻¹ ≤ moranAncestryKernel N hN g (agreePrefixSet N c (m + 1)) := by
  by_cases hmN : m < N
  · let a : Fin N := ⟨m, hmN⟩
    let b : Fin N := ⟨0, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
    have hgb : g b = c := hg b (by simp [b]; omega)
    have hmem : Function.update g a (g b) ∈ agreePrefixSet N c (m + 1) := by
      intro i hi
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self, hgb]
      · have him : i.1 < m := by
          have hne : i.1 ≠ m := fun h ↦ hia (Fin.ext h)
          omega
        rw [Function.update_of_ne hia, hg i him]
    exact (moranAncestryKernel_update_ge N hN g hab).trans
      (measure_mono (Set.singleton_subset_iff.mpr hmem))
  · let a : Fin N := ⟨0, by omega⟩
    let b : Fin N := ⟨1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp [a, b]; omega)
    have hga : g a = c := hg a (by simp [a]; omega)
    have hgb : g b = c := hg b (by simp [b]; omega)
    have hupd : Function.update g a (g b) = g := by
      ext i
      by_cases hia : i = a
      · subst hia
        rw [Function.update_self, hgb, hga]
      · rw [Function.update_of_ne hia]
    have hmem : g ∈ agreePrefixSet N c (m + 1) := fun i hi ↦ hg i (by omega)
    rw [← hupd] at hmem
    exact (moranAncestryKernel_update_ge N hN g hab).trans
      (measure_mono (Set.singleton_subset_iff.mpr hmem))

private lemma agreePrefixSet_pow (N : ℕ) (hN : 2 ≤ N) (c : Fin N) :
    ∀ (r m : ℕ), 1 ≤ m → ∀ g ∈ agreePrefixSet N c m,
      ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ r ≤
        (moranAncestryKernel N hN ^ r) g (agreePrefixSet N c (m + r)) := by
  classical
  intro r
  induction r with
  | zero =>
    intro m _ g hg
    rw [pow_zero, add_zero, pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' g MeasurableSet.of_discrete, Set.indicator_apply, ite_eq_left hg]
    rfl
  | succ r ih =>
    intro m hm g hg
    have hadd : m + (r + 1) = (m + 1) + r := by omega
    rw [hadd, Nat.add_comm r 1,
      Kernel.pow_add_apply_eq_lintegral _ 1 r g MeasurableSet.of_discrete, pow_one]
    have hle : ∫⁻ y in agreePrefixSet N c (m + 1),
          ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ r ∂(moranAncestryKernel N hN g) ≤
        ∫⁻ y, (moranAncestryKernel N hN ^ r) y (agreePrefixSet N c ((m + 1) + r))
          ∂(moranAncestryKernel N hN g) := by
      refine le_trans ?_ (setLIntegral_le_lintegral (agreePrefixSet N c (m + 1)) _)
      exact setLIntegral_mono' MeasurableSet.of_discrete fun y hy ↦ ih (m + 1) (by omega) y hy
    refine le_trans ?_ hle
    rw [setLIntegral_const, pow_add, pow_one, mul_comm ((N * (N - 1) : ℝ≥0∞)⁻¹)]
    have hstep := agreePrefixSet_step N hN c m hm hg
    gcongr

/-- Starting from any labeling `f : Fin N → Fin N`, all `N` bacteria coalesce to a single
ancestor within `N` minutes with probability at least `((N * (N - 1))⁻¹) ^ N`. -/
theorem moranAncestryKernel_N_step_mono_pos (N : ℕ) (hN : 2 ≤ N) (f : Fin N → Fin N) :
    ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ N ≤ (moranAncestryKernel N hN ^ N) f (monoSet N) := by
  classical
  let q : ℝ≥0∞ := (N * (N - 1) : ℝ≥0∞)⁻¹
  let c : Fin N := f ⟨0, by omega⟩
  have hf1 : f ∈ agreePrefixSet N c 1 := fun i hi ↦ by
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi0]
  have hsub : agreePrefixSet N c N ⊆ monoSet N := fun g hg ↦ ⟨c, fun i ↦ hg i i.isLt⟩
  have hN1 : q ^ (N - 1) ≤ (moranAncestryKernel N hN ^ (N - 1)) f (monoSet N) := by
    have h1 : 1 + (N - 1) = N := by omega
    have hpow := agreePrefixSet_pow N hN c (N - 1) 1 le_rfl f hf1
    rw [h1] at hpow
    exact hpow.trans (measure_mono hsub)
  have hN_eq : N = (N - 1) + 1 := by omega
  have hpow_eq : moranAncestryKernel N hN ^ N = moranAncestryKernel N hN ^ ((N - 1) + 1) :=
    congrArg (moranAncestryKernel N hN ^ ·) hN_eq
  have hstep : (moranAncestryKernel N hN ^ (N - 1)) f (monoSet N) ≤
      (moranAncestryKernel N hN ^ N) f (monoSet N) := by
    rw [hpow_eq, Kernel.pow_add_apply_eq_lintegral _ (N - 1) 1 f (measurableSet_monoSet N), pow_one]
    calc (moranAncestryKernel N hN ^ (N - 1)) f (monoSet N)
        = ∫⁻ _ in monoSet N, (1 : ℝ≥0∞) ∂((moranAncestryKernel N hN ^ (N - 1)) f) := by
          rw [setLIntegral_const, one_mul]
      _ = ∫⁻ y in monoSet N, moranAncestryKernel N hN y (monoSet N)
            ∂((moranAncestryKernel N hN ^ (N - 1)) f) := by
          refine setLIntegral_congr_fun (measurableSet_monoSet N) fun y hy ↦ ?_
          rw [moranAncestryKernel_of_isMonochromatic hN hy,
            Measure.dirac_apply' y (measurableSet_monoSet N), Set.indicator_apply, ite_eq_left hy]
          rfl
      _ ≤ ∫⁻ y, moranAncestryKernel N hN y (monoSet N)
            ∂((moranAncestryKernel N hN ^ (N - 1)) f) :=
          setLIntegral_le_lintegral _ _
  have hq_le_one : q ≤ 1 := by
    refine ENNReal.inv_le_one.mpr ?_
    exact_mod_cast (show 1 ≤ N * (N - 1) by nlinarith)
  have hpow_le : q ^ N ≤ q ^ (N - 1) := by
    rw [congrArg (q ^ ·) hN_eq, pow_add, pow_one]
    exact mul_le_of_le_one_right' hq_le_one
  exact hpow_le.trans (hN1.trans hstep)

/-- Over `n` consecutive `N`-minute intervals, the probability that `moranAncestryKernel N hN`
starting from `f` has not yet reached a monochromatic state is at most `(1 - pMin) ^ n`, where
`pMin = ((N * (N - 1))⁻¹) ^ N`. -/
theorem moranAncestryKernel_block_nonMono_le (N : ℕ) (hN : 2 ≤ N) (f : Fin N → Fin N) (n : ℕ) :
    (moranAncestryKernel N hN ^ (n * N)) f (monoSet N)ᶜ ≤
      (1 - ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ N) ^ n := by
  let κ := moranAncestryKernel N hN
  let A := monoSet N
  let pMin : ℝ≥0∞ := ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ N
  let r : ℝ≥0∞ := 1 - pMin
  have hpoint : ∀ g : Fin N → Fin N, (κ ^ N) g Aᶜ ≤ Aᶜ.indicator (fun _ ↦ r) g := fun g ↦ by
    by_cases hg : g ∈ A
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg),
        moranAncestryKernel_pow_of_isMonochromatic hN hg N,
        Measure.dirac_apply' g (measurableSet_monoSet N).compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg)]
    · have hgc : g ∈ Aᶜ := hg
      rw [Set.indicator_of_mem hgc, prob_compl_eq_one_sub (measurableSet_monoSet N)]
      exact tsub_le_tsub_left (moranAncestryKernel_N_step_mono_pos N hN g) 1
  induction n with
  | zero =>
    rw [zero_mul, pow_zero, Kernel.one_def, Kernel.id_apply, pow_zero]
    exact prob_le_one
  | succ n ih =>
    have hmul : (n + 1) * N = n * N + N := by ring
    rw [hmul, Kernel.pow_add_apply_eq_lintegral _ (n * N) N f (measurableSet_monoSet N).compl,
      pow_succ']
    calc ∫⁻ g, (κ ^ N) g Aᶜ ∂((κ ^ (n * N)) f)
        ≤ ∫⁻ g, Aᶜ.indicator (fun _ ↦ r) g ∂((κ ^ (n * N)) f) :=
          lintegral_mono hpoint
      _ = r * (κ ^ (n * N)) f Aᶜ := by
          rw [lintegral_indicator (measurableSet_monoSet N).compl, setLIntegral_const, mul_comm]
      _ ≤ r * r ^ n := by gcongr

/-- **Almost-sure single-ancestor fixation:** For any `N ≥ 2` and any initial labeling
`f : Fin N → Fin N`, the ancestral coalescent chain eventually reaches a monochromatic state with
probability `1`. -/
theorem moranAncestryKernel_ae_eventually_monochromatic (N : ℕ) (hN : 2 ≤ N)
    (f : Fin N → Fin N) :
    TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac f)
        (moranAncestryKernel N hN) {ω | ∃ n : ℕ, ω n ∈ monoSet N} = 1 := by
  let κ := moranAncestryKernel N hN
  let P := markovChainLaw (Measure.dirac f) κ
  let E : Set (ℕ → Fin N → Fin N) := {ω | ∃ n : ℕ, ω n ∈ monoSet N}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ n : ℕ, (fun ω : ℕ → Fin N → Fin N ↦ ω n) ⁻¹' monoSet N := by
      ext ω
      simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ (measurableSet_monoSet N).preimage (measurable_pi_apply n)
  rw [← prob_compl_eq_zero_iff hE]
  have hEc : Eᶜ = {ω : ℕ → Fin N → Fin N | ∀ n : ℕ, ω n ∉ monoSet N} := by
    ext ω
    simp [E]
  let pMin : ℝ≥0∞ := ((N * (N - 1) : ℝ≥0∞)⁻¹) ^ N
  let r : ℝ≥0∞ := 1 - pMin
  have hpMin_pos : 0 < pMin := ENNReal.pow_pos (distinctPairWeight_pos N) N
  have hr_lt_one : r < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpMin_pos.ne'
  have hbound : ∀ n : ℕ, P Eᶜ ≤ r ^ n := fun n ↦ by
    have hsub : Eᶜ ⊆ (fun ω : ℕ → Fin N → Fin N ↦ ω (n * N)) ⁻¹' (monoSet N)ᶜ := by
      rw [hEc]
      intro ω hω
      exact hω (n * N)
    calc P Eᶜ ≤ P ((fun ω : ℕ → Fin N → Fin N ↦ ω (n * N)) ⁻¹' (monoSet N)ᶜ) :=
          measure_mono hsub
      _ = ((κ ^ (n * N)) ∘ₘ Measure.dirac f) (monoSet N)ᶜ := by
          rw [← Measure.map_apply (measurable_pi_apply (n * N)) (measurableSet_monoSet N).compl,
            Measure.markovChainLaw_map_eval]
      _ = (κ ^ (n * N)) f (monoSet N)ᶜ := by
          rw [Measure.dirac_bind (κ ^ (n * N)).measurable]
      _ ≤ r ^ n := moranAncestryKernel_block_nonMono_le N hN f n
  have htend : Filter.Tendsto (fun n : ℕ ↦ r ^ n) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound) zero_le

/-! ### Section 5: Permutation Symmetry and Equipartition of Ancestral Fixation -/

/-- The trajectory event that at some time `n : ℕ`, all `N` bacteria are descendants of initial
bacterium `c : Fin N`. -/
def eventuallyFixedTo (N : ℕ) (c : Fin N) : Set (ℕ → Fin N → Fin N) :=
  {ω | ∃ n : ℕ, ∀ x : Fin N, ω n x = c}

/-- Unfolding equation for `eventuallyFixedTo`. -/
theorem eventuallyFixedTo_def (N : ℕ) (c : Fin N) :
    eventuallyFixedTo N c = {ω | ∃ n : ℕ, ∀ x : Fin N, ω n x = c} := (rfl)

/-- Membership in `eventuallyFixedTo N c` unfolds to eventual constancy equal to `c`. -/
@[simp]
theorem mem_eventuallyFixedTo_iff {N : ℕ} {c : Fin N} {ω : ℕ → Fin N → Fin N} :
    ω ∈ eventuallyFixedTo N c ↔ ∃ n : ℕ, ∀ x : Fin N, ω n x = c := Iff.rfl

/-- `eventuallyFixedTo N c` is measurable in the product `σ`-algebra on `ℕ → Fin N → Fin N`. -/
@[measurability]
theorem measurableSet_eventuallyFixedTo (N : ℕ) (c : Fin N) :
    MeasurableSet (eventuallyFixedTo N c) := by
  have heq : eventuallyFixedTo N c =
      ⋃ n : ℕ, (fun ω : ℕ → Fin N → Fin N ↦ ω n) ⁻¹' ({fun _ : Fin N ↦ c} : Set (Fin N → Fin N)) :=
    by
      ext ω
      simp [eventuallyFixedTo_def, funext_iff]
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (measurableSet_singleton _).preimage (measurable_pi_apply n)

private lemma Function.update_comp_left {α β γ : Type*} [DecidableEq α] (g : β → γ) (f : α → β)
    (a : α) (b : β) :
    g ∘ Function.update f a b = Function.update (g ∘ f) a (g b) := by
  ext x
  by_cases hx : x = a
  · subst hx
    simp
  · simp [hx]

/-- **Post-composition permutation equivariance:** Relabeling ancestral tags by any permutation
`σ : Equiv.Perm (Fin N)` commutes with `moranAncestryKernel N hN`. -/
theorem moranAncestryKernel_map_perm (N : ℕ) (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N))
    (f : Fin N → Fin N) :
    (moranAncestryKernel N hN f).map (fun g ↦ σ ∘ g) = moranAncestryKernel N hN (σ ∘ f) := by
  have hmeas : Measurable (fun g : Fin N → Fin N ↦ σ ∘ g) := measurable_of_finite _
  rw [moranAncestryKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply,
    PMF.toMeasure_map (fun g : Fin N → Fin N ↦ σ ∘ g) _ hmeas, PMF.map_comp]
  congr 2
  funext p
  exact Function.update_comp_left σ f p.1 (f p.2)

/-- **Pre-composition permutation equivariance:** Permuting the positions of bacteria in the test
tube by `σ : Equiv.Perm (Fin N)` commutes with `moranAncestryKernel N hN`. -/
theorem moranAncestryKernel_map_comp_right (N : ℕ) (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N))
    (f : Fin N → Fin N) :
    (moranAncestryKernel N hN f).map (fun g ↦ g ∘ σ) = moranAncestryKernel N hN (f ∘ σ) := by
  have hmeas : Measurable (fun g : Fin N → Fin N ↦ g ∘ σ) := measurable_of_finite _
  rw [moranAncestryKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply,
    PMF.toMeasure_map (fun g : Fin N → Fin N ↦ g ∘ σ) _ hmeas, PMF.map_comp]
  congr 1
  nth_rw 2 [← uniformDistinctPairPMF_map_perm N hN σ.symm]
  rw [PMF.map_comp]
  congr 1
  funext ⟨a, b⟩
  ext x
  simp only [Function.comp_apply]
  by_cases hx : σ x = a
  · have hx' : x = σ.symm a := σ.eq_symm_apply.mpr hx
    rw [hx, hx', Function.update_self, Function.update_self, σ.apply_symm_apply]
  · have hx' : x ≠ σ.symm a := fun h ↦ hx (σ.eq_symm_apply.mp h)
    rw [Function.update_of_ne hx, Function.update_of_ne hx']
    rfl

/-- **Conjugation equivariance:** Simultaneously permuting test-tube positions by `σ` and
relabeling ancestral tags by `σ.symm` preserves `moranAncestryKernel N hN` and fixes the initial
labeling `id`. -/
theorem moranAncestryKernel_map_conj (N : ℕ) (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N))
    (f : Fin N → Fin N) :
    (moranAncestryKernel N hN f).map (fun g ↦ σ.symm ∘ g ∘ σ) =
      moranAncestryKernel N hN (σ.symm ∘ f ∘ σ) := by
  have hcomp : (fun g : Fin N → Fin N ↦ σ.symm ∘ g ∘ σ) =
      (fun g : Fin N → Fin N ↦ σ.symm ∘ g) ∘ (fun g : Fin N → Fin N ↦ g ∘ σ) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
    moranAncestryKernel_map_comp_right N hN σ f,
    moranAncestryKernel_map_perm N hN σ.symm (f ∘ σ)]

private lemma ae_stay_of_dirac {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (ν : Measure S) [IsFiniteMeasure ν] (κ : Kernel S S) [IsMarkovKernel κ]
    {s : S} (hs : κ s = Measure.dirac s) :
    ∀ᵐ ω ∂markovChainLaw ν κ, ∀ m n : ℕ, m ≤ n → ω m = s → ω n = s := by
  have hsucc : ∀ k : ℕ, ∀ᵐ ω ∂markovChainLaw ν κ, ω k = s → ω (k + 1) = s := by
    intro k
    let Bad : Set (S × S) := ({s} : Set S) ×ˢ ({s}ᶜ : Set S)
    have hBad : MeasurableSet Bad :=
      (measurableSet_singleton s).prod (measurableSet_singleton s).compl
    have hzero : markovChainLaw ν κ ((fun ω : ℕ → S ↦ (ω k, ω (k + 1))) ⁻¹' Bad) = 0 := by
      rw [← Measure.map_apply (by fun_prop) hBad, markovChainLaw_map_pair_succ,
        Measure.compProd_apply_prod (measurableSet_singleton s) (measurableSet_singleton s).compl]
      have hcongr : ∫⁻ x in ({s} : Set S), κ x {s}ᶜ ∂((markovChainLaw ν κ).map (fun ω ↦ ω k)) =
          ∫⁻ _ in ({s} : Set S), (0 : ℝ≥0∞) ∂((markovChainLaw ν κ).map (fun ω ↦ ω k)) := by
        refine setLIntegral_congr_fun (measurableSet_singleton s) fun x hx ↦ ?_
        rw [Set.mem_singleton_iff.mp hx, hs,
          Measure.dirac_apply' s (measurableSet_singleton s).compl]
        simp
      rw [hcongr, lintegral_zero]
    rw [ae_iff]
    convert hzero using 2
    ext ω
    simp [Bad]
  filter_upwards [ae_all_iff.mpr hsucc] with ω hω m n hmn hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simpa using hm
  | succ d ih => exact hω (m + d) (ih (by omega))

private lemma aedisjoint_eventuallyFixedTo (N : ℕ) (hN : 2 ≤ N)
    (ν : Measure (Fin N → Fin N)) [IsFiniteMeasure ν] :
    Pairwise (fun c d : Fin N ↦
      AEDisjoint (markovChainLaw ν (moranAncestryKernel N hN))
        (eventuallyFixedTo N c) (eventuallyFixedTo N d)) := by
  intro c d hcd
  have hstay : ∀ᵐ ω ∂markovChainLaw ν (moranAncestryKernel N hN),
      (∀ m n : ℕ, m ≤ n → ω m = (fun _ : Fin N ↦ c) → ω n = (fun _ : Fin N ↦ c)) ∧
      (∀ m n : ℕ, m ≤ n → ω m = (fun _ : Fin N ↦ d) → ω n = (fun _ : Fin N ↦ d)) :=
    (ae_stay_of_dirac ν (moranAncestryKernel N hN)
      (moranAncestryKernel_of_isMonochromatic hN ⟨c, fun _ ↦ rfl⟩)).and
    (ae_stay_of_dirac ν (moranAncestryKernel N hN)
      (moranAncestryKernel_of_isMonochromatic hN ⟨d, fun _ ↦ rfl⟩))
  have hnot : ∀ᵐ ω ∂markovChainLaw ν (moranAncestryKernel N hN),
      ¬(ω ∈ eventuallyFixedTo N c ∧ ω ∈ eventuallyFixedTo N d) := by
    filter_upwards [hstay] with ω ⟨hc, hd⟩ ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    have h1 : ω (max n₁ n₂) = (fun _ : Fin N ↦ c) :=
      hc n₁ (max n₁ n₂) (le_max_left _ _) (funext hn₁)
    have h2 : ω (max n₁ n₂) = (fun _ : Fin N ↦ d) :=
      hd n₂ (max n₁ n₂) (le_max_right _ _) (funext hn₂)
    have heq : (fun _ : Fin N ↦ c) = (fun _ : Fin N ↦ d) := h1.symm.trans h2
    exact hcd (congrFun heq ⟨0, by omega⟩)
  change (markovChainLaw ν (moranAncestryKernel N hN))
    (eventuallyFixedTo N c ∩ eventuallyFixedTo N d) = 0
  have hset : eventuallyFixedTo N c ∩ eventuallyFixedTo N d =
      {ω | ¬¬(ω ∈ eventuallyFixedTo N c ∧ ω ∈ eventuallyFixedTo N d)} := by
    ext ω
    simp
  rw [hset]
  exact ae_iff.mp hnot

/-- **Method 2 (Symmetry / Equipartition of Ancestral Fixation):** Starting from `id` (all `N`
bacteria having distinct ancestral labels), every initial bacterium `c : Fin N` becomes the sole
ancestor of the entire test tube with probability `1 / N`. -/
theorem moranAncestryKernel_ancestor_prob_eq_inv (N : ℕ) (hN : 2 ≤ N) (c : Fin N) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac id)
        (moranAncestryKernel N hN)).real (eventuallyFixedTo N c) = (1 : ℝ) / (N : ℝ) := by
  let κ := moranAncestryKernel N hN
  let P := markovChainLaw (Measure.dirac (id : Fin N → Fin N)) κ
  have hsymm : ∀ d : Fin N, P (eventuallyFixedTo N d) = P (eventuallyFixedTo N c) := by
    intro d
    let σ : Equiv.Perm (Fin N) := Equiv.swap c d
    have hid : σ.symm ∘ (id : Fin N → Fin N) ∘ σ = id := by
      ext x
      simp
    have hdir : (Measure.dirac (id : Fin N → Fin N)).map
        (fun g : Fin N → Fin N ↦ σ.symm ∘ g ∘ σ) = Measure.dirac id := by
      rw [Measure.map_dirac (id : Fin N → Fin N), hid]
    have hmap : P.map (fun ω n ↦ σ.symm ∘ ω n ∘ σ) = P := by
      rw [Measure.markovChainLaw_map_comp (Measure.dirac (id : Fin N → Fin N)) κ κ
        (measurable_of_finite _) (moranAncestryKernel_map_conj N hN σ), hdir]
    have hpre : (fun ω : ℕ → Fin N → Fin N ↦ fun n ↦ σ.symm ∘ ω n ∘ σ) ⁻¹'
        eventuallyFixedTo N c = eventuallyFixedTo N d := by
      ext ω
      simp only [Set.mem_preimage, mem_eventuallyFixedTo_iff]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, fun x ↦ ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, fun x ↦ ?_⟩⟩
      · have hx := hn (σ.symm x)
        simp only [Function.comp_apply, σ.apply_symm_apply] at hx
        rw [← σ.apply_symm_apply (ω n x), hx]
        simp [σ]
      · simp [Function.comp_apply, hn (σ x), σ]
    calc P (eventuallyFixedTo N d)
        = P ((fun ω : ℕ → Fin N → Fin N ↦ fun n ↦ σ.symm ∘ ω n ∘ σ) ⁻¹'
            eventuallyFixedTo N c) := by rw [hpre]
      _ = (P.map (fun ω n ↦ σ.symm ∘ ω n ∘ σ)) (eventuallyFixedTo N c) :=
          (Measure.map_apply (by fun_prop) (measurableSet_eventuallyFixedTo N c)).symm
      _ = P (eventuallyFixedTo N c) := by rw [hmap]
  have hunion : (⋃ d : Fin N, eventuallyFixedTo N d) = {ω | ∃ n : ℕ, ω n ∈ monoSet N} := by
    ext ω
    simp only [Set.mem_iUnion, mem_eventuallyFixedTo_iff, Set.mem_ofPred_eq, mem_monoSet_iff,
      isMonochromatic_def]
    exact exists_comm
  have hsum_enn : (N : ℝ≥0∞) * P (eventuallyFixedTo N c) = 1 := by
    calc (N : ℝ≥0∞) * P (eventuallyFixedTo N c)
        = ∑ _d : Fin N, P (eventuallyFixedTo N c) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ∑ d : Fin N, P (eventuallyFixedTo N d) :=
          Finset.sum_congr rfl fun d _ ↦ (hsymm d).symm
      _ = ∑' d : Fin N, P (eventuallyFixedTo N d) := (tsum_fintype _).symm
      _ = P (⋃ d : Fin N, eventuallyFixedTo N d) :=
          (measure_iUnion₀ (aedisjoint_eventuallyFixedTo N hN (Measure.dirac id))
            fun d ↦ (measurableSet_eventuallyFixedTo N d).nullMeasurableSet).symm
      _ = P {ω | ∃ n : ℕ, ω n ∈ monoSet N} := by rw [hunion]
      _ = 1 := moranAncestryKernel_ae_eventually_monochromatic N hN id
  have hreal : (N : ℝ) * P.real (eventuallyFixedTo N c) = 1 := by
    rw [measureReal_def, ← ENNReal.toReal_natCast,
      ← ENNReal.toReal_mul, hsum_enn, ENNReal.toReal_one]
  exact eq_one_div_of_mul_eq_one_right hreal

/-- **Method 2 (General `N`):** Starting from `id`, for any subset `green : Finset (Fin N)` of
initially green bacteria, all bacteria eventually become descendants of `green` with probability
`green.card / N`. -/
theorem moranAncestryKernel_green_fixation_prob (N : ℕ) (hN : 2 ≤ N) (green : Finset (Fin N)) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac id)
        (moranAncestryKernel N hN)).real
        {ω | ∃ c ∈ green, ∃ n : ℕ, ∀ x : Fin N, ω n x = c} = (green.card : ℝ) / (N : ℝ) := by
  let κ := moranAncestryKernel N hN
  let P := markovChainLaw (Measure.dirac (id : Fin N → Fin N)) κ
  have heq : {ω : ℕ → Fin N → Fin N | ∃ c ∈ green, ∃ n : ℕ, ∀ x : Fin N, ω n x = c} =
      ⋃ c ∈ green, eventuallyFixedTo N c := by
    ext ω
    simp [eventuallyFixedTo_def]
  have hmeas : ∀ c ∈ green, NullMeasurableSet (eventuallyFixedTo N c) P :=
    fun c _ ↦ (measurableSet_eventuallyFixedTo N c).nullMeasurableSet
  have hdisj : (green : Set (Fin N)).Pairwise
      (Function.onFun (AEDisjoint P) (eventuallyFixedTo N)) :=
    fun c _ d _ hcd ↦ aedisjoint_eventuallyFixedTo N hN (Measure.dirac id) hcd
  rw [heq, measureReal_def, measure_biUnion_finset₀ hdisj hmeas,
    ENNReal.toReal_sum (fun c _ ↦ measure_ne_top P _)]
  have hterm : ∀ c ∈ green, (P (eventuallyFixedTo N c)).toReal = (1 : ℝ) / (N : ℝ) :=
    fun c _ ↦ moranAncestryKernel_ancestor_prob_eq_inv N hN c
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

/-- **Method 2 (Test Tube with 10 Bacteria):** Starting from `id` with any `3`-element subset
`green : Finset (Fin 10)` of green bacteria (and `7`-element complement `greenᶜ` of yellow
bacteria), all bacteria eventually become descendants of `green` with probability `3 / 10` and
descendants of `greenᶜ` with probability `7 / 10`. -/
theorem bacteria_ten_three_green_prob_method2 (green : Finset (Fin 10)) (hcard : green.card = 3) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac id)
        (moranAncestryKernel 10 (by omega))).real
        {ω | ∃ c ∈ green, ∃ n : ℕ, ∀ x : Fin 10, ω n x = c} = 3 / 10 ∧
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac id)
        (moranAncestryKernel 10 (by omega))).real
        {ω | ∃ c ∈ greenᶜ, ∃ n : ℕ, ∀ x : Fin 10, ω n x = c} = 7 / 10 := by
  refine ⟨?_, ?_⟩
  · rw [moranAncestryKernel_green_fixation_prob 10 (by omega) green, hcard]
    norm_num
  · have hcomp : (greenᶜ : Finset (Fin 10)).card = 7 := by
      rw [Finset.card_compl, Fintype.card_fin, hcard]
    rw [moranAncestryKernel_green_fixation_prob 10 (by omega) greenᶜ, hcomp]
    norm_num

/-! ### Section 6: Exact Kernel Lumping and Path-Law Equivalence Bridge -/

/-- The green-bacterium count `countGreen green f : Fin (N + 1)` of an ancestral labeling
`f : Fin N → Fin N` with respect to an initial green subset `green : Finset (Fin N)`. -/
def countGreen {N : ℕ} (green : Finset (Fin N)) (f : Fin N → Fin N) : Fin (N + 1) :=
  ⟨(Finset.univ.filter (fun x ↦ f x ∈ green)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin N))⟩

/-- Unfolding equation for `countGreen`. -/
theorem countGreen_def {N : ℕ} (green : Finset (Fin N)) (f : Fin N → Fin N) :
    countGreen green f =
      ⟨(Finset.univ.filter (fun x ↦ f x ∈ green)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin N))⟩ := (rfl)

/-- The underlying natural-number value of `countGreen green f`. -/
@[simp]
theorem countGreen_val {N : ℕ} (green : Finset (Fin N)) (f : Fin N → Fin N) :
    (countGreen green f).1 = (Finset.univ.filter (fun x ↦ f x ∈ green)).card := (rfl)

/-- On the initial labeling `id`, `countGreen green id` has value `green.card`. -/
theorem countGreen_id {N : ℕ} (green : Finset (Fin N)) :
    (countGreen green id).1 = green.card := by
  simp [countGreen_val]

/-- On a constant labeling `fun _ ↦ c`, `countGreen green` equals `Fin.last N` if `c ∈ green` and
`0` if `c ∉ green`. -/
@[simp]
theorem countGreen_const {N : ℕ} (green : Finset (Fin N)) (c : Fin N) :
    countGreen green (fun _ ↦ c) = if c ∈ green then Fin.last N else 0 := by
  ext
  by_cases hc : c ∈ green
  · simp [countGreen_val, hc]
  · simp [countGreen_val, hc]

private lemma exists_perm_green_iff_lt (N : ℕ) (green : Finset (Fin N)) (f : Fin N → Fin N) :
    ∃ σ : Equiv.Perm (Fin N),
      ∀ x : Fin N, f x ∈ green ↔ (σ x).1 < (countGreen green f).1 := by
  let S : Finset (Fin N) := Finset.univ.filter (fun x ↦ f x ∈ green)
  let I : Finset (Fin N) := prefixGreenFinset N S.card
  have hS_le : S.card ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin N)
  have hcard : S.card = I.card := (card_prefixGreenFinset hS_le).symm
  have hcard_compl : (Sᶜ : Finset (Fin N)).card = (Iᶜ : Finset (Fin N)).card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hcard]
  let e₁ : S ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  let e₂ : (Sᶜ : Finset (Fin N)) ≃ (Iᶜ : Finset (Fin N)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_compl])
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun x ↦
        if hx : x ∈ S then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦
        if hy : y ∈ I then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ S
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ I := (e₁ ⟨x, hx⟩).2
          rw [dite_eq_left hx, dite_eq_left hy]
          simp
        · have hy : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ I :=
            Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
          rw [dite_eq_right hx, dite_eq_right hy]
          simp
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ I
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ S := (e₁.symm ⟨y, hy⟩).2
          rw [dite_eq_left hy, dite_eq_left hx]
          simp
        · have hx : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ S :=
            Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          rw [dite_eq_right hy, dite_eq_right hx]
          simp }
  refine ⟨σ, fun x ↦ ?_⟩
  have hxS : f x ∈ green ↔ x ∈ S := by simp [S]
  rw [hxS]
  change x ∈ S ↔ (σ x).1 < S.card
  rw [← mem_prefixGreenFinset_iff]
  change x ∈ S ↔ σ x ∈ I
  by_cases hx : x ∈ S
  · have hmem : (e₁ ⟨x, hx⟩).1 ∈ I := (e₁ ⟨x, hx⟩).2
    simp [σ, hx, hmem]
  · have hmem : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ I :=
      Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
    simp [σ, hx, hmem]

private lemma countGreen_update_eq (N : ℕ) (green : Finset (Fin N)) (f : Fin N → Fin N)
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ x : Fin N, f x ∈ green ↔ (σ x).1 < (countGreen green f).1)
    (p : Fin N × Fin N) :
    countGreen green (Function.update f p.1 (f p.2)) =
      moranStepCount N (countGreen green f) (σ p.1, σ p.2) := by
  have h1 : f p.1 ∈ green ↔ (σ p.1).1 < (countGreen green f).1 := hσ p.1
  have h2 : f p.2 ∈ green ↔ (σ p.2).1 < (countGreen green f).1 := hσ p.2
  apply Fin.ext
  rw [moranStepCount_val]
  split_ifs with hc1
  · have hp1 : f p.1 ∈ green := h1.mpr hc1.1
    have hp2 : f p.2 ∉ green := fun h ↦ hc1.2 (h2.mp h)
    have hfilt : Finset.univ.filter (fun x ↦ Function.update f p.1 (f p.2) x ∈ green) =
        (Finset.univ.filter (fun x ↦ f x ∈ green)).erase p.1 := by
      ext x
      by_cases hx : x = p.1 <;> simp [hx, hp2]
    rw [countGreen_val, countGreen_val, hfilt,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hp1⟩)]
  · rename_i hc2
    have hp1 : f p.1 ∉ green := fun h ↦ hc2.1 (h1.mp h)
    have hp2 : f p.2 ∈ green := h2.mpr hc2.2
    have hfilt : Finset.univ.filter (fun x ↦ Function.update f p.1 (f p.2) x ∈ green) =
        insert p.1 (Finset.univ.filter (fun x ↦ f x ∈ green)) := by
      ext x
      by_cases hx : x = p.1 <;> simp [hx, hp2]
    rw [countGreen_val, countGreen_val, hfilt,
      Finset.card_insert_of_notMem (a := p.1) (fun h ↦ hp1 (Finset.mem_filter.mp h).2)]
  · rename_i hc2
    have hiff : f p.1 ∈ green ↔ f p.2 ∈ green := by
      rw [h1, h2]
      tauto
    have hfilt : Finset.univ.filter (fun x ↦ Function.update f p.1 (f p.2) x ∈ green) =
        Finset.univ.filter (fun x ↦ f x ∈ green) := by
      ext x
      by_cases hx : x = p.1
      · subst hx
        simp [hiff]
      · simp [hx]
    rw [countGreen_val, countGreen_val, hfilt]

/-- **Exact Kernel Lumping Bridge:** Pushing the ancestral coalescent kernel
`moranAncestryKernel N hN` forward along `countGreen green` agrees with stepping the green-count
Moran transition law from `countGreen green f`. -/
theorem moranAncestryKernel_map_countGreen (N : ℕ) (hN : 2 ≤ N) (green : Finset (Fin N)) :
    (moranAncestryKernel N hN).map (countGreen green) =
      ProbabilityTheory.Kernel.ofPMF
        fun f ↦ (uniformDistinctPairPMF N hN).map (moranStepCount N (countGreen green f)) := by
  rw [moranAncestryKernel_def, Kernel.map_ofPMF _ (measurable_of_finite (countGreen green))]
  congr 1
  funext f
  rw [PMF.map_comp]
  obtain ⟨σ, hσ⟩ := exists_perm_green_iff_lt N green f
  have hcomp : (countGreen green ∘ fun p : Fin N × Fin N ↦ Function.update f p.1 (f p.2)) =
      moranStepCount N (countGreen green f) ∘ (fun p : Fin N × Fin N ↦ (σ p.1, σ p.2)) := by
    funext p
    exact countGreen_update_eq N green f σ hσ p
  rw [hcomp, ← PMF.map_comp, uniformDistinctPairPMF_map_perm N hN σ]

/-- **Path-Law Lumping Theorem:** The image of the ancestral Markov chain started at `f` under
`ω ↦ (fun n ↦ countGreen green (ω n))` has the exact path law of the green-count Markov chain
`moranCountKernel N hN` started at `countGreen green f`. -/
theorem moranAncestryKernel_map_path_countGreen (N : ℕ) (hN : 2 ≤ N)
    (green : Finset (Fin N)) (f : Fin N → Fin N) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac f)
        (moranAncestryKernel N hN)).map (fun ω n ↦ countGreen green (ω n)) =
      TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac (countGreen green f))
        (moranCountKernel N hN) := by
  have hmeas : Measurable (countGreen green) := measurable_of_finite _
  have hdir : (Measure.dirac f).map (countGreen green) = Measure.dirac (countGreen green f) := by
    rw [Measure.map_dirac f]
  rw [← hdir]
  refine Measure.markovChainLaw_map_comp (Measure.dirac f) (moranAncestryKernel N hN)
    (moranCountKernel N hN) hmeas fun g ↦ ?_
  rw [← Kernel.map_apply _ hmeas, moranAncestryKernel_map_countGreen N hN green,
    moranCountKernel_def, Kernel.ofPMF_apply, Kernel.ofPMF_apply]

/-- **Equivalence of Methods 1 and 2:** For every `N ≥ 2` and every subset
`green : Finset (Fin N)`, the ancestral fixation probability for `green` in Method 2 equals the
all-green hitting probability `hitBeforeProb {Fin.last N} {0} (countGreen green id)` in Method 1. -/
theorem moranAncestryKernel_green_fixation_prob_eq_hitBeforeProb (N : ℕ) (hN : 2 ≤ N)
    (green : Finset (Fin N)) :
    (TauCeti.Probability.markovChainLaw (MeasureTheory.Measure.dirac id)
        (moranAncestryKernel N hN)).real
        {ω | ∃ c ∈ green, ∃ n : ℕ, ∀ x : Fin N, ω n x = c} =
      (moranCountKernel N hN).hitBeforeProb {Fin.last N} {0} (countGreen green id) := by
  rw [moranAncestryKernel_green_fixation_prob N hN green,
    moranCountKernel_allGreenProb N hN (countGreen green id), countGreen_id]

end Papers.arxiv_1701_00827

end
