module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irit Dinur, Inbal Livni Navon,
   "Exponentially Small Soundness for the Direct Product Z-Test", lipics-ccc-2017-29, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.29. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.Concentration
import Papers.lipics_ccc_2017_29.LocalConsistency
import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

/-!
# Local Agreement of `P_{3/4} h_τ` on `[N]^(Aᶜ)` (`lipics-ccc-2017-29`)

Proves Lemma 28 from Section 3.3 of Dinur and Livni Navon, *Exponentially Small Soundness for the
Direct Product Z-Test* (LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`), under standard Lean
axioms, building on `three_step_corr_marginal` and `pairCorrProb_inter_marginal` from
`Papers.«lipics-ccc-2017-29».LocalConsistency`.

## Main results

- **Lemma 28**: `lemma28_exp` and `lemma28` (`P_{3/4} h_τ` has high agreement on `[N]^(Aᶜ)`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma notApproxEqOn_iff' {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ t < ((S.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

/-! ### Lemma 28: `P_{3/4} h_τ` Has High Agreement on `[N]^(Aᶜ)` -/

private lemma lemma28_eq15 {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) [NeZero M] (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w v : ι → Fin N) (i : ι)
    (hne : localAvgOp (3 / 4) V h w i ≠ localAvgOp (3 / 4) V h v i) :
    (1 / 2 : ℝ) *
        pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V) ≤
      pairCorrProb (3 / 4) w v
        (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i ≠ h v' i) := by
  classical
  let p_eq : Fin M → ℝ := fun β ↦
    ∑ J' : Finset ι, ∑ w' : ι → Fin N,
      if w' ∈ V ∧ w' i = w i ∧ h w' i = β then rhoCorrWeight (3 / 4) w w' J' else 0
  let q_eq : Fin M → ℝ := fun β ↦
    ∑ J'' : Finset ι, ∑ v' : ι → Fin N,
      if v' ∈ V ∧ v' i = v i ∧ h v' i = β then rhoCorrWeight (3 / 4) v v' J'' else 0
  let p_in : Fin M → ℝ := fun β ↦ rhoCorrProb (3 / 4) w (fun w' J' ↦ i ∈ J' ∧ w' ∈ V ∧ h w' i = β)
  let q_in : Fin M → ℝ := fun β ↦ rhoCorrProb (3 / 4) v (fun v' J'' ↦ i ∈ J'' ∧ v' ∈ V ∧ h v' i = β)
  have hc_pos : (0 : ℝ) < (3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ) := by positivity
  have hp_prop : ∀ β, ((3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ)) * p_in β = (3 / 4 : ℝ) * p_eq β :=
    fun β ↦ by simp only [p_in, rhoCorrProb_eq]; exact localAvg_mem_weight_prop hN (3 / 4) V h w i β
  have hq_prop : ∀ β, ((3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ)) * q_in β = (3 / 4 : ℝ) * q_eq β :=
    fun β ↦ by simp only [q_in, rhoCorrProb_eq]; exact localAvg_mem_weight_prop hN (3 / 4) V h v i β
  set a₁ := argmaxWeight p_eq
  set a₂ := argmaxWeight q_eq
  have hcoll := sum_mul_le_half_of_max_ne
    (fun β ↦ rhoCorrProb_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) w _)
    (fun β ↦ rhoCorrProb_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) v _)
    (by simpa only [localAvgOp_eq] using hne : a₁ ≠ a₂)
    (fun β ↦ le_of_mul_le_mul_left
      (by rw [hp_prop β, hp_prop a₁]; linarith [le_argmaxWeight p_eq β]) hc_pos)
    (fun β ↦ le_of_mul_le_mul_left
      (by rw [hq_prop β, hq_prop a₂]; linarith [le_argmaxWeight q_eq β]) hc_pos)
  have htot_eq :
      (∑ β : Fin M, p_in β) * (∑ β : Fin M, q_in β) =
        pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V) := by
    rw [sum_rhoCorrProb_eq_val, sum_rhoCorrProb_eq_val, pairCorrProb_prod]
    congr 1; funext w' J' v' J''; exact propext (by tauto)
  have hagree_eq :
      (∑ β : Fin M, p_in β * q_in β) =
        pairCorrProb (3 / 4) w v
          (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i = h v' i) := by
    simp_rw [p_in, q_in, pairCorrProb_prod, pairCorrProb_eq]
    rw [sum_pairCorrExpect]
    congr 1; funext w' J' v' J''
    simp_rw [cite_eq_ite]
    by_cases hcond : i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V
    · by_cases heq : h w' i = h v' i
      · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, heq, true_and, and_self,
          ↓reduceIte]
        have hc : ∀ β : Fin M, (if h v' i = β then (1 : ℝ) else 0) = if β = h v' i then 1 else 0 :=
          fun β ↦ by simp only [@eq_comm _ (h v' i) β]
        simp_rw [hc]; simp
      · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, heq, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        split_ifs with hc
        · exact absurd (hc.1.2.2.trans hc.2.2.2.symm) heq
        · rfl
    · have h0 : ¬ (i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i = h v' i) :=
        fun hc ↦ hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
      simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      split_ifs with hc
      · exact absurd ⟨hc.1.1, hc.2.1, hc.1.2.1, hc.2.2.1⟩ hcond
      · rfl
  have hsplit :
      pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V) =
      pairCorrProb (3 / 4) w v
        (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i = h v' i) +
      pairCorrProb (3 / 4) w v
        (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i ≠ h v' i) := by
    simp only [pairCorrProb_eq, pairCorrExpect_add]
    congr 1; funext w' J' v' J''
    simp_rw [cite_eq_ite]
    by_cases h1 : i ∈ J' <;> by_cases h2 : i ∈ J'' <;> by_cases h3 : w' ∈ V <;>
      by_cases h4 : v' ∈ V <;> by_cases h5 : h w' i = h v' i <;> simp [h1, h2, h3, h4, h5]
  rw [htot_eq, hagree_eq] at hcoll; linarith

private lemma lemma28_core_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) [NeZero M] (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w v : ι → Fin N) (J : Finset ι)
    {α η : ℝ} {k : ℕ} (hα : 0 < α) (hk : 0 < k) (hη : 0 < η)
    (hnotLw : η < rhoCorrProb (3 / 4) w (fun w' _ ↦ w' ∈ V))
    (hnotLv : η < rhoCorrProb (3 / 4) v (fun v' _ ↦ v' ∈ V))
    (hnotC : pairCorrProb (3 / 4) w v
      (fun w' J' v' J'' ↦ w' ∈ V ∧ v' ∈ V ∧
        notApproxEqOn (J ∩ J' ∩ J'') (α * (k : ℝ)) (h w') (h v')) < η ^ 2 / 4000)
    (hexp : Real.exp (-α * (k : ℝ) / 9000) ≤ η ^ 2 / 56) :
    approxEqOn J (20 * α * (k : ℝ)) (localAvgOp (3 / 4) V h w) (localAvgOp (3 / 4) V h v) := by
  classical
  by_contra hnot
  rw [← notApproxEqOn_iff_not, notApproxEqOn_iff'] at hnot
  let Ph := localAvgOp (3 / 4) V h
  let D : Finset ι := J.filter fun i ↦ Ph w i ≠ Ph v i
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_trans (by positivity) hnot
  let pW : ℝ := rhoCorrProb (3 / 4) w (fun w' _ ↦ w' ∈ V)
  let pV : ℝ := rhoCorrProb (3 / 4) v (fun v' _ ↦ v' ∈ V)
  have hpWV_gt : η ^ 2 < pW * pV := by nlinarith
  have hpWV_eq : pW * pV = pairCorrProb (3 / 4) w v (fun w' _ v' _ ↦ w' ∈ V ∧ v' ∈ V) :=
    pairCorrProb_prod (3 / 4) w v _ _
  let S : ℝ := ∑ i ∈ D, pairCorrProb (3 / 4) w v
    (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V ∧ h w' i ≠ h v' i)
  have hS_low1 : (1 / 2 : ℝ) * ∑ i ∈ D,
      pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V) ≤ S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ lemma28_eq15 hN V h w v i (Finset.mem_filter.mp hi).2
  have hsum_in_eq :
      (∑ i ∈ D, pairCorrProb (3 / 4) w v
        (fun w' J' v' J'' ↦ i ∈ J' ∧ i ∈ J'' ∧ w' ∈ V ∧ v' ∈ V)) =
      pairCorrExpect (3 / 4) w v (fun w' J' v' J'' ↦
        if w' ∈ V ∧ v' ∈ V then (((J' ∩ J'') ∩ D).card : ℝ) else 0) := by
    simp only [pairCorrProb_eq]; rw [sum_pairCorrExpect]
    congr 1; funext w' J' v' J''; simp_rw [cite_eq_ite]
    by_cases hwv : w' ∈ V ∧ v' ∈ V
    · simp only [hwv.1, hwv.2, and_self, and_true, ↓reduceIte, Finset.sum_boole]
      congr 1; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hwv h))]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with hc
      · exact absurd ⟨hc.2.2.1, hc.2.2.2⟩ hwv
      · rfl
  have hchernoff :
      pairCorrProb (3 / 4) w v
          (fun _ J' _ J'' ↦ (((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25 : ℝ) * (D.card : ℝ)) ≤
        Real.exp (-α * (k : ℝ) / 9000) := by
    rw [pairCorrProb_inter_marginal hN (3 / 4) w v
      (fun K ↦ ((K ∩ D).card : ℝ) ≤ (14 / 25 : ℝ) * (D.card : ℝ))]
    have hch := rhoCorrProb_inter_card_le hN (ρ := (3 / 4) * (3 / 4)) (c := 224 / 225)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) w D
    rw [show (224 / 225 : ℝ) * ((3 / 4) * (3 / 4)) * (D.card : ℝ) =
        (14 / 25 : ℝ) * (D.card : ℝ) by ring] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    nlinarith
  have hgood_inter :
      (14 / 25 : ℝ) * (D.card : ℝ) * (pW * pV - Real.exp (-α * (k : ℝ) / 9000)) ≤
        pairCorrExpect (3 / 4) w v (fun w' J' v' J'' ↦
          if w' ∈ V ∧ v' ∈ V then (((J' ∩ J'') ∩ D).card : ℝ) else 0) := by
    have hstep1 :
        (14 / 25 : ℝ) * (D.card : ℝ) *
          pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦
            w' ∈ V ∧ v' ∈ V ∧ ¬ ((((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25) * D.card)) ≤
          pairCorrExpect (3 / 4) w v (fun w' J' v' J'' ↦
            if w' ∈ V ∧ v' ∈ V then (((J' ∩ J'') ∩ D).card : ℝ) else 0) := by
      rw [pairCorrProb_eq, pairCorrExpect_mul_left]
      refine pairCorrExpect_le (by norm_num) (by norm_num) w v fun w' J' v' J'' ↦ ?_
      rw [cite_eq_ite]
      by_cases hwv : w' ∈ V ∧ v' ∈ V
      · by_cases hJ : (((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25) * (D.card : ℝ)
        · simp only [hwv.1, hwv.2, hJ, not_true_eq_false, and_false, and_self, ↓reduceIte, mul_zero]
          exact Nat.cast_nonneg _
        · simp only [hwv.1, hwv.2, hJ, not_false_eq_true, and_self, ↓reduceIte, mul_one]
          push Not at hJ; exact hJ.le
      · have h0 : ¬ (w' ∈ V ∧ v' ∈ V ∧ ¬ ((((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25) * D.card)) :=
          fun hc ↦ hwv ⟨hc.1, hc.2.1⟩
        simp only [hwv, h0, ↓reduceIte, mul_zero, le_rfl]
    have hsplit :
        pW * pV ≤
          pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦
            w' ∈ V ∧ v' ∈ V ∧ ¬ ((((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25) * D.card)) +
          pairCorrProb (3 / 4) w v (fun _ J' _ J'' ↦
            (((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25 : ℝ) * (D.card : ℝ)) := by
      rw [hpWV_eq, pairCorrProb_eq, pairCorrProb_eq, pairCorrProb_eq, pairCorrExpect_add]
      refine pairCorrExpect_le (by norm_num) (by norm_num) w v fun w' J' v' J'' ↦ ?_
      simp_rw [cite_eq_ite]
      by_cases hwv : w' ∈ V ∧ v' ∈ V
      · by_cases hJ : (((J' ∩ J'') ∩ D).card : ℝ) ≤ (14 / 25 : ℝ) * (D.card : ℝ)
        · simp only [hwv.1, hwv.2, hJ, not_true_eq_false, and_false, and_self, ↓reduceIte,
            zero_add, le_rfl]
        · simp only [hwv.1, hwv.2, hJ, not_false_eq_true, and_self, ↓reduceIte, add_zero, le_rfl]
      · simp only [hwv, ↓reduceIte]
        positivity
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hstep1
  have hS_low : (11 / 40 : ℝ) * (D.card : ℝ) * (pW * pV) ≤ S := by
    have h1 : (55 / 56 : ℝ) * (pW * pV) ≤ pW * pV - Real.exp (-α * (k : ℝ) / 9000) := by nlinarith
    have h2 : (11 / 40 : ℝ) * (D.card : ℝ) * (pW * pV) ≤
        (1 / 2 : ℝ) * ((14 / 25 : ℝ) * (D.card : ℝ) * (pW * pV - Real.exp (-α * (k : ℝ) / 9000))) :=
      by nlinarith
    rw [← hsum_in_eq] at hgood_inter
    exact h2.trans ((mul_le_mul_of_nonneg_left hgood_inter (by norm_num)).trans hS_low1)
  have hS_eq :
      S = pairCorrExpect (3 / 4) w v (fun w' J' v' J'' ↦
        if w' ∈ V ∧ v' ∈ V then
          ((D.filter fun i ↦ i ∈ J' ∧ i ∈ J'' ∧ h w' i ≠ h v' i).card : ℝ) else 0) := by
    simp only [S, pairCorrProb_eq]; rw [sum_pairCorrExpect]
    congr 1; funext w' J' v' J''; simp_rw [cite_eq_ite]
    by_cases hwv : w' ∈ V ∧ v' ∈ V
    · simp only [hwv.1, hwv.2, and_self, true_and, ↓reduceIte, Finset.sum_boole]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hwv h))]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      split_ifs with hc
      · exact absurd ⟨hc.2.2.1, hc.2.2.2.1⟩ hwv
      · rfl
  have hS_up : S ≤ (1 / 4000 + 1 / 20 : ℝ) * (D.card : ℝ) * (pW * pV) := by
    have hsplit_up :
        S ≤ (D.card : ℝ) * pairCorrProb (3 / 4) w v
              (fun w' J' v' J'' ↦ w' ∈ V ∧ v' ∈ V ∧
                notApproxEqOn (J ∩ J' ∩ J'') (α * (k : ℝ)) (h w') (h v')) +
            ((D.card : ℝ) / 20) * (pW * pV) := by
      rw [hS_eq, hpWV_eq, pairCorrProb_eq, pairCorrProb_eq, pairCorrExpect_mul_left,
          pairCorrExpect_mul_left, pairCorrExpect_add]
      refine pairCorrExpect_le (by norm_num) (by norm_num) w v fun w' J' v' J'' ↦ ?_
      simp_rw [cite_eq_ite]
      by_cases hwv : w' ∈ V ∧ v' ∈ V
      · by_cases hbad : notApproxEqOn (J ∩ J' ∩ J'') (α * (k : ℝ)) (h w') (h v')
        · simp only [hwv.1, hwv.2, hbad, and_self, ↓reduceIte, mul_one]
          have hcard_le : ((D.filter fun i ↦ i ∈ J' ∧ i ∈ J'' ∧ h w' i ≠ h v' i).card : ℝ) ≤
              (D.card : ℝ) := by exact_mod_cast Finset.card_filter_le D _
          linarith
        · simp only [hwv.1, hwv.2, hbad, and_false, and_self, ↓reduceIte, mul_zero, zero_add,
            mul_one]
          rw [notApproxEqOn_iff'] at hbad; push Not at hbad
          have hsub : (D.filter fun i ↦ i ∈ J' ∧ i ∈ J'' ∧ h w' i ≠ h v' i) ⊆
              (J ∩ J' ∩ J'').filter fun i ↦ h w' i ≠ h v' i := fun i hi ↦ by
            obtain ⟨hiD, hiJ', hiJ'', hne_h⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hiD).1, hiJ'⟩,
                hiJ''⟩, hne_h⟩
          have hc1 : ((D.filter fun i ↦ i ∈ J' ∧ i ∈ J'' ∧ h w' i ≠ h v' i).card : ℝ) ≤
              (((J ∩ J' ∩ J'').filter fun i ↦ h w' i ≠ h v' i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          linarith
      · simp only [hwv, ↓reduceIte, mul_zero, add_zero]
        split_ifs <;> positivity
    nlinarith
  nlinarith

/-- Bad-correlation score of `(w, v, J)` in Lemma 28. -/
private def badPairCorr {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t) (α : ℝ)
    (w v : (τ.Aᶜ : Finset (Fin k)) → Fin N) (J : Finset (τ.Aᶜ : Finset (Fin k))) : ℝ :=
  pairCorrProb (3 / 4) w v (fun w' J' v' J'' ↦
    w' ∈ consistentStrings f τ ∧ v' ∈ consistentStrings f τ ∧
      notApproxEqOn (J ∩ J' ∩ J'') (α * (k : ℝ)) (restrictedFun f τ w') (restrictedFun f τ v'))

private lemma lemma28_badCorr_markov {k N M t : ℕ} (hk : 32 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α η : ℝ} (hη : 0 < η)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦ η ^ 2 / 4000 ≤ badPairCorr f τ α w v J) ≤
      4000 * ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) / η ^ 2 := by
  classical
  have hinc : restrictionInconsistency f τ (9 / 32) α ≤ ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) := by
    have h932 := ((isExcellentRestriction_iff f ε α τ).mp hτ).2 9 32 (by omega) (by omega) hk
    simpa [show ((9 : ℕ) : ℝ) / ((32 : ℕ) : ℝ) = 9 / 32 by norm_num] using h932
  have hbad_nn : ∀ w v J, 0 ≤ badPairCorr f τ α w v J := fun w v J ↦ by
    rw [badPairCorr, pairCorrProb_eq, pairCorrExpect_eq]
    refine Finset.sum_nonneg fun J' _ ↦ Finset.sum_nonneg fun w' _ ↦
      Finset.sum_nonneg fun J'' _ ↦ Finset.sum_nonneg fun v' _ ↦ ?_
    have hwt := mul_nonneg (rhoCorrWeight_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) w w' J')
      (rhoCorrWeight_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) v v' J'')
    rw [cite_eq_ite]; split_ifs <;> linarith
  have hmarg :
      uniformAvg (fun w ↦ rhoCorrExpect (1 / 2) w fun v J ↦ badPairCorr f τ α w v J) =
        restrictionInconsistency f τ (9 / 32) α := by
    let φ : ((τ.Aᶜ : Finset (Fin k)) → Fin N) → ((τ.Aᶜ : Finset (Fin k)) → Fin N) →
        Finset (τ.Aᶜ : Finset (Fin k)) → ℝ := fun w' v' Jt ↦
      if w' ∈ consistentStrings f τ ∧ v' ∈ consistentStrings f τ ∧
          notApproxEqOn Jt (α * (k : ℝ)) (restrictedFun f τ w') (restrictedFun f τ v')
      then 1 else 0
    have h3 := three_step_corr_marginal hN (1 / 2) (3 / 4) (3 / 4) φ
    rw [show (1 / 2 : ℝ) * (3 / 4) * (3 / 4) = 9 / 32 by norm_num] at h3
    have hlhs_eq :
        (fun w ↦ rhoCorrExpect (1 / 2) w fun v J ↦ badPairCorr f τ α w v J) =
        (fun w ↦ rhoCorrExpect (1 / 2) w fun v J ↦
          rhoCorrExpect (3 / 4) w fun w' J' ↦
            rhoCorrExpect (3 / 4) v fun v' J'' ↦ φ w' v' (J ∩ J' ∩ J'')) := by
      funext w; simp only [rhoCorrExpect_eq]
      refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1; simp only [badPairCorr, pairCorrProb_eq, pairCorrExpect_eq, φ, cite_eq_ite]
      refine Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J'' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v' _ ↦ by ring
    have hrhs_eq :
        uniformAvg (fun w' ↦ rhoCorrExpect (9 / 32) w' fun v' Jt ↦ φ w' v' Jt) =
          restrictionInconsistency f τ (9 / 32) α := by
      rw [restrictionInconsistency_eq]; congr 1; funext w'; rw [rhoCorrExpect_eq]
      by_cases hw' : w' ∈ consistentStrings f τ
      · simp only [hw', ↓reduceIte, rhoCorrProb_eq, φ, true_and]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      · simp only [hw', ↓reduceIte, φ, false_and, mul_zero, Finset.sum_const_zero]
    rw [hlhs_eq, h3, hrhs_eq]
  have hmul :
      (η ^ 2 / 4000) *
        uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦ η ^ 2 / 4000 ≤
          badPairCorr f τ α w v J) ≤
      uniformAvg (fun w ↦ rhoCorrExpect (1 / 2) w fun v J ↦ badPairCorr f τ α w v J) := by
    simp_rw [uniformAvg_eq', rhoCorrProb_eq, rhoCorrExpect_eq]
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ ?_) (Nat.cast_nonneg _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
    have hwt := rhoCorrWeight_nonneg (ρ := 1 / 2) (by norm_num) (by norm_num) w v J
    split_ifs with hC
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hC hwt
    · rw [mul_zero]; exact mul_nonneg hwt (hbad_nn w v J)
  rw [hmarg] at hmul
  rw [le_div_iff₀ (sq_pos_of_pos hη)]; linarith

private lemma lemma28_lonely_marginals {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (L : Finset (ι → Fin N)) :
    uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun _ _ ↦ w ∈ L) =
      (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι ∧
    uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v _ ↦ v ∈ L) =
      (L.card : ℝ) / (N : ℝ) ^ Fintype.card ι := by
  have hcard : (Fintype.card (ι → Fin N) : ℝ) = (N : ℝ) ^ Fintype.card ι := by
    simp [Fintype.card_fin]
  constructor
  · rw [uniformAvg_eq', hcard]; congr 1
    have ht : ∀ w, rhoCorrProb (1 / 2) w (fun _ _ ↦ w ∈ L) = if w ∈ L then 1 else 0 := fun w ↦ by
      rw [rhoCorrProb_eq]; by_cases hw : w ∈ L
      · simp only [hw, ↓reduceIte]; exact sum_rhoCorrWeight hN (1 / 2) w
      · simp [hw]
    simp_rw [ht, Finset.sum_boole]; simp
  · have hsymm := uniformAvg_rhoCorrProb_symm (ρ := 1 / 2) (by norm_num) Finset.univ L
    have hlhs :
        uniformAvg (fun w ↦
            if w ∈ Finset.univ then rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ L) else 0) =
          uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v _ ↦ v ∈ L) := by
      congr 1; funext w; simp
    rw [← hlhs, hsymm, uniformAvg_eq', hcard]; congr 1
    have ht : ∀ v, (if v ∈ L then rhoCorrProb (1 / 2) v (fun w _ ↦ w ∈ Finset.univ) else 0) =
        if v ∈ L then 1 else 0 := fun v ↦ by
      by_cases hv : v ∈ L
      · simp only [hv, ↓reduceIte, rhoCorrProb_eq, Finset.mem_univ]
        exact sum_rhoCorrWeight hN (1 / 2) v
      · simp [hv]
    simp_rw [ht, Finset.sum_boole]; simp

private lemma lemma28_eta_bound {k N M t : ℕ} (hk : 32 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α η : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η)
    (hexp : Real.exp (-α * (k : ℝ) / 9000) ≤ η ^ 2 / 56)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    1 - (4000 * ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) / η ^ 2 +
          2 * (ε / 2) ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7)) ≤
      uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        rhoCorrProb (1 / 2) w fun v J ↦
          approxEqOn J (20 * α * (k : ℝ))
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) v) := by
  classical
  let V := consistentStrings f τ
  let Ph := localAvgOp (3 / 4) V (restrictedFun f τ)
  have hcard_tot : (Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) : ℝ) = (N : ℝ) ^ (k - t) := by
    exact_mod_cast card_compl_fun τ
  have hcard_pos : (0 : ℝ) < (N : ℝ) ^ (k - t) := by positivity
  have hgood := ((isExcellentRestriction_iff f ε α τ).mp hτ).1
  rw [isGoodRestriction_iff, consistentDensity_eq] at hgood
  let ν : ℝ := (V.card : ℝ) / (N : ℝ) ^ (k - t)
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hgood
  have hC_meas := lemma28_badCorr_markov hk hN f hη τ hτ
  let L : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N) :=
    cfilter Finset.univ fun w ↦ rhoCorrProb (3 / 4) w (fun w' _ ↦ w' ∈ V) ≤ η
  have hL_meas : (L.card : ℝ) / (N : ℝ) ^ (k - t) ≤
    (ε / 2) ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
    have h1 : (L.card : ℝ) / (N : ℝ) ^ (k - t) ≤ ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
      simpa only [L, card_compl_coe] using
        lonely_set_measure_le hN V (ν := ν) (η := η) (by rw [card_compl_coe]) hν_pos hη.le
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by positivity) hgood (by norm_num)) (Real.rpow_nonneg hη.le _))
  obtain ⟨hLw_eq, hLv_eq⟩ := lemma28_lonely_marginals hN L
  rw [card_compl_coe] at hLw_eq hLv_eq
  have hpoint : ∀ w,
      rhoCorrProb (1 / 2) w (fun v J ↦ ¬ approxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) ≤
        rhoCorrProb (1 / 2) w (fun v J ↦ η ^ 2 / 4000 ≤ badPairCorr f τ α w v J) +
        rhoCorrProb (1 / 2) w (fun _ _ ↦ w ∈ L) +
        rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ L) := fun w ↦ by
    have himp : ∀ v J,
        ¬ approxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v) →
          (η ^ 2 / 4000 ≤ badPairCorr f τ α w v J ∨ w ∈ L) ∨ v ∈ L := fun v J hnot ↦ by
      by_contra hgood'
      push Not at hgood'
      obtain ⟨⟨hnotC, hnotLw⟩, hnotLv⟩ := hgood'
      exact hnot (lemma28_core_contradiction hN V (restrictedFun f τ) w v J hα (by omega) hη
        (lt_of_not_ge (mt (fun hle ↦ mem_cfilter.mpr ⟨Finset.mem_univ w, hle⟩) hnotLw))
        (lt_of_not_ge (mt (fun hle ↦ mem_cfilter.mpr ⟨Finset.mem_univ v, hle⟩) hnotLv))
        hnotC hexp)
    have h1 := rhoCorrProb_mono (ρ := 1 / 2) (by norm_num) (by norm_num) w himp
    have h2 := rhoCorrProb_or_le (ρ := 1 / 2) (by norm_num) (by norm_num) w
      (fun v J ↦ η ^ 2 / 4000 ≤ badPairCorr f τ α w v J ∨ w ∈ L) (fun v _ ↦ v ∈ L)
    have h3 := rhoCorrProb_or_le (ρ := 1 / 2) (by norm_num) (by norm_num) w
      (fun v J ↦ η ^ 2 / 4000 ≤ badPairCorr f τ α w v J) (fun _ _ ↦ w ∈ L)
    linarith
  have havg :
      uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦
          ¬ approxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) ≤
        uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦ η ^ 2 / 4000 ≤
          badPairCorr f τ α w v J) +
        uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun _ _ ↦ w ∈ L) +
        uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v _ ↦ v ∈ L) := by
    simp_rw [uniformAvg_eq']
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hpoint w) (Nat.cast_nonneg _)
  have hsum_one :
      uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦
          approxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) +
        uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w fun v J ↦
          ¬ approxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) = 1 := by
    simp_rw [uniformAvg_eq']
    rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [rhoCorrProb_add_compl hN (1 / 2)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_tot,
      div_self hcard_pos.ne']
  rw [hLw_eq, hLv_eq] at havg
  linarith

/-- Exponential form of Lemma 28 (works for ALL `ε > exp(-α k / 10^7)`):
for every excellent restriction `τ`,
`Pr_{w, (v, J) ~ N_{1/2}(w)}[P_{3/4} h_τ(w)_J ≈_{20 α k} P_{3/4} h_τ(v)_J] ≥ 1 - exp(-α k / 10^6)`.
-/
theorem lemma28_exp {k N M t : ℕ} (hk : 32 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    1 - Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤
      uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        rhoCorrProb (1 / 2) w fun v J ↦
          approxEqOn J (20 * α * (k : ℝ))
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) v) := by
  let X : ℝ := α * (k : ℝ)
  have hX_eq : -α * (k : ℝ) = -X := by simp only [X]; ring
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  let η : ℝ := Real.exp (-X / 10 ^ 5)
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_sq : η ^ 2 = Real.exp (-2 * X / 10 ^ 5) := by
    simp only [η, ← Real.exp_nat_mul]; congr 1; ring
  have hexp_cond : Real.exp (-α * (k : ℝ) / 9000) ≤ η ^ 2 / 56 := by
    rw [hX_eq, hη_sq]
    have hmul := mul_exp_le_of_add_one (C := 56) (a := -X / 9000)
      (b := -2 * X / 10 ^ 5) (by linarith)
    linarith
  have hmain := lemma28_eta_bound hk hN f hε_pos hα hη_pos hexp_cond τ hτ
  have hterm1 : 4000 * ((9 : ℝ) / 10) ^ (X / 2) / η ^ 2 ≤ (1 / 2) * Real.exp (-X / 10 ^ 6) := by
    rw [hη_sq]
    have hμ := nine_tenths_rpow_le_exp (by positivity : 0 ≤ X)
    have hdiv : 4000 * ((9 : ℝ) / 10) ^ (X / 2) / Real.exp (-2 * X / 10 ^ 5) ≤
        4000 * Real.exp (-X / 20 - -2 * X / 10 ^ 5) := by
      rw [Real.exp_sub, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le
    linarith [mul_exp_le_of_add_one (C := 8000)
      (a := -X / 20 - (-2 * X / 10 ^ 5)) (b := -X / 10 ^ 6) (by linarith)]
  have hterm2 : 2 * (ε / 2) ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) ≤
      (1 / 2) * Real.exp (-X / 10 ^ 6) := by
    have h2r : (2 : ℝ) ^ ((8 : ℝ) / 7) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (8 : ℝ) / 7 ≤ 2)).trans
        (by norm_num)
    simpa only [show -((8 : ℝ) / 7) = -(8 : ℝ) / 7 by ring] using
      lonely_term_le_half_exp (A := 2) (C2 := 4) hαk (by rwa [← hX_eq]) (by norm_num)
        (by norm_num) (by norm_num) h2r (by norm_num)
  rw [hX_eq]; linarith

/-- Lemma 28: for every excellent restriction `τ`,
`Pr_{w, (v, J) ~ N_{1/2}(w)}[P_{3/4} h_τ(w)_J ≈_{20 α k} P_{3/4} h_τ(v)_J] ≥ 1 - ε ^ 10`. -/
theorem lemma28 {k N M t : ℕ} (hk : 32 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    1 - ε ^ 10 ≤
      uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        rhoCorrProb (1 / 2) w fun v J ↦
          approxEqOn J (20 * α * (k : ℝ))
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)
            (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) v) := by
  have h1 := lemma28_exp hk hN f hα hαk hε τ hτ
  have hpow : (Real.exp (-α * (k : ℝ) / 10 ^ 7)) ^ 10 = Real.exp (-α * (k : ℝ) / 10 ^ 6) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ ε ^ 10 :=
    hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 10
  linarith

end Papers.lipics_ccc_2017_29

end
