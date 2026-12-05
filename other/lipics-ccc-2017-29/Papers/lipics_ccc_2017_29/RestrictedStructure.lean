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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.Concentration
import Papers.lipics_ccc_2017_29.LocalAgreement
import Papers.lipics_ccc_2017_29.LocalAveraging
import Papers.lipics_ccc_2017_29.LocalConsistency
import Papers.lipics_ccc_2017_29.RestrictedCoupling
import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

/-!
# Restricted Global Structure (`lipics-ccc-2017-29`)

Formalizes Section 3.1 and Section 3.4 (Lemma 29 and Theorem 21 / Theorem 6) of Dinur and
Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms, building on `RestrictedCoupling`,
`LocalConsistency`, `LocalAgreement`, and `ReverseHypercontractivity`.

## Main results

- **Lemma 29**: `lemma29_exp` and `lemma29` (`P_{3/4} h_τ` is close to `candidateProductFun`).
- **Theorem 21 / Theorem 6**: `excellent_is_dp_exp`, `theorem21_with_exponential_error`, and
  `theorem21`.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma notApproxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    notApproxEq t x y ↔ t < ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

private lemma approxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    approxEq t x y ↔ ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) ≤ t := Iff.rfl

private lemma notApproxEqOn_iff' {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ t < ((S.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

/-! ### 3. Lemma 29: `P_{3/4} h_τ` is Close to `g^τ` on `[N]^(Aᶜ)` -/

private lemma good_approx_C_measure {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N)
    [NeZero M] (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α)
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    (1 / 5 : ℝ) ≤
      ((Finset.univ.filter fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        ((Finset.univ.filter fun i : (τ.Aᶜ : Finset (Fin k)) ↦
          localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w i ≠
            candidateProductFun f τ i (w i)).card : ℝ) ≤ 500 * α * (k : ℝ)).card : ℝ) /
      (N : ℝ) ^ (k - t) := by
  classical
  let ι := (τ.Aᶜ : Finset (Fin k))
  let Ph := localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ)
  let g := candidateProductFun f τ
  let D : (ι → Fin N) → Finset ι := fun w ↦ Finset.univ.filter fun i ↦ Ph w i ≠ g i (w i)
  have hcardι : Fintype.card ι = k - t := card_compl_coe τ
  have hcard_fun : Fintype.card (ι → Fin N) = N ^ (k - t) := card_compl_fun τ
  have hk_pos : 0 < k - t := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcardι]; exact hk_pos)
  have h34 := corollary34 hk ht hN f hα hαk hα_exp hε τ hτ
  have hsum_one := coord_fun_eq_add_ne_one hN Ph g
  have hdis_avg : (uniformAvg fun w : ι → Fin N ↦
      uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) ≤ 400 * α := by
    linarith
  have hdis : (uniformAvg fun w : ι → Fin N ↦ ((D w).card : ℝ)) ≤ 400 * α * (k : ℝ) := by
    have hcardι_le : (Fintype.card ι : ℝ) ≤ (k : ℝ) := by rw [hcardι]; exact_mod_cast Nat.sub_le k t
    have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by rw [hcardι]; positivity
    have hD_avg : (uniformAvg fun w : ι → Fin N ↦ ((D w).card : ℝ)) =
        (Fintype.card ι : ℝ) * (uniformAvg fun w : ι → Fin N ↦
          uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) := by
      simp_rw [uniformAvg_eq']; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hcardι_pos.ne', Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hD_avg]
    calc _ ≤ (k : ℝ) * (400 * α) :=
          mul_le_mul hcardι_le hdis_avg (by simp_rw [uniformAvg_eq']; positivity) (by positivity)
      _ = 400 * α * (k : ℝ) := by ring
  have hcardN_pos : (0 : ℝ) < (N : ℝ) ^ (k - t) := by positivity
  have hmarkov : ((Finset.univ.filter fun w : ι → Fin N ↦
      500 * α * (k : ℝ) < ((D w).card : ℝ)).card : ℝ) ≤ (4 / 5 : ℝ) * (N : ℝ) ^ (k - t) := by
    have hsum_le : ((Finset.univ.filter fun w : ι → Fin N ↦
          500 * α * (k : ℝ) < ((D w).card : ℝ)).card : ℝ) * (500 * α * (k : ℝ)) ≤
        ∑ w : ι → Fin N, ((D w).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      split_ifs with hw
      · rw [one_mul]; exact hw.le
      · rw [zero_mul]; exact Nat.cast_nonneg _
    have havg_mul : ∑ w : ι →
      Fin N, ((D w).card : ℝ) ≤ (400 * α * (k : ℝ)) * (N : ℝ) ^ (k - t) := by
      rw [uniformAvg_eq', hcard_fun] at hdis
      have hcast : ((N ^ (k - t) : ℕ) : ℝ) = (N : ℝ) ^ (k - t) := by push_cast; rfl
      rwa [hcast, div_le_iff₀ hcardN_pos] at hdis
    nlinarith [show (0 : ℝ) < 500 * α * (k : ℝ) by positivity]
  have htot :
      ((Finset.univ.filter fun w : ι → Fin N ↦ ((D w).card : ℝ) ≤ 500 * α * (k : ℝ)).card : ℝ) +
      ((Finset.univ.filter fun w : ι → Fin N ↦ 500 * α * (k : ℝ) < ((D w).card : ℝ)).card : ℝ) =
      (N : ℝ) ^ (k - t) := by
    have hpart : (Finset.univ : Finset (ι → Fin N)).card =
        (Finset.univ.filter fun w : ι → Fin N ↦ ((D w).card : ℝ) ≤ 500 * α * (k : ℝ)).card +
        (Finset.univ.filter fun w : ι → Fin N ↦ 500 * α * (k : ℝ) < ((D w).card : ℝ)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (iff_true_intro (le_or_gt _ _)).symm
      · rw [Finset.disjoint_left]; intro w h1 h2
        exact not_le.mpr (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcast : ((Finset.univ : Finset (ι → Fin N)).card : ℝ) = (N : ℝ) ^ (k - t) := by
      rw [Finset.card_univ, hcard_fun]; push_cast; rfl
    rw [← hcast]; exact_mod_cast hpart.symm
  rw [le_div_iff₀ hcardN_pos]; linarith

private lemma rhc_B_measure_exp {k N M t : ℕ} (hk : 32 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    let ι := (τ.Aᶜ : Finset (Fin k))
    let Ph := localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ)
    let g := candidateProductFun f τ
    let D : (ι → Fin N) → Finset ι := fun w ↦ Finset.univ.filter fun i ↦ Ph w i ≠ g i (w i)
    let C : Finset (ι → Fin N) := Finset.univ.filter fun w ↦ ((D w).card : ℝ) ≤ 500 * α * (k : ℝ)
    let B : Finset (ι → Fin N) := Finset.univ.filter fun w ↦ 1500 * α * (k : ℝ) < ((D w).card : ℝ)
    uniformAvg (fun w : ι → Fin N ↦
        if w ∈ B then rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ C) else 0) ≤
      2 * Real.exp (-α * (k : ℝ) / 10 ^ 6) := by
  classical
  intro ι Ph g D C B
  let E₁ : (ι → Fin N) → (ι → Fin N) → Finset ι → Prop :=
    fun w _ J ↦ 600 * α * (k : ℝ) < ((J ∩ D w).card : ℝ)
  have hpt : ∀ w : ι → Fin N,
      (if w ∈ B then rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ C) else 0) ≤
        rhoCorrProb (1 / 2) w (fun v J ↦
          notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) + Real.exp (-15 * α * (k : ℝ)) := by
    intro w; by_cases hwB : w ∈ B
    · simp only [hwB, ↓reduceIte]
      have hDw : 1500 * α * (k : ℝ) < ((D w).card : ℝ) := (Finset.mem_filter.mp hwB).2
      have htail : rhoCorrProb (1 / 2) w (fun v J ↦ ¬ E₁ w v J) ≤ Real.exp (-15 * α * (k : ℝ)) := by
        have hmono := rhoCorrProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤
          1)
          w (E₁ := fun v J ↦ ¬ E₁ w v J)
          (E₂ := fun _ J ↦ ((J ∩ D w).card : ℝ) ≤ (4 / 5 : ℝ) * (1 / 2) * ((D w).card : ℝ))
          (fun _ J hJ ↦ by dsimp [E₁] at hJ; linarith)
        have hch := rhoCorrProb_inter_card_le hN (ρ := 1 / 2) (c := 4 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) w (D w)
        exact hmono.trans (hch.trans (Real.exp_le_exp.mpr (by linarith)))
      have hagree0 : rhoCorrProb (1 / 2) w (fun v J ↦ ¬ ∀ i ∈ J, v i = w i) = 0 := by
        rw [rhoCorrProb_eq]; refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hvw : ∀ i ∈ J, v i = w i
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.mpr hvw))]
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hvw), rhoCorrWeight_eq,
            ite_eq_right_of_eq_false _ _ (eq_false hvw)]
      have hgood_imp : ∀ v J,
          (v ∈ C ∧ E₁ w v J ∧ ∀ i ∈ J, v i = w i) →
            notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v) := by
        intro v J ⟨hvC, hE₁, hvw⟩
        have hvC' : ((D v).card : ℝ) ≤ 500 * α * (k : ℝ) := (Finset.mem_filter.mp hvC).2
        have hsub : J ∩ D w ⊆ (J.filter fun i ↦ Ph w i ≠ Ph v i) ∪ D v := by
          intro i hi; rw [Finset.mem_inter, Finset.mem_filter] at hi
          have hiJ := hi.1; have hiDw : Ph w i ≠ g i (w i) := hi.2.2
          have hgv : g i (w i) = g i (v i) := by rw [hvw i hiJ]
          rw [Finset.mem_union]; by_cases hPh : Ph w i = Ph v i
          · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hvg; exact hiDw (hPh.trans (hvg.trans hgv.symm))
          · left; exact Finset.mem_filter.mpr ⟨hiJ, hPh⟩
        have hcard_real : ((J ∩ D w).card : ℝ) ≤
            ((J.filter fun i ↦ Ph w i ≠ Ph v i).card : ℝ) + ((D v).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rw [notApproxEqOn_iff']; dsimp [E₁] at hE₁; linarith
      have hsplit_C :
          rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ C) ≤
            rhoCorrProb (1 / 2) w (fun v J ↦ v ∈ C ∧ E₁ w v J ∧ ∀ i ∈ J, v i = w i) +
              rhoCorrProb (1 / 2) w (fun v J ↦ ¬ E₁ w v J) +
              rhoCorrProb (1 / 2) w (fun v J ↦ ¬ ∀ i ∈ J, v i = w i) := by
        have h1 := rhoCorrProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          w (E₁ := fun v _ ↦ v ∈ C) (E₂ := fun v J ↦
            (v ∈ C ∧ E₁ w v J ∧ ∀ i ∈ J, v i = w i) ∨ (¬ E₁ w v J ∨ ¬ ∀ i ∈ J, v i = w i))
          (fun _ _ hvC ↦ by tauto)
        have h2 := rhoCorrProb_or_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          w (fun v J ↦ v ∈ C ∧ E₁ w v J ∧ ∀ i ∈ J, v i = w i)
          (fun v J ↦ ¬ E₁ w v J ∨ ¬ ∀ i ∈ J, v i = w i)
        have h3 := rhoCorrProb_or_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          w (fun v J ↦ ¬ E₁ w v J) (fun v J ↦ ¬ ∀ i ∈ J, v i = w i)
        linarith
      have hfirst := rhoCorrProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) w hgood_imp
      linarith
    · simp only [hwB, ↓reduceIte]
      have hnn := rhoCorrProb_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        w (fun v J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v))
      linarith [Real.exp_pos (-15 * α * (k : ℝ))]
  have havg_le :
      uniformAvg (fun w : ι → Fin N ↦
        if w ∈ B then rhoCorrProb (1 / 2) w (fun v _ ↦ v ∈ C) else 0) ≤
      uniformAvg (fun w : ι → Fin N ↦
        rhoCorrProb (1 / 2) w (fun v J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v))) +
        Real.exp (-15 * α * (k : ℝ)) := by
    have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    simp_rw [uniformAvg_eq']
    calc _ ≤ (∑ w : ι → Fin N,
            (rhoCorrProb (1 / 2) w (fun v J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph v)) +
              Real.exp (-15 * α * (k : ℝ)))) / (Fintype.card (ι → Fin N) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hpt w) hcardN_pos.le
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            add_div, mul_div_cancel_left₀ _ hcardN_pos.ne']
  have h28 := lemma28_exp hk hN f hα hαk hε τ hτ
  have hsum_one := approxEqOn_add_not_one hN Ph (20 * α * (k : ℝ))
  have h15_le : Real.exp (-15 * α * (k : ℝ)) ≤ Real.exp (-α * (k : ℝ) / 10 ^ 6) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- Exponential form of Lemma 29: for every excellent restriction `τ` (`t ≤ k / 10`, `32 ≤ k`,
`10^8 ≤ α k`, `exp(-α k / 10^6) ≤ α`, `ε > exp(-α k / 10^7)`),
`Pr_{w ∈ [N]^(Aᶜ)}[P_{3/4} h_τ(w) ≉_{1500 α k} g^τ(w)] ≤ exp(-α k / (5 * 10^6))`. -/
theorem lemma29_exp {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α)
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    uniformProb (fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
      notApproxEq (1500 * α * (k : ℝ))
        (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)
        (fun i ↦ candidateProductFun f τ i (w i))) ≤
      Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) := by
  classical
  let ι := (τ.Aᶜ : Finset (Fin k))
  let Ph := localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ)
  let g := candidateProductFun f τ
  have hcardι : Fintype.card ι = k - t := card_compl_coe τ
  have hcard_fun : Fintype.card (ι → Fin N) = N ^ (k - t) := card_compl_fun τ
  by_cases hα_large : (1 / 1500 : ℝ) ≤ α
  · have hemp : (Finset.univ.filter fun w : ι → Fin N ↦
        notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw; rw [Finset.mem_filter, notApproxEq_iff'] at hw
      have hdist : ((Finset.univ.filter fun i : ι ↦ Ph w i ≠ g i (w i)).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, hcardι]; exact Nat.sub_le k t)
      have h1500 : (k : ℝ) ≤ 1500 * α * (k : ℝ) := by nlinarith
      linarith [hw.2]
    rw [uniformProb_eq, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  · push Not at hα_large
    let D : (ι → Fin N) → Finset ι := fun w ↦ Finset.univ.filter fun i ↦ Ph w i ≠ g i (w i)
    have hD_eq : ∀ w : ι → Fin N,
        (D w).card = hammingDist (Ph w) (fun i ↦ g i (w i)) := fun _ ↦ rfl
    let C : Finset (ι → Fin N) := Finset.univ.filter fun w ↦ ((D w).card : ℝ) ≤ 500 * α * (k : ℝ)
    let B : Finset (ι → Fin N) := Finset.univ.filter fun w ↦ 1500 * α * (k : ℝ) < ((D w).card : ℝ)
    have hB_prob :
        uniformProb (fun w : ι → Fin N ↦
          notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))) =
        (B.card : ℝ) / (N : ℝ) ^ (k - t) := by
      have hfilt : (Finset.univ.filter fun w : ι → Fin N ↦
          notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))) = B := by
        ext w
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, notApproxEq_iff']
        rfl
      rw [uniformProb_eq, hfilt, hcard_fun]; push_cast; rfl
    have hC_ge : (1 / 5 : ℝ) ≤ (C.card : ℝ) / (N : ℝ) ^ (k - t) :=
      good_approx_C_measure hk ht hN f hα hαk hα_exp hε τ hτ
    have hrhc := two_set_rhc_half hN B C
    rw [show (N : ℝ) ^ Fintype.card ι = (N : ℝ) ^ (k - t) by rw [hcardι]] at hrhc
    have hB_exp :
        ((B.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 * ((C.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 ≤
        2 * Real.exp (-α * (k : ℝ) / 10 ^ 6) :=
      hrhc.trans (rhc_B_measure_exp hk hN f hα hαk hε τ hτ)
    have hC4 : (1 / 625 : ℝ) ≤ ((C.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 := by
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 5) hC_ge 4
      linarith [show ((1 / 5 : ℝ) ^ 4) = 1 / 625 by norm_num]
    have hB4 : ((B.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 ≤
      1250 * Real.exp (-α * (k : ℝ) / 10 ^ 6) := by
      have h1 : ((B.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 * (1 / 625 : ℝ) ≤
          ((B.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 * ((C.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4 :=
        mul_le_mul_of_nonneg_left hC4 (by positivity)
      linarith
    have hB_rpow : (B.card : ℝ) / (N : ℝ) ^ (k - t) ≤
        6 * Real.exp (-α * (k : ℝ) / (4 * 10 ^ 6)) := by
      have hpos_nn : 0 ≤ (B.card : ℝ) / (N : ℝ) ^ (k - t) := by positivity
      have hrpow := Real.rpow_le_rpow (by positivity) hB4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have hlhs : (((B.card : ℝ) / (N : ℝ) ^ (k - t)) ^ 4) ^ ((1 : ℝ) / 4) =
          (B.card : ℝ) / (N : ℝ) ^ (k - t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos_nn]; norm_num
      have hrhs : (1250 * Real.exp (-α * (k : ℝ) / 10 ^ 6)) ^ ((1 : ℝ) / 4) ≤
          6 * Real.exp (-α * (k : ℝ) / (4 * 10 ^ 6)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        have h1250 : (1250 : ℝ) ^ ((1 : ℝ) / 4) ≤ 6 := by
          have h2 := Real.rpow_le_rpow (by norm_num) (by norm_num : (1250 : ℝ) ≤ (6 : ℝ) ^ (4 : ℕ))
            (by norm_num : (0 : ℝ) ≤ 1 / 4)
          exact h2.trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
        rw [show Real.exp (-α * (k : ℝ) / 10 ^ 6 * ((1 : ℝ) / 4)) =
            Real.exp (-α * (k : ℝ) / (4 * 10 ^ 6)) by congr 1; ring]
        exact mul_le_mul_of_nonneg_right h1250 (Real.exp_pos _).le
      linarith
    have h6_exp : 6 * Real.exp (-α * (k : ℝ) / (4 * 10 ^ 6)) ≤
        Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) :=
      mul_exp_le_of_add_one (C := 6)
        (a := -α * (k : ℝ) / (4 * 10 ^ 6)) (b := -α * (k : ℝ) / (5 * 10 ^ 6)) (by linarith)
    rw [hB_prob]; exact hB_rpow.trans h6_exp

/-- Lemma 29: for every excellent restriction `τ` (`t ≤ k / 10`, `32 ≤ k`, `10^8 ≤ α k`,
`exp(-α k / 10^6) ≤ α`, `ε > exp(-α k / (2 * 10^7))`),
`Pr_{w ∈ [N]^(Aᶜ)}[P_{3/4} h_τ(w) ≉_{1500 α k} g^τ(w)] ≤ 3 * ε ^ 4`. -/
theorem lemma29 {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α)
    (hε : Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    uniformProb (fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
      notApproxEq (1500 * α * (k : ℝ))
        (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)
        (fun i ↦ candidateProductFun f τ i (w i))) ≤ 3 * ε ^ 4 := by
  have hε' : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt hε
  have h29 := lemma29_exp hk ht hN f hα hαk hα_exp hε' τ hτ
  have hpow : (Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7))) ^ 4 =
      Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4 : Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) ≤ ε ^ 4 :=
    hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 4
  linarith [show 0 ≤ ε ^ 4 by positivity]

/-! ### 4. Theorem 21 / Theorem 6: Restricted Global Structure -/

/-- Every excellent restriction `τ` (with `α = lam / 1600`, `t ≤ k / 10`, `32 ≤ k`,
`10^8 ≤ α k`, `exp(-α k / 10^6) ≤ α`, `exp(-α k / 10^7) < ε`) satisfies the DP property
with candidate product function `candidateProductFun f τ` and error at most
`exp (-α * k / (2 * 10^7))` on `V_τ`. -/
theorem excellent_is_dp_exp {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam : ℝ} (hlam : 0 < lam)
    (hαk : (10 ^ 8 : ℝ) ≤ (lam / 1600) * (k : ℝ))
    (hα_exp : Real.exp (-(lam / 1600) * (k : ℝ) / 10 ^ 6) ≤ lam / 1600)
    (hε : Real.exp (-(lam / 1600) * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε (lam / 1600) τ) :
    ((cfilter (consistentStrings f τ) fun w ↦
      notApproxEq (lam * (k : ℝ)) (restrictedFun f τ w)
        (fun i ↦ candidateProductFun f τ i (w i))).card : ℝ) /
      ((consistentStrings f τ).card : ℝ) ≤
      Real.exp (-(lam / 1600) * (k : ℝ) / (2 * 10 ^ 7)) := by
  classical
  set α : ℝ := lam / 1600; have hα : 0 < α := by positivity
  let V := consistentStrings f τ; let h := restrictedFun f τ
  let Ph := localAvgOp (3 / 4) V h; let g := candidateProductFun f τ
  have hgood : IsGoodRestriction f ε τ := ((isExcellentRestriction_iff f ε α τ).mp hτ).1
  have hV_dens : ε / 2 ≤ (V.card : ℝ) / (N : ℝ) ^ (k - t) := by
    rwa [isGoodRestriction_iff, consistentDensity_eq] at hgood
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  have hV_mul : (ε / 2) * (N : ℝ) ^ (k - t) ≤ (V.card : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ (k - t))).mp hV_dens
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := by
    have hmul_pos : 0 < (ε / 2) * (N : ℝ) ^ (k - t) := mul_pos (by linarith) (by positivity)
    linarith
  have h27 := lemma27_exp (by omega : 4 ≤ k) hN f hα hαk hε τ hτ
  have h29 := lemma29_exp hk ht hN f hα hαk hα_exp hε τ hτ
  have hcard_fun : Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := card_compl_fun τ
  have h29_V :
      ((cfilter V fun w ↦ notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card :
          ℝ) / (V.card : ℝ) ≤ 2 * Real.exp (-α * (k : ℝ) / 10 ^ 7) := by
    rw [uniformProb_eq, hcard_fun] at h29
    have hcast : ((N ^ (k - t) : ℕ) : ℝ) = (N : ℝ) ^ (k - t) := by push_cast; rfl
    rw [hcast, div_le_iff₀ (by positivity)] at h29
    have hsub :
        (cfilter V fun w ↦ notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card ≤
          (Finset.univ.filter fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
            notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card :=
      Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (mem_cfilter.mp hw).2⟩
    have hsub_r :
        ((cfilter V fun w ↦ notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card :
            ℝ) ≤ Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) * (N : ℝ) ^ (k - t) :=
      (Nat.cast_le.mpr hsub).trans h29
    have hdiv_le :
        ((cfilter V fun w ↦ notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card :
            ℝ) / (V.card : ℝ) ≤ Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) / (ε / 2) := by
      rw [div_le_div_iff₀ hV_pos (by positivity : 0 < ε / 2)]
      calc _ ≤ (Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) * (N : ℝ) ^ (k - t)) * (ε / 2) :=
            mul_le_mul_of_nonneg_right hsub_r (by positivity)
        _ = Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) * ((ε / 2) * (N : ℝ) ^ (k - t)) := by ring
        _ ≤ Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) * (V.card : ℝ) :=
            mul_le_mul_of_nonneg_left hV_mul (Real.exp_pos _).le
    have hexp_div : Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) / (ε / 2) ≤
        2 * Real.exp (-α * (k : ℝ) / 10 ^ 7) := by
      rw [div_le_iff₀ (by positivity : 0 < ε / 2)]
      have h1 : Real.exp (-α * (k : ℝ) / (5 * 10 ^ 6)) =
          Real.exp (-α * (k : ℝ) / 10 ^ 7) * Real.exp (-α * (k : ℝ) / 10 ^ 7) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]; nlinarith [Real.exp_pos (-α * (k : ℝ) / 10 ^ 7)]
    exact hdiv_le.trans hexp_div
  have htri :
      (cfilter V fun w ↦ notApproxEq (lam * (k : ℝ)) (h w) (fun i ↦ g i (w i))) ⊆
        (cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)) ∪
          (cfilter V fun w ↦ notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))) := by
    intro w hw; rw [mem_cfilter] at hw; by_contra hnot
    rw [Finset.mem_union, mem_cfilter, mem_cfilter] at hnot; push Not at hnot
    have h1 : approxEq (12 * α * (k : ℝ)) (h w) (Ph w) := by
      by_contra hna; exact hnot.1 hw.1 ((notApproxEq_iff_not _ _ _).mpr hna)
    have h2 : approxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i)) := by
      by_contra hna; exact hnot.2 hw.1 ((notApproxEq_iff_not _ _ _).mpr hna)
    have h12 := approxEq_trans h1 h2; rw [approxEq_iff'] at h12
    have hlam_eq : 12 * α * (k : ℝ) + 1500 * α * (k : ℝ) ≤ lam * (k : ℝ) := by dsimp [α]; nlinarith
    have hlt := (notApproxEq_iff' _ _ _).mp hw.2; linarith
  have hunion_le :
      ((cfilter V fun w ↦ notApproxEq (lam * (k : ℝ)) (h w) (fun i ↦ g i (w i))).card : ℝ) /
          (V.card : ℝ) ≤
            Real.exp (-α * (k : ℝ) / 10 ^ 6) + 2 * Real.exp (-α * (k : ℝ) / 10 ^ 7) := by
    have hc :
        ((cfilter V fun w ↦ notApproxEq (lam * (k : ℝ)) (h w) (fun i ↦ g i (w i))).card : ℝ) ≤
        ((cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)).card : ℝ) +
          ((cfilter V fun w ↦
            notApproxEq (1500 * α * (k : ℝ)) (Ph w) (fun i ↦ g i (w i))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    calc _ ≤ _ := div_le_div_of_nonneg_right hc hV_pos.le
      _ = _ := add_div _ _ _
      _ ≤ _ := add_le_add h27 h29_V
  have h106 : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ Real.exp (-α * (k : ℝ) / 10 ^ 7) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3_exp : 3 * Real.exp (-α * (k : ℝ) / 10 ^ 7) ≤ Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) :=
    mul_exp_le_of_add_one (C := 3)
      (a := -α * (k : ℝ) / 10 ^ 7) (b := -α * (k : ℝ) / (2 * 10 ^ 7)) (by linarith)
  exact hunion_le.trans (by linarith)

/-- Strengthened Restricted Global Structure (Theorem 21 / Theorem 6) with explicit exponential
error `exp (-c * lam * k)` for both the non-excellent good restriction measure and the DP
disagreement error on `V_τ`. Works uniformly for all `lam > 0`, all `k ≥ k₀`, and all
`ε ∈ (exp (-δ * lam * k), 1]`, without assuming `10 ∣ k`. -/
theorem theorem21_with_exponential_error :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < N → 0 < M →
      ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
        let ε := alphaV (k / 10) f
        let α := lam / 1600
        Real.exp (-δ * lam * (k : ℝ)) < ε →
        ε / 2 ≤ restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ∧
        restrictionDistProb (k / 10) f
            (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
          Real.exp (-c * lam * (k : ℝ)) ∧
        (1 - ε ^ 2) * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ≤
          restrictionDistProb (k / 10) f (IsExcellentRestriction f ε α) ∧
        (∀ τ : Restriction k N M (k / 10), IsExcellentRestriction f ε α τ →
          ∃ g : (τ.Aᶜ : Finset (Fin k)) → Fin N → Fin M,
            ((cfilter (consistentStrings f τ) fun w ↦
              notApproxEq (lam * (k : ℝ)) (restrictedFun f τ w) (fun i ↦ g i (w i))).card : ℝ) /
              ((consistentStrings f τ).card : ℝ) ≤ Real.exp (-c * lam * (k : ℝ))) ∧
        (1 - ε ^ 2) * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ≤
          restrictionDistProb (k / 10) f (IsDPRestriction f ε lam) := by
  refine ⟨1 / 10 ^ 12, 1 / (32 * 10 ^ 9), by norm_num, by norm_num, fun lam hlam ↦ ?_⟩
  let α : ℝ := lam / 1600; have hα : 0 < α := by positivity
  refine ⟨max 32 (max (Nat.ceil ((10 : ℝ) ^ 8 / α))
      (max (Nat.ceil ((10 : ℝ) ^ 6 / α ^ 2)) (Nat.ceil (12 * (120 : ℝ) ^ 3 / α ^ 3)))),
    fun k hk N M hN hM f hε ↦ ?_⟩
  have hk32 : 32 ≤ k := le_trans (le_max_left _ _) hk
  have hk20 : 20 ≤ k := le_trans (by norm_num) hk32
  have hk_m1 : Nat.ceil ((10 : ℝ) ^ 8 / α) ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
  have hk_m2 : Nat.ceil ((10 : ℝ) ^ 6 / α ^ 2) ≤ k :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hk_m3 : Nat.ceil (12 * (120 : ℝ) ^ 3 / α ^ 3) ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk))
  have hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ) := by
    have h1 : (10 ^ 8 / α : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_m1)
    have := (div_le_iff₀ hα).mp h1; linarith
  have hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α := by
    have h1 : (10 ^ 6 / α ^ 2 : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_m2)
    have h2 : 1 / α ≤ α * (k : ℝ) / 10 ^ 6 := by
      have hmul := (div_le_iff₀ (pow_pos hα 2)).mp h1
      rw [div_le_div_iff₀ hα (by norm_num)]; nlinarith
    have hexp_lb : 1 / α ≤ Real.exp (α * (k : ℝ) / 10 ^ 6) :=
      h2.trans (by linarith [Real.add_one_le_exp (α * (k : ℝ) / 10 ^ 6)])
    have hneg : Real.exp (-α * (k : ℝ) / 10 ^ 6) = 1 / Real.exp (α * (k : ℝ) / 10 ^ 6) := by
      rw [one_div, ← Real.exp_neg]; congr 1; ring
    rw [hneg, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hexp_lb hα.le
    rwa [mul_one_div_cancel hα.ne'] at hmul
  have hk_exp : 2 * (k : ℝ) ^ 2 ≤ Real.exp (α * (k : ℝ) / 120) := by
    have hk_ceil : 12 * (120 : ℝ) ^ 3 / α ^ 3 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_m3)
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * (k : ℝ) / 120) 4
    have hterm3 : (α * (k : ℝ) / 120) ^ 3 / 6 ≤
        ∑ i ∈ Finset.range 4, (α * (k : ℝ) / 120) ^ i / (i.factorial : ℝ) := by
      simpa [Nat.factorial] using Finset.single_le_sum
        (f := fun i ↦ (α * (k : ℝ) / 120) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (by decide : 3 ∈ Finset.range 4)
    have hpoly : 2 * (k : ℝ) ^ 2 ≤ (α * (k : ℝ) / 120) ^ 3 / 6 := by
      have h1 := (div_le_iff₀ (pow_pos hα 3)).mp hk_ceil
      have h3 : (α * (k : ℝ) / 120) ^ 3 / 6 = ((k : ℝ) * α ^ 3) * (k : ℝ) ^ 2 / (6 * 120 ^ 3) :=
        by ring
      rw [h3, le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg (k : ℝ)]
    exact hpoly.trans (hterm3.trans hsum)
  have hlamk_nn : 0 ≤ lam * (k : ℝ) := by positivity
  have hε_107 : Real.exp (-α * (k : ℝ) / 10 ^ 7) < alphaV (k / 10) f :=
    (Real.exp_le_exp.mpr (by dsimp [α]; nlinarith)).trans_lt hε
  have hε_360 : Real.exp (-α * (k : ℝ) / 360) < alphaV (k / 10) f :=
    (Real.exp_le_exp.mpr (by linarith)).trans_lt hε_107
  have hgood := restrictionDistProb_good_ge (Nat.div_le_self k 10) hN f rfl
  have hcor24 := corollary24_of_bound hk20 hN f hα rfl hk_exp hε_360
  have hc_eq : Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) =
      Real.exp (-(1 / (32 * 10 ^ 9)) * lam * (k : ℝ)) := by congr 1; dsimp [α]; ring
  have hc_le120 : Real.exp (-α * (k : ℝ) / 120) ≤
      Real.exp (-(1 / (32 * 10 ^ 9)) * lam * (k : ℝ)) := by
    rw [← hc_eq]; exact Real.exp_le_exp.mpr (by linarith)
  have hinst : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hexcel_dp : ∀ τ : Restriction k N M (k / 10),
      IsExcellentRestriction f (alphaV (k / 10) f) α τ →
      ∃ g : (τ.Aᶜ : Finset (Fin k)) → Fin N → Fin M,
        ((cfilter (consistentStrings f τ) fun w ↦
          notApproxEq (lam * (k : ℝ)) (restrictedFun f τ w) (fun i ↦ g i (w i))).card : ℝ) /
          ((consistentStrings f τ).card : ℝ) ≤ Real.exp (-(1 / (32 * 10 ^ 9)) * lam * (k : ℝ)) := by
    intro τ hτ; refine ⟨candidateProductFun f τ, ?_⟩; rw [← hc_eq]
    exact @excellent_is_dp_exp k N M (k / 10) hk32 le_rfl hN hinst f (alphaV (k / 10) f) lam
      hlam hαk hα_exp hε_107 τ hτ
  have hexp_eps2 : Real.exp (-(1 / (32 * 10 ^ 9)) * lam * (k : ℝ)) ≤ (alphaV (k / 10) f) ^ 2 := by
    have hpow : (Real.exp (-(1 / 10 ^ 12) * lam * (k : ℝ))) ^ 2 =
        Real.exp (-2 / 10 ^ 12 * lam * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans
      (hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 2)
  have hdp_ge :
      restrictionDistProb (k / 10) f (IsExcellentRestriction f (alphaV (k / 10) f) α) ≤
        restrictionDistProb (k / 10) f (IsDPRestriction f (alphaV (k / 10) f) lam) := by
    classical
    rw [restrictionDistProb_eq, restrictionDistProb_eq]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) (Nat.cast_nonneg _)
    rw [uniformProb_eq, uniformProb_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_))
      (Nat.cast_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [isDPRestriction_iff]
    obtain ⟨g, hg⟩ := hexcel_dp _ hx
    exact ⟨((isExcellentRestriction_iff _ _ _ _).mp hx).1, g, hg.trans hexp_eps2⟩
  exact ⟨hgood, hcor24.1.trans hc_le120, hcor24.2, hexcel_dp, hcor24.2.trans hdp_ge⟩

/-- Theorem 21 / Theorem 6 (Restricted Global Structure): there exists `δ > 0` such that for
every `λ > 0` and all sufficiently large `k`, if `ε = α_{V(k/10)}(f) > exp (-δ λ k)`, then
at least `ε / 2` fraction of restrictions `τ ~ D` are good, and at least a `1 - ε^2` fraction of
good restrictions are DP restrictions. -/
theorem theorem21 :
    ∃ δ > 0, ∀ lam > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < N → 0 < M →
      ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
        let ε := alphaV (k / 10) f
        Real.exp (-δ * lam * (k : ℝ)) < ε →
        ε / 2 ≤ restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ∧
        (1 - ε ^ 2) * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ≤
          restrictionDistProb (k / 10) f (IsDPRestriction f ε lam) := by
  obtain ⟨δ, _, hδ_pos, _, hmain⟩ := theorem21_with_exponential_error
  refine ⟨δ, hδ_pos, fun lam hlam ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hmain lam hlam
  refine ⟨k₀, fun k hk N M hN hM f hε ↦ ?_⟩
  obtain ⟨h1, _, _, _, h5⟩ := hk₀ k hk N M hN hM f hε
  exact ⟨h1, h5⟩

end Papers.lipics_ccc_2017_29

end
