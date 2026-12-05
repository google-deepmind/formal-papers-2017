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
import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

/-!
# Almost-Rho Correlation and Coordinate Agreement (`lipics-ccc-2017-29`)

Formalizes Section 3.4 (Claim 33, Claim 31, and Corollary 34) of Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main results

- **Claim 33**: `almostRhoCorrProb_le_two_mul_rhoCorrProb` and `claim33`.
- **Claim 31**: `claim31` (coordinate agreement of `P_{3/4} h_τ` on `w_i = v_i` pairs).
- **Corollary 34**: `corollary34` (coordinate agreement of `P_{3/4} h_τ` with
  `candidateProductFun`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Private API Wrappers -/

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma uniformAvg_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    uniformAvg (fun a ↦ uniformAvg (f a)) = uniformAvg (fun b ↦ uniformAvg (fun a ↦ f a b)) := by
  simp_rw [uniformAvg_eq', ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private lemma notApproxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) : notApproxEq t x y ↔ t < (hammingDist x y : ℝ) := Iff.rfl

private lemma approxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) : approxEq t x y ↔ (hammingDist x y : ℝ) ≤ t := Iff.rfl

private lemma notApproxEqOn_iff' {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ t < ((S.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

private lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun j : ι ↦ j ≠ i) = Finset.univ.erase i := by
    ext j; simp [Finset.mem_erase, ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-! ### 1. Claim 33: Almost `ρ`-Correlated Distribution vs `ρ`-Correlated Distribution -/

private lemma almostRhoCorrProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (y : ι → Fin N)
    {E₁ E₂ : (ι → Fin N) → Finset ι → Prop} (h : ∀ x J, E₁ x J → E₂ x J) :
    almostRhoCorrProb ρ y E₁ ≤ almostRhoCorrProb ρ y E₂ := by
  classical
  rw [almostRhoCorrProb_eq, almostRhoCorrProb_eq]
  refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h x J h1) h2
  · exact almostRhoCorrWeight_nonneg hρ0 hρ1 y x J
  · exact le_rfl

private lemma sum_almostRhoCorrWeight_x {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (y : ι → Fin N) (J : Finset ι) :
    ∑ x : ι → Fin N, almostRhoCorrWeight ρ y x J =
      if J.Nonempty then (J.card : ℝ) / (Fintype.card ι : ℝ) * ρ ^ (J.card - 1) *
        (1 - ρ) ^ (Fintype.card ι - J.card) else 0 := by
  by_cases hJ : J.Nonempty
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ)]
    have hcard : (Finset.univ.filter fun x : ι → Fin N ↦ ∀ i ∈ J, x i = y i).card =
        N ^ (Fintype.card ι - J.card) := by
      let e : {x : ι → Fin N // ∀ i ∈ J, x i = y i} ≃ ({i : ι // i ∉ J} → Fin N) :=
        { toFun := fun x i ↦ x.1 i.1
          invFun := fun w ↦ ⟨fun i ↦ if h : i ∈ J then y i else w ⟨i, h⟩, fun i hi ↦ by simp [hi]⟩
          left_inv := fun ⟨x, hx⟩ ↦ by ext i; by_cases h : i ∈ J <;> simp [h, hx]
          right_inv := fun w ↦ by funext ⟨i, hi⟩; simp [hi] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1; rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hsum : ∑ x : ι → Fin N, almostRhoCorrWeight ρ y x J =
        ((Finset.univ.filter fun x : ι → Fin N ↦ ∀ i ∈ J, x i = y i).card : ℝ) *
          ((J.card : ℝ) / (Fintype.card ι : ℝ) * ρ ^ (J.card - 1) *
            (1 - ρ) ^ (Fintype.card ι - J.card) / (N : ℝ) ^ (Fintype.card ι - J.card)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [almostRhoCorrWeight_eq]
      by_cases hx : ∀ i ∈ J, x i = y i <;> simp [hJ, hx]
    rw [hsum, hcard]
    have hden : ((N : ℝ) ^ (Fintype.card ι - J.card)) ≠ 0 := by positivity
    push_cast; field_simp [hden]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ)]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [almostRhoCorrWeight_eq]; simp [hJ]

private lemma almostRhoCorrProb_subset_event_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {N : ℕ} (hN : 0 < N) (ρ : ℝ) (y : ι → Fin N) (P : Finset ι → Prop) :
    almostRhoCorrProb ρ y (fun _ J ↦ P J) =
      (∑ i : ι, rhoCorrProb (ι := {j : ι // j ≠ i}) ρ (fun _ ↦ (⟨0, hN⟩ : Fin N))
        (fun _ K ↦ P (insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)))) /
      (Fintype.card ι : ℝ) := by
  classical
  rw [almostRhoCorrProb_eq]
  have hstep1 :
      (∑ J : Finset ι, ∑ x : ι → Fin N, if P J then almostRhoCorrWeight ρ y x J else 0) =
        ∑ J : Finset ι, if J.Nonempty ∧ P J then ((J.card : ℝ) / (Fintype.card ι : ℝ)) *
          (ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card)) else 0 := by
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hP : P J
    · simp only [hP, ↓reduceIte, and_true, sum_almostRhoCorrWeight_x hN ρ y J]
      split_ifs <;> ring
    · simp [hP]
  have hcard_sum : ∀ J : Finset ι, (J.card : ℝ) = ∑ i : ι, if i ∈ J then (1 : ℝ) else 0 := by
    intro J; symm; rw [Finset.sum_boole, Nat.cast_inj]; congr 1; ext i; simp
  have hι0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  have hstep2 :
      (∑ J : Finset ι, if J.Nonempty ∧ P J then ((J.card : ℝ) / (Fintype.card ι : ℝ)) *
          (ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card)) else 0) =
        (∑ i : ι, ∑ J : Finset ι, if i ∈ J ∧ P J then
          ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0) /
        (Fintype.card ι : ℝ) := by
    rw [eq_div_iff hι0, Finset.sum_mul]; symm; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hP : P J
    · by_cases hJ : J.Nonempty
      · have hsum_i : (∑ i : ι, if i ∈ J then
              ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0) =
            (J.card : ℝ) * (ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card)) := by
          rw [hcard_sum J, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        have hLHS : (∑ i : ι, if i ∈ J ∧ P J then
              ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0) =
            ∑ i : ι, if i ∈ J then
              ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [hP]
        rw [hLHS, hsum_i, ite_eq_left_of_eq_true _ _ (eq_true ⟨hJ, hP⟩), div_mul_eq_mul_div,
          div_mul_cancel₀ _ hι0]
      · simp only [hJ, hP, false_and, ↓reduceIte, zero_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hi : i ∉ J := fun hi ↦ hJ ⟨i, hi⟩; simp [hi]
    · simp [hP]
  rw [hstep1, hstep2]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rhoCorrProb_eq]
  have hinner : ∀ K : Finset {j : ι // j ≠ i},
      (∑ x : {j : ι // j ≠ i} → Fin N,
        if P (insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)) then
          rhoCorrWeight ρ (fun _ ↦ (⟨0, hN⟩ : Fin N)) x K else 0) =
        if P (insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)) then
          ρ ^ K.card * (1 - ρ) ^ (Fintype.card {j : ι // j ≠ i} - K.card) else 0 := by
    intro K; split_ifs; exacts [sum_rhoCorrWeight_x hN ρ _ K, by simp]
  simp_rw [hinner]
  let e : Finset {j : ι // j ≠ i} ≃ {J : Finset ι // i ∈ J} :=
    { toFun := fun K ↦ ⟨insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩),
        Finset.mem_insert_self i _⟩
      invFun := fun J ↦ (J.1.erase i).subtype (fun j ↦ j ≠ i)
      left_inv := fun K ↦ by ext ⟨j, hj⟩; simp [hj]
      right_inv := fun ⟨J, hiJ⟩ ↦ by
        ext j; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨⟨k, _⟩, hk, rfl⟩); exacts [hiJ, hk.2]
        · intro hj; by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨⟨j, hji⟩, ⟨hji, hj⟩, rfl⟩ }
  have hfilt : (∑ J : Finset ι, if i ∈ J ∧ P J then
      ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0) =
      ∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ i ∈ J), if P J then
        ρ ^ (J.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.card) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ ↦ by by_cases hi : i ∈ J <;> simp [hi]
  have hsub_eq :
      (∑ J : {J : Finset ι // J ∈ Finset.univ.filter fun J : Finset ι ↦ i ∈ J},
        if P J.1 then ρ ^ (J.1.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.1.card) else 0) =
      ∑ J : {J : Finset ι // i ∈ J},
        if P J.1 then ρ ^ (J.1.card - 1) * (1 - ρ) ^ (Fintype.card ι - J.1.card) else 0 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ (fun _ ↦ rfl)
  rw [hfilt, ← Finset.sum_coe_sort (Finset.univ.filter fun J : Finset ι ↦ i ∈ J), hsub_eq]
  symm; refine Fintype.sum_equiv e _ _ fun K ↦ ?_
  have hin : i ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
  have hcardK : (e K).1.card = K.card + 1 := by
    change (insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)).card = K.card + 1
    rw [Finset.card_insert_of_notMem hin, Finset.card_map]
  have hcardι : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := card_subtype_ne i
  have hle : K.card + 1 ≤ Fintype.card ι := hcardK ▸ Finset.card_le_univ _
  have hsub1 : (e K).1.card - 1 = K.card := by omega
  have hsub2 : Fintype.card {j : ι // j ≠ i} - K.card = Fintype.card ι - (e K).1.card := by omega
  change (if P (e K).1 then ρ ^ K.card * (1 - ρ) ^ (Fintype.card {j : ι // j ≠ i} - K.card)
      else 0) =
    if P (e K).1 then ρ ^ ((e K).1.card - 1) * (1 - ρ) ^ (Fintype.card ι - (e K).1.card)
      else 0
  rw [hsub1, hsub2]

private lemma almostRhoCorrProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) : almostRhoCorrProb ρ y E ≤ 1 := by
  have hmono := almostRhoCorrProb_mono hρ0 hρ1 y (E₁ := E) (E₂ := fun _ _ ↦ True)
    (fun _ _ _ ↦ trivial)
  have h1 : almostRhoCorrProb ρ y (fun _ (_ : Finset ι) ↦ True) = 1 := by
    rw [almostRhoCorrProb_subset_event_eq hN ρ y (fun _ ↦ True)]
    have hterm : ∀ i : ι,
        rhoCorrProb (ι := {j : ι // j ≠ i}) ρ (fun _ ↦ (⟨0, hN⟩ : Fin N)) (fun _ _ ↦ True) =
          1 := by
      intro i
      classical
      rw [rhoCorrProb_eq]
      have hT : ∀ K : Finset {j : ι // j ≠ i},
          (∑ x : {j : ι // j ≠ i} → Fin N,
            if True then rhoCorrWeight ρ (fun _ ↦ (⟨0, hN⟩ : Fin N)) x K else 0) =
          ∑ x : {j : ι // j ≠ i} → Fin N,
            rhoCorrWeight ρ (fun _ ↦ (⟨0, hN⟩ : Fin N)) x K := fun K ↦ by simp
      simp_rw [hT]; exact sum_rhoCorrWeight hN ρ _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by positivity : (Fintype.card ι : ℝ) ≠ 0)
  exact hmono.trans h1.le

private lemma almostRhoCorrProb_card_gt_aux {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ} (hN : 0 < N) {ρ c' : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc1 : 1 ≤ c') (hc2 : c' ≤ 2) (y : ι → Fin N)
    (hc_imp : ∀ (i : ι) (K : Finset {j : ι // j ≠ i}),
      2 * ρ * (Fintype.card ι : ℝ) <
        ((insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)).card : ℝ) →
      c' * ρ * (Fintype.card {j : ι // j ≠ i} : ℝ) ≤ (K.card : ℝ))
    (hexp : ∀ i : ι, Real.exp (-(c' - 1) ^ 2 / 3 * ρ * (Fintype.card {j : ι // j ≠ i} : ℝ)) ≤
      5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4)) :
    almostRhoCorrProb ρ y (fun _ J ↦ 2 * ρ * (Fintype.card ι : ℝ) < (J.card : ℝ)) ≤
      5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) := by
  rw [almostRhoCorrProb_subset_event_eq hN ρ y, div_le_iff₀ (by positivity)]
  calc ∑ i : ι, rhoCorrProb (ι := {j : ι // j ≠ i}) ρ (fun _ ↦ (⟨0, hN⟩ : Fin N))
          (fun _ K ↦ 2 * ρ * (Fintype.card ι : ℝ) <
            ((insert i (K.map ⟨Subtype.val, Subtype.val_injective⟩)).card : ℝ))
      ≤ ∑ _i : ι, 5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) :=
        Finset.sum_le_sum fun i _ ↦ ((rhoCorrProb_mono hρ0.le hρ1 (ι := {j : ι // j ≠ i})
          (fun _ ↦ (⟨0, hN⟩ : Fin N)) (fun _ K hK ↦ hc_imp i K hK)).trans
          (rhoCorrProb_card_ge hN hρ0.le hρ1 hc1 hc2 _)).trans (hexp i)
    _ = 5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) * (Fintype.card ι : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

private lemma almostRhoCorrProb_card_gt_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (y : ι → Fin N) :
    almostRhoCorrProb ρ y (fun _ J ↦ 2 * ρ * (Fintype.card ι : ℝ) < (J.card : ℝ)) ≤
      5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) := by
  set X : ℝ := ρ * (Fintype.card ι : ℝ)
  by_cases hX6 : X ≤ 6
  · have hle1 := almostRhoCorrProb_le_one hN hρ0.le hρ1 y
      (fun _ J ↦ 2 * ρ * (Fintype.card ι : ℝ) < (J.card : ℝ))
    have hexp3 : Real.exp (X / 2) ≤ (25 : ℝ) := by
      have h1 : Real.exp (X / 2) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul] at h1
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h272 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
      linarith [show (2.72 : ℝ) ^ 3 < 25 by norm_num]
    have hexp5 : Real.exp (X / 4) ≤ 5 := by
      have hsq : (Real.exp (X / 4)) ^ 2 = Real.exp (X / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [Real.exp_pos (X / 4)]
    have h5 : 1 ≤ 5 * Real.exp (-X / 4) := by
      rw [show -X / 4 = -(X / 4) by ring, Real.exp_neg]
      have hmul : Real.exp (X / 4) * (Real.exp (X / 4))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos _).ne'
      have hle := mul_le_mul_of_nonneg_right hexp5 (inv_nonneg.mpr (Real.exp_pos (X / 4)).le)
      linarith
    have hX_eq : -X / 4 = -ρ * (Fintype.card ι : ℝ) / 4 := by simp [X]
    exact hle1.trans (hX_eq ▸ h5)
  · push Not at hX6
    have hsub_le : ∀ i : ι, (Fintype.card {j : ι // j ≠ i} : ℝ) ≤ (Fintype.card ι : ℝ) :=
      fun i ↦ by rw [card_subtype_ne]; exact_mod_cast Nat.sub_le _ 1
    by_cases hX16 : X ≤ 16
    · have hι6 : 7 ≤ Fintype.card ι := by
        have h1 : (6 : ℝ) < (Fintype.card ι : ℝ) := by nlinarith
        exact_mod_cast (show 6 < Fintype.card ι from by exact_mod_cast h1)
      refine almostRhoCorrProb_card_gt_aux hN hρ0 hρ1 (c' := 11 / 6) (by norm_num) (by norm_num)
        y (fun i K hK ↦ ?_) (fun i ↦ ?_)
      · have hin : i ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
        rw [Finset.card_insert_of_notMem hin, Finset.card_map, Nat.cast_add, Nat.cast_one] at hK
        have := mul_le_mul_of_nonneg_left (hsub_le i) (by positivity : 0 ≤ (11 / 6 : ℝ) * ρ)
        linarith
      · have hι_sub : (6 / 7 : ℝ) * (Fintype.card ι : ℝ) ≤ (Fintype.card {j : ι // j ≠ i} : ℝ) := by
          rw [card_subtype_ne]
          have : (6 : ℝ) * (Fintype.card ι : ℝ) ≤ 7 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 6 * Fintype.card ι ≤ 7 * (Fintype.card ι - 1))
          linarith
        have h1 : Real.exp (-((11 / 6 : ℝ) - 1) ^ 2 / 3 * ρ *
            (Fintype.card {j : ι // j ≠ i} : ℝ)) ≤ Real.exp (-25 / 126 * X) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp (-25 / 126 * X) ≤ Real.exp 1 * Real.exp (-X / 4) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have he : Real.exp 1 ≤ 5 := by linarith [Real.exp_one_lt_d9]
        have h3 := mul_le_mul_of_nonneg_right he (Real.exp_pos (-X / 4)).le
        have hX_eq : -X / 4 = -ρ * (Fintype.card ι : ℝ) / 4 := by simp [X]
        rw [hX_eq] at h3; exact h1.trans (h2.trans (hX_eq ▸ h3))
    · push Not at hX16
      have hι16 : 17 ≤ Fintype.card ι := by
        have h1 : (16 : ℝ) < (Fintype.card ι : ℝ) := by nlinarith
        exact_mod_cast (show 16 < Fintype.card ι from by exact_mod_cast h1)
      refine almostRhoCorrProb_card_gt_aux hN hρ0 hρ1 (c' := 31 / 16) (by norm_num) (by norm_num)
        y (fun i K hK ↦ ?_) (fun i ↦ ?_)
      · have hin : i ∉ K.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
        rw [Finset.card_insert_of_notMem hin, Finset.card_map, Nat.cast_add, Nat.cast_one] at hK
        have := mul_le_mul_of_nonneg_left (hsub_le i) (by positivity : 0 ≤ (31 / 16 : ℝ) * ρ)
        linarith
      · have hι_sub : (16 / 17 : ℝ) * (Fintype.card ι : ℝ) ≤
            (Fintype.card {j : ι // j ≠ i} : ℝ) := by
          rw [card_subtype_ne]
          have : (16 : ℝ) * (Fintype.card ι : ℝ) ≤ 17 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 16 * Fintype.card ι ≤ 17 * (Fintype.card ι - 1))
          linarith
        have hX_def : X = ρ * (Fintype.card ι : ℝ) := rfl
        have h1 : Real.exp (-((31 / 16 : ℝ) - 1) ^ 2 / 3 * ρ *
            (Fintype.card {j : ι // j ≠ i} : ℝ)) ≤
            Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show -ρ * (Fintype.card ι : ℝ) / 4 = -X / 4 by rw [hX_def]; ring]
          nlinarith
        exact h1.trans (by linarith [Real.exp_pos (-ρ * (Fintype.card ι : ℝ) / 4)])

/-- Pointwise Claim 33: for any `y : ι → Fin N` and event `E`,
`Pr_{(x, J) ~ A_ρ(y)}[E x J] ≤ 2 * Pr_{(x, J) ~ N_ρ(y)}[E x J] + 5 * exp (-ρ |ι| / 4)`. -/
theorem almostRhoCorrProb_le_two_mul_rhoCorrProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {N : ℕ} (hN : 0 < N) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (y : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) :
    almostRhoCorrProb ρ y E ≤
      2 * rhoCorrProb ρ y E + 5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) := by
  classical
  have hsplit : almostRhoCorrProb ρ y E ≤
      almostRhoCorrProb ρ y (fun x J ↦ E x J ∧ (J.card : ℝ) ≤ 2 * ρ * (Fintype.card ι : ℝ)) +
        almostRhoCorrProb ρ y (fun _ J ↦ 2 * ρ * (Fintype.card ι : ℝ) < (J.card : ℝ)) := by
    rw [almostRhoCorrProb_eq, almostRhoCorrProb_eq, almostRhoCorrProb_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hnn := almostRhoCorrWeight_nonneg hρ0.le hρ1 y x J
    by_cases hE : E x J <;> by_cases hJ : (J.card : ℝ) ≤ 2 * ρ * (Fintype.card ι : ℝ)
    · simp only [hE, hJ, and_self, ↓reduceIte, not_lt.mpr hJ, add_zero, le_rfl]
    · simp only [hE, hJ, and_false, ↓reduceIte, lt_of_not_ge hJ, zero_add, le_rfl]
    · simp only [hE, hJ, false_and, ↓reduceIte, not_lt.mpr hJ, add_zero, le_rfl]
    · simp only [hE, hJ, false_and, ↓reduceIte, lt_of_not_ge hJ, zero_add]; exact hnn
  have hfirst :
      almostRhoCorrProb ρ y (fun x J ↦ E x J ∧ (J.card : ℝ) ≤ 2 * ρ * (Fintype.card ι : ℝ)) ≤
        2 * rhoCorrProb ρ y E := by
    rw [almostRhoCorrProb_eq, rhoCorrProb_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun J _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact almostRhoCorrWeight_le_two_mul_rhoCorrWeight hρ0 hρ1 y x J h1.2
    · exact absurd h1.1 h2
    · exact mul_nonneg (by norm_num) (rhoCorrWeight_nonneg hρ0.le hρ1 y x J)
    · rw [mul_zero]
  linarith [almostRhoCorrProb_card_gt_le hN hρ0 hρ1 y]

/-- Claim 33: for any `ρ ∈ (0, 1]`, nonempty finite `ι`, `0 < N`, and event `E`,
`Pr_{y, (x, J) ~ A_ρ(y)}[E y x J] ≤ 2 * Pr_{y, (x, J) ~ N_ρ(y)}[E y x J] + 5 * exp(-ρ |ι| / 4)`.
-/
theorem claim33 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℕ} (hN : 0 < N)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (E : (ι → Fin N) → (ι → Fin N) → Finset ι → Prop) :
    uniformAvg (fun y ↦ almostRhoCorrProb ρ y (E y)) ≤
      2 * uniformAvg (fun y ↦ rhoCorrProb ρ y (E y)) +
        5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4) := by
  have hne : Nonempty (ι → Fin N) := ⟨fun _ ↦ ⟨0, hN⟩⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by positivity
  simp_rw [uniformAvg_eq']
  calc _ ≤ (∑ y : ι → Fin N,
          (2 * rhoCorrProb ρ y (E y) + 5 * Real.exp (-ρ * (Fintype.card ι : ℝ) / 4))) /
          (Fintype.card (ι → Fin N) : ℝ) :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun y _ ↦ almostRhoCorrProb_le_two_mul_rhoCorrProb hN hρ0 hρ1 y (E y))
          hcard_pos.le
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard_pos.ne']

/-! ### 2. Claim 31 and Corollary 34: Coordinate Agreement of `P_{3/4} h_τ` and `g^τ` -/

private def extendCoord {ι : Type*} [DecidableEq ι] {N : ℕ} (i : ι) (b : Fin N)
    (v : {j : ι // j ≠ i} → Fin N) : ι → Fin N :=
  fun j ↦ if h : j = i then b else v ⟨j, h⟩

private lemma extendCoord_self {ι : Type*} [DecidableEq ι] {N : ℕ} (i : ι) (b : Fin N)
    (v : {j : ι // j ≠ i} → Fin N) : extendCoord i b v i = b := by simp [extendCoord]

private def coordSplitEquiv {ι : Type*} [DecidableEq ι] {N : ℕ} (i : ι) :
    (ι → Fin N) ≃ Fin N × ({j : ι // j ≠ i} → Fin N) where
  toFun v := (v i, fun j ↦ v j.1)
  invFun p := extendCoord i p.1 p.2
  left_inv v := by
    funext j; by_cases h : j = i
    · subst h; simp [extendCoord]
    · simp [extendCoord, h]
  right_inv p := Prod.ext (by simp [extendCoord]) (funext fun j ↦ by simp [extendCoord, j.2])

private lemma card_fiber_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (b : Fin N) :
    (Finset.univ.filter fun v : ι → Fin N ↦ v i = b).card = N ^ (Fintype.card ι - 1) := by
  let e : {v : ι → Fin N // v i = b} ≃ ({j : ι // j ≠ i} → Fin N) :=
    { toFun := fun v j ↦ v.1 j.1
      invFun := fun r ↦ ⟨extendCoord i b r, extendCoord_self i b r⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        ext j; by_cases h : j = i
        · subst h; simp [extendCoord, hv]
        · simp [extendCoord, h]
      right_inv := fun r ↦ by funext j; simp [extendCoord, j.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    card_subtype_ne]

private lemma filter_coord_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (b : Fin N) (P : (ι → Fin N) → ℝ) :
    (∑ v : ι → Fin N, if v i = b then P v else 0) =
      ∑ r : {j : ι // j ≠ i} → Fin N, P (extendCoord i b r) := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun r _ ↦ extendCoord i b r)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendCoord_self i b r⟩) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro r₁ _ r₂ _ h; funext ⟨j, hj⟩; simpa [extendCoord, hj] using congrFun h j
  · intro v hv; refine ⟨fun j ↦ v j.1, Finset.mem_univ _, ?_⟩
    funext j; by_cases hj : j = i
    · subst hj; simp [extendCoord, (Finset.mem_filter.mp hv).2]
    · simp [extendCoord, hj]

private lemma sum_subset_split_rest {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (i : ι) (w : ι → Fin N) (J₀ : Finset {j : ι // j ≠ i}) (ψ : (ι → Fin N) → ℝ) :
    (∑ r : {j : ι // j ≠ i} → Fin N,
        ψ (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j))) =
      (N : ℝ) ^ J₀.card *
        ∑ u : ι → Fin N, if (∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩),
          u j = w j) then ψ u else 0 := by
  let eR : ({j : ι // j ≠ i} → Fin N) ≃
      (J₀ → Fin N) × ((J₀ᶜ : Finset {j : ι // j ≠ i}) → Fin N) :=
    { toFun := fun r ↦ (fun j ↦ r j.1, fun j ↦ r j.1)
      invFun := fun p j ↦ if h : j ∈ J₀ then p.1 ⟨j, h⟩ else p.2 ⟨j, Finset.mem_compl.mpr h⟩
      left_inv := fun r ↦ by funext j; by_cases h : j ∈ J₀ <;> simp [h]
      right_inv := fun ⟨p₁, p₂⟩ ↦ Prod.ext (funext fun j ↦ by simp [j.2])
        (funext fun j ↦ by simp [Finset.mem_compl.mp j.2]) }
  have heR :
      (∑ r : {j : ι // j ≠ i} → Fin N,
        ψ (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j))) =
      ∑ p : (J₀ → Fin N) × ((J₀ᶜ : Finset {j : ι // j ≠ i}) → Fin N),
        ψ (extendCoord i (w i)
          (fun j ↦ if h : j ∈ J₀ then w j.1 else p.2 ⟨j, Finset.mem_compl.mpr h⟩)) :=
    Fintype.sum_equiv eR _ _ fun r ↦ by congr 2
  rw [heR, Fintype.sum_prod_type]; dsimp only
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    nsmul_eq_mul, Nat.cast_pow]; congr 1
  let J := insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩)
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun p₂ _ ↦ extendCoord i (w i)
      (fun j ↦ if h : j ∈ J₀ then w j.1 else p₂ ⟨j, Finset.mem_compl.mpr h⟩))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p₂ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with hji | hj'
    · rw [hji]; exact extendCoord_self i (w i) _
    · obtain ⟨⟨j', hj'ne⟩, hj'J₀, rfl⟩ := Finset.mem_map.mp hj'; simp [extendCoord, hj'ne, hj'J₀]
  · intro p₂ _ _ _ h; funext ⟨⟨j, hjne⟩, hjc⟩
    simpa [extendCoord, hjne, Finset.mem_compl.mp hjc] using congrFun h j
  · intro u hu; have hu' := (Finset.mem_filter.mp hu).2
    refine ⟨fun k ↦ u k.1.1, Finset.mem_univ _, ?_⟩
    funext j; by_cases hji : j = i
    · rw [hji]; simp [extendCoord, hu' i (Finset.mem_insert_self i _)]
    · by_cases hjJ₀ : ⟨j, hji⟩ ∈ J₀
      · have hjJ : j ∈ J := Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨j, hji⟩, hjJ₀, rfl⟩)
        simp [extendCoord, hji, hjJ₀, hu' j hjJ]
      · simp [extendCoord, hji, hjJ₀]

private lemma coupling_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (Ph : (ι → Fin N) → ι → Fin M) (i : ι) :
    (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
      if Ph (extendCoord i (w i) r) i ≠
          Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
      then (1 : ℝ) else 0) =
    ∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
      if Ph w i ≠ Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
      then (1 : ℝ) else 0 := by
  classical
  have hinv_rw : ∀ w : ι → Fin N, extendCoord i (w i) (fun j ↦ w j.1) = w :=
    fun w ↦ (coordSplitEquiv i).left_inv w
  have hL :
      (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
        if Ph (extendCoord i (w i) r) i ≠
            Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
        then (1 : ℝ) else 0) =
      ∑ p : Fin N × ({j : ι // j ≠ i} → Fin N),
        ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
          if Ph (extendCoord i p.1 r) i ≠
              Ph (extendCoord i p.1 (fun j ↦ if j ∈ J₀ then p.2 j else r j)) i
          then (1 : ℝ) else 0 := Fintype.sum_equiv (coordSplitEquiv i) _ _ (fun _ ↦ rfl)
  have hR :
      (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
        if Ph w i ≠ Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
        then (1 : ℝ) else 0) =
      ∑ p : Fin N × ({j : ι // j ≠ i} → Fin N),
        ∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
          if Ph (extendCoord i p.1 p.2) i ≠
              Ph (extendCoord i p.1 (fun j ↦ if j ∈ J₀ then p.2 j else r j)) i
          then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (coordSplitEquiv i) _ _ fun w ↦ by
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun J₀ _ ↦ ?_
      simp only [coordSplitEquiv, Equiv.coe_fn_mk, hinv_rw]
  rw [hL, hR, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w_rest _ ↦ ?_
  let eC : Finset {j : ι // j ≠ i} ≃ Finset {j : ι // j ≠ i} :=
    { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
  refine Fintype.sum_equiv eC _ _ fun J₀ ↦ ?_; dsimp [eC]
  have hfun : (fun j : {j : ι // j ≠ i} ↦ if j ∈ J₀ᶜ then r j else w_rest j) =
      fun j : {j : ι // j ≠ i} ↦ if j ∈ J₀ then w_rest j else r j := by
    funext j; by_cases hj : j ∈ J₀ <;> simp [hj]
  simp only [hfun]

private lemma coupling_term_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N M : ℕ} (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) (w : ι → Fin N) :
    (∑ i : ι, ∑ J₀ : Finset {j : ι // j ≠ i}, ∑ r : {j : ι // j ≠ i} → Fin N,
        if Ph w i ≠ Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
        then (1 : ℝ) else 0) /
      ((Fintype.card ι : ℝ) *
        ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1))) =
    ∑ J : Finset ι, ∑ u : ι → Fin N,
      if J.Nonempty then
        almostRhoCorrWeight (1 / 2) w u J *
          (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0)
      else 0 := by
  classical
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  have hsplit_inner : ∀ (i : ι) (J₀ : Finset {j : ι // j ≠ i}),
      (∑ r : {j : ι // j ≠ i} → Fin N,
        if Ph w i ≠ Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
        then (1 : ℝ) else 0) =
      (N : ℝ) ^ J₀.card *
        ∑ u : ι → Fin N, if (∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩),
          u j = w j) then (if Ph w i ≠ Ph u i then (1 : ℝ) else 0) else 0 :=
    fun i J₀ ↦ sum_subset_split_rest i w J₀ (fun u ↦ if Ph w i ≠ Ph u i then (1 : ℝ) else 0)
  simp_rw [hsplit_inner]
  let ePair : (Σ i : ι, Finset {j : ι // j ≠ i}) ≃ {p : Finset ι × ι // p.2 ∈ p.1} :=
    { toFun := fun ⟨i, J₀⟩ ↦ ⟨(insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩), i),
        Finset.mem_insert_self i _⟩
      invFun := fun ⟨⟨J, i⟩, _⟩ ↦ ⟨i, (J.erase i).subtype (fun j ↦ j ≠ i)⟩
      left_inv := fun ⟨i, J₀⟩ ↦ Sigma.ext rfl (heq_of_eq (by ext ⟨j, hj⟩; simp [hj]))
      right_inv := fun ⟨⟨J, i⟩, hi⟩ ↦ by
        ext j
        · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro (rfl | ⟨⟨k, _⟩, hk, rfl⟩); exacts [hi, hk.2]
          · intro hj; by_cases hji : j = i
            · exact Or.inl hji
            · exact Or.inr ⟨⟨j, hji⟩, ⟨hji, hj⟩, rfl⟩
        · rfl }
  have hsigma :
      (∑ i : ι, ∑ J₀ : Finset {j : ι // j ≠ i},
        ((N : ℝ) ^ J₀.card *
          ∑ u : ι → Fin N, if (∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩),
            u j = w j) then (if Ph w i ≠ Ph u i then (1 : ℝ) else 0) else 0) /
          ((Fintype.card ι : ℝ) *
            ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1)))) =
      ∑ p : {p : Finset ι × ι // p.2 ∈ p.1}, ∑ u : ι → Fin N,
        if ∀ j ∈ p.1.1, u j = w j then
          almostRhoCorrWeight (1 / 2) w u p.1.1 *
            (if Ph w p.1.2 ≠ Ph u p.1.2 then (1 : ℝ) / (p.1.1.card : ℝ) else 0)
        else 0 := by
    rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv ePair _ _ fun ⟨i, J₀⟩ ↦ ?_; dsimp [ePair]
    let J := insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hin : i ∉ J₀.map ⟨Subtype.val, Subtype.val_injective⟩ := by simp
    have hJcard : J.card = J₀.card + 1 := by
      dsimp [J]; rw [Finset.card_insert_of_notMem hin, Finset.card_map]
    have hJne : J.Nonempty := ⟨i, Finset.mem_insert_self i _⟩
    have hle : J.card ≤ Fintype.card ι := Finset.card_le_univ J
    have hsub1 : J.card - 1 = J₀.card := by omega
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : ∀ j ∈ J, u j = w j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hu)]
      by_cases hPh : Ph w i ≠ Ph u i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hPh), ite_eq_left_of_eq_true _ _ (eq_true hPh),
          almostRhoCorrWeight_eq, ite_eq_left_of_eq_true _ _ (eq_true ⟨hJne, hu⟩), hsub1]
        have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJne.card_pos
        have hJ_def : insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩) = J := rfl
        rw [hJ_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          mul_assoc _ ((1 / 2 : ℝ) ^ J₀.card), ← pow_add,
          show J₀.card + (Fintype.card ι - J.card) = Fintype.card ι - 1 by omega,
          show (N : ℝ) ^ (Fintype.card ι - 1) =
            (N : ℝ) ^ J₀.card * (N : ℝ) ^ (Fintype.card ι - J.card) by
            rw [← pow_add]; congr 1; omega,
          show ((1 : ℝ) / 2) ^ (Fintype.card ι - 1) =
            1 / (2 : ℝ) ^ (Fintype.card ι - 1) by rw [one_div_pow]]
        field_simp [hJpos.ne', hcardι_pos.ne']
      · simp [hPh]
    · have hu' : ¬ ∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩), u j = w j := hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu'), ite_eq_right_of_eq_false _ _ (eq_false hu),
        mul_zero, zero_div]
  rw [Finset.sum_div]
  have hsum_i_div :
      (∑ i : ι, (∑ J₀ : Finset {j : ι // j ≠ i}, (N : ℝ) ^ J₀.card *
        ∑ u : ι → Fin N, if (∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩),
          u j = w j) then (if Ph w i ≠ Ph u i then (1 : ℝ) else 0) else 0) /
        ((Fintype.card ι : ℝ) *
          ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1)))) =
      ∑ i : ι, ∑ J₀ : Finset {j : ι // j ≠ i},
        ((N : ℝ) ^ J₀.card *
          ∑ u : ι → Fin N, if (∀ j ∈ insert i (J₀.map ⟨Subtype.val, Subtype.val_injective⟩),
            u j = w j) then (if Ph w i ≠ Ph u i then (1 : ℝ) else 0) else 0) /
          ((Fintype.card ι : ℝ) *
            ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1))) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_div _ _ _
  rw [hsum_i_div, hsigma]
  let eT : {p : Finset ι × ι // p.2 ∈ p.1} ≃ (J : {J : Finset ι // J.Nonempty}) × J.1 :=
    { toFun := fun ⟨⟨J, i⟩, hi⟩ ↦ ⟨⟨J, ⟨i, hi⟩⟩, ⟨i, hi⟩⟩
      invFun := fun ⟨⟨J, _⟩, ⟨i, hi⟩⟩ ↦ ⟨⟨J, i⟩, hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have heT :
      (∑ p : {p : Finset ι × ι // p.2 ∈ p.1}, ∑ u : ι → Fin N,
        if ∀ j ∈ p.1.1, u j = w j then
          almostRhoCorrWeight (1 / 2) w u p.1.1 *
            (if Ph w p.1.2 ≠ Ph u p.1.2 then (1 : ℝ) / (p.1.1.card : ℝ) else 0)
        else 0) =
      ∑ q : (J : {J : Finset ι // J.Nonempty}) × J.1, ∑ u : ι → Fin N,
        if ∀ j ∈ q.1.1, u j = w j then
          almostRhoCorrWeight (1 / 2) w u q.1.1 *
            (if Ph w q.2.1 ≠ Ph u q.2.1 then (1 : ℝ) / (q.1.1.card : ℝ) else 0)
        else 0 := Fintype.sum_equiv eT _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  rw [heT, Fintype.sum_sigma]; dsimp only
  have hpull : ∀ J : Finset ι,
      (∑ u : ι → Fin N, if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J *
        (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0) =
      if J.Nonempty then ∑ u : ι → Fin N, almostRhoCorrWeight (1 / 2) w u J *
        (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0 :=
    fun J ↦ by by_cases h : J.Nonempty <;> simp [h]
  simp_rw [hpull]
  have hsplitJ :
      (∑ J : Finset ι, if J.Nonempty then ∑ u : ι → Fin N, almostRhoCorrWeight (1 / 2) w u J *
        (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0) =
      ∑ J : {J : Finset ι // J.Nonempty}, ∑ u : ι → Fin N, almostRhoCorrWeight (1 / 2) w u J.1 *
        (∑ i ∈ J.1, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.1.card : ℝ) else 0) := by
    rw [← Finset.sum_filter,
      ← Finset.sum_coe_sort (Finset.univ.filter fun J : Finset ι ↦ J.Nonempty)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ (fun _ ↦ rfl)
  rw [hsplitJ]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_coe_sort J.1 (fun i ↦ ∑ u : ι → Fin N,
    if ∀ j ∈ J.1, u j = w j then almostRhoCorrWeight (1 / 2) w u J.1 *
      (if Ph w i ≠ Ph u i then (1 : ℝ) / (J.1.card : ℝ) else 0) else 0), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hu : ∀ j ∈ J.1, u j = w j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
  · have hw0 : almostRhoCorrWeight (1 / 2) w u J.1 = 0 := by rw [almostRhoCorrWeight_eq]; simp [hu]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hu), hw0, zero_mul]

private lemma coupling_Q_le_two_mul_almostRhoCorr {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {N M : ℕ} (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) :
    (uniformAvg fun i : ι ↦
        uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) ≤
      2 * uniformAvg fun w : ι → Fin N ↦
        ∑ J : Finset ι, ∑ u : ι → Fin N,
          if J.Nonempty then
            almostRhoCorrWeight (1 / 2) w u J *
              (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0)
          else 0 := by
  classical
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  let term : (i : ι) → (ι → Fin N) → ({j : ι // j ≠ i} → Fin N) →
      Finset {j : ι // j ≠ i} → ℝ :=
    fun i w r J₀ ↦
      if Ph w i ≠ Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i then 1 else 0
  have hcard_fn : (Fintype.card (ι → Fin N) : ℝ) = (N : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hrew_i : ∀ i : ι,
      (∑ w : ι → Fin N,
        (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) /
          (N : ℝ) ^ Fintype.card ι ≤
        2 * (∑ w : ι → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
          ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀) /
          ((N : ℝ) ^ Fintype.card ι *
            ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1))) := by
    intro i; rw [← Finset.sum_div, div_div]
    have hsub : ∀ w : ι → Fin N,
        (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1) ≤
          (∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i}, term i w r J₀) +
          (∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
            if Ph (extendCoord i (w i) r) i ≠
                Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
            then (1 : ℝ) else 0) := by
      intro w
      have hfilt : (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) =
          ∑ r : {j : ι // j ≠ i} → Fin N,
            if Ph w i ≠ Ph (extendCoord i (w i) r) i then (1 : ℝ) else 0 := by
        rw [← filter_coord_eq_sum i (w i) (fun v ↦ if Ph w i ≠ Ph v i then (1 : ℝ) else 0),
          Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          by_cases h1 : v i = w i <;> by_cases h2 : Ph w i ≠ Ph v i <;> simp [h1, h2]
      have h2card : (2 : ℝ) ^ (Fintype.card ι - 1) =
          ∑ _J₀ : Finset {j : ι // j ≠ i}, (1 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, card_subtype_ne,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      rw [hfilt, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [h2card, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun J₀ _ ↦ ?_
      dsimp [term]; rw [mul_one]
      rcases eq_or_ne (Ph w i) (Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i)
        with hac | hac
      · rw [← hac]
        rcases eq_or_ne (Ph w i) (Ph (extendCoord i (w i) r) i) with hab | hab
        · simp [hab]
        · simp [hab, hab.symm]
      · simp [hac]
        split_ifs <;> norm_num
    have hle_sum :
        (∑ w : ι → Fin N, (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ)) * (2 : ℝ) ^ (Fintype.card ι - 1) ≤
          2 * ∑ w : ι → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
            ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀ := by
      rw [Finset.sum_mul]
      have hsum_w :
          (∑ w : ι → Fin N, (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
              v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1)) ≤
          (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N,
            ∑ J₀ : Finset {j : ι // j ≠ i}, term i w r J₀) +
          (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N,
            ∑ J₀ : Finset {j : ι // j ≠ i}, if Ph (extendCoord i (w i) r) i ≠
                Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
            then (1 : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun w _ ↦ hsub w
      refine hsum_w.trans_eq ?_
      have hfold :
          (∑ w : ι → Fin N, ∑ r : {j : ι // j ≠ i} → Fin N,
            ∑ J₀ : Finset {j : ι // j ≠ i},
              if Ph (extendCoord i (w i) r) i ≠
                  Ph (extendCoord i (w i) (fun j ↦ if j ∈ J₀ then w j.1 else r j)) i
              then (1 : ℝ) else 0) =
          ∑ w : ι → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
            ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀ := by
        rw [coupling_symm Ph i]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hfold]
      have hcomm : ∀ w : ι → Fin N,
          (∑ r : {j : ι // j ≠ i} → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i}, term i w r J₀) =
          ∑ J₀ : Finset {j : ι // j ≠ i}, ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀ :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hcomm]; ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = ((∑ w : ι → Fin N, (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ)) * (2 : ℝ) ^ (Fintype.card ι - 1)) *
          ((N : ℝ) ^ Fintype.card ι * (N : ℝ) ^ (Fintype.card ι - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle_sum (by positivity)
      _ = _ := by ring
  calc _ ≤ (∑ i : ι, 2 * (∑ w : ι → Fin N, ∑ J₀ : Finset {j : ι // j ≠ i},
            ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀) /
            ((N : ℝ) ^ Fintype.card ι *
              ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1)))) /
          (Fintype.card ι : ℝ) := by
        simp_rw [uniformAvg_eq', hcard_fn]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hrew_i i) hcardι_pos.le
    _ = 2 * ((∑ w : ι → Fin N, (∑ i : ι, ∑ J₀ : Finset {j : ι // j ≠ i},
            ∑ r : {j : ι // j ≠ i} → Fin N, term i w r J₀) /
          ((Fintype.card ι : ℝ) *
            ((N : ℝ) ^ (Fintype.card ι - 1) * (2 : ℝ) ^ (Fintype.card ι - 1)))) /
          (N : ℝ) ^ Fintype.card ι) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_div, div_div,
          div_div, mul_div_assoc]; congr 2; ring
    _ = _ := by
        rw [uniformAvg_eq', hcard_fn]; congr 2
        exact Finset.sum_congr rfl fun w _ ↦ coupling_term_eq hN Ph w

private lemma coord_eq_add_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N M : ℕ} (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) :
    (uniformAvg fun i : ι ↦
        uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i = Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) +
      (uniformAvg fun i : ι ↦
        uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) = 1 := by
  classical
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hpt : ∀ (i : ι) (w : ι → Fin N),
      (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i = Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1) +
        (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1) = 1 := by
    intro i w; have htot := card_fiber_coord_eq i (w i)
    have hpart : (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i).card =
        (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i = Ph v i).card +
        (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i ≠ Ph v i).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]; tauto
      · rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    rw [← add_div, div_eq_one_iff_eq (by positivity : (N : ℝ) ^ (Fintype.card ι - 1) ≠ 0)]
    exact_mod_cast hpart.symm.trans htot
  simp_rw [uniformAvg_eq']; rw [← add_div, ← Finset.sum_add_distrib]
  have hinner : ∀ i : ι,
      (∑ w : ι → Fin N,
        (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i = Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) /
          (Fintype.card (ι → Fin N) : ℝ) +
        (∑ w : ι → Fin N,
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (Fintype.card ι - 1)) /
          (Fintype.card (ι → Fin N) : ℝ) = 1 := fun i ↦ by
    rw [← add_div, ← Finset.sum_add_distrib]
    simp_rw [hpt i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hcardN_pos.ne']
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self hcardι_pos.ne']

theorem coord_fun_eq_add_ne_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N M : ℕ} (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) (g : ι → Fin N → Fin M) :
    (uniformAvg fun w : ι → Fin N ↦
        uniformAvg fun i : ι ↦ if Ph w i = g i (w i) then (1 : ℝ) else 0) +
      (uniformAvg fun w : ι → Fin N ↦
        uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) = 1 := by
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
  have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  simp_rw [uniformAvg_eq']; rw [← add_div, ← Finset.sum_add_distrib]
  have hinner : ∀ w : ι → Fin N,
      (∑ i : ι, if Ph w i = g i (w i) then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) +
        (∑ i : ι, if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) / (Fintype.card ι : ℝ) = 1 :=
          fun w ↦ by
    rw [← add_div, ← Finset.sum_add_distrib]
    have h1 : ∀ i : ι, (if Ph w i = g i (w i) then (1 : ℝ) else 0) +
          (if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) = 1 :=
      fun i ↦ by by_cases h : Ph w i = g i (w i) <;> simp [h]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      div_self hcardι_pos.ne']
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self hcardN_pos.ne']

theorem approxEqOn_add_not_one {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) (t : ℝ) :
    (uniformAvg fun w : ι → Fin N ↦
        rhoCorrProb (1 / 2) w fun v J ↦ approxEqOn J t (Ph w) (Ph v)) +
      (uniformAvg fun w : ι → Fin N ↦
        rhoCorrProb (1 / 2) w fun v J ↦ notApproxEqOn J t (Ph w) (Ph v)) = 1 := by
  have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  simp_rw [uniformAvg_eq']; rw [← add_div, ← Finset.sum_add_distrib]
  have hcompl : ∀ w : ι → Fin N,
      rhoCorrProb (1 / 2) w (fun v J ↦ approxEqOn J t (Ph w) (Ph v)) +
        rhoCorrProb (1 / 2) w (fun v J ↦ notApproxEqOn J t (Ph w) (Ph v)) = 1 := fun w ↦ by
    have heq : (fun v J ↦ notApproxEqOn J t (Ph w) (Ph v)) =
        fun v J ↦ ¬ approxEqOn J t (Ph w) (Ph v) := by
      ext v J; exact notApproxEqOn_iff_not _ _ _ _
    rw [heq]; exact rhoCorrProb_add_compl hN (1 / 2) w _
  simp_rw [hcompl, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    div_self hcardN_pos.ne']

private lemma almostRhoCorr_weighted_pt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {N M : ℕ} (hN : 0 < N) (Ph : (ι → Fin N) → ι → Fin M) {α : ℝ} (hα : 0 ≤ α) (k : ℕ)
    (w : ι → Fin N) :
    (∑ J : Finset ι, ∑ u : ι → Fin N,
      if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J *
          (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0) ≤
    80 * α + almostRhoCorrProb (1 / 2) w
        (fun u J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph u)) +
      almostRhoCorrProb (1 / 2) w (fun _ J ↦ (J.card : ℝ) < (k : ℝ) / 4) := by
  classical
  let E₂ : (ι → Fin N) → Finset ι → Prop :=
    fun u J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph u)
  let E₃ : (ι → Fin N) → Finset ι → Prop := fun _ J ↦ (J.card : ℝ) < (k : ℝ) / 4
  rw [almostRhoCorrProb_eq, almostRhoCorrProb_eq]
  have h1 :
      (∑ J : Finset ι, ∑ u : ι → Fin N,
        if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J * (80 * α) else 0) ≤ 80 * α := by
    have hle1 := almostRhoCorrProb_le_one (ρ := 1 / 2) hN (by norm_num) (by norm_num) w
      (fun _ (_ : Finset ι) ↦ True)
    rw [almostRhoCorrProb_eq] at hle1
    have heq :
        (∑ J : Finset ι, ∑ u : ι → Fin N,
          if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J * (80 * α) else 0) =
        (∑ J : Finset ι, ∑ u : ι → Fin N,
          if True then almostRhoCorrWeight (1 / 2) w u J else 0) * (80 * α) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hJ : J.Nonempty
      · simp [hJ]
      · have hw0 : almostRhoCorrWeight (1 / 2) w u J = 0 := by
          rw [almostRhoCorrWeight_eq]; simp [hJ]
        simp only [hJ, ↓reduceIte, hw0, zero_mul]
    rw [heq]; exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans (by rw [one_mul])
  suffices hsum :
      (∑ J : Finset ι, ∑ u : ι → Fin N, if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J *
          (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0) ≤
      (∑ J : Finset ι, ∑ u : ι → Fin N,
        if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J * (80 * α) else 0) +
      (∑ J : Finset ι, ∑ u : ι → Fin N, if E₂ u J then almostRhoCorrWeight (1 / 2) w u J else 0) +
      (∑ J : Finset ι, ∑ u : ι → Fin N, if E₃ u J then almostRhoCorrWeight (1 / 2) w u J else 0) by
    linarith
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  have hw_nn : 0 ≤ almostRhoCorrWeight (1 / 2) w u J :=
    almostRhoCorrWeight_nonneg (by norm_num) (by norm_num) w u J
  by_cases hJ : J.Nonempty
  · simp only [hJ, ↓reduceIte]
    have havg_le1 : (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) ≤ 1 := by
      calc _ ≤ ∑ _i ∈ J, (1 : ℝ) / (J.card : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ by split_ifs <;> first | exact le_rfl | positivity
        _ = (J.card : ℝ) * ((1 : ℝ) / (J.card : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
            field_simp [hpos.ne']
    by_cases hE₂ : E₂ u J
    · simp only [hE₂, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left havg_le1 hw_nn
      have := mul_nonneg hw_nn (by positivity : 0 ≤ 80 * α)
      have : 0 ≤ (if E₃ u J then almostRhoCorrWeight (1 / 2) w u J else 0) := by
        split_ifs <;> first | exact hw_nn | exact le_rfl
      linarith
    · by_cases hE₃ : E₃ u J
      · simp only [hE₂, hE₃, ↓reduceIte]
        have := mul_le_mul_of_nonneg_left havg_le1 hw_nn
        have := mul_nonneg hw_nn (by positivity : 0 ≤ 80 * α)
        linarith
      · simp only [hE₂, hE₃, ↓reduceIte, add_zero]
        have hnot2 : ((J.filter fun i ↦ Ph w i ≠ Ph u i).card : ℝ) ≤ 20 * α * (k : ℝ) :=
          not_lt.mp ((notApproxEqOn_iff' _ _ _ _).mp.mt hE₂)
        have hnot3 : (k : ℝ) / 4 ≤ (J.card : ℝ) := not_lt.mp hE₃
        have hsum_eq : (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) =
            ((J.filter fun i ↦ Ph w i ≠ Ph u i).card : ℝ) / (J.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hbound : ((J.filter fun i ↦ Ph w i ≠ Ph u i).card : ℝ) / (J.card : ℝ) ≤ 80 * α := by
          have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hJ.card_pos
          rw [div_le_iff₀ hJpos]
          calc _ ≤ 20 * α * (k : ℝ) := hnot2
            _ = 80 * α * ((k : ℝ) / 4) := by ring
            _ ≤ 80 * α * (J.card : ℝ) := mul_le_mul_of_nonneg_left hnot3 (by positivity)
        rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hbound hw_nn
  · simp only [hJ, ↓reduceIte, zero_add]; split_ifs <;> linarith

/-- Claim 31: for every excellent restriction `τ` (`t ≤ k / 10`, `32 ≤ k`, `10^8 ≤ α k`,
`exp(-α k / 10^6) ≤ α`, `ε > exp(-α k / 10^7)`),
`Pr_{i, w, v | w_i = v_i}[P_{3/4} h_τ(w)_i = P_{3/4} h_τ(v)_i] ≥ 1 - 200 * α`. -/
theorem claim31 {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α)
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    1 - 200 * α ≤
      uniformAvg fun i : (τ.Aᶜ : Finset (Fin k)) ↦
        uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
          (((Finset.univ : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N)).filter fun v ↦
            v i = w i ∧
              localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w i =
                localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) v i).card :
            ℝ) / (N : ℝ) ^ (k - t - 1) := by
  classical
  let ι := (τ.Aᶜ : Finset (Fin k))
  let Ph := localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ)
  have hcardι : Fintype.card ι = k - t := card_compl_coe τ
  have hk_pos : 0 < k - t := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcardι]; exact hk_pos)
  have hsplit_one := coord_eq_add_ne_one hN Ph
  rw [hcardι] at hsplit_one
  by_cases hα_large : (1 / 200 : ℝ) ≤ α
  · have hnn : 0 ≤ uniformAvg fun i : ι ↦
        uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i = Ph v i).card : ℝ) / (N : ℝ) ^ (k - t - 1) := by
      rw [uniformAvg_eq']
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Nat.cast_nonneg _)
      rw [uniformAvg_eq']
      exact div_nonneg (Finset.sum_nonneg fun w _ ↦ div_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)
    linarith
  · push Not at hα_large
    suffices hQ : (uniformAvg fun i : ι ↦
        uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (k - t - 1)) ≤ 200 * α by
      linarith
    have hcoup := coupling_Q_le_two_mul_almostRhoCorr hN Ph
    rw [hcardι] at hcoup
    let E₂ : (ι → Fin N) → (ι → Fin N) → Finset ι → Prop :=
      fun w u J ↦ notApproxEqOn J (20 * α * (k : ℝ)) (Ph w) (Ph u)
    let E₃ : (ι → Fin N) → Finset ι → Prop := fun _ J ↦ (J.card : ℝ) < (k : ℝ) / 4
    have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    have havg_bound :
        (uniformAvg fun w : ι → Fin N ↦
          ∑ J : Finset ι, ∑ u : ι → Fin N, if J.Nonempty then almostRhoCorrWeight (1 / 2) w u J *
              (∑ i ∈ J, if Ph w i ≠ Ph u i then (1 : ℝ) / (J.card : ℝ) else 0) else 0) ≤
        80 * α + uniformAvg (fun w ↦ almostRhoCorrProb (1 / 2) w (E₂ w)) +
          uniformAvg (fun w ↦ almostRhoCorrProb (1 / 2) w E₃) := by
      simp_rw [uniformAvg_eq']
      calc _ ≤ (∑ w : ι → Fin N,
              (80 * α + almostRhoCorrProb (1 / 2) w (E₂ w) + almostRhoCorrProb (1 / 2) w E₃)) /
              (Fintype.card (ι → Fin N) : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun w _ ↦ almostRhoCorr_weighted_pt hN Ph hα.le k w)
              hcardN_pos.le
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              add_div, mul_div_cancel_left₀ _ hcardN_pos.ne']
    have hE₂_bound : uniformAvg (fun w ↦ almostRhoCorrProb (1 / 2) w (E₂ w)) ≤
        2 * Real.exp (-α * (k : ℝ) / 10 ^ 6) +
          5 * Real.exp (-(1 / 2 : ℝ) * (Fintype.card ι : ℝ) / 4) := by
      have hc33 := claim33 hN (ρ := 1 / 2) (by norm_num) (by norm_num) E₂
      have h28 := lemma28_exp hk hN f hα hαk hε τ hτ
      have hsum_one := approxEqOn_add_not_one hN Ph (20 * α * (k : ℝ))
      linarith
    have hι_ge : (9 / 10 : ℝ) * (k : ℝ) ≤ (Fintype.card ι : ℝ) := by
      rw [hcardι]
      have h' : (9 : ℝ) * (k : ℝ) ≤ 10 * ((k - t : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 9 * k ≤ 10 * (k - t))
      linarith
    have hE₃_bound : uniformAvg (fun w ↦ almostRhoCorrProb (1 / 2) w E₃) ≤
        2 * Real.exp (-(k : ℝ) / 25) + 5 * Real.exp (-(1 / 2 : ℝ) * (Fintype.card ι : ℝ) / 4) := by
      have hc33 := claim33 hN (ρ := 1 / 2) (by norm_num) (by norm_num) (fun _ ↦ E₃)
      have hrho_e3 : ∀ w : ι → Fin N, rhoCorrProb (1 / 2) w E₃ ≤ Real.exp (-(k : ℝ) / 25) := by
        intro w
        have hmono := rhoCorrProb_mono (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) w (E₁ := E₃)
          (E₂ := fun _ J ↦ (J.card : ℝ) ≤ (5 / 9 : ℝ) * (1 / 2) * (Fintype.card ι : ℝ))
          (fun _ J hJ ↦ by dsimp [E₃] at hJ; linarith)
        have htail := rhoCorrProb_card_le hN (ρ := 1 / 2) (c := 5 / 9)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) w
        exact hmono.trans (htail.trans (Real.exp_le_exp.mpr (by nlinarith)))
      have havg_e3 : uniformAvg (fun w ↦ rhoCorrProb (1 / 2) w E₃) ≤ Real.exp (-(k : ℝ) / 25) := by
        rw [uniformAvg_eq']
        calc _ ≤ (∑ _w : ι → Fin N, Real.exp (-(k : ℝ) / 25)) / (Fintype.card (ι → Fin N) : ℝ) :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hrho_e3 w) hcardN_pos.le
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _
                hcardN_pos.ne']
      linarith
    have hk_large : (2 * 10 ^ 10 : ℝ) ≤ (k : ℝ) := by nlinarith
    have hexp_iota :
        Real.exp (-(1 / 2 : ℝ) * (Fintype.card ι : ℝ) / 4) ≤ Real.exp (-(k : ℝ) / 25) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_k25 : 12 * Real.exp (-(k : ℝ) / 25) ≤ α := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 25) 3
      have hterm2 : ((k : ℝ) / 25) ^ 2 / 2 ≤
          ∑ i ∈ Finset.range 3, ((k : ℝ) / 25) ^ i / (i.factorial : ℝ) := by
        simpa [Nat.factorial] using Finset.single_le_sum
          (f := fun i ↦ ((k : ℝ) / 25) ^ i / (i.factorial : ℝ))
          (fun i _ ↦ by positivity) (by decide : 2 ∈ Finset.range 3)
      have hneg : Real.exp (-(k : ℝ) / 25) = (Real.exp ((k : ℝ) / 25))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      have hinv : 12 * Real.exp (-(k : ℝ) / 25) ≤ 15000 / (k : ℝ) ^ 2 := by
        rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]; linarith
      have hdiv_le : 15000 / (k : ℝ) ^ 2 ≤ α := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [show (15000 : ℝ) ≤ 10 ^ 8 * (2 * 10 ^ 10) by norm_num]
      exact hinv.trans hdiv_le
    linarith

/-- Corollary 34: for every excellent restriction `τ` (`t ≤ k / 10`, `32 ≤ k`, `10^8 ≤ α k`,
`exp(-α k / 10^6) ≤ α`, `ε > exp(-α k / 10^7)`),
`Pr_{w, i}[P_{3/4} h_τ(w)_i = g^τ(w)_i] ≥ 1 - 400 * α`. -/
theorem corollary34 {k N M t : ℕ} (hk : 32 ≤ k) (ht : t ≤ k / 10) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hα_exp : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ α)
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    1 - 400 * α ≤
      uniformAvg fun w : (τ.Aᶜ : Finset (Fin k)) → Fin N ↦
        uniformAvg fun i : (τ.Aᶜ : Finset (Fin k)) ↦
          if localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w i =
              candidateProductFun f τ i (w i) then (1 : ℝ) else 0 := by
  classical
  let ι := (τ.Aᶜ : Finset (Fin k))
  let Ph := localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ)
  let g := candidateProductFun f τ
  have hcardι : Fintype.card ι = k - t := card_compl_coe τ
  have hk_pos : 0 < k - t := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hcardι]; exact hk_pos)
  have hcardι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by rw [hcardι]; positivity
  have hcardN_pos : (0 : ℝ) < (Fintype.card (ι → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have h31 := claim31 hk ht hN f hα hαk hα_exp hε τ hτ
  have hQ_eq := coord_eq_add_ne_one hN Ph
  rw [hcardι] at hQ_eq
  have hQ_le :
      (uniformAvg fun i : ι ↦ uniformAvg fun w : ι → Fin N ↦
          (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
            v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (k - t - 1)) ≤ 200 * α := by
    linarith
  have hsplit : ∀ (i : ι) (w : ι → Fin N),
      (if Ph w i ≠ g i (w i) then (1 / 2 : ℝ) else 0) ≤
        (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
          v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (k - t - 1) := by
    intro i w; by_cases hne : Ph w i ≠ g i (w i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
      let wt : Fin M → ℝ := fun β ↦
        ((Finset.univ.filter fun u : ι → Fin N ↦ u i = w i ∧ Ph u i = β).card : ℝ)
      have hg_eq : g i (w i) = argmaxWeight wt := by
        dsimp [g]; rw [candidateProductFun_eq]
      have hhalf := weight_le_half_sum_of_ne_argmax (fun β ↦ by positivity) (hg_eq ▸ hne)
      have hsum_wt : ∑ β : Fin M, wt β = (N : ℝ) ^ (k - t - 1) := by
        dsimp [wt]; rw [← Nat.cast_sum]
        have hfib : (∑ β : Fin M, (Finset.univ.filter fun u : ι → Fin N ↦
              u i = w i ∧ Ph u i = β).card) =
            (Finset.univ.filter fun u : ι → Fin N ↦ u i = w i).card := by
          symm
          refine (Finset.card_eq_sum_card_fiberwise (f := fun u : ι → Fin N ↦ Ph u i)
            (s := Finset.univ.filter fun u : ι → Fin N ↦ u i = w i) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)).trans (Finset.sum_congr rfl fun β _ ↦ ?_)
          congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hfib, card_fiber_coord_eq i (w i), hcardι]; push_cast; rfl
      have hcomp :
          ((Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) =
          (N : ℝ) ^ (k - t - 1) - wt (Ph w i) := by
        have htot := card_fiber_coord_eq i (w i)
        have hpart : (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i).card =
            (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i = Ph v i).card +
            (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i ≠ Ph v i).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_union]; tauto
          · rw [Finset.disjoint_left]; intro v h1 h2
            exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
        have hwt_eq : (Finset.univ.filter fun v : ι → Fin N ↦ v i = w i ∧ Ph w i = Ph v i).card =
            (Finset.univ.filter fun u : ι → Fin N ↦ u i = w i ∧ Ph u i = Ph w i).card := by
          congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
        have hcast :
            wt (Ph w i) + ((Finset.univ.filter fun v : ι → Fin N ↦
              v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) = (N : ℝ) ^ (k - t - 1) := by
          dsimp [wt]; rw [← hwt_eq]
          rw [hcardι] at htot; exact_mod_cast hpart.symm.trans htot
        linarith
      rw [hsum_wt] at hhalf; rw [hcomp, le_div_iff₀ (by positivity)]; linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; positivity
  have havg_le :
      (uniformAvg fun w : ι → Fin N ↦
        uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 / 2 : ℝ) else 0) ≤ 200 * α := by
    rw [uniformAvg_comm]
    have hle :
        (uniformAvg fun i : ι ↦
          uniformAvg fun w : ι → Fin N ↦ if Ph w i ≠ g i (w i) then (1 / 2 : ℝ) else 0) ≤
        uniformAvg fun i : ι ↦ uniformAvg fun w : ι → Fin N ↦
            (((Finset.univ : Finset (ι → Fin N)).filter fun v ↦
              v i = w i ∧ Ph w i ≠ Ph v i).card : ℝ) / (N : ℝ) ^ (k - t - 1) := by
      simp_rw [uniformAvg_eq']
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ ↦ hsplit i w) hcardN_pos.le)
        hcardι_pos.le
    exact hle.trans hQ_le
  have h2 :
      (uniformAvg fun w : ι → Fin N ↦
        uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 : ℝ) else 0) =
      2 * uniformAvg fun w : ι → Fin N ↦
        uniformAvg fun i : ι ↦ if Ph w i ≠ g i (w i) then (1 / 2 : ℝ) else 0 := by
    simp_rw [uniformAvg_eq']; rw [← mul_div_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← mul_div_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> norm_num
  have hsum_one := coord_fun_eq_add_ne_one hN Ph g
  linarith

end Papers.lipics_ccc_2017_29

end
