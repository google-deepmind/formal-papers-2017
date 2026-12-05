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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.Concentration
import Papers.lipics_ccc_2017_29.LocalAveraging
import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

/-!
# Local Consistency of Excellent Restrictions (`lipics-ccc-2017-29`)

Proves Corollary 24 and Lemma 27 from Sections 3.2 and 3.3 of Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main results

- **Corollary 24**: `corollary24_general`, `corollary24_exp`, `corollary24_of_bound`, and
  `corollary24` (good restrictions are excellent with high probability).
- **3-Step Correlation Marginal Identity**: `three_step_corr_marginal` (marginal distribution of
  `(w', v', J ∩ J' ∩ J'')` under `N_{ρ₀}`, `N_{ρ₁}`, `N_{ρ₂}` is `N_{ρ₀ * ρ₁ * ρ₂}`).
- **Lemma 27**: `lemma27_exp` and `lemma27` (`P_{3/4} h_τ` is close to `h_τ` on `V_τ`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### Private API Wrappers and Probability Helpers -/

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma notApproxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    notApproxEq t x y ↔ t < ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

private lemma notApproxEqOn_iff' {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ t < ((S.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

theorem rhoCorrProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ι → Fin N)
    (E : (ι → Fin N) → Finset ι → Prop) : 0 ≤ rhoCorrProb ρ w E := by
  classical
  rw [rhoCorrProb_eq]
  exact Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun v _ ↦ by
    split_ifs; exacts [rhoCorrWeight_nonneg hρ0 hρ1 w v J, le_rfl]

theorem rhoCorrProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ι → Fin N)
    {E₁ E₂ : (ι → Fin N) → Finset ι → Prop} (h : ∀ v J, E₁ v J → E₂ v J) :
    rhoCorrProb ρ w E₁ ≤ rhoCorrProb ρ w E₂ := by
  classical
  rw [rhoCorrProb_eq, rhoCorrProb_eq]
  refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h v J h1) h2
  · exact rhoCorrWeight_nonneg hρ0 hρ1 w v J
  · exact le_rfl

theorem rhoCorrProb_add_compl {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (w : ι → Fin N) (E : (ι → Fin N) → Finset ι → Prop) :
    rhoCorrProb ρ w E + rhoCorrProb ρ w (fun v J ↦ ¬ E v J) = 1 := by
  classical
  rw [rhoCorrProb_eq, rhoCorrProb_eq, ← Finset.sum_add_distrib]
  have hinner : ∀ J : Finset ι,
      (∑ v : ι → Fin N, if E v J then rhoCorrWeight ρ w v J else 0) +
      (∑ v : ι → Fin N, if ¬ E v J then rhoCorrWeight ρ w v J else 0) =
        ∑ v : ι → Fin N, rhoCorrWeight ρ w v J := fun J ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases h : E v J <;> simp [h]
  simp_rw [hinner]
  exact sum_rhoCorrWeight hN ρ w

private lemma rhoCorrProb_and_add_not {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w : ι → Fin N) (P Q : (ι → Fin N) → Finset ι → Prop) :
    rhoCorrProb ρ w (fun v J ↦ P v J ∧ Q v J) +
      rhoCorrProb ρ w (fun v J ↦ P v J ∧ ¬ Q v J) = rhoCorrProb ρ w P := by
  classical
  rw [rhoCorrProb_eq, rhoCorrProb_eq, rhoCorrProb_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by
    by_cases hP : P v J <;> by_cases hQ : Q v J <;> simp [hP, hQ]

theorem rhoCorrProb_or_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w : ι → Fin N)
    (P Q : (ι → Fin N) → Finset ι → Prop) :
    rhoCorrProb ρ w (fun v J ↦ P v J ∨ Q v J) ≤ rhoCorrProb ρ w P + rhoCorrProb ρ w Q := by
  classical
  rw [rhoCorrProb_eq, rhoCorrProb_eq, rhoCorrProb_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hnn := rhoCorrWeight_nonneg hρ0 hρ1 w v J
  by_cases hP : P v J <;> by_cases hQ : Q v J
  · simp [hP, hQ]; linarith
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

theorem nine_tenths_rpow_le_exp {x : ℝ} (hx : 0 ≤ x) :
    ((9 : ℝ) / 10) ^ (x / 2) ≤ Real.exp (-x / 20) := by
  have h1 : (9 : ℝ) / 10 ≤ Real.exp (-(1 : ℝ) / 10) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 10)]
  have h2 := Real.rpow_le_rpow (by norm_num) h1 (by linarith : 0 ≤ x / 2)
  rw [← Real.exp_mul] at h2
  convert h2 using 2; ring

theorem mul_exp_le_of_add_one {C a b : ℝ} (hgap : C ≤ 1 + (b - a)) :
    C * Real.exp a ≤ Real.exp b := by
  have h1 : C ≤ Real.exp (b - a) := hgap.trans (by linarith [Real.add_one_le_exp (b - a)])
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos a).le
  rwa [← Real.exp_add, sub_add_cancel] at h2

theorem lonely_term_le_half_exp {X ε r A C2 : ℝ} (hX : (10 ^ 8 : ℝ) ≤ X)
    (hε : Real.exp (-X / 10 ^ 7) < ε) (hA0 : 0 ≤ A) (hr : 0 ≤ r) (hr3 : r ≤ 15 / 7)
    (hC2 : (2 : ℝ) ^ r ≤ C2) (hAC2 : A * C2 ≤ 8) :
    A * (ε / 2) ^ (-r) * (Real.exp (-X / 10 ^ 5)) ^ ((1 : ℝ) / 7) ≤
      (1 / 2) * Real.exp (-X / 10 ^ 6) := by
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  have hε_pow : (ε / 2) ^ (-r) ≤ C2 * Real.exp (r / 10 ^ 7 * X) := by
    rw [Real.div_rpow hε_pos.le (by norm_num), div_eq_mul_inv, mul_comm]
    have h2pow : ((2 : ℝ) ^ (-r))⁻¹ ≤ C2 := by
      rw [← Real.rpow_neg (by norm_num), neg_neg]; exact hC2
    have hεpow : ε ^ (-r) ≤ Real.exp (r / 10 ^ 7 * X) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hε.le (by linarith : -r ≤ 0)
      rw [← Real.exp_mul] at h1
      convert h1 using 2; ring
    have hC2_nn : 0 ≤ C2 := le_trans (Real.rpow_nonneg (by norm_num) _) hC2
    exact mul_le_mul h2pow hεpow (Real.rpow_nonneg hε_pos.le _) hC2_nn
  have hη_pow : (Real.exp (-X / 10 ^ 5)) ^ ((1 : ℝ) / 7) = Real.exp (-X / (7 * 10 ^ 5)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hprod : A * (ε / 2) ^ (-r) * (Real.exp (-X / 10 ^ 5)) ^ ((1 : ℝ) / 7) ≤
      8 * Real.exp ((r / 10 ^ 7 - 1 / (7 * 10 ^ 5)) * X) := by
    rw [hη_pow]
    have h1 : A * (ε / 2) ^ (-r) ≤ 8 * Real.exp (r / 10 ^ 7 * X) := by
      calc A * (ε / 2) ^ (-r) ≤ A * (C2 * Real.exp (r / 10 ^ 7 * X)) :=
            mul_le_mul_of_nonneg_left hε_pow hA0
        _ = (A * C2) * Real.exp (r / 10 ^ 7 * X) := by ring
        _ ≤ 8 * Real.exp (r / 10 ^ 7 * X) := mul_le_mul_of_nonneg_right hAC2 (Real.exp_pos _).le
    calc _ ≤ (8 * Real.exp (r / 10 ^ 7 * X)) * Real.exp (-X / (7 * 10 ^ 5)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 8 * Real.exp ((r / 10 ^ 7 - 1 / (7 * 10 ^ 5)) * X) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h16 := mul_exp_le_of_add_one (C := 16)
    (a := (r / 10 ^ 7 - 1 / (7 * 10 ^ 5)) * X) (b := -X / 10 ^ 6) (by nlinarith)
  linarith

theorem card_compl_coe {k N M t : ℕ} (τ : Restriction k N M t) :
    Fintype.card (τ.Aᶜ : Finset (Fin k)) = k - t := by
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, τ.hA]

theorem card_compl_fun {k N M t : ℕ} (τ : Restriction k N M t) :
    Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_compl_coe]

private lemma restrictionInconsistency_nonneg {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (α : ℝ) :
    0 ≤ restrictionInconsistency f τ ρ α := by
  rw [restrictionInconsistency_eq, uniformAvg_eq']
  refine div_nonneg (Finset.sum_nonneg fun w _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs; exacts [rhoCorrProb_nonneg hρ0 hρ1 w _, le_rfl]

private def finsetBoolEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Finset ι ≃ (ι → Bool) where
  toFun S i := decide (i ∈ S)
  invFun b := Finset.univ.filter fun i ↦ b i = true
  left_inv S := by ext i; simp
  right_inv b := by funext i; cases hb : b i <;> simp [hb]

/-! ### 1. Corollary 24: Good Restrictions Are Excellent With High Probability -/

private lemma uniformProb_exists_le_sum {Ω ι : Type*} [Fintype Ω]
    (s : Finset ι) (Q : ι → Ω → Prop) :
    uniformProb (fun x ↦ ∃ i ∈ s, Q i x) ≤ ∑ i ∈ s, uniformProb (Q i) := by
  classical
  simp_rw [uniformProb_eq]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun x : Ω ↦ ∃ i ∈ s, Q i x) ⊆
      s.biUnion (fun i ↦ Finset.univ.filter (Q i)) := fun x hx ↦ by
    obtain ⟨_, i, hi, hQ⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hQ⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

private lemma restrictionDistProb_exists_le_sum {k N M t : ℕ} {ι : Type*}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (s : Finset ι)
    (P : ι → Restriction k N M t → Prop) :
    restrictionDistProb t f (fun τ ↦ ∃ i ∈ s, P i τ) ≤
      ∑ i ∈ s, restrictionDistProb t f (P i) := by
  simp_rw [restrictionDistProb_eq]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun A _ ↦
    uniformProb_exists_le_sum s (fun i x ↦ P i (mkRestriction f A.1
      (Finset.mem_powersetCard.mp A.2).2 x))

private lemma restrictionDistProb_mono {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    {P Q : Restriction k N M t → Prop} (h : ∀ τ, P τ → Q τ) :
    restrictionDistProb t f P ≤ restrictionDistProb t f Q := by
  classical
  simp_rw [restrictionDistProb_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) (Nat.cast_nonneg _)
  simp_rw [uniformProb_eq]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_))
    (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact h _ hx

private lemma restrictionDistProb_split {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (P Q : Restriction k N M t → Prop) :
    restrictionDistProb t f P =
      restrictionDistProb t f (fun τ ↦ P τ ∧ Q τ) +
        restrictionDistProb t f (fun τ ↦ P τ ∧ ¬ Q τ) := by
  classical
  simp_rw [restrictionDistProb_eq]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
  simp_rw [uniformProb_eq]; rw [← add_div]; congr 1
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin k → Fin N ↦
        P (mkRestriction f A.1 hA x) ∧ Q (mkRestriction f A.1 hA x))
      (Finset.univ.filter fun x : Fin k → Fin N ↦
        P (mkRestriction f A.1 hA x) ∧ ¬ Q (mkRestriction f A.1 hA x)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hunion :
      (Finset.univ.filter fun x : Fin k → Fin N ↦ P (mkRestriction f A.1 hA x)) =
      (Finset.univ.filter fun x : Fin k → Fin N ↦
        P (mkRestriction f A.1 hA x) ∧ Q (mkRestriction f A.1 hA x)) ∪
      (Finset.univ.filter fun x : Fin k → Fin N ↦
        P (mkRestriction f A.1 hA x) ∧ ¬ Q (mkRestriction f A.1 hA x)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

/-- General form of Corollary 24 for any intersection size `t ≤ k`:
`Pr[τ is good ∧ ¬ excellent] ≤ k^2 * (1 - t/k)^(α k) / (9/10)^(α k / 2)`. -/
theorem corollary24_general {k N M t : ℕ} (ht : t ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ} (hα : 0 ≤ α) :
    restrictionDistProb t f
        (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
      (k : ℝ) ^ 2 * (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) /
        ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) := by
  let pairs : Finset (ℕ × ℕ) := (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p ↦ p.1 < p.2
  let μ : ℝ := ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (by norm_num) _
  have himp : ∀ τ : Restriction k N M t,
      (IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) →
        ∃ p ∈ pairs, μ < restrictionInconsistency f τ ((p.1 : ℝ) / (p.2 : ℝ)) α := by
    intro τ ⟨hgood, hnot⟩
    rw [isExcellentRestriction_iff] at hnot; push Not at hnot
    obtain ⟨a, b, ha, hab, hbk, hgt⟩ := hnot hgood
    exact ⟨(a, b), by
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, hbk⟩⟩, hab⟩, hgt⟩
  have hle := (restrictionDistProb_mono f himp).trans
    (restrictionDistProb_exists_le_sum (t := t) f pairs
      (fun p τ ↦ μ < restrictionInconsistency f τ ((p.1 : ℝ) / (p.2 : ℝ)) α))
  have hterm : ∀ p ∈ pairs,
      restrictionDistProb t f
          (fun τ ↦ μ < restrictionInconsistency f τ ((p.1 : ℝ) / (p.2 : ℝ)) α) ≤
        (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ := fun p hp ↦ by
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    have hρ0 : (0 : ℝ) ≤ (p.1 : ℝ) / (p.2 : ℝ) := by positivity
    have hρ1 : (p.1 : ℝ) / (p.2 : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast (by omega : 0 < p.2))).mpr (by exact_mod_cast hp.2.le)
    exact (restrictionDistProb_le_div_of_expect t f
      (fun τ ↦ restrictionInconsistency_nonneg f τ hρ0 hρ1 α) hμ_pos).trans
      (div_le_div_of_nonneg_right (lemma26_general ht hN f hρ0 hρ1 hα) hμ_pos.le)
  have hcard_pairs : (pairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : pairs.card ≤ (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).card := Finset.card_filter_le _ _
    have h2 : (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).card = k ^ 2 := by
      rw [Finset.card_product, Nat.card_Icc]; simp [pow_two]
    exact_mod_cast h1.trans_eq h2
  have hfrac_nn : 0 ≤ (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ := by
    have hbase : 0 ≤ 1 - (t : ℝ) / (k : ℝ) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · linarith [(div_le_one (by exact_mod_cast hk : (0 : ℝ) < k)).mpr
          (show (t : ℝ) ≤ k from by exact_mod_cast ht)]
    exact div_nonneg (Real.rpow_nonneg hbase _) hμ_pos.le
  calc _ ≤ ∑ _p ∈ pairs, ((1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ) :=
        hle.trans (Finset.sum_le_sum hterm)
    _ = (pairs.card : ℝ) * ((1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * ((1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ) :=
        mul_le_mul_of_nonneg_right hcard_pairs hfrac_nn
    _ = (k : ℝ) ^ 2 * (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) / μ := by ring

/-- Exponential form of Corollary 24 for `t = k / 10` and all `k ≥ 20` (no divisibility needed):
`Pr[τ is good ∧ ¬ excellent] ≤ k^2 * exp(-α k / 60)`. -/
theorem corollary24_exp {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ} (hα : 0 ≤ α) :
    restrictionDistProb (k / 10) f
        (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
      (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) := by
  have ht : k / 10 ≤ k := Nat.div_le_self k 10
  have hgen := corollary24_general ht hN f (ε := ε) hα
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htk : (2 : ℝ) / 29 ≤ ((k / 10 : ℕ) : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hk_pos]
    exact_mod_cast (by omega : 2 * k ≤ (k / 10) * 29)
  have h1mt_le : 1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ) ≤ 27 / 29 := by linarith
  have h1mt_nn : 0 ≤ 1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ) := by
    linarith [(div_le_one hk_pos).mpr (by exact_mod_cast ht : ((k / 10 : ℕ) : ℝ) ≤ k)]
  have hratio :
      (1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) /
        ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) ≤ Real.exp (-α * (k : ℝ) / 60) := by
    have hsq : (1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) =
        ((1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ)) ^ 2) ^ (α * (k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mt_nn]; congr 1; ring
    rw [hsq, ← Real.div_rpow (sq_nonneg _) (by norm_num)]
    have hbase_le : (1 - ((k / 10 : ℕ) : ℝ) / (k : ℝ)) ^ 2 / ((9 : ℝ) / 10) ≤
        Real.exp (-(1 : ℝ) / 30) := by
      have hsq_le := sq_le_sq' (by linarith) h1mt_le
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 30)]
    have hpow := Real.rpow_le_rpow (by positivity) hbase_le (by positivity : 0 ≤ α * (k : ℝ) / 2)
    rw [← Real.exp_mul] at hpow
    convert hpow using 2; ring
  rw [mul_div_assoc] at hgen
  exact hgen.trans (mul_le_mul_of_nonneg_left hratio (sq_nonneg _))

/-- Explicit-threshold form of Corollary 24 (without existential `δ`):
whenever `20 ≤ k`, `2 * k^2 ≤ exp(α k / 120)`, and `exp(-α k / 360) < ε = alphaV (k / 10) f`,
both the exponential bound `≤ exp(-α k / 120)` and the `(1 - ε^2)` excellence fraction hold. -/
theorem corollary24_of_bound {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hε_eq : alphaV (k / 10) f = ε)
    (hk_exp : 2 * (k : ℝ) ^ 2 ≤ Real.exp (α * (k : ℝ) / 120))
    (hε : Real.exp (-α * (k : ℝ) / 360) < ε) :
    restrictionDistProb (k / 10) f
        (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
      Real.exp (-α * (k : ℝ) / 120) ∧
    (1 - ε ^ 2) * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ≤
      restrictionDistProb (k / 10) f (IsExcellentRestriction f ε α) := by
  have hexp_bad :
      restrictionDistProb (k / 10) f
          (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
        (1 / 2) * Real.exp (-α * (k : ℝ) / 120) := by
    have h1 := corollary24_exp hk hN f (ε := ε) hα.le
    have hmul := mul_le_mul_of_nonneg_right hk_exp (Real.exp_pos (-α * (k : ℝ) / 60)).le
    have hcomb : Real.exp (α * (k : ℝ) / 120) * Real.exp (-α * (k : ℝ) / 60) =
        Real.exp (-α * (k : ℝ) / 120) := by rw [← Real.exp_add]; congr 1; ring
    rw [hcomb] at hmul; linarith
  refine ⟨hexp_bad.trans (by linarith [Real.exp_pos (-α * (k : ℝ) / 120)]), ?_⟩
  have hgood_ge := restrictionDistProb_good_ge (Nat.div_le_self k 10) hN f hε_eq
  have hε3 : Real.exp (-α * (k : ℝ) / 120) ≤ ε ^ 3 := by
    have hpow : (Real.exp (-α * (k : ℝ) / 360)) ^ 3 = Real.exp (-α * (k : ℝ) / 120) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [← hpow]; exact pow_le_pow_left₀ (Real.exp_pos _).le hε.le 3
  have hbad_le :
      restrictionDistProb (k / 10) f
          (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
        ε ^ 2 * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) := by
    calc _ ≤ (1 / 2) * Real.exp (-α * (k : ℝ) / 120) := hexp_bad
      _ ≤ (1 / 2) * ε ^ 3 := by linarith
      _ = ε ^ 2 * (ε / 2) := by ring
      _ ≤ ε ^ 2 * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) :=
          mul_le_mul_of_nonneg_left hgood_ge (sq_nonneg ε)
  have hsplit := restrictionDistProb_split (t := k / 10) f
    (IsGoodRestriction f ε) (IsExcellentRestriction f ε α)
  have heq_exc :
      restrictionDistProb (k / 10) f
          (fun τ ↦ IsGoodRestriction f ε τ ∧ IsExcellentRestriction f ε α τ) =
        restrictionDistProb (k / 10) f (IsExcellentRestriction f ε α) :=
    le_antisymm (restrictionDistProb_mono f fun _ h ↦ h.2)
      (restrictionDistProb_mono f fun τ h ↦ ⟨((isExcellentRestriction_iff f ε α τ).mp h).1, h⟩)
  rw [heq_exc] at hsplit; linarith

/-- Corollary 24: there exists `δ > 0` such that for every `α > 0`, for sufficiently large `k`,
if `ε = alphaV (k / 10) f > exp(-δ * α * k)`, then the bad-good probability is at most
`exp(-α * k / 120)` and at least a `(1 - ε^2)` fraction of good restrictions are excellent. -/
theorem corollary24 :
    ∃ δ > 0, ∀ α > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < N →
      ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
        let ε := alphaV (k / 10) f
        Real.exp (-δ * α * (k : ℝ)) < ε →
        restrictionDistProb (k / 10) f
            (fun τ ↦ IsGoodRestriction f ε τ ∧ ¬ IsExcellentRestriction f ε α τ) ≤
          Real.exp (-α * (k : ℝ) / 120) ∧
        (1 - ε ^ 2) * restrictionDistProb (k / 10) f (IsGoodRestriction f ε) ≤
          restrictionDistProb (k / 10) f (IsExcellentRestriction f ε α) := by
  refine ⟨1 / 360, by norm_num, fun α hα ↦ ?_⟩
  refine ⟨max 20 (Nat.ceil (12 * (120 : ℝ) ^ 3 / α ^ 3)), fun k hk N M hN f hε ↦ ?_⟩
  have hk20 : 20 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ceil : 12 * (120 : ℝ) ^ 3 / α ^ 3 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have hk_exp : 2 * (k : ℝ) ^ 2 ≤ Real.exp (α * (k : ℝ) / 120) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * (k : ℝ) / 120) 4
    have hterm3 : (α * (k : ℝ) / 120) ^ 3 / 6 ≤
        ∑ i ∈ Finset.range 4, (α * (k : ℝ) / 120) ^ i / (i.factorial : ℝ) := by
      simpa [Nat.factorial] using Finset.single_le_sum
        (f := fun i ↦ (α * (k : ℝ) / 120) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (by decide : 3 ∈ Finset.range 4)
    have hpoly : 2 * (k : ℝ) ^ 2 ≤ (α * (k : ℝ) / 120) ^ 3 / 6 := by
      have h1 := (div_le_iff₀ (pow_pos hα 3)).mp hk_ceil
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (k : ℝ))
      have h3 : (α * (k : ℝ) / 120) ^ 3 / 6 = ((k : ℝ) * α ^ 3) * (k : ℝ) ^ 2 / (6 * 120 ^ 3) := by
        ring
      rw [h3, le_div_iff₀ (by norm_num)]; linarith
    exact hpoly.trans (hterm3.trans hsum)
  exact corollary24_of_bound hk20 hN f hα rfl hk_exp (by convert hε using 2; ring)

/-! ### 2. Coordinate Factorization, Local Averaging Proportionality,
  and 3-Step Marginal Identity -/

private def coordWeight (N : ℕ) (ρ : ℝ) (a b : Fin N) (mem : Bool) : ℝ :=
  if mem then (if b = a then ρ else 0) else (1 - ρ) / (N : ℝ)

private def coordKernel (N : ℕ) (ρ : ℝ) (a b : Fin N) : ℝ :=
  (if b = a then ρ else 0) + (1 - ρ) / (N : ℝ)

private lemma rhoCorrWeight_eq_prod_coordWeight {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (y x : ι → Fin N) (J : Finset ι) :
    rhoCorrWeight ρ y x J = ∏ i : ι, coordWeight N ρ (y i) (x i) (decide (i ∈ J)) := by
  rw [rhoCorrWeight_eq]
  split_ifs with h
  · rw [← Finset.union_compl J, Finset.prod_union disjoint_compl_right]
    have h1 : (∏ i ∈ J, coordWeight N ρ (y i) (x i) (decide (i ∈ J))) = ρ ^ J.card := by
      have hc : ∀ i ∈ J, coordWeight N ρ (y i) (x i) (decide (i ∈ J)) = ρ := fun i hi ↦ by
        simp [coordWeight, hi, h i hi]
      rw [Finset.prod_congr rfl hc, Finset.prod_const]
    have h2 : (∏ i ∈ Jᶜ, coordWeight N ρ (y i) (x i) (decide (i ∈ J))) =
        ((1 - ρ) / (N : ℝ)) ^ (Fintype.card ι - J.card) := by
      have hc : ∀ i ∈ Jᶜ, coordWeight N ρ (y i) (x i) (decide (i ∈ J)) = (1 - ρ) / (N : ℝ) :=
        fun i hi ↦ by simp [coordWeight, Finset.mem_compl.mp hi]
      rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_compl]
    rw [h1, h2, div_pow, mul_div_assoc]
  · push Not at h
    obtain ⟨i₀, hi₀J, hne⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [coordWeight, hi₀J, hne])).symm

private lemma sum_rhoCorrWeight_mem_eq_prop {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (w v : ι → Fin N) (i : ι) :
    (ρ + (1 - ρ) / (N : ℝ)) *
        (∑ J : Finset ι, if i ∈ J then rhoCorrWeight ρ w v J else 0) =
      ρ * (if v i = w i then ∑ J : Finset ι, rhoCorrWeight ρ w v J else 0) := by
  by_cases hvi : v i = w i
  · simp only [hvi, ↓reduceIte]
    let S_in := Finset.univ.filter fun J : Finset ι ↦ i ∈ J
    let S_out := Finset.univ.filter fun J : Finset ι ↦ i ∉ J
    have hsplit : (∑ J : Finset ι, rhoCorrWeight ρ w v J) =
        (∑ J ∈ S_in, rhoCorrWeight ρ w v J) + (∑ J ∈ S_out, rhoCorrWeight ρ w v J) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset ι ↦ i ∈ J) _).symm
    have hbij : ((1 - ρ) / (N : ℝ)) * (∑ J ∈ S_in, rhoCorrWeight ρ w v J) =
        ρ * (∑ J ∈ S_out, rhoCorrWeight ρ w v J) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun J _ ↦ J.erase i) (fun _ _ ↦ by simp [S_out]) ?_ ?_ ?_
      · intro J₁ hJ₁ J₂ hJ₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, heq]
      · intro J hJ
        exact ⟨insert i J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i J⟩,
          Finset.erase_insert (Finset.mem_filter.mp hJ).2⟩
      · intro J hJ
        have hiJ : i ∈ J := (Finset.mem_filter.mp hJ).2
        have hcard_pos : 0 < J.card := Finset.card_pos.mpr ⟨i, hiJ⟩
        have hcard_le : J.card ≤ Fintype.card ι := Finset.card_le_univ J
        have hcard_erase : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hiJ
        have hall_iff : (∀ j ∈ J, v j = w j) ↔ (∀ j ∈ J.erase i, v j = w j) := by
          refine ⟨fun h j hj ↦ h j (Finset.mem_of_mem_erase hj), fun h j hj ↦ ?_⟩
          by_cases hji : j = i
          · rwa [hji]
          · exact h j (Finset.mem_erase.mpr ⟨hji, hj⟩)
        rw [rhoCorrWeight_eq, rhoCorrWeight_eq]
        split_ifs with h1 h2 h3
        · have hpow1 : ρ ^ J.card = ρ * ρ ^ (J.erase i).card := by
            rw [hcard_erase, ← pow_succ', Nat.sub_add_cancel hcard_pos]
          have hsub : Fintype.card ι - (J.erase i).card = (Fintype.card ι - J.card) + 1 := by omega
          rw [hpow1, hsub, pow_succ', pow_succ']
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          have hNpow0 : (N : ℝ) ^ (Fintype.card ι - J.card) ≠ 0 := by positivity
          field_simp [hN0, hNpow0]
        · exact absurd (hall_iff.mp h1) h2
        · exact absurd (hall_iff.mpr h3) h1
        · simp
    rw [← Finset.sum_filter, hsplit, add_mul, hbij, mul_add]
  · simp only [hvi, ↓reduceIte, mul_zero]
    have hzero : (∑ J : Finset ι, if i ∈ J then rhoCorrWeight ρ w v J else 0) = 0 := by
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      split_ifs with hiJ
      · rw [rhoCorrWeight_eq]
        split_ifs with hall
        · exact absurd (hall i hiJ) hvi
        · rfl
      · rfl
    rw [hzero, mul_zero]

theorem localAvg_mem_weight_prop {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) (ρ : ℝ) (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N) (i : ι) (β : Fin M) :
    (ρ + (1 - ρ) / (N : ℝ)) *
        (∑ J : Finset ι, ∑ v : ι → Fin N,
          if i ∈ J ∧ v ∈ V ∧ h v i = β then rhoCorrWeight ρ w v J else 0) =
      ρ * (∑ J : Finset ι, ∑ v : ι → Fin N,
        if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight ρ w v J else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Finset ι))),
      Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ V ∧ h v i = β
  · have h1 : (∑ J : Finset ι, if i ∈ J ∧ v ∈ V ∧ h v i = β then rhoCorrWeight ρ w v J else 0) =
        ∑ J : Finset ι, if i ∈ J then rhoCorrWeight ρ w v J else 0 :=
      Finset.sum_congr rfl fun J _ ↦ by simp [hv.1, hv.2]
    have h2 : (∑ J : Finset ι,
        if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight ρ w v J else 0) =
        if v i = w i then ∑ J : Finset ι, rhoCorrWeight ρ w v J else 0 := by
      by_cases hvi : v i = w i <;> simp [hv.1, hv.2, hvi]
    rw [h1, h2]
    exact sum_rhoCorrWeight_mem_eq_prop hN ρ w v i
  · have h1 : (∑ J : Finset ι,
        if i ∈ J ∧ v ∈ V ∧ h v i = β then rhoCorrWeight ρ w v J else 0) = 0 := by
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      split_ifs with hc
      · exact absurd ⟨hc.2.1, hc.2.2⟩ hv
      · rfl
    have h2 : (∑ J : Finset ι,
        if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight ρ w v J else 0) = 0 := by
      refine Finset.sum_eq_zero fun J _ ↦ ?_
      split_ifs with hc
      · exact absurd ⟨hc.1, hc.2.2⟩ hv
      · rfl
    rw [h1, h2, mul_zero, mul_zero]

theorem sum_rhoCorrProb_eq_val {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (ρ : ℝ) (V : Finset (ι → Fin N)) (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N) (i : ι) :
    (∑ β : Fin M, rhoCorrProb ρ w (fun v J ↦ i ∈ J ∧ v ∈ V ∧ h v i = β)) =
      rhoCorrProb ρ w (fun v J ↦ i ∈ J ∧ v ∈ V) := by
  classical
  simp_rw [rhoCorrProb_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : i ∈ J ∧ v ∈ V
  · simp [hv.1, hv.2]
  · simp [hv, show ∀ β : Fin M, ¬ (i ∈ J ∧ v ∈ V ∧ h v i = β) from fun _ hc ↦ hv ⟨hc.1, hc.2.1⟩]

theorem sum_mul_le_half_of_max_ne {α : Type*} [Fintype α]
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) (hp_max : ∀ a, p a ≤ p a₁) (hq_max : ∀ a, q a ≤ q a₂) :
    ∑ a : α, p a * q a ≤ (∑ a : α, p a) * (∑ a : α, q a) / 2 := by
  classical
  set P := ∑ a : α, p a
  set Q := ∑ a : α, q a
  by_cases hp1 : p a₁ ≤ P / 2
  · calc ∑ a : α, p a * q a
        ≤ ∑ a : α, (P / 2) * q a := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right ((hp_max a).trans hp1) (hq a)
      _ = P * Q / 2 := by rw [← Finset.mul_sum]; ring
  · push Not at hp1
    by_cases hq2 : q a₂ ≤ Q / 2
    · calc ∑ a : α, p a * q a
          ≤ ∑ a : α, p a * (Q / 2) := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left ((hq_max a).trans hq2) (hp a)
        _ = P * Q / 2 := by rw [← Finset.sum_mul]; ring
    · push Not at hq2
      have hq1 : q a₁ ≤ Q - q a₂ := by
        have hpair := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({a₁, a₂} : Finset α)) (fun a _ _ ↦ hq a)
        rw [Finset.sum_pair hne] at hpair; linarith
      have hrest : ∑ a ∈ Finset.univ.erase a₁, p a = P - p a₁ := by
        linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ a₁)]
      have hsplit := (Finset.add_sum_erase Finset.univ (fun a ↦ p a * q a)
        (Finset.mem_univ a₁)).symm
      have hbound2 : ∑ a ∈ Finset.univ.erase a₁, p a * q a ≤ (P - p a₁) * q a₂ := by
        calc _ ≤ ∑ a ∈ Finset.univ.erase a₁, p a * q a₂ :=
              Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hq_max a) (hp a)
          _ = (P - p a₁) * q a₂ := by rw [← Finset.sum_mul, hrest]
      have hbound1 := mul_le_mul_of_nonneg_left hq1 (hp a₁)
      have hprod : 0 ≤ (p a₁ - P / 2) * (q a₂ - Q / 2) := mul_nonneg (by linarith) (by linarith)
      nlinarith

private lemma sum_coordWeight_bool (N : ℕ) (ρ : ℝ) (a b : Fin N) :
    ∑ m : Bool, coordWeight N ρ a b m = coordKernel N ρ a b := by
  simp [coordWeight, coordKernel]

private lemma sum_coordKernel_mul {N : ℕ} (hN : 0 < N) (ρ₁ ρ₂ : ℝ) (a b : Fin N) :
    ∑ c : Fin N, coordKernel N ρ₁ a c * coordKernel N ρ₂ c b = coordKernel N (ρ₁ * ρ₂) a b := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  simp only [coordKernel]
  have hexpand : ∀ c : Fin N,
      ((if c = a then ρ₁ else 0) + (1 - ρ₁) / (N : ℝ)) *
        ((if b = c then ρ₂ else 0) + (1 - ρ₂) / (N : ℝ)) =
      (if c = a then (if b = c then ρ₁ * ρ₂ else 0) else 0) +
      (if c = a then ρ₁ * ((1 - ρ₂) / (N : ℝ)) else 0) +
      (if c = b then ((1 - ρ₁) / (N : ℝ)) * ρ₂ else 0) +
      ((1 - ρ₁) / (N : ℝ)) * ((1 - ρ₂) / (N : ℝ)) := fun c ↦ by
    by_cases hca : c = a <;> by_cases hcb : c = b
    · subst hca hcb; simp only [↓reduceIte]; ring
    · subst hca; simp only [↓reduceIte, hcb, Ne.symm hcb]; ring
    · subst hcb; simp only [↓reduceIte, hca]; ring
    · simp only [↓reduceIte, hca, hcb, Ne.symm hcb]; ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN0]; ring

private lemma three_step_one_coord {N : ℕ} (hN : 0 < N) (ρ₀ ρ₁ ρ₂ : ℝ) (a b : Fin N) (m : Bool) :
    (∑ p : Fin N × Fin N × Bool × Bool × Bool,
      if (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) = m then
        coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 *
          coordWeight N ρ₁ p.1 a p.2.2.2.1 *
          coordWeight N ρ₂ p.2.1 b p.2.2.2.2
      else 0) = coordWeight N (ρ₀ * ρ₁ * ρ₂) a b m := by
  have htrue :
      (∑ p : Fin N × Fin N × Bool × Bool × Bool,
        if (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) = true then
          coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 *
            coordWeight N ρ₁ p.1 a p.2.2.2.1 *
            coordWeight N ρ₂ p.2.1 b p.2.2.2.2
        else 0) = if b = a then ρ₀ * ρ₁ * ρ₂ else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, add_zero]
    have hinner : ∀ c : Fin N,
        (∑ d : Fin N,
          coordWeight N ρ₀ c d true * coordWeight N ρ₁ c a true * coordWeight N ρ₂ d b true) =
          if c = a then (if b = a then ρ₀ * ρ₁ * ρ₂ else 0) else 0 := fun c ↦ by
      simp only [coordWeight, ↓reduceIte]
      by_cases hca : c = a
      · subst hca; simp only [↓reduceIte]
        have hstep : ∀ d : Fin N,
            (if d = c then ρ₀ else 0) * ρ₁ * (if b = d then ρ₂ else 0) =
              if d = c then (if b = c then ρ₀ * ρ₁ * ρ₂ else 0) else 0 := fun d ↦ by
          by_cases hdc : d = c <;> by_cases hbc : b = c <;> simp [hdc, hbc]
        simp_rw [hstep]; simp
      · simp only [hca, ↓reduceIte]
        exact Finset.sum_eq_zero fun d _ ↦ by simp [Ne.symm hca]
    simp_rw [hinner]; simp
  cases m
  · have htot :
        (∑ p : Fin N × Fin N × Bool × Bool × Bool,
          coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 *
            coordWeight N ρ₁ p.1 a p.2.2.2.1 *
            coordWeight N ρ₂ p.2.1 b p.2.2.2.2) = coordKernel N (ρ₀ * ρ₁ * ρ₂) a b := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hfactor : ∀ c d : Fin N,
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
            coordWeight N ρ₀ c d b₀ * coordWeight N ρ₁ c a b₁ * coordWeight N ρ₂ d b b₂) =
            coordKernel N ρ₀ c d * coordKernel N ρ₁ c a * coordKernel N ρ₂ d b := fun c d ↦ by
        simp_rw [← Finset.mul_sum, sum_coordWeight_bool, ← Finset.sum_mul,
          ← Finset.mul_sum, sum_coordWeight_bool, ← Finset.sum_mul, sum_coordWeight_bool]
      simp_rw [hfactor]
      have hstep1 : ∀ c : Fin N,
          (∑ d : Fin N, coordKernel N ρ₀ c d * coordKernel N ρ₁ c a * coordKernel N ρ₂ d b) =
            coordKernel N ρ₁ a c * coordKernel N (ρ₀ * ρ₂) c b := fun c ↦ by
        have hcomm : coordKernel N ρ₁ c a = coordKernel N ρ₁ a c := by
          simp only [coordKernel, eq_comm]
        rw [hcomm, ← sum_coordKernel_mul hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
      simp_rw [hstep1]; rw [sum_coordKernel_mul hN, show ρ₁ * (ρ₀ * ρ₂) = ρ₀ * ρ₁ * ρ₂ by ring]
    have hsplit_bool :
        (∑ p : Fin N × Fin N × Bool × Bool × Bool,
          if (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) = true then
            coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 * coordWeight N ρ₁ p.1 a p.2.2.2.1 *
              coordWeight N ρ₂ p.2.1 b p.2.2.2.2 else 0) +
        (∑ p : Fin N × Fin N × Bool × Bool × Bool,
          if (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) = false then
            coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 * coordWeight N ρ₁ p.1 a p.2.2.2.1 *
              coordWeight N ρ₂ p.2.1 b p.2.2.2.2 else 0) =
        ∑ p : Fin N × Fin N × Bool × Bool × Bool,
          coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 * coordWeight N ρ₁ p.1 a p.2.2.2.1 *
            coordWeight N ρ₂ p.2.1 b p.2.2.2.2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by
        cases (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) <;> simp
    rw [htrue, htot] at hsplit_bool
    simp only [coordKernel, coordWeight, Bool.false_eq_true, ↓reduceIte] at hsplit_bool ⊢
    linarith
  · simpa [coordWeight] using htrue

private lemma three_step_corr_marginal_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ₀ ρ₁ ρ₂ : ℝ) (w' v' : ι → Fin N) (Jt : Finset ι) :
    (∑ w : ι → Fin N, ∑ J : Finset ι, ∑ v : ι → Fin N, ∑ J' : Finset ι, ∑ J'' : Finset ι,
      if J ∩ J' ∩ J'' = Jt then
        rhoCorrWeight ρ₀ w v J * rhoCorrWeight ρ₁ w w' J' * rhoCorrWeight ρ₂ v v' J''
      else 0) = rhoCorrWeight (ρ₀ * ρ₁ * ρ₂) w' v' Jt := by
  let eSet := finsetBoolEquiv ι
  let eProd :
      ((ι → Fin N) × (ι → Fin N) × Finset ι × Finset ι × Finset ι) ≃
      (ι → Fin N × Fin N × Bool × Bool × Bool) :=
    { toFun := fun x i ↦ (x.1 i, x.2.1 i, eSet x.2.2.1 i, eSet x.2.2.2.1 i, eSet x.2.2.2.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2.1, eSet.symm (fun i ↦ (f i).2.2.1),
         eSet.symm (fun i ↦ (f i).2.2.2.1), eSet.symm (fun i ↦ (f i).2.2.2.2))
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ by simp only [Equiv.symm_apply_apply]
      right_inv := fun f ↦ by funext i; simp only [Equiv.apply_symm_apply] }
  have hlhs_prod :
      (∑ w : ι → Fin N, ∑ J : Finset ι, ∑ v : ι → Fin N, ∑ J' : Finset ι, ∑ J'' : Finset ι,
        if J ∩ J' ∩ J'' = Jt then
          rhoCorrWeight ρ₀ w v J * rhoCorrWeight ρ₁ w w' J' * rhoCorrWeight ρ₂ v v' J''
        else 0) =
      ∑ x : (ι → Fin N) × (ι → Fin N) × Finset ι × Finset ι × Finset ι,
        if x.2.2.1 ∩ x.2.2.2.1 ∩ x.2.2.2.2 = Jt then
          rhoCorrWeight ρ₀ x.1 x.2.1 x.2.2.1 * rhoCorrWeight ρ₁ x.1 w' x.2.2.2.1 *
            rhoCorrWeight ρ₂ x.2.1 v' x.2.2.2.2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    symm
    exact Fintype.sum_prod_type _
  rw [hlhs_prod]
  let g : ι → (Fin N × Fin N × Bool × Bool × Bool) → ℝ := fun i p ↦
    if (p.2.2.1 && p.2.2.2.1 && p.2.2.2.2) = decide (i ∈ Jt) then
      coordWeight N ρ₀ p.1 p.2.1 p.2.2.1 * coordWeight N ρ₁ p.1 (w' i) p.2.2.2.1 *
        coordWeight N ρ₂ p.2.1 (v' i) p.2.2.2.2 else 0
  have heq_equiv :
      (∑ x : (ι → Fin N) × (ι → Fin N) × Finset ι × Finset ι × Finset ι,
        if x.2.2.1 ∩ x.2.2.2.1 ∩ x.2.2.2.2 = Jt then
          rhoCorrWeight ρ₀ x.1 x.2.1 x.2.2.1 * rhoCorrWeight ρ₁ x.1 w' x.2.2.2.1 *
            rhoCorrWeight ρ₂ x.2.1 v' x.2.2.2.2 else 0) =
      ∑ f : ι → Fin N × Fin N × Bool × Bool × Bool, ∏ i : ι, g i (f i) := by
    refine Fintype.sum_equiv eProd _ _ fun ⟨w, v, J, J', J''⟩ ↦ ?_
    have hinter_iff : (J ∩ J' ∩ J'' = Jt) ↔
        ∀ i : ι, (decide (i ∈ J) && decide (i ∈ J') && decide (i ∈ J'')) = decide (i ∈ Jt) := by
      constructor
      · intro h i; rw [← h]
        by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ J' <;> by_cases h3 : i ∈ J'' <;> simp [h1, h2, h3]
      · intro h; ext i; have hi := h i
        by_cases h1 : i ∈ J <;> by_cases h2 : i ∈ J' <;> by_cases h3 : i ∈ J'' <;>
          by_cases h4 : i ∈ Jt <;> simp [h1, h2, h3, h4] at hi ⊢
    by_cases h : J ∩ J' ∩ J'' = Jt
    · have hall := hinter_iff.mp h
      simp only [h, ↓reduceIte, rhoCorrWeight_eq_prod_coordWeight, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [g, eProd, eSet, finsetBoolEquiv, hall i]
    · simp only [h, ↓reduceIte]
      have hnot : ¬ ∀ i : ι,
          (decide (i ∈ J) && decide (i ∈ J') && decide (i ∈ J'')) = decide (i ∈ Jt) :=
        fun hall ↦ h (hinter_iff.mpr hall)
      push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by simp [g, eProd, eSet, finsetBoolEquiv, hi₀])).symm
  rw [heq_equiv, ← Fintype.prod_sum g, rhoCorrWeight_eq_prod_coordWeight]
  exact Finset.prod_congr rfl fun i _ ↦ three_step_one_coord hN ρ₀ ρ₁ ρ₂ (w' i) (v' i)
    (decide (i ∈ Jt))

/-- 3-Step Correlation Marginal Identity (Section 3.3, Lemma 28):
when `w` is uniform, `(v, J) ~ N_{ρ₀}(w)`, `(w', J') ~ N_{ρ₁}(w)`, `(v', J'') ~ N_{ρ₂}(v)`,
and `Jt = J ∩ J' ∩ J''`, the marginal distribution of `(w', v', Jt)` has `w'` uniform and
`(v', Jt) ~ N_{ρ₀ * ρ₁ * ρ₂}(w')`. -/
theorem three_step_corr_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    (ρ₀ ρ₁ ρ₂ : ℝ) (φ : (ι → Fin N) → (ι → Fin N) → Finset ι → ℝ) :
    uniformAvg (fun w : ι → Fin N ↦
      rhoCorrExpect ρ₀ w fun v J ↦
        rhoCorrExpect ρ₁ w fun w' J' ↦
          rhoCorrExpect ρ₂ v fun v' J'' ↦ φ w' v' (J ∩ J' ∩ J'')) =
    uniformAvg (fun w' : ι → Fin N ↦
      rhoCorrExpect (ρ₀ * ρ₁ * ρ₂) w' fun v' Jt ↦ φ w' v' Jt) := by
  simp_rw [uniformAvg_eq', rhoCorrExpect_eq]
  congr 1
  let Ω₁ := (ι → Fin N) × Finset ι × (ι → Fin N) × Finset ι × (ι → Fin N) ×
    Finset ι × (ι → Fin N) × Finset ι
  let Ω₂ := (ι → Fin N) × Finset ι × (ι → Fin N) × (ι → Fin N) × Finset ι ×
    (ι → Fin N) × Finset ι × Finset ι
  let perm : Ω₁ ≃ Ω₂ :=
    { toFun := fun ⟨w, J, v, J', w', J'', v', Jt⟩ ↦ (w', Jt, v', w, J, v, J', J'')
      invFun := fun ⟨w', Jt, v', w, J, v, J', J''⟩ ↦ (w, J, v, J', w', J'', v', Jt)
      left_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl }
  have hlhs :
      (∑ w : ι → Fin N, ∑ J : Finset ι, ∑ v : ι → Fin N,
        rhoCorrWeight ρ₀ w v J *
          (∑ J' : Finset ι, ∑ w' : ι → Fin N,
            rhoCorrWeight ρ₁ w w' J' *
              (∑ J'' : Finset ι, ∑ v' : ι → Fin N,
                rhoCorrWeight ρ₂ v v' J'' * φ w' v' (J ∩ J' ∩ J'')))) =
      ∑ p : Ω₁,
        if p.2.1 ∩ p.2.2.2.1 ∩ p.2.2.2.2.2.1 = p.2.2.2.2.2.2.2 then
          rhoCorrWeight ρ₀ p.1 p.2.2.1 p.2.1 * rhoCorrWeight ρ₁ p.1 p.2.2.2.2.1 p.2.2.2.1 *
            rhoCorrWeight ρ₂ p.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.1 *
            φ p.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2 else 0 := by
    simp only [Ω₁, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun J _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun J'' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v' _ ↦ by simp [mul_assoc]
  have hrhs :
      (∑ q : Ω₂,
        if q.2.2.2.2.1 ∩ q.2.2.2.2.2.2.1 ∩ q.2.2.2.2.2.2.2 = q.2.1 then
          rhoCorrWeight ρ₀ q.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.1 *
            rhoCorrWeight ρ₁ q.2.2.2.1 q.1 q.2.2.2.2.2.2.1 *
            rhoCorrWeight ρ₂ q.2.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.2 *
            φ q.1 q.2.2.1 q.2.1 else 0) =
      ∑ w' : ι → Fin N, ∑ Jt : Finset ι, ∑ v' : ι → Fin N,
        rhoCorrWeight (ρ₀ * ρ₁ * ρ₂) w' v' Jt * φ w' v' Jt := by
    simp only [Ω₂, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w' _ ↦ Finset.sum_congr rfl fun Jt _ ↦
      Finset.sum_congr rfl fun v' _ ↦ ?_
    rw [← three_step_corr_marginal_pointwise hN ρ₀ ρ₁ ρ₂ w' v' Jt]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hlhs, ← hrhs]
  exact Fintype.sum_equiv perm _ _ fun ⟨_, _, _, _, _, _, _, _⟩ ↦ rfl

/-! ### Helper Abstraction for Independent Pair Correlation (Lemma 28) -/

/-- Expectation of `φ w' J' v' J''` over independent `ρ`-correlated samples
`(w', J') ~ N_ρ(w)` and `(v', J'') ~ N_ρ(v)`. -/
def pairCorrExpect {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N)
    (φ : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ) : ℝ :=
  ∑ J' : Finset ι, ∑ w' : ι → Fin N, ∑ J'' : Finset ι, ∑ v' : ι → Fin N,
    rhoCorrWeight ρ w w' J' * rhoCorrWeight ρ v v' J'' * φ w' J' v' J''

theorem pairCorrExpect_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N)
    (φ : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ) :
    pairCorrExpect ρ w v φ =
      ∑ J' : Finset ι, ∑ w' : ι → Fin N, ∑ J'' : Finset ι, ∑ v' : ι → Fin N,
        rhoCorrWeight ρ w w' J' * rhoCorrWeight ρ v v' J'' * φ w' J' v' J'' := by rfl

/-- Probability of an event `E w' J' v' J''` over independent `ρ`-correlated samples
`(w', J') ~ N_ρ(w)` and `(v', J'') ~ N_ρ(v)`. -/
def pairCorrProb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N)
    (E : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → Prop) : ℝ :=
  pairCorrExpect ρ w v (fun w' J' v' J'' ↦ cite (E w' J' v' J'') 1 0)

theorem pairCorrProb_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N)
    (E : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → Prop) :
    pairCorrProb ρ w v E =
      pairCorrExpect ρ w v (fun w' J' v' J'' ↦ cite (E w' J' v' J'') 1 0) := by rfl

theorem pairCorrExpect_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (w v : ι → Fin N)
    {φ ψ : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ}
    (h : ∀ w' J' v' J'', φ w' J' v' J'' ≤ ψ w' J' v' J'') :
    pairCorrExpect ρ w v φ ≤ pairCorrExpect ρ w v ψ :=
  Finset.sum_le_sum fun J' _ ↦ Finset.sum_le_sum fun w' _ ↦
    Finset.sum_le_sum fun J'' _ ↦ Finset.sum_le_sum fun v' _ ↦
      mul_le_mul_of_nonneg_left (h w' J' v' J'')
        (mul_nonneg (rhoCorrWeight_nonneg hρ0 hρ1 w w' J') (rhoCorrWeight_nonneg hρ0 hρ1 v v' J''))

theorem pairCorrExpect_mul_left {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N) (c : ℝ)
    (φ : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ) :
    c * pairCorrExpect ρ w v φ = pairCorrExpect ρ w v (fun w' J' v' J'' ↦ c * φ w' J' v' J'') := by
  simp only [pairCorrExpect_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem pairCorrExpect_add {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N)
    (φ ψ : (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ) :
    pairCorrExpect ρ w v φ + pairCorrExpect ρ w v ψ =
      pairCorrExpect ρ w v (fun w' J' v' J'' ↦ φ w' J' v' J'' + ψ w' J' v' J'') := by
  simp only [pairCorrExpect_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sum_pairCorrExpect {ι κ : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N) (s : Finset κ)
    (φ : κ → (ι → Fin N) → Finset ι → (ι → Fin N) → Finset ι → ℝ) :
    (∑ i ∈ s, pairCorrExpect ρ w v (φ i)) =
      pairCorrExpect ρ w v (fun w' J' v' J'' ↦ ∑ i ∈ s, φ i w' J' v' J'') := by
  simp only [pairCorrExpect_eq]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum s _ _).symm

theorem pairCorrProb_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (ρ : ℝ) (w v : ι → Fin N) (P Q : (ι → Fin N) → Finset ι → Prop) :
    rhoCorrProb ρ w P * rhoCorrProb ρ v Q =
      pairCorrProb ρ w v (fun w' J' v' J'' ↦ P w' J' ∧ Q v' J'') := by
  classical
  simp only [rhoCorrProb_eq, pairCorrProb_eq, pairCorrExpect_eq, cite_eq_ite, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J' _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J'' _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v' _ ↦ by
    by_cases hP : P w' J' <;> by_cases hQ : Q v' J'' <;> simp [hP, hQ]

theorem pairCorrProb_inter_marginal {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (w v : ι → Fin N) (P : Finset ι → Prop) :
    pairCorrProb ρ w v (fun _ J' _ J'' ↦ P (J' ∩ J'')) =
      rhoCorrProb (ρ * ρ) w (fun _ K ↦ P K) := by
  classical
  let eSet := finsetBoolEquiv ι
  let swt (r : ℝ) (S : Finset ι) : ℝ := r ^ S.card * (1 - r) ^ (Fintype.card ι - S.card)
  have hsum_wv :
      pairCorrProb ρ w v (fun _ J' _ J'' ↦ P (J' ∩ J'')) =
        ∑ p : Finset ι × Finset ι, if P (p.1 ∩ p.2) then swt ρ p.1 * swt ρ p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [pairCorrProb_eq, pairCorrExpect_eq, cite_eq_ite, swt]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J'' _ ↦ ?_
    by_cases hP : P (J' ∩ J'')
    · simp only [hP, ↓reduceIte, mul_one]
      have hfac :
          (∑ w' : ι → Fin N, ∑ v' : ι → Fin N, rhoCorrWeight ρ w w' J' * rhoCorrWeight ρ v v' J'') =
          (∑ w' : ι → Fin N, rhoCorrWeight ρ w w' J') *
            (∑ v' : ι → Fin N, rhoCorrWeight ρ v v' J'') := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfac, sum_rhoCorrWeight_x hN, sum_rhoCorrWeight_x hN]
    · simp [hP]
  have hpointwise : ∀ K : Finset ι,
      (∑ p : Finset ι × Finset ι, if p.1 ∩ p.2 = K then swt ρ p.1 * swt ρ p.2 else 0) =
        swt (ρ * ρ) K := by
    intro K
    let bwt (r : ℝ) (m : Bool) : ℝ := if m then r else 1 - r
    have hprod_wt : ∀ (r : ℝ) (S : Finset ι), swt r S = ∏ i : ι, bwt r (decide (i ∈ S)) :=
      fun r S ↦ by
        simp only [swt]; rw [← Finset.union_compl S, Finset.prod_union disjoint_compl_right]
        have h1 : (∏ i ∈ S, bwt r (decide (i ∈ S))) = r ^ S.card := by
          have hc : ∀ i ∈ S, bwt r (decide (i ∈ S)) = r := fun i hi ↦ by simp [bwt, hi]
          rw [Finset.prod_congr rfl hc, Finset.prod_const]
        have h2 : (∏ i ∈ Sᶜ, bwt r (decide (i ∈ S))) = (1 - r) ^ (Fintype.card ι - S.card) := by
          have hc : ∀ i ∈ Sᶜ, bwt r (decide (i ∈ S)) = 1 - r := fun i hi ↦ by
            simp [bwt, Finset.mem_compl.mp hi]
          rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_compl]
        rw [h1, h2]
    let ePair : (Finset ι × Finset ι) ≃ (ι → Bool × Bool) :=
      { toFun := fun p i ↦ (eSet p.1 i, eSet p.2 i)
        invFun := fun f ↦ (eSet.symm (fun i ↦ (f i).1), eSet.symm (fun i ↦ (f i).2))
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun f ↦ by funext i; simp }
    let g : ι → Bool × Bool → ℝ := fun i q ↦
      if (q.1 && q.2) = decide (i ∈ K) then bwt ρ q.1 * bwt ρ q.2 else 0
    have heq :
        (∑ p : Finset ι × Finset ι, if p.1 ∩ p.2 = K then swt ρ p.1 * swt ρ p.2 else 0) =
          ∑ f : ι → Bool × Bool, ∏ i : ι, g i (f i) := by
      refine Fintype.sum_equiv ePair _ _ fun ⟨J', J''⟩ ↦ ?_
      have hiff : (J' ∩ J'' = K) ↔
          ∀ i : ι, (decide (i ∈ J') && decide (i ∈ J'')) = decide (i ∈ K) := by
        constructor
        · intro h i; rw [← h]; by_cases h1 : i ∈ J' <;> by_cases h2 : i ∈ J'' <;> simp [h1, h2]
        · intro h; ext i; have hi := h i
          by_cases h1 : i ∈ J' <;> by_cases h2 : i ∈ J'' <;> by_cases h3 : i ∈ K <;>
            simp [h1, h2, h3] at hi ⊢
      by_cases h : J' ∩ J'' = K
      · have hall := hiff.mp h
        simp only [h, ↓reduceIte, hprod_wt, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [g, ePair, eSet, finsetBoolEquiv, hall i]
      · simp only [h, ↓reduceIte]
        have hnot : ¬ ∀ i : ι, (decide (i ∈ J') && decide (i ∈ J'')) = decide (i ∈ K) :=
          fun hall ↦ h (hiff.mpr hall)
        push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (by simp [g, ePair, eSet, finsetBoolEquiv, hi₀])).symm
    rw [heq, ← Fintype.prod_sum g, hprod_wt]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]
    by_cases hi : i ∈ K <;> simp [g, bwt, hi]; ring
  rw [hsum_wv, rhoCorrProb_eq, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Finset ι × Finset ι ↦ p.1 ∩ p.2) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  by_cases hPK : P K
  · simp only [hPK, ↓reduceIte]
    have hfilt :
        (∑ p ∈ Finset.univ.filter (fun p : Finset ι × Finset ι ↦ p.1 ∩ p.2 = K),
          if P (p.1 ∩ p.2) then swt ρ p.1 * swt ρ p.2 else 0) =
        ∑ p : Finset ι × Finset ι, if p.1 ∩ p.2 = K then swt ρ p.1 * swt ρ p.2 else 0 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1 ∩ p.2 = K <;> simp [h, hPK]
    rw [hfilt, hpointwise K]
    exact (sum_rhoCorrWeight_x hN (ρ * ρ) w K).symm
  · simp only [hPK, ↓reduceIte, Finset.sum_const_zero]
    exact Finset.sum_eq_zero fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2, hPK]

/-! ### 3. Lemma 27: `P_{3/4} h_τ` Is Close to `h_τ` on `V_τ` -/

private lemma lemma27_eq9 {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) [NeZero M] (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N) (i : ι)
    (hne : h w i ≠ localAvgOp (3 / 4) V h w i) :
    (1 / 2 : ℝ) * rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V) ≤
      rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V ∧ h w i ≠ h v i) := by
  classical
  let wt_eq : Fin M → ℝ := fun β ↦
    ∑ J : Finset ι, ∑ v : ι → Fin N,
      if v ∈ V ∧ v i = w i ∧ h v i = β then rhoCorrWeight (3 / 4) w v J else 0
  let wt_in : Fin M → ℝ := fun β ↦ rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V ∧ h v i = β)
  have hwt_eq_nn : ∀ β, 0 ≤ wt_eq β := fun β ↦
    Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun v _ ↦ by
      split_ifs; exacts [rhoCorrWeight_nonneg (ρ :=
        3 / 4) (by norm_num) (by norm_num) w v J, le_rfl]
  have hhalf_eq : wt_eq (h w i) ≤ (∑ β : Fin M, wt_eq β) / 2 :=
    weight_le_half_sum_of_ne_argmax hwt_eq_nn (by rwa [localAvgOp_eq] at hne)
  have hc_pos : (0 : ℝ) < (3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ) := by positivity
  have hprop : ∀ β, ((3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ)) * wt_in β = (3 / 4 : ℝ) * wt_eq β :=
    fun β ↦ by simp only [wt_in,
      rhoCorrProb_eq]; exact localAvg_mem_weight_prop hN (3 / 4) V h w i β
  have hhalf_in : wt_in (h w i) ≤ (∑ β : Fin M, wt_in β) / 2 := by
    have hsum_prop : ((3 / 4 : ℝ) + (1 - 3 / 4) / (N : ℝ)) * (∑ β : Fin M, wt_in β) =
        (3 / 4 : ℝ) * (∑ β : Fin M, wt_eq β) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ hprop β
    exact le_of_mul_le_mul_left (by rw [hprop (h w i)]; linarith) hc_pos
  rw [sum_rhoCorrProb_eq_val (3 / 4) V h w i] at hhalf_in
  have heq_part : wt_in (h w i) =
      rhoCorrProb (3 / 4) w (fun v J ↦ (i ∈ J ∧ v ∈ V) ∧ ¬ (h w i ≠ h v i)) := by
    simp only [wt_in, rhoCorrProb_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [not_not, eq_comm, and_assoc]
  have hsplit := rhoCorrProb_and_add_not (3 / 4) w (fun v J ↦ i ∈ J ∧
    v ∈ V) (fun v _ ↦ h w i ≠ h v i)
  have hne_part :
      rhoCorrProb (3 / 4) w (fun v J ↦ (i ∈ J ∧ v ∈ V) ∧ h w i ≠ h v i) =
        rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V ∧ h w i ≠ h v i) := by simp_rw [and_assoc]
  rw [hne_part, ← heq_part] at hsplit; linarith

private lemma lemma27_core_contradiction {ι : Type*} [Fintype ι] [DecidableEq ι] {N M : ℕ}
    (hN : 0 < N) [NeZero M] (V : Finset (ι → Fin N))
    (h : (ι → Fin N) → (ι → Fin M)) (w : ι → Fin N)
    {α η : ℝ} {k : ℕ} (hα : 0 < α) (hk : 0 < k) (hη : 0 < η)
    (hnotL : η < rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ V))
    (hnotB : rhoCorrProb (3 / 4) w
      (fun v J ↦ v ∈ V ∧ notApproxEqOn J (α * (k : ℝ)) (h w) (h v)) < η / 100)
    (hexp : Real.exp (-α * (k : ℝ) / 10) ≤ η / 3) :
    ¬ notApproxEq (12 * α * (k : ℝ)) (h w) (localAvgOp (3 / 4) V h w) := by
  classical
  intro hD_gt
  rw [notApproxEq_iff'] at hD_gt
  let Ph := localAvgOp (3 / 4) V h
  let D : Finset ι := Finset.univ.filter fun i ↦ h w i ≠ Ph w i
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := lt_trans (by positivity) hD_gt
  let pV : ℝ := rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ V)
  have hpV_pos : 0 < pV := hη.trans hnotL
  let S : ℝ := ∑ i ∈ D, rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V ∧ h w i ≠ h v i)
  have hS_low1 : (1 / 2 : ℝ) * ∑ i ∈ D, rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V) ≤ S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ lemma27_eq9 hN V h w i (Finset.mem_filter.mp hi).2
  have hsum_in_eq :
      (∑ i ∈ D, rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V)) =
        ∑ J : Finset ι, ∑ v : ι → Fin N,
          if v ∈ V then ((J ∩ D).card : ℝ) * rhoCorrWeight (3 / 4) w v J else 0 := by
    simp_rw [rhoCorrProb_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ V
    · simp only [hv, and_true, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1; congr 1; congr 1; ext i; simp [and_comm]
    · simp [hv]
  have hchernoff :
      rhoCorrProb (3 / 4) w (fun _ J ↦ ((J ∩ D).card : ℝ) ≤ (3 / 5 : ℝ) * (D.card : ℝ)) ≤
        Real.exp (-α * (k : ℝ) / 10) := by
    have hch := rhoCorrProb_inter_card_le hN (ρ := 3 / 4) (c := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) w D
    rw [show (4 / 5 : ℝ) * (3 / 4) * (D.card : ℝ) = (3 / 5 : ℝ) * (D.card : ℝ) by ring] at hch
    exact hch.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hgoodJ :
      (3 / 5 : ℝ) * (D.card : ℝ) * (pV - Real.exp (-α * (k : ℝ) / 10)) ≤
        ∑ i ∈ D, rhoCorrProb (3 / 4) w (fun v J ↦ i ∈ J ∧ v ∈ V) := by
    rw [hsum_in_eq]
    have hstep1 :
        (3 / 5 : ℝ) * (D.card : ℝ) *
            rhoCorrProb (3 / 4) w (fun v J ↦ v ∈ V ∧ ¬ (((J ∩ D).card : ℝ) ≤ (3 / 5) * D.card)) ≤
          ∑ J : Finset ι, ∑ v : ι → Fin N,
            if v ∈ V then ((J ∩ D).card : ℝ) * rhoCorrWeight (3 / 4) w v J else 0 := by
      rw [rhoCorrProb_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun J _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hwt := rhoCorrWeight_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) w v J
      by_cases hv : v ∈ V
      · by_cases hJ : ((J ∩ D).card : ℝ) ≤ (3 / 5) * (D.card : ℝ)
        · simp only [hv, hJ, not_true_eq_false, and_false, ↓reduceIte, mul_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hwt
        · simp only [hv, hJ, not_false_eq_true, and_true, ↓reduceIte]
          push Not at hJ; exact mul_le_mul_of_nonneg_right hJ.le hwt
      · simp [hv]
    have hsplit_pV := rhoCorrProb_and_add_not (3 / 4) w (fun v _ ↦ v ∈ V)
      (fun _ J ↦ ((J ∩ D).card : ℝ) ≤ (3 / 5) * (D.card : ℝ))
    have hbad_le :
        rhoCorrProb (3 / 4) w (fun v J ↦ v ∈ V ∧ ((J ∩ D).card : ℝ) ≤ (3 / 5) * (D.card : ℝ)) ≤
          Real.exp (-α * (k : ℝ) / 10) :=
      (rhoCorrProb_mono (ρ := 3 / 4) (by norm_num) (by norm_num) w
        (fun _ _ (h : _ ∧ _) ↦ h.2)).trans hchernoff
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hstep1
  have hS_low : (1 / 5 : ℝ) * (D.card : ℝ) * pV ≤ S := by
    have h2 : (1 / 5 : ℝ) * (D.card : ℝ) * pV ≤
        (1 / 2 : ℝ) * ((3 / 5 : ℝ) * (D.card : ℝ) * (pV - Real.exp (-α * (k : ℝ) / 10))) := by
      nlinarith
    exact h2.trans ((mul_le_mul_of_nonneg_left hgoodJ (by norm_num)).trans hS_low1)
  have hS_eq :
      S = ∑ J : Finset ι, ∑ v : ι → Fin N,
        if v ∈ V then
          ((D.filter fun i ↦ i ∈ J ∧ h w i ≠ h v i).card : ℝ) * rhoCorrWeight (3 / 4) w v J
        else 0 := by
    simp only [S, rhoCorrProb_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ V
    · simp only [hv, ↓reduceIte]
      have hc : ∀ i ∈ D,
          (if i ∈ J ∧ True ∧ h w i ≠ h v i then rhoCorrWeight (3 / 4) w v J else 0) =
            if i ∈ J ∧ h w i ≠ h v i then rhoCorrWeight (3 / 4) w v J else 0 := fun _ _ ↦ by simp
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · simp [hv]
  have hS_up : S ≤ (1 / 100 + 1 / 12 : ℝ) * (D.card : ℝ) * pV := by
    have hsplit_up :
        S ≤ (D.card : ℝ) * rhoCorrProb (3 / 4) w
              (fun v J ↦ v ∈ V ∧ notApproxEqOn J (α * (k : ℝ)) (h w) (h v)) +
            ((D.card : ℝ) / 12) * pV := by
      rw [hS_eq]; dsimp only [pV]
      rw [rhoCorrProb_eq, rhoCorrProb_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun J _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hwt := rhoCorrWeight_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) w v J
      by_cases hv : v ∈ V
      · by_cases hbad : notApproxEqOn J (α * (k : ℝ)) (h w) (h v)
        · simp only [hv, hbad, and_self, ↓reduceIte]
          have hcard_le : ((D.filter fun i ↦ i ∈ J ∧ h w i ≠ h v i).card : ℝ) ≤ (D.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le D _
          have h1 := mul_le_mul_of_nonneg_right hcard_le hwt
          have h2 : 0 ≤ (D.card : ℝ) / 12 * rhoCorrWeight (3 / 4) w v J := by positivity
          linarith
        · simp only [hv, hbad, and_false, ↓reduceIte, mul_zero, zero_add]
          rw [notApproxEqOn_iff'] at hbad; push Not at hbad
          have hsub : (D.filter fun i ↦ i ∈ J ∧ h w i ≠ h v i) ⊆ J.filter fun i ↦ h w i ≠ h v i :=
            fun i hi ↦ let hm := (Finset.mem_filter.mp hi).2; Finset.mem_filter.mpr ⟨hm.1, hm.2⟩
          have hc1 : ((D.filter fun i ↦ i ∈ J ∧ h w i ≠ h v i).card : ℝ) ≤
              ((J.filter fun i ↦ h w i ≠ h v i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact mul_le_mul_of_nonneg_right (by linarith) hwt
      · simp [hv]
    nlinarith
  nlinarith

private lemma lemma27_eta_bound {k N M t : ℕ} (hk : 4 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α η : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hη : 0 < η)
    (hexp : Real.exp (-α * (k : ℝ) / 10) ≤ η / 3)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    ((cfilter (consistentStrings f τ) fun w ↦
        notApproxEq (12 * α * (k : ℝ)) (restrictedFun f τ w)
          (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)).card : ℝ) /
      ((consistentStrings f τ).card : ℝ) ≤
      200 * ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2) / (η * ε) +
        (ε / 2) ^ (-(15 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
  classical
  let V := consistentStrings f τ
  let h := restrictedFun f τ
  let Ph := localAvgOp (3 / 4) V h
  let μ : ℝ := ((9 : ℝ) / 10) ^ (α * (k : ℝ) / 2)
  have hcard_tot : (Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) : ℝ) = (N : ℝ) ^ (k - t) := by
    exact_mod_cast card_compl_fun τ
  have hcard_pos : (0 : ℝ) < (N : ℝ) ^ (k - t) := by positivity
  obtain ⟨hgood, hexc⟩ := (isExcellentRestriction_iff f ε α τ).mp hτ
  rw [isGoodRestriction_iff, consistentDensity_eq] at hgood
  let ν : ℝ := (V.card : ℝ) / (N : ℝ) ^ (k - t)
  have hν_ge : ε / 2 ≤ ν := hgood
  have hν_pos : 0 < ν := lt_of_lt_of_le (by positivity) hν_ge
  have hinc : restrictionInconsistency f τ (3 / 4) α ≤ μ := by
    simpa [show ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num] using
      hexc 3 4 (by omega) (by omega) hk
  let B : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N) :=
    cfilter V fun w ↦ η / 100 ≤
      rhoCorrProb (3 / 4) w (fun v J ↦ v ∈ V ∧ notApproxEqOn J (α * (k : ℝ)) (h w) (h v))
  let L : Finset ((τ.Aᶜ : Finset (Fin k)) → Fin N) :=
    cfilter Finset.univ fun w ↦ rhoCorrProb (3 / 4) w (fun v _ ↦ v ∈ V) ≤ η
  have hB_meas : (B.card : ℝ) / (N : ℝ) ^ (k - t) ≤ 100 * μ / η := by
    rw [restrictionInconsistency_eq, uniformAvg_eq', hcard_tot] at hinc
    have hsum_ge : (B.card : ℝ) * (η / 100) ≤
        ∑ w : (τ.Aᶜ : Finset (Fin k)) → Fin N,
          if w ∈ V then
            rhoCorrProb (3 / 4) w (fun v J ↦ v ∈ V ∧ notApproxEqOn J (α * (k : ℝ)) (h w) (h v))
          else 0 := by
      calc _ = ∑ _w ∈ B, (η / 100) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ B, (if w ∈ V then
              rhoCorrProb (3 / 4) w (fun v J ↦ v ∈ V ∧ notApproxEqOn J (α * (k : ℝ)) (h w) (h v))
            else 0) := Finset.sum_le_sum fun w hw ↦ by
              obtain ⟨hwV, hwB⟩ := mem_cfilter.mp hw; simp [hwV, hwB]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun w _ _ ↦ by
            split_ifs
            exacts [rhoCorrProb_nonneg (ρ := 3 / 4) (by norm_num) (by norm_num) w _, le_rfl]
    have h1 : ((B.card : ℝ) / (N : ℝ) ^ (k - t)) * (η / 100) ≤ μ := by
      rw [div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hsum_ge hcard_pos.le).trans hinc
    rw [le_div_iff₀ hη]; linarith
  have hL_meas : (L.card : ℝ) / (N : ℝ) ^ (k - t) ≤ ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
    simpa only [L, card_compl_coe] using
      lonely_set_measure_le hN V (ν := ν) (η := η) (by rw [card_compl_coe]) hν_pos hη.le
  have hbad_sub : (cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)) ⊆ B ∪ L := by
    intro w hw; obtain ⟨hwV, hw_not⟩ := mem_cfilter.mp hw
    by_contra hnot; rw [Finset.mem_union, not_or] at hnot
    exact lemma27_core_contradiction hN V h w hα (by omega) hη
      (lt_of_not_ge (mt (fun hle ↦ mem_cfilter.mpr ⟨Finset.mem_univ w, hle⟩) hnot.2))
      (lt_of_not_ge (mt (fun hle ↦ mem_cfilter.mpr ⟨hwV, hle⟩) hnot.1)) hexp hw_not
  have hbad_meas :
      ((cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)).card : ℝ) /
        (N : ℝ) ^ (k - t) ≤ 100 * μ / η + ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
    have hcard_le : ((cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)).card : ℝ) ≤
        (B.card : ℝ) + (L.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans (Finset.card_union_le B L)
    calc _ ≤ ((B.card : ℝ) + (L.card : ℝ)) / (N : ℝ) ^ (k - t) :=
          div_le_div_of_nonneg_right hcard_le hcard_pos.le
      _ = (B.card : ℝ) / (N : ℝ) ^ (k - t) + (L.card : ℝ) / (N : ℝ) ^ (k - t) := add_div _ _ _
      _ ≤ _ := add_le_add hB_meas hL_meas
  have hdiv_eq :
      ((cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)).card : ℝ) / (V.card : ℝ) =
        (((cfilter V fun w ↦ notApproxEq (12 * α * (k : ℝ)) (h w) (Ph w)).card : ℝ) /
          (N : ℝ) ^ (k - t)) / ν := by simp only [ν]; field_simp [hcard_pos.ne']
  rw [hdiv_eq]
  have hdiv_pow : ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) / ν =
      ν ^ (-(15 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
    rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    congr 1
    calc ν ^ (-(8 : ℝ) / 7) / ν = ν ^ (-(8 : ℝ) / 7) / ν ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ν ^ (-(8 : ℝ) / 7 - 1) := (Real.rpow_sub hν_pos _ _).symm
      _ = ν ^ (-(15 : ℝ) / 7) := by congr 1; norm_num
  calc _ ≤ (100 * μ / η + ν ^ (-(8 : ℝ) / 7) * η ^ ((1 : ℝ) / 7)) / ν :=
        div_le_div_of_nonneg_right hbad_meas hν_pos.le
    _ = 100 * μ / (η * ν) + ν ^ (-(15 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
        rw [add_div, div_div, hdiv_pow]
    _ ≤ 200 * μ / (η * ε) + (ε / 2) ^ (-(15 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hν_ge (by norm_num))
          (Real.rpow_nonneg hη.le _))
        have h1 : 100 * μ / (η * ν) ≤ 100 * μ / (η * (ε / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hν_ge hη.le)
        linarith [show 100 * μ / (η * (ε / 2)) = 200 * μ / (η * ε) by ring]

/-- Exponential form of Lemma 27 (works for ALL `ε > exp(-α k / 10^7)`):
for every excellent restriction `τ`,
`Pr[h_τ(w) ≉_{12 α k} P_{3/4} h_τ(w) | w ∈ V_τ] ≤ exp(-α k / 10^6)`. -/
theorem lemma27_exp {k N M t : ℕ} (hk : 4 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    ((cfilter (consistentStrings f τ) fun w ↦
        notApproxEq (12 * α * (k : ℝ)) (restrictedFun f τ w)
          (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)).card : ℝ) /
      ((consistentStrings f τ).card : ℝ) ≤
      Real.exp (-α * (k : ℝ) / 10 ^ 6) := by
  let X : ℝ := α * (k : ℝ)
  have hX_eq : -α * (k : ℝ) = -X := by simp only [X]; ring
  have hε_pos : 0 < ε := (Real.exp_pos _).trans hε
  let η : ℝ := Real.exp (-X / 10 ^ 5)
  have hη_pos : 0 < η := Real.exp_pos _
  have hexp_cond : Real.exp (-α * (k : ℝ) / 10) ≤ η / 3 := by
    rw [hX_eq]
    have hmul := mul_exp_le_of_add_one (C := 3) (a := -X / 10) (b := -X / 10 ^ 5) (by linarith)
    change 3 * Real.exp (-X / 10) ≤ η at hmul
    linarith
  have hmain := lemma27_eta_bound hk hN f hε_pos hα hη_pos hexp_cond τ hτ
  have hterm1 : 200 * ((9 : ℝ) / 10) ^ (X / 2) / (η * ε) ≤ (1 / 2) * Real.exp (-X / 10 ^ 6) := by
    have hμ := nine_tenths_rpow_le_exp (by positivity : 0 ≤ X)
    have hηε : Real.exp (-X / 10 ^ 5 + -X / 10 ^ 7) ≤ η * ε := by
      rw [Real.exp_add]
      change η * Real.exp (-X / 10 ^ 7) ≤ η * ε
      rw [← hX_eq]
      exact mul_le_mul_of_nonneg_left hε.le hη_pos.le
    have hdiv : 200 * ((9 : ℝ) / 10) ^ (X / 2) / (η * ε) ≤
        200 * Real.exp (-X / 20 - (-X / 10 ^ 5 + -X / 10 ^ 7)) := by
      rw [Real.exp_sub, ← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (by linarith) (mul_pos hη_pos hε_pos).le).trans
        (div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hηε)
    linarith [mul_exp_le_of_add_one (C := 400)
      (a := -X / 20 - (-X / 10 ^ 5 + -X / 10 ^ 7)) (b := -X / 10 ^ 6) (by linarith)]
  have hterm2 : (ε / 2) ^ (-(15 : ℝ) / 7) * η ^ ((1 : ℝ) / 7) ≤
    (1 / 2) * Real.exp (-X / 10 ^ 6) := by
    have h2r : (2 : ℝ) ^ ((15 : ℝ) / 7) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (15 : ℝ) / 7 ≤ 3)).trans
        (by norm_num)
    simpa only [one_mul, show -((15 : ℝ) / 7) = -(15 : ℝ) / 7 by ring] using
      lonely_term_le_half_exp (A := 1) (C2 := 8) hαk (by rwa [← hX_eq]) (by norm_num)
        (by norm_num) (by norm_num) h2r (by norm_num)
  rw [hX_eq]; exact hmain.trans (by linarith)

/-- Lemma 27: for every excellent restriction `τ`,
`Pr[h_τ(w) ≉_{12 α k} P_{3/4} h_τ(w) | w ∈ V_τ] ≤ ε ^ 3`. -/
theorem lemma27 {k N M t : ℕ} (hk : 4 ≤ k) (hN : 0 < N) [NeZero M]
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε α : ℝ}
    (hα : 0 < α) (hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ))
    (hε : Real.exp (-α * (k : ℝ) / 10 ^ 7) < ε)
    (τ : Restriction k N M t) (hτ : IsExcellentRestriction f ε α τ) :
    ((cfilter (consistentStrings f τ) fun w ↦
        notApproxEq (12 * α * (k : ℝ)) (restrictedFun f τ w)
          (localAvgOp (3 / 4) (consistentStrings f τ) (restrictedFun f τ) w)).card : ℝ) /
      ((consistentStrings f τ).card : ℝ) ≤ ε ^ 3 := by
  have h1 := lemma27_exp hk hN f hα hαk hε τ hτ
  have hpow : (Real.exp (-α * (k : ℝ) / 10 ^ 7)) ^ 3 = Real.exp (-3 * α * (k : ℝ) / 10 ^ 7) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-α * (k : ℝ) / 10 ^ 6) ≤ ε ^ 3 :=
    (Real.exp_le_exp.mpr (by linarith)).trans (hpow ▸ pow_le_pow_left₀ (Real.exp_pos _).le hε.le 3)
  exact h1.trans h2

end Papers.lipics_ccc_2017_29

end
