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
import Papers.lipics_ccc_2017_29.ReverseHypercontractivity

/-!
# Restriction Expectations and Local Averaging (`lipics-ccc-2017-29`)

Proves the restriction distribution expectation (`restrictionDistExpect`), Markov bound,
Equation (4), and Lemma 26 from Sections 3.1 and 3.2 of Dinur and Livni Navon, *Exponentially
Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms. Corollary 24 and Lemmas 27–28 are
proved in `LocalConsistency.lean` and `LocalAgreement.lean`.

## Main definitions

- `restrictionDistExpect`: expectation of a functional over random `t`-restrictions `τ ~ D`.

## Main results

- **Equation (4)**: `alphaV_eq_restrictionDistExpect` and `restrictionDistProb_good_ge` (also
  `restrictionDistProb_le_div_of_expect`).
- **Lemma 26**: `lemma26_general` and `lemma26` (expected inconsistency over `τ ~ D`).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma splitTupleEquiv_apply' {k : ℕ} {α : Type*} (A : Finset (Fin k)) (x : Fin k → α) :
    splitTupleEquiv A x = (restrictTuple A x, restrictTuple Aᶜ x) := rfl

private lemma glueTuple_of_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∈ A) :
    glueTuple A r w i = r ⟨i, hi⟩ := dite_eq_left hi

private lemma glueTuple_of_not_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∉ A) :
    glueTuple A r w i = w ⟨i, Finset.mem_compl.mpr hi⟩ := dite_eq_right hi

private lemma restrictTuple_apply' {k : ℕ} {α : Type*} {S : Finset (Fin k)}
    (x : Fin k → α) (i : S) :
    restrictTuple S x i = x i.1 := rfl

private lemma notApproxEqOn_iff' {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (t : ℝ) (x y : ι → α) :
    notApproxEqOn S t x y ↔ t < ((S.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

/-! ### 1. Expectation over Restrictions and Equation (4) -/

/-- Expectation of a real-valued function `φ` of a restriction `τ ~ D`. -/
def restrictionDistExpect {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (φ : Restriction k N M t → ℝ) : ℝ :=
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  (∑ A ∈ sets.attach,
    have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
    uniformAvg (fun x : Fin k → Fin N ↦ φ (mkRestriction f A.1 hA x))) / (sets.card : ℝ)

theorem restrictionDistExpect_eq {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    (φ : Restriction k N M t → ℝ) :
    restrictionDistExpect t f φ =
      (∑ A ∈ ((Finset.univ : Finset (Fin k)).powersetCard t).attach,
        have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
        uniformAvg (fun x : Fin k → Fin N ↦ φ (mkRestriction f A.1 hA x))) /
        (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by
  rfl

private lemma restrictionDistExpect_le {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    {φ ψ : Restriction k N M t → ℝ} (h : ∀ τ, φ τ ≤ ψ τ) :
    restrictionDistExpect t f φ ≤ restrictionDistExpect t f ψ := by
  simp only [restrictionDistExpect_eq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) (Nat.cast_nonneg _)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h _) (Nat.cast_nonneg _)

/-- Markov's inequality for `restrictionDistProb` in terms of `restrictionDistExpect`. -/
theorem restrictionDistProb_le_div_of_expect {k N M : ℕ} (t : ℕ)
    (f : (Fin k → Fin N) → (Fin k → Fin M))
    {φ : Restriction k N M t → ℝ} (hφ : ∀ τ, 0 ≤ φ τ)
    {c : ℝ} (hc : 0 < c) :
    restrictionDistProb t f (fun τ ↦ c < φ τ) ≤ restrictionDistExpect t f φ / c := by
  classical
  rw [restrictionDistProb_eq, restrictionDistExpect_eq, div_div, mul_comm _ c, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [← div_eq_mul_inv, uniformProb_eq_uniformAvg]
  simp only [uniformAvg_eq', div_div]
  by_cases hcard : Fintype.card (Fin k → Fin N) = 0
  · simp [hcard]
  · have hc_card : (0 : ℝ) < (Fintype.card (Fin k → Fin N) : ℝ) := by positivity
    rw [div_le_div_iff₀ hc_card (mul_pos hc_card hc)]
    have hmul : (∑ x : Fin k → Fin N,
        if c < φ (mkRestriction f A.1 (Finset.mem_powersetCard.mp A.2).2 x)
        then (1 : ℝ) else 0) * c ≤
        ∑ x : Fin k → Fin N, φ (mkRestriction f A.1 (Finset.mem_powersetCard.mp A.2).2 x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      split_ifs with hx
      · rw [one_mul]; exact hx.le
      · rw [zero_mul]; exact hφ _
    nlinarith

private lemma alphaV_set_eq_sum_consistentStrings {k N M t : ℕ} (ht : t ≤ k)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (A : Finset (Fin k)) (hA : A.card = t) :
    ((∑ r : A → Fin N,
      ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
          ((Aᶜ : Finset (Fin k)) → Fin N))).filter
        (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
          restrictTuple A (f (glueTuple A r p.2)))).card : ℝ) /
      ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t))) =
      uniformAvg (fun x : Fin k → Fin N ↦ consistentDensity f (mkRestriction f A hA x)) := by
  have hcount :
      (∑ r : A → Fin N,
        ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
            ((Aᶜ : Finset (Fin k)) → Fin N))).filter
          (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
            restrictTuple A (f (glueTuple A r p.2)))).card) =
        ∑ x : Fin k → Fin N, (consistentStrings f (mkRestriction f A hA x)).card := by
    have hsplit :
        (∑ x : Fin k → Fin N, (consistentStrings f (mkRestriction f A hA x)).card) =
          ∑ r : A → Fin N, ∑ w₁ : (Aᶜ : Finset (Fin k)) → Fin N,
            (Finset.univ.filter fun w₂ : (Aᶜ : Finset (Fin k)) → Fin N ↦
              restrictTuple A (f (glueTuple A r w₂)) =
                restrictTuple A (f (glueTuple A r w₁))).card := by
      have heq := Fintype.sum_equiv (splitTupleEquiv A)
        (fun x ↦ (consistentStrings f (mkRestriction f A hA x)).card)
        (fun p ↦ (consistentStrings f (mkRestriction f A hA
          ((splitTupleEquiv A).symm p))).card)
        (fun x ↦ by rw [Equiv.symm_apply_apply])
      rw [heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w₁ _ ↦ ?_
      refine Finset.card_bij (fun w₂ _ i ↦ w₂ ⟨i.1, i.2⟩) ?_ ?_ ?_
      · intro w₂ hw₂
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [mem_consistentStrings] at hw₂
        change restrictTuple A (f (glueTuple A (restrictTuple A (glueTuple A r w₁)) w₂)) =
          restrictTuple A (f (glueTuple A r w₁)) at hw₂
        rwa [restrictTuple_glueTuple_left] at hw₂
      · intro w₂ _ w₂' _ h
        funext i; exact congrFun h ⟨i.1, i.2⟩
      · intro w₂ hw₂
        rw [Finset.mem_filter] at hw₂
        refine ⟨fun i ↦ w₂ ⟨i.1, i.2⟩, ?_, by ext i; rfl⟩
        rw [mem_consistentStrings]
        change restrictTuple A (f (glueTuple A (restrictTuple A (glueTuple A r w₁))
          (fun i ↦ w₂ ⟨i.1, i.2⟩))) = restrictTuple A (f (glueTuple A r w₁))
        rw [restrictTuple_glueTuple_left]
        exact hw₂.2
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    let S := (Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
      ((Aᶜ : Finset (Fin k)) → Fin N))).filter
      (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
        restrictTuple A (f (glueTuple A r p.2)))
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := Prod.fst) (s := S) (t := (Finset.univ : Finset ((Aᶜ : Finset (Fin k)) → Fin N)))
      (fun p _ ↦ Finset.mem_univ p.1)
    rw [hcard]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpS, hpw⟩ := Finset.mem_filter.mp hp
      have hp' := (Finset.mem_filter.mp hpS).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hpw, hp']
    · intro p₁ hp₁ p₂ hp₂ h2
      have h1₁ := (Finset.mem_filter.mp hp₁).2
      have h1₂ := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1₁.trans h1₂.symm) h2
    · intro w₂ hw₂
      have hw₂' := (Finset.mem_filter.mp hw₂).2
      refine ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw₂'.symm⟩, rfl⟩, rfl⟩
  rw [← Nat.cast_sum, hcount, uniformAvg_eq']
  have hsum_div : ∀ (g : (Fin k → Fin N) → ℝ) (c : ℝ),
      (∑ x : Fin k → Fin N, g x / c) = (∑ x : Fin k → Fin N, g x) / c := fun g c ↦ by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  simp_rw [consistentDensity_eq]
  rw [hsum_div, div_div]
  have hcardX : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hcardX, Nat.cast_sum]
  have hpow : (N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t) =
      (N : ℝ) ^ (k - t) * (N : ℝ) ^ k := by
    have h1 : (N : ℝ) ^ t * (N : ℝ) ^ (k - t) = (N : ℝ) ^ k := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    rw [h1, mul_comm]
  rw [hpow]

/-- Exact identification of `alphaV t f` with `restrictionDistExpect t f (consistentDensity f)`. -/
theorem alphaV_eq_restrictionDistExpect {k N M t : ℕ} (ht : t ≤ k)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaV t f = restrictionDistExpect t f (consistentDensity f) := by
  rw [alphaV_eq, restrictionDistExpect_eq]
  congr 1
  rw [← Finset.sum_attach ((Finset.univ : Finset (Fin k)).powersetCard t)
    (fun A ↦ ((∑ r : A → Fin N,
      ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
          ((Aᶜ : Finset (Fin k)) → Fin N))).filter
        (fun p ↦ restrictTuple A (f (glueTuple A r p.1)) =
          restrictTuple A (f (glueTuple A r p.2)))).card : ℕ) : ℝ) /
      ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)))]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
  exact_mod_cast alphaV_set_eq_sum_consistentStrings ht f A.1 hA

/-- Equation (4): if `alphaV t f = ε` with `0 ≤ ε`, then at least an `ε / 2` fraction of
restrictions `τ ~ D` are good. -/
theorem restrictionDistProb_good_ge {k N M t : ℕ} (ht : t ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε : ℝ} (hε : alphaV t f = ε) :
    ε / 2 ≤ restrictionDistProb t f (IsGoodRestriction f ε) := by
  classical
  have hle : restrictionDistExpect t f (consistentDensity f) ≤
      restrictionDistProb t f (IsGoodRestriction f ε) + ε / 2 := by
    rw [restrictionDistExpect_eq, restrictionDistProb_eq]
    have hsets_pos :
        (0 : ℝ) < (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by
      have hne : ((Finset.univ : Finset (Fin k)).powersetCard t).Nonempty := by
        refine ⟨Finset.univ.image (Fin.castLE ht), Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, ?_⟩⟩
        rw [Finset.card_image_of_injective _ (Fin.castLE_injective ht), Finset.card_fin]
      exact_mod_cast Finset.card_pos.mpr hne
    have hsplit :
        (∑ A ∈ ((Finset.univ : Finset (Fin k)).powersetCard t).attach,
          have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
          uniformAvg (fun x : Fin k → Fin N ↦
            consistentDensity f (mkRestriction f A.1 hA x))) /
          (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
        (∑ A ∈ ((Finset.univ : Finset (Fin k)).powersetCard t).attach,
          have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
          (uniformProb (fun x : Fin k → Fin N ↦
            IsGoodRestriction f ε (mkRestriction f A.1 hA x)) + ε / 2)) /
          (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ ?_) hsets_pos.le
      have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
      dsimp only
      rw [uniformProb_eq_uniformAvg]
      simp only [uniformAvg_eq']
      have hcardX : (0 : ℝ) < (Fintype.card (Fin k → Fin N) : ℝ) := by
        rw [Fintype.card_fun, Fintype.card_fin]; positivity
      have havg_c : (∑ _x : Fin k → Fin N, (ε / 2)) / (Fintype.card (Fin k → Fin N) : ℝ) =
          ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardX.ne']
      rw [← havg_c, ← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hcardX.le
      set τ := mkRestriction f A.1 hA x
      by_cases hgood : IsGoodRestriction f ε τ
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hgood)]
        have hdens1 : consistentDensity f τ ≤ 1 := by
          rw [consistentDensity_eq, div_le_one (by positivity)]
          have hle_univ : (consistentStrings f τ).card ≤
              Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card (Finset.subset_univ _)
          have hcardτ : Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
              Fintype.card_fin, τ.hA]
          rw [hcardτ] at hle_univ
          exact_mod_cast hle_univ
        have hε0 : 0 ≤ ε := by rw [← hε]; exact alphaV_nonneg t f
        linarith
      · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hgood hy), zero_add]
        rw [isGoodRestriction_iff, not_le] at hgood
        exact hgood.le
    refine hsplit.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hsets_pos.ne']
  rw [← alphaV_eq_restrictionDistExpect ht f, hε] at hle
  linarith

/-! ### 2. Lemma 26 (Expected Inconsistency over `τ ~ D`) -/

private lemma nat_add_one_sub_mul_choose (m t : ℕ) (ht : t ≤ m) :
    (m + 1 - t) * Nat.choose (m + 1) t = (m + 1) * Nat.choose m t := by
  induction m generalizing t with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; simp
  | succ m ih =>
    cases t with
    | zero => simp
    | succ u =>
      rcases eq_or_lt_of_le ht with h_eq | h_lt
      · have hu : u = m := by omega
        subst hu; simp
      · have h1 : (m + 1 - u) * Nat.choose (m + 1) u = (m + 1) * Nat.choose m u :=
          ih u (by omega)
        have h2 : (m + 1 - (u + 1)) * Nat.choose (m + 1) (u + 1) =
            (m + 1) * Nat.choose m (u + 1) :=
          ih (u + 1) (by omega)
        rw [Nat.choose_succ_succ (m + 1) u]
        have h3 : m + 1 + 1 - (u + 1) = m + 1 - u := by omega
        have h4 : m + 1 - (u + 1) + 1 = m + 1 - u := by omega
        rw [h3, mul_add, h1]
        have h5 : (m + 1 - u) * Nat.choose (m + 1) (u + 1) =
            (m + 1 - (u + 1)) * Nat.choose (m + 1) (u + 1) + Nat.choose (m + 1) (u + 1) := by
          rw [← h4, add_mul, one_mul]
        rw [h5, h2, Nat.choose_succ_succ m u]
        ring

private lemma choose_sub_le_choose_mul_pow {k t : ℕ} (hk : 0 < k) :
    ∀ d m : ℕ, t + d ≤ m → m ≤ k →
      (Nat.choose (m - d) t : ℝ) ≤ (Nat.choose m t : ℝ) * (1 - (t : ℝ) / (k : ℝ)) ^ d
  | 0, m, _, _ => by simp
  | d + 1, m, htd, hmk => by
    have hm1 : 1 ≤ m := by omega
    have htd' : t + d ≤ m - 1 := by omega
    have hmk' : m - 1 ≤ k := by omega
    have hih := choose_sub_le_choose_mul_pow hk d (m - 1) htd' hmk'
    have hsub : m - 1 - d = m - (d + 1) := by omega
    rw [hsub] at hih
    have hstep_nat : (m - t) * Nat.choose m t = m * Nat.choose (m - 1) t := by
      have h := nat_add_one_sub_mul_choose (m - 1) t (by omega)
      have hm_eq : m - 1 + 1 = m := by omega
      rwa [hm_eq] at h
    have hstep_r : ((m : ℝ) - (t : ℝ)) * (Nat.choose m t : ℝ) =
        (m : ℝ) * (Nat.choose (m - 1) t : ℝ) := by
      have ht_m : t ≤ m := by omega
      exact_mod_cast hstep_nat
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hstep : (Nat.choose (m - 1) t : ℝ) ≤
        (Nat.choose m t : ℝ) * (1 - (t : ℝ) / (k : ℝ)) := by
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have htk : (t : ℝ) / (k : ℝ) ≤ (t : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg t) hm_pos hm_le_k
      have heq : (Nat.choose (m - 1) t : ℝ) =
          (Nat.choose m t : ℝ) * (1 - (t : ℝ) / (m : ℝ)) := by
        field_simp [hm_pos.ne']
        linarith [hstep_r]
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hbase_nn : 0 ≤ (1 - (t : ℝ) / (k : ℝ)) ^ d := by
      have htk1 : (t : ℝ) / (k : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast (by omega : t ≤ k))
      exact pow_nonneg (by linarith) d
    calc (Nat.choose (m - (d + 1)) t : ℝ)
        ≤ (Nat.choose (m - 1) t : ℝ) * (1 - (t : ℝ) / (k : ℝ)) ^ d := hih
      _ ≤ ((Nat.choose m t : ℝ) * (1 - (t : ℝ) / (k : ℝ))) * (1 - (t : ℝ) / (k : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right hstep hbase_nn
      _ = (Nat.choose m t : ℝ) * (1 - (t : ℝ) / (k : ℝ)) ^ (d + 1) := by
          rw [pow_succ', mul_assoc]

private lemma card_powersetCard_disjoint_le {k t : ℕ} (hk : 0 < k) (ht : t ≤ k)
    {α : ℝ} (hα : 0 ≤ α) (A' D : Finset (Fin k)) (_htA' : t ≤ A'.card)
    (hD_sub : D ⊆ A') (hD_gt : α * (k : ℝ) < (D.card : ℝ)) :
    (((A'.powersetCard t).filter fun A ↦ Disjoint A D).card : ℝ) ≤
      ((A'.powersetCard t).card : ℝ) * (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) := by
  have hfilt : (A'.powersetCard t).filter (fun A ↦ Disjoint A D) = (A' \ D).powersetCard t := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    tauto
  rw [hfilt, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff_of_subset hD_sub]
  rcases lt_or_ge (A'.card - D.card) t with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    have hbase : 0 ≤ 1 - (t : ℝ) / (k : ℝ) := by
      have : (t : ℝ) / (k : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast ht)
      linarith
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hbase _)
  · have hD_le : D.card ≤ A'.card := Finset.card_le_card hD_sub
    have htd : t + D.card ≤ A'.card := by omega
    have hA'k : A'.card ≤ k := by simpa using Finset.card_le_univ A'
    have hstep := choose_sub_le_choose_mul_pow hk D.card A'.card htd hA'k
    refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [← Real.rpow_natCast]
    have hbase_nn : 0 ≤ 1 - (t : ℝ) / (k : ℝ) := by
      have : (t : ℝ) / (k : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast ht)
      linarith
    have hbase_le : 1 - (t : ℝ) / (k : ℝ) ≤ 1 := by
      have : 0 ≤ (t : ℝ) / (k : ℝ) := by positivity
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge' hbase_nn hbase_le (by positivity) hD_gt.le

private lemma restrictionInconsistency_le_one {k N M t : ℕ} (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (τ : Restriction k N M t)
    {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    restrictionInconsistency f τ ρ α ≤ 1 := by
  classical
  rw [restrictionInconsistency_eq, uniformAvg_eq']
  have hcardAc : (0 : ℝ) < (Fintype.card ((τ.Aᶜ : Finset (Fin k)) → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  rw [div_le_one hcardAc]
  calc ∑ w : (τ.Aᶜ : Finset (Fin k)) → Fin N,
        (if w ∈ consistentStrings f τ then
          rhoCorrProb ρ w (fun v J ↦ v ∈ consistentStrings f τ ∧
            notApproxEqOn J (α * k) (restrictedFun f τ w) (restrictedFun f τ v))
        else 0)
      ≤ ∑ _w : (τ.Aᶜ : Finset (Fin k)) → Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        split_ifs
        · rw [rhoCorrProb_eq]
          calc ∑ J : Finset (τ.Aᶜ : Finset (Fin k)), ∑ v : (τ.Aᶜ : Finset (Fin k)) → Fin N,
                (if v ∈ consistentStrings f τ ∧
                    notApproxEqOn J (α * k) (restrictedFun f τ w) (restrictedFun f τ v)
                 then rhoCorrWeight ρ w v J else 0)
              ≤ ∑ J : Finset (τ.Aᶜ : Finset (Fin k)), ∑ v : (τ.Aᶜ : Finset (Fin k)) → Fin N,
                  rhoCorrWeight ρ w v J :=
                Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun v _ ↦ by
                  split_ifs
                  · exact le_rfl
                  · exact rhoCorrWeight_nonneg hρ0 hρ1 w v J
            _ = 1 := sum_rhoCorrWeight hN ρ w
        · exact zero_le_one
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private def lemma26Wt (k N t s : ℕ) (ρ : ℝ) (m : ℕ) : ℝ :=
  (1 / (s : ℝ)) * (1 / (N : ℝ) ^ k) *
    (ρ ^ (m - t) * (1 - ρ) ^ (k - m) / (N : ℝ) ^ (k - m))

private def lemma26GoodTriple {k N M : ℕ} (f : (Fin k → Fin N) → (Fin k → Fin M)) (α : ℝ)
    (A' A : Finset (Fin k)) (y z : Fin k → Fin N) : Prop :=
  (∀ i ∈ A', z i = y i) ∧ (∀ i ∈ A, f y i = f z i) ∧
    α * (k : ℝ) < (((A' \ A).filter fun i ↦ f y i ≠ f z i).card : ℝ)

private lemma lemma26_wt_nonneg {k N t s m : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    0 ≤ lemma26Wt k N t s ρ m := by
  dsimp [lemma26Wt]
  positivity

private lemma lemma26_single_A_step1 {k N M t : ℕ} (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : Finset (Fin k)) (hA : A.card = t) :
    uniformAvg (fun x : Fin k → Fin N ↦
      restrictionInconsistency f (mkRestriction f A hA x) ρ α) ≤
      (∑ r : A → Fin N, ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
          cite ((∀ i ∈ J, v i = w i) ∧
            (restrictTuple A (f (glueTuple A r w)) =
              restrictTuple A (f (glueTuple A r v))) ∧
            notApproxEqOn J (α * k) (restrictTuple Aᶜ (f (glueTuple A r w)))
              (restrictTuple Aᶜ (f (glueTuple A r v))))
            (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
            0) / (N : ℝ) ^ k := by
  classical
  have hcardAc : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
  have hcardX : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    simp only [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have hcardAcN : (Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) : ℝ) = (N : ℝ) ^ (k - t) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardAc]; push_cast; rfl
  rw [uniformAvg_eq', hcardX]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsplitX :
      (∑ x : Fin k → Fin N, restrictionInconsistency f (mkRestriction f A hA x) ρ α) ≤
        ∑ x : Fin k → Fin N, (1 / (N : ℝ) ^ (k - t)) *
          ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
            ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
              cite ((∀ i ∈ J, v i = w i) ∧
                (restrictTuple A (f (glueTuple A (restrictTuple A x) w)) =
                  restrictTuple A (f (glueTuple A (restrictTuple A x) v))) ∧
                notApproxEqOn J (α * k)
                  (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A x) w)))
                  (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A x) v))))
                (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
                0 := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [restrictionInconsistency_eq, uniformAvg_eq']
    have hcardAcN' :
        (Fintype.card (((mkRestriction f A hA x).Aᶜ : Finset (Fin k)) → Fin N) : ℝ) =
          (N : ℝ) ^ (k - t) := hcardAcN
    rw [hcardAcN', ← one_div_mul_eq_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) (by positivity)
    by_cases hw : w ∈ consistentStrings f (mkRestriction f A hA x)
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hw), rhoCorrProb_eq]
      refine Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      rw [cite_eq_ite]
      by_cases hcond :
          v ∈ consistentStrings f (mkRestriction f A hA x) ∧
            notApproxEqOn J (α * k) (restrictedFun f (mkRestriction f A hA x) w)
              (restrictedFun f (mkRestriction f A hA x) v)
      · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond), rhoCorrWeight_eq]
        have hcardAc' : Fintype.card ((mkRestriction f A hA x).Aᶜ : Finset (Fin k)) =
            k - t := hcardAc
        rw [hcardAc']
        have hw' := (mem_consistentStrings f (mkRestriction f A hA x) w).mp hw
        have hv' := (mem_consistentStrings f (mkRestriction f A hA x) v).mp hcond.1
        have heqA : restrictTuple A (f (glueTuple A (restrictTuple A x) w)) =
            restrictTuple A (f (glueTuple A (restrictTuple A x) v)) :=
          hw'.trans hv'.symm
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 ⟨h1, heqA, hcond.2⟩
        · positivity
        · exact le_rfl
      · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hcond hy)]
        split_ifs <;> positivity
    · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (hw hy)]
      refine Finset.sum_nonneg fun J _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
      rw [cite_eq_ite]; split_ifs <;> positivity
  refine hsplitX.trans_eq ?_
  have hsum_eq := Fintype.sum_equiv (splitTupleEquiv A)
    (fun x ↦ (1 / (N : ℝ) ^ (k - t)) *
      ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
          cite ((∀ i ∈ J, v i = w i) ∧
            (restrictTuple A (f (glueTuple A (restrictTuple A x) w)) =
              restrictTuple A (f (glueTuple A (restrictTuple A x) v))) ∧
            notApproxEqOn J (α * k)
              (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A x) w)))
              (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A x) v))))
            (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card)) 0)
    (fun p ↦ (1 / (N : ℝ) ^ (k - t)) *
      ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
          cite ((∀ i ∈ J, v i = w i) ∧
            (restrictTuple A (f (glueTuple A p.1 w)) =
              restrictTuple A (f (glueTuple A p.1 v))) ∧
            notApproxEqOn J (α * k) (restrictTuple Aᶜ (f (glueTuple A p.1 w)))
              (restrictTuple Aᶜ (f (glueTuple A p.1 v))))
            (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card)) 0)
    (fun _ ↦ rfl)
  rw [hsum_eq, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardAc_nat : Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardAc]
  rw [hcardAc_nat]
  have hden : (N : ℝ) ^ (k - t) ≠ 0 := by positivity
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  field_simp [hden]

private lemma lemma26_single_A_hvz {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ρ α : ℝ}
    (A : Finset (Fin k)) (hA : A.card = t)
    (J : Finset (Aᶜ : Finset (Fin k))) (y : Fin k → Fin N) :
    let J' := J.map ⟨Subtype.val, Subtype.val_injective⟩
    (∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
      cite ((∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
        (restrictTuple A (f y) = restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
        notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
          (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v))))
        (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card)) 0) =
      ∑ z : Fin k → Fin N,
        cite (lemma26GoodTriple f α (A ∪ J') A y z)
          (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) / (N : ℝ) ^ (k - (A ∪ J').card)) 0 := by
  classical
  intro J'
  have hJ'disj : Disjoint A J' := Finset.disjoint_right.mpr fun i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Finset.mem_compl.mp j.2
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hAJ'card : (A ∪ J').card = t + J.card := by
    rw [Finset.card_union_of_disjoint hJ'disj, hA, hJ'card]
  have hsub_eq : (k - t) - J.card = k - (A ∪ J').card := by omega
  have hsdiff_eq : (A ∪ J') \ A = J' := Finset.union_sdiff_cancel_left hJ'disj
  have hz_eq := Fintype.sum_equiv (splitTupleEquiv A)
    (fun z ↦ cite (lemma26GoodTriple f α (A ∪ J') A y z)
      (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) / (N : ℝ) ^ (k - (A ∪ J').card)) 0)
    (fun p ↦ cite (lemma26GoodTriple f α (A ∪ J') A y (glueTuple A p.1 p.2))
      (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) / (N : ℝ) ^ (k - (A ∪ J').card)) 0)
    (fun z ↦ by rw [splitTupleEquiv_apply', glueTuple_restrictTuple])
  rw [hz_eq, Fintype.sum_prod_type, Finset.sum_comm]
  have honly : ∀ v : (Aᶜ : Finset (Fin k)) → Fin N,
      (∑ r : A → Fin N,
        cite (lemma26GoodTriple f α (A ∪ J') A y (glueTuple A r v))
          (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) / (N : ℝ) ^ (k - (A ∪ J').card)) 0) =
        cite (lemma26GoodTriple f α (A ∪ J') A y (glueTuple A (restrictTuple A y) v))
          (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) / (N : ℝ) ^ (k - (A ∪ J').card)) 0 := by
    intro v
    rw [Finset.sum_eq_single (restrictTuple A y)]
    · intro r _ hne
      rw [cite_eq_ite, ite_eq_right_iff]
      intro hgt
      exfalso
      apply hne
      funext ⟨i, hi⟩
      have := hgt.1 i (Finset.mem_union_left J' hi)
      rw [glueTuple_of_mem' hi] at this
      rw [restrictTuple_apply']
      exact this
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  symm
  rw [Finset.sum_congr rfl fun v _ ↦ honly v]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcond_iff :
      ((∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
       (restrictTuple A (f y) = restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
       notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
         (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v)))) ↔
        lemma26GoodTriple f α (A ∪ J') A y (glueTuple A (restrictTuple A y) v) := by
    have h1 : (∀ i ∈ J, v i = restrictTuple Aᶜ y i) ↔
        (∀ i ∈ A ∪ J', glueTuple A (restrictTuple A y) v i = y i) := by
      constructor
      · intro h i hi
        rcases Finset.mem_union.mp hi with hiA | hiJ'
        · rw [glueTuple_of_mem' hiA, restrictTuple_apply']
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hiJ'
          have hnj : j.1 ∉ A := Finset.mem_compl.mp j.2
          have h' := h j hj
          rw [restrictTuple_apply'] at h'
          dsimp only [Function.Embedding.coeFn_mk]
          rw [glueTuple_of_not_mem' hnj]
          exact h'
      · intro h j hj
        have hjmem : j.1 ∈ A ∪ J' := Finset.mem_union_right A
          (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
        have hnj : j.1 ∉ A := Finset.mem_compl.mp j.2
        have h' := h j.1 hjmem
        rw [glueTuple_of_not_mem' hnj] at h'
        rw [restrictTuple_apply']
        exact h'
    have h2 : (restrictTuple A (f y) =
          restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ↔
        (∀ i ∈ A, f y i = f (glueTuple A (restrictTuple A y) v) i) :=
      ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun ⟨i, hi⟩ ↦ h i hi⟩
    have h3 : notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
          (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v))) ↔
        α * (k : ℝ) < (((A ∪ J') \ A).filter fun i ↦
          f y i ≠ f (glueTuple A (restrictTuple A y) v) i).card := by
      rw [hsdiff_eq, notApproxEqOn_iff']
      have hcard_eq : (J.filter fun j ↦
          restrictTuple Aᶜ (f y) j ≠
            restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v)) j).card =
          (J'.filter fun i ↦ f y i ≠ f (glueTuple A (restrictTuple A y) v) i).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
        · intro j hj
          obtain ⟨hjJ, hjne⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j, hjJ, rfl⟩, hjne⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro i hi
          obtain ⟨hiJ', hine⟩ := Finset.mem_filter.mp hi
          obtain ⟨j, hjJ, rfl⟩ := Finset.mem_map.mp hiJ'
          exact ⟨j, Finset.mem_filter.mpr ⟨hjJ, hine⟩, rfl⟩
      rw [hcard_eq]
    exact and_congr h1 (and_congr h2 h3)
  simp_rw [cite_eq_ite, hJ'card, hsub_eq]
  by_cases h : (∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
      (restrictTuple A (f y) = restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
      notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
        (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v)))
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hcond_iff.mp h))]
  · rw [ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy),
      ite_eq_right_iff.mpr fun hy ↦ False.elim (h (hcond_iff.mpr hy))]

private lemma lemma26_single_A {k N M t : ℕ} (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ρ α : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (A : Finset (Fin k)) (hA : A.card = t) :
    (uniformAvg fun x : Fin k → Fin N ↦
      restrictionInconsistency f (mkRestriction f A hA x) ρ α) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
      ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
        cite (lemma26GoodTriple f α (A ∪ J') A y z)
          (lemma26Wt k N t (((Finset.univ : Finset (Fin k)).powersetCard t).card) ρ
            (A ∪ J').card) 0 := by
  classical
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by
    have hAt : A ∈ sets := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩
    exact_mod_cast Finset.card_pos.mpr ⟨A, hAt⟩
  let eJ : Finset (Aᶜ : Finset (Fin k)) ≃ {J' : Finset (Fin k) // J' ∈ Aᶜ.powerset} :=
    { toFun := fun J ↦ ⟨J.map ⟨Subtype.val, Subtype.val_injective⟩, by
        rw [Finset.mem_powerset]
        intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2⟩
      invFun := fun J' ↦ Finset.univ.filter fun j : (Aᶜ : Finset (Fin k)) ↦ j.1 ∈ J'.1
      left_inv := fun J ↦ by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨j.2, h⟩⟩
      right_inv := fun J' ↦ by
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun hi ↦ ⟨Finset.mem_powerset.mp J'.2 hi, hi⟩⟩ }
  have hstep1 := lemma26_single_A_step1 (α := α) hN f hρ0 hρ1 A hA
  have hstep2 :
      (∑ r : A → Fin N, ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
          cite ((∀ i ∈ J, v i = w i) ∧
            (restrictTuple A (f (glueTuple A r w)) =
              restrictTuple A (f (glueTuple A r v))) ∧
            notApproxEqOn J (α * k) (restrictTuple Aᶜ (f (glueTuple A r w)))
              (restrictTuple Aᶜ (f (glueTuple A r v))))
            (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
            0) / ((sets.card : ℝ) * (N : ℝ) ^ k) =
        ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
          cite (lemma26GoodTriple f α (A ∪ J') A y z)
            (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0 := by
    rw [← Fintype.sum_prod_type']
    have hbij_rw :
        (∑ p : (A → Fin N) × ((Aᶜ : Finset (Fin k)) → Fin N),
          ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
            cite ((∀ i ∈ J, v i = p.2 i) ∧
              (restrictTuple A (f (glueTuple A p.1 p.2)) =
                restrictTuple A (f (glueTuple A p.1 v))) ∧
              notApproxEqOn J (α * k) (restrictTuple Aᶜ (f (glueTuple A p.1 p.2)))
                (restrictTuple Aᶜ (f (glueTuple A p.1 v))))
              (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
              0) =
          ∑ y : Fin k → Fin N, ∑ J : Finset (Aᶜ : Finset (Fin k)),
            ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
              cite ((∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
                (restrictTuple A (f y) =
                  restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
                notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
                  (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v))))
                (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
                0 := by
      exact (Fintype.sum_equiv (splitTupleEquiv A)
        (fun y : Fin k → Fin N ↦
          ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
            cite ((∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
              (restrictTuple A (f y) =
                restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
              notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
                (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v))))
              (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
              0)
        (fun p : (A → Fin N) × ((Aᶜ : Finset (Fin k)) → Fin N) ↦
          ∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
            cite ((∀ i ∈ J, v i = p.2 i) ∧
              (restrictTuple A (f (glueTuple A p.1 p.2)) =
                restrictTuple A (f (glueTuple A p.1 v))) ∧
              notApproxEqOn J (α * k) (restrictTuple Aᶜ (f (glueTuple A p.1 p.2)))
                (restrictTuple Aᶜ (f (glueTuple A p.1 v))))
              (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
              0)
        (fun y ↦ by
          rw [splitTupleEquiv_apply', glueTuple_restrictTuple])).symm
    rw [hbij_rw, Finset.sum_comm]
    have hJ_equiv :
        (∑ J : Finset (Aᶜ : Finset (Fin k)), ∑ y : Fin k → Fin N,
          ∑ v : (Aᶜ : Finset (Fin k)) → Fin N,
            cite ((∀ i ∈ J, v i = restrictTuple Aᶜ y i) ∧
              (restrictTuple A (f y) =
                restrictTuple A (f (glueTuple A (restrictTuple A y) v))) ∧
              notApproxEqOn J (α * k) (restrictTuple Aᶜ (f y))
                (restrictTuple Aᶜ (f (glueTuple A (restrictTuple A y) v))))
              (ρ ^ J.card * (1 - ρ) ^ ((k - t) - J.card) / (N : ℝ) ^ ((k - t) - J.card))
              0) =
          ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
            cite (lemma26GoodTriple f α (A ∪ J') A y z)
              (ρ ^ J'.card * (1 - ρ) ^ (k - (A ∪ J').card) /
                (N : ℝ) ^ (k - (A ∪ J').card)) 0 := by
      rw [← Finset.sum_attach Aᶜ.powerset]
      refine Fintype.sum_equiv eJ _ _ fun J ↦ ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact lemma26_single_A_hvz f A hA J y
    rw [hJ_equiv]
    simp_rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun J' hJ' ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ ?_
    simp_rw [cite_eq_ite]
    split_ifs with hgt
    · dsimp [lemma26Wt]
      have hJ'sub : J' ⊆ Aᶜ := Finset.mem_powerset.mp hJ'
      have hJ'disj : Disjoint A J' := Finset.disjoint_right.mpr fun i hi ↦
        Finset.mem_compl.mp (hJ'sub hi)
      have hcard_eq : (A ∪ J').card - t = J'.card := by
        rw [Finset.card_union_of_disjoint hJ'disj, hA]; omega
      rw [hcard_eq]
      ring
    · rw [zero_mul]
  calc (uniformAvg fun x : Fin k → Fin N ↦
          restrictionInconsistency f (mkRestriction f A hA x) ρ α) / (sets.card : ℝ)
      ≤ _ := div_le_div_of_nonneg_right hstep1 hsets_pos.le
    _ = _ := by rw [div_div, mul_comm ((N : ℝ) ^ k), hstep2]

private lemma lemma26_sum_swap {k t : ℕ} (F : Finset (Fin k) → Finset (Fin k) → ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard t, ∑ J' ∈ Aᶜ.powerset, F (A ∪ J') A) =
      ∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin k) ↦ t ≤ A'.card),
        ∑ A ∈ A'.powersetCard t, F A' A := by
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  let S₁ := sets.sigma (fun A ↦ Aᶜ.powerset)
  let S₂ := (Finset.univ.filter fun A' : Finset (Fin k) ↦ t ≤ A'.card).sigma
    (fun A' ↦ A'.powersetCard t)
  have hs1 : (∑ A ∈ sets, ∑ J' ∈ Aᶜ.powerset, F (A ∪ J') A) =
      ∑ p ∈ S₁, F (p.1 ∪ p.2) p.1 :=
    Finset.sum_sigma' (s := sets) (t := fun A ↦ Aᶜ.powerset) (f := fun A J' ↦ F (A ∪ J') A)
  have hs2 : (∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin k) ↦ t ≤ A'.card),
      ∑ A ∈ A'.powersetCard t, F A' A) = ∑ q ∈ S₂, F q.1 q.2 :=
    Finset.sum_sigma' (s := Finset.univ.filter fun A' : Finset (Fin k) ↦ t ≤ A'.card)
      (t := fun A' ↦ A'.powersetCard t) (f := fun A' A ↦ F A' A)
  rw [hs1, hs2]
  refine Finset.sum_bij'
    (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩)
    (fun q _ ↦ ⟨q.2, q.1 \ q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨A, J'⟩ hp
    dsimp only [S₁, S₂, sets] at hp ⊢
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hdisj : Disjoint A J' := Finset.disjoint_right.mpr fun i hi ↦
      Finset.mem_compl.mp (hp.2 hi)
    refine ⟨?_, Finset.subset_union_left, hp.1.2⟩
    rw [Finset.card_union_of_disjoint hdisj, hp.1.2]
    omega
  · intro ⟨A', A⟩ hq
    dsimp only [S₁, S₂, sets] at hq ⊢
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.mem_powerset] at hq ⊢
    refine ⟨⟨Finset.subset_univ _, hq.2.2⟩, ?_⟩
    intro i hi
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  · intro ⟨A, J'⟩ hp
    dsimp only [S₁] at hp
    rw [Finset.mem_sigma, Finset.mem_powerset] at hp
    have hdisj : Disjoint A J' := Finset.disjoint_right.mpr fun i hi ↦
      Finset.mem_compl.mp (hp.2 hi)
    ext i <;> simp [Finset.union_sdiff_cancel_left hdisj]
  · intro ⟨A', A⟩ hq
    dsimp only [S₂] at hq
    rw [Finset.mem_sigma, Finset.mem_powersetCard] at hq
    ext i
    · simp [Finset.union_sdiff_of_subset hq.2.1]
    · rfl
  · intro ⟨_, _⟩ _; rfl

private lemma lemma26_total_one {k N t : ℕ} (ht : t ≤ k) (hN : 0 < N) (ρ : ℝ) :
    (∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin k) ↦ t ≤ A'.card),
      ∑ _A ∈ A'.powersetCard t, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
        cite (∀ i ∈ A', z i = y i)
          (lemma26Wt k N t (((Finset.univ : Finset (Fin k)).powersetCard t).card) ρ A'.card)
          0) = 1 := by
  classical
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by
    have hne : sets.Nonempty := by
      refine ⟨Finset.univ.image (Fin.castLE ht), Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective ht), Finset.card_fin]
    exact_mod_cast Finset.card_pos.mpr hne
  rw [← lemma26_sum_swap (fun A' _ ↦ ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
    cite (∀ i ∈ A', z i = y i) (lemma26Wt k N t sets.card ρ A'.card) 0)]
  have hinner : ∀ A ∈ sets,
      (∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
        cite (∀ i ∈ A ∪ J', z i = y i)
          (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0) = 1 / (sets.card : ℝ) := by
    intro A hAmem
    have hA : A.card = t := (Finset.mem_powersetCard.mp hAmem).2
    have hcardAc : Fintype.card (Aᶜ : Finset (Fin k)) = k - t := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hA]
    have hz_count : ∀ J' ∈ Aᶜ.powerset, ∀ y : Fin k → Fin N,
        (∑ z : Fin k → Fin N,
          cite (∀ i ∈ A ∪ J', z i = y i)
            (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0) =
          (N : ℝ) ^ (k - (A ∪ J').card) * lemma26Wt k N t sets.card ρ (A ∪ J').card := by
      intro J' _ y
      simp_rw [cite_eq_ite]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      let eZ : {z : Fin k → Fin N // ∀ i ∈ A ∪ J', z i = y i} ≃
          (((A ∪ J')ᶜ : Finset (Fin k)) → Fin N) :=
        { toFun := fun z i ↦ z.1 i.1
          invFun := fun u ↦ ⟨fun i ↦ if h : i ∈ A ∪ J' then y i else u ⟨i, Finset.mem_compl.mpr h⟩,
            fun i hi ↦ by simp [hi]⟩
          left_inv := fun ⟨z, hz⟩ ↦ by ext i; by_cases h : i ∈ A ∪ J' <;> simp [h, hz]
          right_inv := fun u ↦ by
            funext ⟨i, hi⟩
            have hni : i ∉ A ∪ J' := Finset.mem_compl.mp hi
            simp [hni] }
      have hcard_z : (Finset.univ.filter fun z : Fin k → Fin N ↦
          ∀ i ∈ A ∪ J', z i = y i).card = N ^ (k - (A ∪ J').card) := by
        rw [← Fintype.card_subtype, Fintype.card_congr eZ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
      exact_mod_cast hcard_z
    have hsum_y : ∀ J' ∈ Aᶜ.powerset,
        (∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
          cite (∀ i ∈ A ∪ J', z i = y i)
            (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0) =
          (1 / (sets.card : ℝ)) * (ρ ^ J'.card * (1 - ρ) ^ ((k - t) - J'.card)) := by
      intro J' hJ'
      simp_rw [hz_count J' hJ']
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [Fintype.card_fun, Fintype.card_fin]
      dsimp [lemma26Wt]
      have hJ'sub : J' ⊆ Aᶜ := Finset.mem_powerset.mp hJ'
      have hJ'disj : Disjoint A J' := Finset.disjoint_right.mpr fun i hi ↦
        Finset.mem_compl.mp (hJ'sub hi)
      have hAJ'c : (A ∪ J').card = t + J'.card := by
        rw [Finset.card_union_of_disjoint hJ'disj, hA]
      have h1 : (A ∪ J').card - t = J'.card := by omega
      have h2 : k - (A ∪ J').card = (k - t) - J'.card := by omega
      rw [h1, h2]
      have hNk : ((N ^ k : ℕ) : ℝ) = (N : ℝ) ^ k := by push_cast; rfl
      have hden1 : (N : ℝ) ^ k ≠ 0 := by positivity
      have hden2 : (N : ℝ) ^ ((k - t) - J'.card) ≠ 0 := by positivity
      rw [hNk]
      field_simp [hden1, hden2]
    rw [Finset.sum_congr rfl hsum_y, ← Finset.mul_sum]
    let eJ : Finset (Aᶜ : Finset (Fin k)) ≃ {J' : Finset (Fin k) // J' ∈ Aᶜ.powerset} :=
      { toFun := fun J ↦ ⟨J.map ⟨Subtype.val, Subtype.val_injective⟩, by
          rw [Finset.mem_powerset]
          intro i hi; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi; exact j.2⟩
        invFun := fun J' ↦ Finset.univ.filter fun j : (Aᶜ : Finset (Fin k)) ↦ j.1 ∈ J'.1
        left_inv := fun J ↦ by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨j.2, h⟩⟩
        right_inv := fun J' ↦ by
          ext i
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun hi ↦ ⟨Finset.mem_powerset.mp J'.2 hi, hi⟩⟩ }
    have hbin : (∑ J' ∈ Aᶜ.powerset, ρ ^ J'.card * (1 - ρ) ^ ((k - t) - J'.card)) = 1 := by
      rw [← Finset.sum_attach Aᶜ.powerset]
      symm
      calc (1 : ℝ) = (ρ + (1 - ρ)) ^ Fintype.card (Aᶜ : Finset (Fin k)) := by simp
        _ = ∑ J : Finset (Aᶜ : Finset (Fin k)),
              ρ ^ J.card * (1 - ρ) ^ (Fintype.card (Aᶜ : Finset (Fin k)) - J.card) :=
            (Fintype.sum_pow_mul_eq_add_pow (ι := (Aᶜ : Finset (Fin k))) ρ (1 - ρ)).symm
        _ = ∑ J' ∈ Aᶜ.powerset.attach, ρ ^ J'.1.card * (1 - ρ) ^ ((k - t) - J'.1.card) := by
            refine Fintype.sum_equiv eJ _ _ fun J ↦ ?_
            have hcard : (eJ J).1.card = J.card := Finset.card_map _
            rw [hcard, hcardAc]
    rw [hbin, mul_one]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    mul_one_div_cancel hsets_pos.ne']

/-- Lemma 26 (general intersection size `t ≤ k`): averaging over `τ = (A, x|_A, f(x)|_A) ~ D`,
`E_τ[restrictionInconsistency f τ ρ α] ≤ (1 - t / k) ^ (α * k)`. -/
theorem lemma26_general {k N M t : ℕ} (ht : t ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ρ α : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) :
    restrictionDistExpect t f (fun τ ↦ restrictionInconsistency f τ ρ α) ≤
      (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ht0 : t = 0 := by omega
    subst ht0
    simp only [CharP.cast_eq_zero, zero_div, sub_zero, mul_zero, Real.rpow_zero]
    rw [restrictionDistExpect_eq]
    have hsets_pos : (0 : ℝ) < (((Finset.univ : Finset (Fin 0)).powersetCard 0).card : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [div_le_one hsets_pos]
    calc (∑ A ∈ ((Finset.univ : Finset (Fin 0)).powersetCard 0).attach,
            (have hA : A.1.card = 0 := (Finset.mem_powersetCard.mp A.2).2
             uniformAvg (fun x : Fin 0 → Fin N ↦
               restrictionInconsistency f (mkRestriction f A.1 hA x) ρ α)))
        ≤ ∑ _A ∈ ((Finset.univ : Finset (Fin 0)).powersetCard 0).attach, (1 : ℝ) := by
          refine Finset.sum_le_sum fun A _ ↦ ?_
          dsimp only
          have hA : A.1.card = 0 := (Finset.mem_powersetCard.mp A.2).2
          have hcardX : (0 : ℝ) < (Fintype.card (Fin 0 → Fin N) : ℝ) := by
            simp only [Fintype.card_fun, Fintype.card_fin, pow_zero]
            norm_num
          rw [uniformAvg_eq', div_le_one hcardX]
          calc ∑ x : Fin 0 → Fin N,
                restrictionInconsistency f (mkRestriction f A.1 hA x) ρ α
              ≤ ∑ _x : Fin 0 → Fin N, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ ↦ restrictionInconsistency_le_one hN f _ hρ0 hρ1
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
  · let sets := (Finset.univ : Finset (Fin k)).powersetCard t
    have hupper :
        restrictionDistExpect t f (fun τ ↦ restrictionInconsistency f τ ρ α) ≤
          ∑ A ∈ sets, ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
            cite (lemma26GoodTriple f α (A ∪ J') A y z)
              (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0 := by
      rw [restrictionDistExpect_eq, div_eq_mul_inv, Finset.sum_mul]
      calc (∑ A ∈ sets.attach,
              (have hA : A.1.card = t := (Finset.mem_powersetCard.mp A.2).2
              uniformAvg fun x : Fin k → Fin N ↦
                restrictionInconsistency f (mkRestriction f A.1 hA x) ρ α) * (sets.card : ℝ)⁻¹)
          ≤ ∑ A ∈ sets.attach,
              ∑ J' ∈ A.1ᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
                cite (lemma26GoodTriple f α (A.1 ∪ J') A.1 y z)
                  (lemma26Wt k N t sets.card ρ (A.1 ∪ J').card) 0 := by
            refine Finset.sum_le_sum fun A _ ↦ ?_
            dsimp only
            rw [← div_eq_mul_inv]
            exact lemma26_single_A hN f hρ0 hρ1 A.1 (Finset.mem_powersetCard.mp A.2).2
        _ = _ := Finset.sum_attach sets fun A ↦
              ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
                cite (lemma26GoodTriple f α (A ∪ J') A y z)
                  (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0
    have hsum_bound :
        (∑ A ∈ sets, ∑ J' ∈ Aᶜ.powerset, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
          cite (lemma26GoodTriple f α (A ∪ J') A y z)
            (lemma26Wt k N t sets.card ρ (A ∪ J').card) 0) ≤
          (1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)) *
            ∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin k) ↦ t ≤ A'.card),
              ∑ _A ∈ A'.powersetCard t, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
                cite (∀ i ∈ A', z i = y i) (lemma26Wt k N t sets.card ρ A'.card) 0 := by
      rw [lemma26_sum_swap (fun A' A ↦ ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
        cite (lemma26GoodTriple f α A' A y z) (lemma26Wt k N t sets.card ρ A'.card) 0),
        Finset.mul_sum]
      refine Finset.sum_le_sum fun A' hA' ↦ ?_
      have htA' : t ≤ A'.card := (Finset.mem_filter.mp hA').2
      have hswap1 :
          (∑ A ∈ A'.powersetCard t, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
            cite (lemma26GoodTriple f α A' A y z) (lemma26Wt k N t sets.card ρ A'.card) 0) =
            ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N, ∑ A ∈ A'.powersetCard t,
              cite (lemma26GoodTriple f α A' A y z) (lemma26Wt k N t sets.card ρ A'.card) 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hswap2 :
          (∑ _A ∈ A'.powersetCard t, ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N,
            cite (∀ i ∈ A', z i = y i) (lemma26Wt k N t sets.card ρ A'.card) 0) =
            ∑ y : Fin k → Fin N, ∑ z : Fin k → Fin N, ∑ _A ∈ A'.powersetCard t,
              cite (∀ i ∈ A', z i = y i) (lemma26Wt k N t sets.card ρ A'.card) 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, hswap2, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simp_rw [cite_eq_ite]
      by_cases hyz : ∀ i ∈ A', z i = y i
      · let D : Finset (Fin k) := A'.filter fun i ↦ f y i ≠ f z i
        have hD_sub : D ⊆ A' := Finset.filter_subset _ _
        by_cases hD_gt : α * (k : ℝ) < (D.card : ℝ)
        · have hsub_A : ∀ A ∈ A'.powersetCard t,
              lemma26GoodTriple f α A' A y z → Disjoint A D := by
            intro A _ hgt
            rw [Finset.disjoint_left]
            intro i hiA hiD
            exact (Finset.mem_filter.mp hiD).2 (hgt.2.1 i hiA)
          have hcard_le :
              (∑ A ∈ A'.powersetCard t,
                if lemma26GoodTriple f α A' A y z then
                  lemma26Wt k N t sets.card ρ A'.card
                else 0) ≤
                (((A'.powersetCard t).filter fun A ↦ Disjoint A D).card : ℝ) *
                  lemma26Wt k N t sets.card ρ A'.card := by
            calc (∑ A ∈ A'.powersetCard t,
                    if lemma26GoodTriple f α A' A y z then
                      lemma26Wt k N t sets.card ρ A'.card
                    else 0)
                ≤ ∑ A ∈ A'.powersetCard t,
                    if Disjoint A D then lemma26Wt k N t sets.card ρ A'.card else 0 := by
                  refine Finset.sum_le_sum fun A hA ↦ ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd (hsub_A A hA h1) h2
                  · exact lemma26_wt_nonneg hρ0 hρ1
                  · exact le_rfl
              _ = (((A'.powersetCard t).filter fun A ↦ Disjoint A D).card : ℝ) *
                    lemma26Wt k N t sets.card ρ A'.card := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hright :
              (∑ _A ∈ A'.powersetCard t,
                if ∀ i ∈ A', z i = y i then lemma26Wt k N t sets.card ρ A'.card else 0) =
                ((A'.powersetCard t).card : ℝ) * lemma26Wt k N t sets.card ρ A'.card := by
            have hcongr : ∀ _A ∈ A'.powersetCard t,
                (if ∀ i ∈ A', z i = y i then lemma26Wt k N t sets.card ρ A'.card else 0) =
                  lemma26Wt k N t sets.card ρ A'.card := fun _ _ ↦ by
              rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hyz)]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hright, ← mul_assoc, mul_comm ((1 - (t : ℝ) / (k : ℝ)) ^ (α * (k : ℝ)))]
          refine hcard_le.trans (mul_le_mul_of_nonneg_right ?_ (lemma26_wt_nonneg hρ0 hρ1))
          exact card_powersetCard_disjoint_le hk ht hα A' D htA' hD_sub hD_gt
        · have hzero :
              (∑ A ∈ A'.powersetCard t,
                if lemma26GoodTriple f α A' A y z then
                  lemma26Wt k N t sets.card ρ A'.card
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun A _ ↦ ?_
            rw [ite_eq_right_iff]
            intro hgt
            exfalso
            apply hD_gt
            refine hgt.2.2.trans_le ?_
            exact_mod_cast Finset.card_le_card
              (Finset.filter_subset_filter _ Finset.sdiff_subset)
          rw [hzero]
          have hbase_nn : 0 ≤ 1 - (t : ℝ) / (k : ℝ) := by
            have : (t : ℝ) / (k : ℝ) ≤ 1 :=
              (div_le_one (by exact_mod_cast hk)).mpr (by exact_mod_cast ht)
            linarith
          refine mul_nonneg (Real.rpow_nonneg hbase_nn _) (Finset.sum_nonneg fun _ _ ↦ ?_)
          rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hyz)]
          exact lemma26_wt_nonneg hρ0 hρ1
      · have hzero :
            (∑ A ∈ A'.powersetCard t,
              if lemma26GoodTriple f α A' A y z then
                lemma26Wt k N t sets.card ρ A'.card
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ ↦ ?_
          rw [ite_eq_right_iff]
          intro hgt
          exact absurd hgt.1 hyz
        have hzero2 :
            (∑ _A ∈ A'.powersetCard t,
              if ∀ i ∈ A', z i = y i then lemma26Wt k N t sets.card ρ A'.card else 0) = 0 := by
          refine Finset.sum_eq_zero fun A _ ↦ ?_
          rw [ite_eq_right_iff]
          intro h
          exact absurd h hyz
        rw [hzero, hzero2, mul_zero]
    have htotal := lemma26_total_one (N := N) ht hN ρ
    exact hupper.trans (hsum_bound.trans (by rw [htotal, mul_one]))

/-- Lemma 26 (`t = k / 10` specialization): for `10 * t = k`,
`E_τ[restrictionInconsistency f τ ρ α] ≤ (9 / 10) ^ (α * k)`. -/
theorem lemma26 {k N M t : ℕ} (ht : 10 * t = k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ρ α : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hα : 0 ≤ α) :
    restrictionDistExpect t f (fun τ ↦ restrictionInconsistency f τ ρ α) ≤
      ((9 : ℝ) / 10) ^ (α * (k : ℝ)) := by
  have htk : t ≤ k := by omega
  have h := lemma26_general htk hN f hρ0 hρ1 hα
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h
  · have h910 : 1 - (t : ℝ) / (k : ℝ) = (9 : ℝ) / 10 := by
      have hk_r : (k : ℝ) ≠ 0 := by positivity
      have hkt : (10 : ℝ) * (t : ℝ) = (k : ℝ) := by exact_mod_cast ht
      field_simp [hk_r]
      linarith
    rwa [h910] at h

end Papers.lipics_ccc_2017_29

end

