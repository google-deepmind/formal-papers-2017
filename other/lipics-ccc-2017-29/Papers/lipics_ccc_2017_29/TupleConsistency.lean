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
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Concentration.AdaptedBernoulli
import Papers.lipics_ccc_2017_29.LocalConsistency
import Papers.lipics_ccc_2017_29.RestrictedStructure
import Papers.lipics_ccc_2017_29.SubsetConcentration

/-!
# Consistency Between Restricted Global Functions (`lipics-ccc-2017-29`)

Formalizes Section 5.2 (Claims 41, 43, 44, 45, and 40) of Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms.

## Main results

- `uniformProb_prod_chernoff_lower`, `uniformProb_prod_chernoff_upper`: direct Chernoff bounds
  for independent coordinatewise indicators on `ι → Fin N`.
- `zTestPassGivenAX_le_consistentDensity`, `alphaZ_le_one`: Test 1 pass-rate bounds.
- `claim41_strong`, `claim41`: existence of an anchor input `x ∈ X₁ ∩ X₂`.
- `claim43_of_dp`, `claim43`: for every `A ∈ goodTupleSets (k / 10) f ε α x`, `g_A` agrees with
  `f` on `Aᶜ` up to `20 * lam' * k` coordinates on at least an `ε / 4` fraction of inputs `z`.
- `claim44`: Cauchy–Schwarz pair-intersection lower bound for families of dense subsets `Z_A`.
- `claim45`: large overlap `|Z_{A₁} ∩ Z_{A₂}| ≥ (ε^2 / 32) * N^k` implies
  `ConsistentProductFuns lam' A₁ A₂ g₁ g₂`.
- `claim40_of_bounds`, `claim40`: main Section 5.2 summary.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_eq' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma notApproxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α] (t : ℝ) (x y : ι → α) :
    notApproxEq t x y ↔ t < ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) := Iff.rfl

private lemma approxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α] (t : ℝ) (x y : ι → α) :
    approxEq t x y ↔ ((Finset.univ.filter fun i ↦ x i ≠ y i).card : ℝ) ≤ t := Iff.rfl

private lemma restrictTuple_apply' {k : ℕ} {α : Type*} (S : Finset (Fin k))
    (x : Fin k → α) (i : S) : restrictTuple S x i = x i.1 := rfl

private lemma restrictedFun_mkRestriction_apply {k N M t : ℕ}
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (A : Finset (Fin k)) (hA : A.card = t)
    (x : Fin k → Fin N) (w : (Aᶜ : Finset (Fin k)) → Fin N) (i : (Aᶜ : Finset (Fin k))) :
    restrictedFun f (mkRestriction f A hA x) w i =
      f (glueTuple A (restrictTuple A x) w) i.1 := rfl

private lemma glueTuple_of_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∈ A) :
    glueTuple A r w i = r ⟨i, hi⟩ := dite_eq_left hi

private lemma glueTuple_of_not_mem' {k : ℕ} {α : Type*} {A : Finset (Fin k)}
    {r : A → α} {w : (Aᶜ : Finset (Fin k)) → α} {i : Fin k} (hi : i ∉ A) :
    glueTuple A r w i = w ⟨i, Finset.mem_compl.mpr hi⟩ := dite_eq_right hi

/-! ### Product-Space Chernoff Bounds on `ι → Fin N` -/

private lemma uniform_prod_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    (B : ι → Fin N → Prop) [∀ i, DecidablePred (B i)] (t : ℝ) :
    let p : ι → ℝ := fun i ↦ ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ)
    (∑ w : ι → Fin N,
        Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ))) /
      ((N : ℝ) ^ Fintype.card ι) ≤ Real.exp ((∑ i : ι, p i) * (Real.exp t - 1)) := by
  intro p
  have hexp : ∀ w : ι → Fin N,
      Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) =
        ∏ i : ι, if B i (w i) then Real.exp t else (1 : ℝ) := fun w ↦ by
    have hc : ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) =
        ∑ i : ι, if B i (w i) then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
    rw [hc, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun i (u : Fin N) ↦ if B i u then Real.exp t else (1 : ℝ))]
  have hden : (N : ℝ) ^ Fintype.card ι = ∏ _i : ι, (N : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hden, ← Finset.prod_div_distrib]
  have hterm : ∀ i : ι,
      (∑ u : Fin N, if B i u then Real.exp t else (1 : ℝ)) / (N : ℝ) =
        1 + p i * (Real.exp t - 1) := fun i ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin N ↦ B i u)]
    have hc1 : ∀ u ∈ Finset.univ.filter (fun u : Fin N ↦ B i u),
        (if B i u then Real.exp t else (1 : ℝ)) = Real.exp t :=
      fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
    have hc2 : ∀ u ∈ Finset.univ.filter (fun u : Fin N ↦ ¬ B i u),
        (if B i u then Real.exp t else (1 : ℝ)) = (1 : ℝ) :=
      fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun u ↦ B i u)
    rw [Finset.card_univ, Fintype.card_fin] at htot
    have htot_r : ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) +
        ((Finset.univ.filter fun u : Fin N ↦ ¬ B i u).card : ℝ) = (N : ℝ) := by
      exact_mod_cast htot
    rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    dsimp [p]; have hN_ne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN_ne]; linarith
  calc ∏ i : ι, (∑ u : Fin N, if B i u then Real.exp t else (1 : ℝ)) / (N : ℝ)
      = ∏ i : ι, (1 + p i * (Real.exp t - 1)) := Finset.prod_congr rfl fun i _ ↦ hterm i
    _ ≤ ∏ i : ι, Real.exp (p i * (Real.exp t - 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have h1 : 0 ≤ p i := by dsimp [p]; positivity
          have h2 : p i ≤ 1 := by
            dsimp [p]; rw [div_le_one (by positivity)]
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          nlinarith [Real.exp_pos t]
        · linarith [Real.add_one_le_exp (p i * (Real.exp t - 1))]
    _ = Real.exp ((∑ i : ι, p i) * (Real.exp t - 1)) := by rw [← Real.exp_sum, Finset.sum_mul]

private lemma uniformProb_prod_markov {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (B : ι → Fin N → Prop) [∀ i, DecidablePred (B i)] (Q : ℝ → Prop) {t thresh : ℝ}
    (hbound : ∀ w : ι → Fin N,
      Q ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) →
        t * thresh ≤ t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) :
    uniformProb (fun w : ι → Fin N ↦
        Q ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) * Real.exp (t * thresh) ≤
      (∑ w : ι → Fin N, Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ))) /
        ((N : ℝ) ^ Fintype.card ι) := by
  classical
  have hcardW : (Fintype.card (ι → Fin N) : ℝ) = (N : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [uniformProb_eq, hcardW, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ((Finset.univ.filter fun w : ι → Fin N ↦
          Q ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)).card : ℝ) *
          Real.exp (t * thresh)
      = ∑ _w ∈ Finset.univ.filter (fun w : ι → Fin N ↦
          Q ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)),
          Real.exp (t * thresh) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ Finset.univ.filter (fun w : ι → Fin N ↦
          Q ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)),
          Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) :=
        Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr (hbound w (Finset.mem_filter.mp hw).2)
    _ ≤ ∑ w : ι → Fin N, Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ (Real.exp_pos _).le

/-- Multiplicative Chernoff lower-tail bound for independent coordinatewise indicators on
`ι → Fin N` with a lower bound `μ₀ ≤ ∑ i, p i` on the mean. -/
theorem uniformProb_prod_chernoff_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN : 0 < N) (B : ι → Fin N → Prop) [∀ i, DecidablePred (B i)] {δ μ₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hμ : μ₀ ≤ ∑ i : ι, ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ)) :
    uniformProb (fun w : ι → Fin N ↦
      ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) ≤ (1 - δ) * μ₀) ≤
      Real.exp (-δ ^ 2 * μ₀ / 2) := by
  classical
  let μ : ℝ := ∑ i : ι, ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ)
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1mδ : 0 < 1 - δ := by linarith
  set t : ℝ := Real.log (1 - δ)
  have ht_neg : t < 0 := Real.log_neg h1mδ (by linarith)
  have hexpt : Real.exp t = 1 - δ := Real.exp_log h1mδ
  have hmono : uniformProb (fun w : ι → Fin N ↦
        ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) ≤ (1 - δ) * μ₀) ≤
      uniformProb (fun w : ι → Fin N ↦
        ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) ≤ (1 - δ) * μ) := by
    rw [uniformProb_eq, uniformProb_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun w hw ↦ ?_))
      (Nat.cast_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans (by nlinarith [hμ])
  have hmarkov := uniformProb_prod_markov B (fun r ↦ r ≤ (1 - δ) * μ) (t := t)
    (thresh := (1 - δ) * μ) (fun _ hw ↦ by nlinarith)
  have hdiv : uniformProb (fun w : ι → Fin N ↦
        ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ) ≤ (1 - δ) * μ) ≤
      Real.exp (μ * (Real.exp t - 1) - t * ((1 - δ) * μ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans (uniform_prod_mgf_le hN B t)
  refine hmono.trans (hdiv.trans (Real.exp_le_exp.mpr ?_))
  have hlog := PaperLib.Probability.chernoff_log_lower_bound hδ0.le hδ1
  rw [hexpt]
  have hmul : μ * (δ ^ 2 / 2) ≤ μ * ((1 - δ) * t + δ) := mul_le_mul_of_nonneg_left hlog hμ0
  nlinarith [sq_nonneg δ, hμ]

/-- Multiplicative Chernoff upper-tail bound for independent coordinatewise indicators on
`ι → Fin N` with an upper bound `∑ i, p i ≤ μ₀` on the mean. -/
theorem uniformProb_prod_chernoff_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ℕ} (hN : 0 < N) (B : ι → Fin N → Prop) [∀ i, DecidablePred (B i)] {δ μ₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hμ : ∑ i : ι, ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ) ≤ μ₀) :
    uniformProb (fun w : ι → Fin N ↦
      (1 + δ) * μ₀ ≤ ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) ≤
      Real.exp (-δ ^ 2 * μ₀ / 3) := by
  classical
  have hμ₀ : 0 ≤ μ₀ := (Finset.sum_nonneg fun _ _ ↦
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hμ
  set t : ℝ := Real.log (1 + δ); have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
  have hmarkov := uniformProb_prod_markov B (fun r ↦ (1 + δ) * μ₀ ≤ r) (t := t)
    (thresh := (1 + δ) * μ₀) (fun _ hw ↦ by nlinarith)
  have hmgf : (∑ w : ι → Fin N,
        Real.exp (t * ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ))) /
      ((N : ℝ) ^ Fintype.card ι) ≤ Real.exp (μ₀ * δ) := by
    refine (uniform_prod_mgf_le hN B t).trans (Real.exp_le_exp.mpr ?_); rw [hexpt]; nlinarith
  have hdiv : uniformProb (fun w : ι → Fin N ↦
        (1 + δ) * μ₀ ≤ ((Finset.univ.filter fun i : ι ↦ B i (w i)).card : ℝ)) ≤
      Real.exp (μ₀ * δ - t * ((1 + δ) * μ₀)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]; exact hmarkov.trans hmgf
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hbern := PaperLib.Probability.bernstein_log_lower_bound hδ0.le
  have h3 : δ ^ 2 / 3 ≤ δ ^ 2 / (2 * (1 + δ / 3)) := by
    have hden : 0 < 2 * (1 + δ / 3) := by linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]; nlinarith [sq_nonneg δ]
  have hmul : μ₀ * (δ ^ 2 / 3) ≤ μ₀ * ((1 + δ) * t - δ) :=
    mul_le_mul_of_nonneg_left (h3.trans hbern) hμ₀
  linarith

/-! ### Basic Bounds on Test 1 Pass Rates -/

theorem zTestPassGivenAX_nonneg {k N M : ℕ} (t : ℕ) (A : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    0 ≤ zTestPassGivenAX t A f x := by
  rw [zTestPassGivenAX_eq]
  exact div_nonneg (Finset.sum_nonneg fun B _ ↦ zTestPassGivenABX_nonneg A B f x)
    (Nat.cast_nonneg _)

theorem zTestPassGivenAX_le_one {k N M : ℕ} (hN : 0 < N) (t : ℕ) (A : Finset (Fin k))
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    zTestPassGivenAX t A f x ≤ 1 := by
  rw [zTestPassGivenAX_eq]
  rcases Nat.eq_zero_or_pos (Aᶜ.powersetCard t).card with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact (Finset.sum_le_sum fun B _ ↦ zTestPassGivenABX_le_one hN A B f x).trans_eq (by simp)

/-- Conditional Test 1 pass rate given `(A, B, x)` is at most the consistency density of
`τ = mkRestriction f A hA x`. -/
theorem zTestPassGivenABX_le_consistentDensity {k N M t : ℕ} (hN : 0 < N)
    (A B : Finset (Fin k)) (hA : A.card = t) (f : (Fin k → Fin N) → (Fin k → Fin M))
    (x : Fin k → Fin N) :
    zTestPassGivenABX A B f x ≤ consistentDensity f (mkRestriction f A hA x) := by
  classical
  rw [zTestPassGivenABX_eq, consistentDensity_eq]
  have hden1 : (0 : ℝ) < (N : ℝ) ^ (k - B.card) := by positivity
  let S_A := Finset.univ.filter fun w : (Aᶜ : Finset (Fin k)) → Fin N ↦
    restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w))
  have hS_card : S_A.card = (consistentStrings f (mkRestriction f A hA x)).card := by
    refine Finset.card_bij (fun w _ i ↦ w ⟨i.1, i.2⟩)
      (fun w hw ↦ (mem_consistentStrings f (mkRestriction f A hA x) _).mpr
        (Finset.mem_filter.mp hw).2.symm)
      (fun _ _ _ _ h ↦ by funext i; exact congrFun h ⟨i.1, i.2⟩) ?_
    intro w hw; have hm := (mem_consistentStrings f (mkRestriction f A hA x) w).mp hw
    exact ⟨fun i ↦ w ⟨i.1, i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.symm⟩, rfl⟩
  have hcard_sum :
      (∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
          ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
            (fun u ↦ restrictTuple B (f (glueTuple B (restrictTuple B
              (glueTuple A (restrictTuple A x) w)) u)) =
              restrictTuple B (f (glueTuple A (restrictTuple A x) w)))).card
        else 0) ≤ (consistentStrings f (mkRestriction f A hA x)).card * N ^ (k - B.card) := by
    rw [← hS_card]
    calc _ ≤ ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
            if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
              N ^ (k - B.card) else 0 := by
          refine Finset.sum_le_sum fun w _ ↦ ?_; split_ifs
          · exact (Finset.card_filter_le _ _).trans_eq (by
              rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
                Finset.card_compl, Fintype.card_fin])
          · exact le_rfl
      _ = S_A.card * N ^ (k - B.card) := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcast :
      ((∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
        if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
          ((Finset.univ : Finset ((Bᶜ : Finset (Fin k)) → Fin N)).filter
            (fun u ↦ restrictTuple B (f (glueTuple B (restrictTuple B
              (glueTuple A (restrictTuple A x) w)) u)) =
              restrictTuple B (f (glueTuple A (restrictTuple A x) w)))).card
        else 0 : ℕ) : ℝ) ≤
      ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) * (N : ℝ) ^ (k - B.card) := by
    exact_mod_cast hcard_sum
  rw [hA]
  calc _ ≤ (((consistentStrings f (mkRestriction f A hA x)).card : ℝ) * (N : ℝ) ^ (k - B.card)) /
          ((N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - B.card)) :=
        div_le_div_of_nonneg_right hcast (by positivity)
    _ = ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) / (N : ℝ) ^ (k - t) := by
        field_simp [hden1.ne']

/-- Conditional Test 1 pass rate given `(A, x)` is at most the consistency density of
`τ = mkRestriction f A hA x`. -/
theorem zTestPassGivenAX_le_consistentDensity {k N M t : ℕ} (hN : 0 < N)
    (ht : 2 * t ≤ k) (A : Finset (Fin k)) (hA : A.card = t)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (x : Fin k → Fin N) :
    zTestPassGivenAX t A f x ≤ consistentDensity f (mkRestriction f A hA x) := by
  rw [zTestPassGivenAX_eq]
  have hbs_pos : (0 : ℝ) < ((Aᶜ.powersetCard t).card : ℝ) := by
    have hle : t ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
    obtain ⟨B, hB⟩ := Finset.exists_subset_card_eq hle
    exact_mod_cast Finset.card_pos.mpr ⟨B, Finset.mem_powersetCard.mpr hB⟩
  rw [div_le_iff₀ hbs_pos]
  calc ∑ B ∈ Aᶜ.powersetCard t, zTestPassGivenABX A B f x
      ≤ ∑ _B ∈ Aᶜ.powersetCard t, consistentDensity f (mkRestriction f A hA x) :=
        Finset.sum_le_sum fun B _ ↦ zTestPassGivenABX_le_consistentDensity hN A B hA f x
    _ = consistentDensity f (mkRestriction f A hA x) * ((Aᶜ.powersetCard t).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma mem_disjointPairs' {k t₁ t₂ : ℕ} {p : Finset (Fin k) × Finset (Fin k)} :
    p ∈ disjointPairs k t₁ t₂ ↔ p.1.card = t₁ ∧ p.2.card = t₂ ∧ Disjoint p.1 p.2 := by
  change p ∈ (((Finset.univ : Finset (Fin k)).powersetCard t₁) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard t₂)).filter (fun p ↦ Disjoint p.1 p.2) ↔ _
  simp [Finset.mem_powersetCard, and_assoc]

/-- Symmetry identity rewriting `alphaZ t f` as the uniform average over `(x, A)` of
`zTestPassGivenAX t A f x`. -/
theorem alphaZ_eq_avg_x_A {k N M t : ℕ} (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaZ t f =
      uniformAvg (fun x : Fin k → Fin N ↦
        (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard t, zTestPassGivenAX t A f x) /
        (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ)) := by
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  have hbs_card : ∀ A ∈ sets, (Aᶜ.powersetCard t).card = Nat.choose (k - t) t := fun A hA ↦ by
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hA).2]
  have hpair_mem : ∀ A B : Finset (Fin k),
      (A, B) ∈ disjointPairs k t t ↔ A ∈ sets ∧ B ∈ Aᶜ.powersetCard t := fun A B ↦ by
    rw [mem_disjointPairs']
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_compl_iff_disjoint_left, sets]; tauto
  have hsum_pairs : ∀ φ : Finset (Fin k) → Finset (Fin k) → ℝ,
      ∑ p ∈ disjointPairs k t t, φ p.1 p.2 = ∑ A ∈ sets, ∑ B ∈ Aᶜ.powersetCard t, φ A B := by
    intro φ
    have hs := Finset.sum_sigma (s := sets) (t := fun A ↦ Aᶜ.powersetCard t)
      (f := fun q : Σ _ : Finset (Fin k), Finset (Fin k) ↦ φ q.1 q.2)
    rw [← hs]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
      (fun p hp ↦ Finset.mem_sigma.mpr ((hpair_mem p.1 p.2).mp hp))
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h))
      (fun ⟨A, B⟩ hAB ↦ ⟨(A, B), (hpair_mem A B).mpr (Finset.mem_sigma.mp hAB), rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard_pairs : ((disjointPairs k t t).card : ℝ) =
      (sets.card : ℝ) * (Nat.choose (k - t) t : ℝ) := by
    have h1 := hsum_pairs (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hc : ∀ A ∈ sets, ((Aᶜ.powersetCard t).card : ℝ) = (Nat.choose (k - t) t : ℝ) :=
      fun A hA ↦ by exact_mod_cast hbs_card A hA
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul] at h1; exact h1
  have hinner : ∀ A ∈ sets,
      (∑ B ∈ Aᶜ.powersetCard t, uniformAvg (fun x ↦ zTestPassGivenABX A B f x)) /
          (Nat.choose (k - t) t : ℝ) =
        uniformAvg (fun x ↦ zTestPassGivenAX t A f x) := fun A hA ↦ by
    simp_rw [uniformAvg_eq', zTestPassGivenAX_eq]
    rw [← Finset.sum_div, Finset.sum_comm, ← hbs_card A hA, div_div,
      mul_comm (Fintype.card (Fin k → Fin N) : ℝ), ← div_div, Finset.sum_div]
  change alphaZTwo t t f = _
  have hsp := hsum_pairs (fun A B ↦ uniformAvg (fun x ↦ zTestPassGivenABX A B f x))
  rw [alphaZTwo_eq, hsp, hcard_pairs, mul_comm (sets.card : ℝ), div_mul_eq_div_div,
    Finset.sum_div, Finset.sum_congr rfl hinner]
  simp_rw [uniformAvg_eq']
  rw [← Finset.sum_div, Finset.sum_comm, div_div,
    mul_comm (Fintype.card (Fin k → Fin N) : ℝ), ← div_div, Finset.sum_div]

theorem alphaZ_le_one {k N M : ℕ} (hN : 0 < N) {t : ℕ} (ht : 2 * t ≤ k)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) : alphaZ t f ≤ 1 := by
  rw [alphaZ_eq_avg_x_A f, uniformAvg_eq']
  have hcardX : (0 : ℝ) < (Fintype.card (Fin k → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  rw [div_le_one hcardX]
  calc ∑ x : Fin k → Fin N,
        (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard t, zTestPassGivenAX t A f x) /
          (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ)
      ≤ ∑ _x : Fin k → Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hsets_pos :
            (0 : ℝ) < (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) := by
          have hle : t ≤ (Finset.univ : Finset (Fin k)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq hle
          exact_mod_cast Finset.card_pos.mpr ⟨A, Finset.mem_powersetCard.mpr hA⟩
        rw [div_le_one hsets_pos]
        exact (Finset.sum_le_sum fun A _ ↦ zTestPassGivenAX_le_one hN t A f x).trans_eq (by simp)
    _ = (Fintype.card (Fin k → Fin N) : ℝ) := by simp

/-! ### Claim 41: Choosing an Anchor Input `x` -/

/-- Strong form of Claim 41: when `20 ≤ k`, `0 < N`, `0 ≤ α`, and
`k^2 * exp (-α * k / 60) ≤ ε / 6` (with `ε = alphaZ (k / 10) f`), there exists `x : Fin k → Fin N`
such that Test 1 passes with probability at least `ε / 3` given `x`, and at least `ε / 3`
fraction of `(k / 10)`-subsets `A` belong to `goodTupleSets (k / 10) f ε α x`. -/
theorem claim41_strong {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {α : ℝ} (hα : 0 ≤ α)
    (hbad : (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) ≤ alphaZ (k / 10) f / 6) :
    let ε := alphaZ (k / 10) f
    let sets := (Finset.univ : Finset (Fin k)).powersetCard (k / 10)
    ∃ x : Fin k → Fin N,
      ε / 3 ≤ (∑ A ∈ sets, zTestPassGivenAX (k / 10) A f x) / (sets.card : ℝ) ∧
      ε / 3 ≤ ((goodTupleSets (k / 10) f ε α x).card : ℝ) / (sets.card : ℝ) := by
  classical
  intro ε sets
  have ht : 2 * (k / 10) ≤ k := by omega
  have hε0 : 0 ≤ ε := alphaZ_nonneg _ _
  have hsets_ne : sets.Nonempty := by
    have hle : k / 10 ≤ (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨A, hA⟩ := Finset.exists_subset_card_eq hle; exact ⟨A, Finset.mem_powersetCard.mpr hA⟩
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by exact_mod_cast hsets_ne.card_pos
  let w₁ : Finset (Fin k) → (Fin k → Fin N) → ℝ := fun A x ↦
    if ε / 2 ≤ zTestPassGivenAX (k / 10) A f x then zTestPassGivenAX (k / 10) A f x else 0
  let w₂ : ∀ A ∈ sets, (Fin k → Fin N) → ℝ := fun A hA x ↦
    if IsExcellentRestriction f ε α (mkRestriction f A (Finset.mem_powersetCard.mp hA).2 x)
    then w₁ A x else 0
  have hw₁_bound : ∀ A x, zTestPassGivenAX (k / 10) A f x ≤ w₁ A x + ε / 2 := fun A x ↦ by
    dsimp [w₁]; split_ifs <;> linarith
  have hw₁_le : ∀ A x, w₁ A x ≤ zTestPassGivenAX (k / 10) A f x := fun A x ↦ by
    dsimp [w₁]; split_ifs; exacts [le_rfl, zTestPassGivenAX_nonneg _ _ _ _]
  have hw₂_le_w₁ : ∀ (A : Finset (Fin k)) (hA : A ∈ sets) x, w₂ A hA x ≤ w₁ A x :=
    fun A hA x ↦ by
      dsimp [w₂]; split_ifs
      · exact le_rfl
      · dsimp [w₁]; split_ifs; exacts [zTestPassGivenAX_nonneg _ _ _ _, le_rfl]
  have hw₁_diff : ∀ (A : Finset (Fin k)) (hA : A ∈ sets) x,
      let hAc : A.card = k / 10 := (Finset.mem_powersetCard.mp hA).2
      w₁ A x ≤ w₂ A hA x +
        (if IsGoodRestriction f ε (mkRestriction f A hAc x) ∧
            ¬ IsExcellentRestriction f ε α (mkRestriction f A hAc x) then 1 else 0) := by
    intro A hA x hAc; dsimp [w₂]
    by_cases hexc : IsExcellentRestriction f ε α (mkRestriction f A hAc x)
    · simp only [hexc, ↓reduceIte, not_true_eq_false, and_false, add_zero, le_rfl]
    · simp only [hexc, ↓reduceIte, not_false_eq_true, and_true, zero_add]; dsimp [w₁]
      by_cases hpass : ε / 2 ≤ zTestPassGivenAX (k / 10) A f x
      · have hgood : IsGoodRestriction f ε (mkRestriction f A hAc x) :=
          (isGoodRestriction_iff _ _ _).mpr
            (hpass.trans (zTestPassGivenAX_le_consistentDensity hN ht A hAc f x))
        simp only [hpass, ↓reduceIte, hgood]; exact zTestPassGivenAX_le_one hN _ _ _ _
      · simp only [hpass, ↓reduceIte]; split_ifs <;> norm_num
  have hcardX : (0 : ℝ) < (Fintype.card (Fin k → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have havg_w₁ : ε / 2 ≤
      uniformAvg (fun x : Fin k → Fin N ↦ (∑ A ∈ sets, w₁ A x) / (sets.card : ℝ)) := by
    have h1 : ε = uniformAvg (fun x : Fin k → Fin N ↦
        (∑ A ∈ sets, zTestPassGivenAX (k / 10) A f x) / (sets.card : ℝ)) := alphaZ_eq_avg_x_A f
    have h2 : uniformAvg (fun x : Fin k → Fin N ↦
        (∑ A ∈ sets, zTestPassGivenAX (k / 10) A f x) / (sets.card : ℝ)) ≤
        uniformAvg (fun x : Fin k → Fin N ↦ (∑ A ∈ sets, w₁ A x) / (sets.card : ℝ)) + ε / 2 := by
      simp_rw [uniformAvg_eq']
      have havg_c : (∑ _x : Fin k → Fin N, (ε / 2)) / (Fintype.card (Fin k → Fin N) : ℝ) =
          ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcardX.ne']
      rw [← havg_c, ← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hcardX.le
      have hc2 : (∑ _A ∈ sets, (ε / 2)) / (sets.card : ℝ) = ε / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hsets_pos.ne']
      rw [← hc2, ← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ hw₁_bound A x) hsets_pos.le
    linarith
  have hbad_avg :
      uniformAvg (fun x : Fin k → Fin N ↦
        (∑ A ∈ sets.attach,
          let hAc : A.1.card = k / 10 := (Finset.mem_powersetCard.mp A.2).2
          if IsGoodRestriction f ε (mkRestriction f A.1 hAc x) ∧
              ¬ IsExcellentRestriction f ε α (mkRestriction f A.1 hAc x) then (1 : ℝ) else 0) /
          (sets.card : ℝ)) ≤ (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) := by
    refine le_trans (le_of_eq ?_) (corollary24_exp hk hN f (ε := ε) hα)
    rw [restrictionDistProb_eq]; simp_rw [uniformProb_eq_uniformAvg, uniformAvg_eq']
    rw [← Finset.sum_div, Finset.sum_comm]
    conv_rhs => rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (Fin k → Fin N) : ℝ)]
    rw [div_div, mul_comm (sets.card : ℝ)]
  have havg_w₂ : ε / 3 ≤
      uniformAvg (fun x : Fin k → Fin N ↦ (∑ A ∈ sets.attach, w₂ A.1 A.2 x) / (sets.card : ℝ)) := by
    have hle :
        uniformAvg (fun x : Fin k → Fin N ↦ (∑ A ∈ sets, w₁ A x) / (sets.card : ℝ)) ≤
          uniformAvg (fun x : Fin k → Fin N ↦ (∑ A ∈ sets.attach, w₂ A.1 A.2 x) / (sets.card : ℝ)) +
          uniformAvg (fun x : Fin k → Fin N ↦
            (∑ A ∈ sets.attach,
              let hAc : A.1.card = k / 10 := (Finset.mem_powersetCard.mp A.2).2
              if IsGoodRestriction f ε (mkRestriction f A.1 hAc x) ∧
                  ¬ IsExcellentRestriction f ε α (mkRestriction f A.1 hAc x)
              then (1 : ℝ) else 0) / (sets.card : ℝ)) := by
      simp_rw [uniformAvg_eq']; rw [← add_div, ← Finset.sum_add_distrib]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hcardX.le
      rw [← add_div, ← Finset.sum_add_distrib, ← Finset.sum_attach sets (fun A ↦ w₁ A x)]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ hw₁_diff A.1 A.2 x)
        hsets_pos.le
    linarith
  have hex : ∃ x : Fin k → Fin N,
      ε / 3 ≤ (∑ A ∈ sets.attach, w₂ A.1 A.2 x) / (sets.card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hlt : uniformAvg (fun x : Fin k → Fin N ↦
        (∑ A ∈ sets.attach, w₂ A.1 A.2 x) / (sets.card : ℝ)) < ε / 3 := by
      rw [uniformAvg_eq', div_lt_iff₀ hcardX]
      calc ∑ x : Fin k → Fin N, (∑ A ∈ sets.attach, w₂ A.1 A.2 x) / (sets.card : ℝ)
          < ∑ _x : Fin k → Fin N, (ε / 3) :=
            Finset.sum_lt_sum_of_nonempty (@Finset.univ_nonempty (Fin k → Fin N) _
              ⟨fun _ ↦ ⟨0, hN⟩⟩) (fun x _ ↦ hnone x)
        _ = (ε / 3) * (Fintype.card (Fin k → Fin N) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    linarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, hx.trans (div_le_div_of_nonneg_right ?_ hsets_pos.le),
    hx.trans (div_le_div_of_nonneg_right ?_ hsets_pos.le)⟩
  · rw [← Finset.sum_attach sets (fun A ↦ zTestPassGivenAX (k / 10) A f x)]
    exact Finset.sum_le_sum fun A _ ↦ (hw₂_le_w₁ A.1 A.2 x).trans (hw₁_le A.1 x)
  · have hsub_sets : goodTupleSets (k / 10) f ε α x ⊆ sets := fun A hA ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        ((mem_goodTupleSets _ _ _ _ _ _).mp hA).1⟩
    have hcard_nat :
        (sets.attach.filter fun A : {A // A ∈ sets} ↦ A.1 ∈ goodTupleSets (k / 10) f ε α x).card =
        (goodTupleSets (k / 10) f ε α x).card :=
      Finset.card_bij (fun A _ ↦ A.1) (fun _ hA ↦ (Finset.mem_filter.mp hA).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun A hA ↦
          ⟨⟨A, hsub_sets hA⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA⟩, rfl⟩)
    have hcard_eq : ((goodTupleSets (k / 10) f ε α x).card : ℝ) =
        ∑ A ∈ sets.attach, if A.1 ∈ goodTupleSets (k / 10) f ε α x then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        mul_one]; exact_mod_cast hcard_nat.symm
    rw [hcard_eq]; refine Finset.sum_le_sum fun A _ ↦ ?_
    have hAc : A.1.card = k / 10 := (Finset.mem_powersetCard.mp A.2).2
    dsimp [w₂, w₁]
    by_cases hexc : IsExcellentRestriction f ε α (mkRestriction f A.1 hAc x)
    · by_cases hpass : ε / 2 ≤ zTestPassGivenAX (k / 10) A.1 f x
      · have hmem : A.1 ∈ goodTupleSets (k / 10) f ε α x :=
          (mem_goodTupleSets _ _ _ _ _ _).mpr ⟨hAc, by linarith, hexc⟩
        simp only [hexc, ↓reduceIte, hpass, hmem]; exact zTestPassGivenAX_le_one hN _ _ _ _
      · simp only [hexc, ↓reduceIte, hpass]; split_ifs <;> norm_num
    · simp only [hexc, ↓reduceIte]; split_ifs <;> norm_num

/-- Claim 41: there exists `x ∈ X₁ ∩ X₂` (`Pr[Test 1 passed | x] ≥ ε / 4` and
`Pr_A[A ∈ goodTupleSets (k / 10) f ε α x] ≥ ε / 8`). -/
theorem claim41 {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {α : ℝ} (hα : 0 ≤ α)
    (hbad : (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) ≤ alphaZ (k / 10) f / 6) :
    let ε := alphaZ (k / 10) f
    let sets := (Finset.univ : Finset (Fin k)).powersetCard (k / 10)
    ∃ x : Fin k → Fin N,
      ε / 4 ≤ (∑ A ∈ sets, zTestPassGivenAX (k / 10) A f x) / (sets.card : ℝ) ∧
      ε / 8 ≤ ((goodTupleSets (k / 10) f ε α x).card : ℝ) / (sets.card : ℝ) := by
  intro ε sets; obtain ⟨x, hx1, hx2⟩ := claim41_strong hk hN f hα hbad
  have hε0 : 0 ≤ ε := alphaZ_nonneg _ _; exact ⟨x, by linarith, by linarith⟩

/-! ### Claim 43: Density of Consistent Inputs `Z_A` -/

private abbrev ZPairSpace (k N : ℕ) (A B : Finset (Fin k)) :=
  ((Aᶜ : Finset (Fin k)) → Fin N) × ((Bᶜ : Finset (Fin k)) → Fin N)

private lemma bs_compl_pos {k : ℕ} (hk : 20 ≤ k) {A : Finset (Fin k)} (hA : A.card = k / 10) :
    (0 : ℝ) < ((Aᶜ.powersetCard (k / 10)).card : ℝ) := by
  have hle : k / 10 ≤ Aᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hA]; omega
  obtain ⟨B, hB⟩ := Finset.exists_subset_card_eq hle
  exact_mod_cast Finset.card_pos.mpr ⟨B, Finset.mem_powersetCard.mpr hB⟩

private def zSample {k N : ℕ} (A B : Finset (Fin k)) (x : Fin k → Fin N)
    (p : ZPairSpace k N A B) : Fin k → Fin N :=
  glueTuple B (restrictTuple B (glueTuple A (restrictTuple A x) p.1)) p.2

private lemma fiber_card_z_eq {k N t : ℕ} (A B : Finset (Fin k))
    (hA : A.card = t) (hB : B.card = t) (hBAc : B ⊆ Aᶜ) (x z₀ : Fin k → Fin N) :
    ((Finset.univ : Finset (ZPairSpace k N A B)).filter
      (fun p ↦ zSample A B x p = z₀)).card = N ^ ((k - t) - t) := by
  classical
  let R : Finset (Fin k) := Aᶜ \ B
  have hR_card : R.card = (k - t) - t := by
    rw [Finset.card_sdiff_of_subset hBAc, Finset.card_compl, Fintype.card_fin, hA, hB]
  let e : {p : ZPairSpace k N A B // zSample A B x p = z₀} ≃ (R → Fin N) :=
    { toFun := fun ⟨p, _⟩ i ↦ p.1 ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
      invFun := fun r ↦
        ⟨(fun i ↦ if hiB : i.1 ∈ B then z₀ i.1 else r ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiB⟩⟩,
          restrictTuple Bᶜ z₀), by
          funext i
          by_cases hiB : i ∈ B
          · rw [zSample, glueTuple_of_mem' hiB]
            change glueTuple A (restrictTuple A x) _ i = z₀ i
            rw [glueTuple_of_not_mem' (Finset.mem_compl.mp (hBAc hiB))]; simp [hiB]
          · rw [zSample, glueTuple_of_not_mem' hiB]; rfl⟩
      left_inv := fun ⟨⟨w, u⟩, hwu⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · funext ⟨i, hiAc⟩
          by_cases hiB : i ∈ B
          · simp only [hiB, ↓reduceDIte]
            have h1 := congrFun hwu i; rw [zSample, glueTuple_of_mem' hiB] at h1
            change glueTuple A (restrictTuple A x) w i = z₀ i at h1
            rw [glueTuple_of_not_mem' (Finset.mem_compl.mp hiAc)] at h1; exact h1.symm
          · simp [hiB]
        · funext ⟨i, hiBc⟩
          have h1 := congrFun hwu i
          rw [zSample, glueTuple_of_not_mem' (Finset.mem_compl.mp hiBc)] at h1; exact h1.symm
      right_inv := fun r ↦ by funext ⟨i, hiR⟩; simp [(Finset.mem_sdiff.mp hiR).2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hR_card]

private lemma card_filter_fiber_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (P : β → Prop) [DecidablePred P] (c : ℕ)
    (hc : ∀ y, P y → (Finset.univ.filter fun a ↦ g a = y).card = c) :
    (Finset.univ.filter fun a ↦ P (g a)).card = ∑ y : β, if P y then c else 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : P y
  · rw [ite_eq_left hy, ← hc y hy]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy,
      h⟩⟩
  · rw [ite_eq_right hy, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha_mem ha; exact hy (ha ▸ (Finset.mem_filter.mp ha_mem).2)

private lemma claim43_term1_bound {k N M : ℕ} (hk : 99 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {lam' : ℝ} (hlam' : 0 ≤ lam')
    (A : Finset (Fin k)) (hA : A.card = k / 10) (x : Fin k → Fin N)
    (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M) :
    (∑ B ∈ (Aᶜ.powersetCard (k / 10)).attach,
      ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
          approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
            (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩
              (zSample A B.1 x p i.1)))).card : ℝ)) /
      (((Aᶜ.powersetCard (k / 10)).card : ℝ) *
        ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10))) ≤
      Real.exp (-lam' * (k : ℝ) / 60) := by
  classical
  let bs := Aᶜ.powersetCard (k / 10)
  have hbs_pos : (0 : ℝ) < (bs.card : ℝ) := bs_compl_pos (by omega) hA
  have hk_add : (k - k / 10) + (k - k / 10) = k + ((k - k / 10) - k / 10) := by omega
  have hpow_eq : (N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10) =
      (N : ℝ) ^ k * (N : ℝ) ^ ((k - k / 10) - k / 10) := by rw [← pow_add, hk_add, pow_add]
  let P₁ : Finset (Fin k) → (Fin k → Fin N) → Prop := fun B z ↦
    if hBAc : B ⊆ Aᶜ then z ∉ consistentInputs lam' f A gA ∧
      approxEq (lam' * (k : ℝ)) (restrictTuple B (f z)) (fun i : B ↦ gA ⟨i.1, hBAc i.2⟩ (z i.1))
    else False
  have hrew_B : ∀ B ∈ bs.attach,
      (cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
          approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
            (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩
              (zSample A B.1 x p i.1)))).card =
      ∑ z₀ : Fin k → Fin N, if P₁ B.1 z₀ then N ^ ((k - k / 10) - k / 10) else 0 := by
    intro B _; have hBAc : B.1 ⊆ Aᶜ := (Finset.mem_powersetCard.mp B.2).1
    have hB : B.1.card = k / 10 := (Finset.mem_powersetCard.mp B.2).2
    rw [cfilter_eq_filter]
    have heq_f : (Finset.univ.filter fun p : ZPairSpace k N A B.1 ↦
          zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
            approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
              (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (zSample A B.1 x p i.1))) =
        Finset.univ.filter (fun p ↦ P₁ B.1 (zSample A B.1 x p)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁, hBAc, ↓reduceDIte]
    rw [heq_f]
    exact card_filter_fiber_eq (zSample A B.1 x) (P₁ B.1) (N ^ ((k - k / 10) - k / 10))
      (fun z₀ _ ↦ fiber_card_z_eq A B.1 hA hB hBAc x z₀)
  have hsum_cast :
      (∑ B ∈ bs.attach,
        ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
          (fun p ↦ zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
            approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
              (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩
                (zSample A B.1 x p i.1)))).card : ℝ)) =
      (∑ z₀ : Fin k → Fin N, ∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) *
        (N : ℝ) ^ ((k - k / 10) - k / 10) := by
    calc _ = ∑ B ∈ bs.attach, ∑ z₀ : Fin k → Fin N,
            if P₁ B.1 z₀ then ((N : ℝ) ^ ((k - k / 10) - k / 10)) else 0 := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [hrew_B B hB,
            Nat.cast_sum]; exact Finset.sum_congr rfl fun z₀ _ ↦ by split_ifs <;> simp
      _ = ∑ z₀ : Fin k → Fin N, ∑ B ∈ bs.attach,
            (if P₁ B.1 z₀ then (1 : ℝ) else 0) * (N : ℝ) ^ ((k - k / 10) - k / 10) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z₀ _ ↦ Finset.sum_congr rfl fun B _ ↦ by split_ifs <;> simp
      _ = (∑ z₀ : Fin k → Fin N, ∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) *
            (N : ℝ) ^ ((k - k / 10) - k / 10) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
          rw [← Finset.sum_mul, Finset.sum_attach bs (fun B ↦ if P₁ B z₀ then (1 : ℝ) else 0)]
  have hhyper : ∀ z₀ : Fin k → Fin N,
      (∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) / (bs.card : ℝ) ≤
        Real.exp (-lam' * (k : ℝ) / 60) := by
    intro z₀
    by_cases hz₀ : z₀ ∈ consistentInputs lam' f A gA
    · have hzero : ∑ B ∈ bs, (if P₁ B z₀ then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun B hB ↦ by
          have hP0 : ¬ P₁ B z₀ := fun h ↦ by
            dsimp [P₁] at h; rw [dite_eq_left (Finset.mem_powersetCard.mp hB).1] at h; exact h.1 hz₀
          exact ite_eq_right_iff.mpr (fun hy ↦ False.elim (hP0 hy))
      rw [hzero, zero_div]; exact (Real.exp_pos _).le
    · let D' : Finset (Fin k) :=
        (Aᶜ.attach.filter fun i ↦ f z₀ i.1 ≠ gA i (z₀ i.1)).image Subtype.val
      have hDA : D' ⊆ Aᶜ := fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact j.2
      have hD'_card : 20 * lam' * (k : ℝ) ≤ (D'.card : ℝ) := by
        rw [mem_consistentInputs, ← notApproxEq_iff_not, notApproxEq_iff'] at hz₀
        have hcard_eq : (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦
            restrictTuple Aᶜ (f z₀) i ≠ gA i (z₀ i.1)).card = D'.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]; congr 1
        rw [hcard_eq] at hz₀; exact hz₀.le
      have hsub : bs.filter (fun B ↦ P₁ B z₀) ⊆
          bs.filter (fun B ↦ ((B ∩ D').card : ℝ) ≤ lam' * (k : ℝ)) := by
        intro B hB; obtain ⟨hBbs, hPB⟩ := Finset.mem_filter.mp hB
        have hBAc : B ⊆ Aᶜ := (Finset.mem_powersetCard.mp hBbs).1
        have hPB' : approxEq (lam' * (k : ℝ)) (restrictTuple B (f z₀))
            (fun i : B ↦ gA ⟨i.1, hBAc i.2⟩ (z₀ i.1)) := by
          dsimp [P₁] at hPB; rw [dite_eq_left hBAc] at hPB; exact hPB.2
        rw [approxEq_iff'] at hPB'
        have hinter_eq : (B ∩ D').card =
            (Finset.univ.filter fun i : B ↦
              restrictTuple B (f z₀) i ≠ gA ⟨i.1, hBAc i.2⟩ (z₀ i.1)).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_
            (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
          · intro i hi; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · intro ⟨i, hiB⟩ hi
            exact ⟨i, Finset.mem_inter.mpr ⟨hiB, Finset.mem_image.mpr
              ⟨⟨i, hBAc hiB⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩⟩, rfl⟩
        exact Finset.mem_filter.mpr ⟨hBbs, by rwa [hinter_eq]⟩
      have hsum_filt : (∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) =
          ((bs.filter fun B ↦ P₁ B z₀).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_filt]
      exact (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        hbs_pos.le).trans (claim43_hypergeom_lower hk hA hDA hlam' hD'_card)
  change (∑ B ∈ bs.attach, _) / ((bs.card : ℝ) * ((N : ℝ) ^ (k - k / 10) *
    (N : ℝ) ^ (k - k / 10))) ≤ _
  rw [hsum_cast, hpow_eq]
  have hpow_ne : (N : ℝ) ^ ((k - k / 10) - k / 10) ≠ 0 := by positivity
  have hcardX : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hdiv_eq :
      (∑ z₀ : Fin k → Fin N, ∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) *
          (N : ℝ) ^ ((k - k / 10) - k / 10) /
        ((bs.card : ℝ) * ((N : ℝ) ^ k * (N : ℝ) ^ ((k - k / 10) - k / 10))) =
      (∑ z₀ : Fin k → Fin N,
          (∑ B ∈ bs, if P₁ B z₀ then (1 : ℝ) else 0) / (bs.card : ℝ)) / (N : ℝ) ^ k := by
    rw [← mul_assoc (bs.card : ℝ), mul_div_mul_right _ _ hpow_ne, Finset.sum_div]
    simp_rw [← div_div]; rw [← Finset.sum_div]
  rw [hdiv_eq]
  calc _ ≤ (∑ _z₀ : Fin k → Fin N, Real.exp (-lam' * (k : ℝ) / 60)) / (N : ℝ) ^ k :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun z₀ _ ↦ hhyper z₀) (by positivity)
    _ = Real.exp (-lam' * (k : ℝ) / 60) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX,
          mul_div_cancel_left₀ _ (by positivity)]

private lemma claim43_term2_bound {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {lam' dpErr : ℝ}
    (A : Finset (Fin k)) (hA : A.card = k / 10) (x : Fin k → Fin N)
    (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (hdp : ((cfilter (consistentStrings f (mkRestriction f A hA x)) fun w ↦
        notApproxEq (lam' * (k : ℝ)) (restrictedFun f (mkRestriction f A hA x) w)
          (fun i ↦ gA i (w i))).card : ℝ) /
      ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) ≤ dpErr)
    (hdp_nn : 0 ≤ dpErr) :
    (∑ B ∈ (Aᶜ.powersetCard (k / 10)).attach,
      ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
              (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩ (y i.1)))).card :
        ℝ)) /
      (((Aᶜ.powersetCard (k / 10)).card : ℝ) *
        ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10))) ≤ dpErr := by
  classical
  let bs := Aᶜ.powersetCard (k / 10)
  have hbs_pos : (0 : ℝ) < (bs.card : ℝ) := bs_compl_pos hk hA
  let badW : Finset ((Aᶜ : Finset (Fin k)) → Fin N) :=
    cfilter (consistentStrings f (mkRestriction f A hA x)) fun w ↦
      notApproxEq (lam' * (k : ℝ)) (restrictedFun f (mkRestriction f A hA x) w) (fun i ↦ gA i (w i))
  have hper_B : ∀ B ∈ bs.attach,
      (cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
              (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩ (y i.1)))).card ≤
      badW.card * N ^ (k - k / 10) := by
    intro B _; have hBAc : B.1 ⊆ Aᶜ := (Finset.mem_powersetCard.mp B.2).1
    have hB : B.1.card = k / 10 := (Finset.mem_powersetCard.mp B.2).2
    rw [cfilter_eq_filter]
    have hsub : (Finset.univ : Finset (ZPairSpace k N A B.1)).filter
        (fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
              (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (y i.1))) ⊆
        badW ×ˢ (Finset.univ : Finset ((B.1ᶜ : Finset (Fin k)) → Fin N)) := by
      intro ⟨w, u⟩ hp; obtain ⟨hcons, hna⟩ := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_product]; refine ⟨mem_cfilter.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · exact (mem_consistentStrings f (mkRestriction f A hA x) w).mpr hcons.symm
      · rw [notApproxEq_iff'] at hna ⊢
        let mapI : B.1 → (Aᶜ : Finset (Fin k)) := fun i ↦ ⟨i.1, hBAc i.2⟩
        have hinj : (Finset.univ.filter fun i : B.1 ↦
            restrictTuple B.1 (f (glueTuple A (restrictTuple A x) w)) i ≠
              gA ⟨i.1, hBAc i.2⟩ (glueTuple A (restrictTuple A x) w i.1)).card ≤
            (Finset.univ.filter fun i : ((mkRestriction f A hA x).Aᶜ : Finset (Fin k)) ↦
              restrictedFun f (mkRestriction f A hA x) w i ≠ gA i (w i)).card := by
          refine Finset.card_le_card_of_injOn mapI ?_
            (fun _ _ _ _ h ↦ Subtype.ext (by simpa [mapI] using congrArg Subtype.val h))
          intro i hi
          have hy_eq : glueTuple A (restrictTuple A x) w i.1 = w ⟨i.1, hBAc i.2⟩ :=
            glueTuple_of_not_mem' (Finset.mem_compl.mp (hBAc i.2))
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hne := (Finset.mem_filter.mp hi).2
          rw [restrictTuple_apply', hy_eq] at hne
          change restrictedFun f (mkRestriction f A hA x) w (mapI i) ≠ gA (mapI i) (w (mapI i))
          rw [restrictedFun_mkRestriction_apply]; exact hne
        exact lt_of_lt_of_le hna (by exact_mod_cast hinj)
    calc _ ≤ (badW ×ˢ (Finset.univ : Finset ((B.1ᶜ : Finset (Fin k)) → Fin N))).card :=
          Finset.card_le_card hsub
      _ = badW.card * N ^ (k - k / 10) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hB]
  have hbadW_le : (badW.card : ℝ) / (N : ℝ) ^ (k - k / 10) ≤ dpErr := by
    rcases Nat.eq_zero_or_pos (consistentStrings f (mkRestriction f A hA x)).card with h0 | hVpos
    · have hemp : badW = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        have hm := (mem_cfilter.mp hw).1; rw [Finset.card_eq_zero.mp h0] at hm
        exact Finset.notMem_empty w hm
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; exact hdp_nn
    · have hV_le : ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) ≤
          (N : ℝ) ^ (k - k / 10) := by
        have hle : (consistentStrings f (mkRestriction f A hA x)).card ≤
            Fintype.card (((mkRestriction f A hA x).Aᶜ : Finset (Fin k)) → Fin N) := by
          rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
        rw [card_compl_fun] at hle; exact_mod_cast hle
      calc (badW.card : ℝ) / (N : ℝ) ^ (k - k / 10)
          ≤ (badW.card : ℝ) / ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hVpos) hV_le
        _ ≤ dpErr := hdp
  have hsum_le :
      (∑ B ∈ bs.attach,
        ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
          (fun p ↦
            let y := glueTuple A (restrictTuple A x) p.1
            restrictTuple A (f x) = restrictTuple A (f y) ∧
              notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
                (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩ (y i.1)))).card :
          ℝ)) ≤ (bs.card : ℝ) * ((badW.card : ℝ) * (N : ℝ) ^ (k - k / 10)) := by
    calc _ ≤ ∑ _B ∈ bs.attach, ((badW.card : ℝ) * (N : ℝ) ^ (k - k / 10)) :=
          Finset.sum_le_sum fun B hB ↦ by exact_mod_cast hper_B B hB
      _ = (bs.card : ℝ) * ((badW.card : ℝ) * (N : ℝ) ^ (k - k / 10)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hNt_ne : (N : ℝ) ^ (k - k / 10) ≠ 0 := by positivity
  change (∑ B ∈ bs.attach, _) / ((bs.card : ℝ) * ((N : ℝ) ^ (k - k / 10) *
    (N : ℝ) ^ (k - k / 10))) ≤ _
  calc _ ≤ ((bs.card : ℝ) * ((badW.card : ℝ) * (N : ℝ) ^ (k - k / 10))) /
          ((bs.card : ℝ) * ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10))) :=
        div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = (badW.card : ℝ) / (N : ℝ) ^ (k - k / 10) := by field_simp [hbs_pos.ne', hNt_ne]
    _ ≤ dpErr := hbadW_le

private lemma claim43_term3_eq {k N M : ℕ} (hk : 99 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) (lam' : ℝ)
    (A : Finset (Fin k)) (hA : A.card = k / 10) (x : Fin k → Fin N)
    (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M) :
    (∑ B ∈ (Aᶜ.powersetCard (k / 10)).attach,
      ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA)).card : ℝ)) /
      (((Aᶜ.powersetCard (k / 10)).card : ℝ) *
        ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10))) =
    ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k := by
  classical
  let bs := Aᶜ.powersetCard (k / 10)
  have hbs_pos : (0 : ℝ) < (bs.card : ℝ) := bs_compl_pos (by omega) hA
  have hk_add : (k - k / 10) + (k - k / 10) = k + ((k - k / 10) - k / 10) := by omega
  have hpow_eq : (N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10) =
      (N : ℝ) ^ k * (N : ℝ) ^ ((k - k / 10) - k / 10) := by rw [← pow_add, hk_add, pow_add]
  have hper_B : ∀ B ∈ bs.attach,
      (cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA)).card =
      (consistentInputs lam' f A gA).card * N ^ ((k - k / 10) - k / 10) := by
    intro B _; have hBAc : B.1 ⊆ Aᶜ := (Finset.mem_powersetCard.mp B.2).1
    have hB : B.1.card = k / 10 := (Finset.mem_powersetCard.mp B.2).2
    have hfilt : (Finset.univ.filter fun z₀ ↦ z₀ ∈ consistentInputs lam' f A gA) =
        consistentInputs lam' f A gA := by ext z₀; simp
    rw [cfilter_eq_filter, card_filter_fiber_eq (zSample A B.1 x) (· ∈ consistentInputs lam' f A gA)
      (N ^ ((k - k / 10) - k / 10)) (fun z₀ _ ↦ fiber_card_z_eq A B.1 hA hB hBAc x z₀),
      ← Finset.sum_filter, hfilt, Finset.sum_const, smul_eq_mul]
  have hsum_eq :
      (∑ B ∈ bs.attach,
        ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
          (fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA)).card : ℝ)) =
      (bs.card : ℝ) * (((consistentInputs lam' f A gA).card : ℝ) *
        (N : ℝ) ^ ((k - k / 10) - k / 10)) := by
    have h1 : ∀ B ∈ bs.attach,
        ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
          (fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA)).card : ℝ) =
        ((consistentInputs lam' f A gA).card : ℝ) * (N : ℝ) ^ ((k - k / 10) - k / 10) :=
      fun B hB ↦ by exact_mod_cast hper_B B hB
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  change (∑ B ∈ bs.attach, _) / ((bs.card : ℝ) * ((N : ℝ) ^ (k - k / 10) *
    (N : ℝ) ^ (k - k / 10))) = _
  rw [hsum_eq, hpow_eq]
  have hNpow : (N : ℝ) ^ ((k - k / 10) - k / 10) ≠ 0 := by positivity
  field_simp [hbs_pos.ne', hNpow]

/-- Claim 43 (explicit DP error form): if `gA` has DP error `< ε / 24` on `V_τ` and
`exp (-lam' * k / 60) < ε / 24`, then `ε / 4 ≤ |Z_A| / N^k`. -/
theorem claim43_of_dp {k N M : ℕ} (hk : 99 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' dpErr : ℝ}
    (hlam' : 0 ≤ lam') (hdp_nn : 0 ≤ dpErr) (hdp_lt : dpErr < ε / 24)
    (hexp1 : Real.exp (-lam' * (k : ℝ) / 60) < ε / 24)
    (A : Finset (Fin k)) (hA : A.card = k / 10) (x : Fin k → Fin N)
    (hpass : ε / 3 ≤ zTestPassGivenAX (k / 10) A f x)
    (gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M)
    (hdp : ((cfilter (consistentStrings f (mkRestriction f A hA x)) fun w ↦
        notApproxEq (lam' * (k : ℝ)) (restrictedFun f (mkRestriction f A hA x) w)
          (fun i ↦ gA i (w i))).card : ℝ) /
      ((consistentStrings f (mkRestriction f A hA x)).card : ℝ) ≤ dpErr) :
    ε / 4 ≤ ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k := by
  classical
  by_contra hlt; push Not at hlt
  let bs := Aᶜ.powersetCard (k / 10)
  have hbs_pos : (0 : ℝ) < (bs.card : ℝ) := bs_compl_pos (by omega) hA
  have ht1 := claim43_term1_bound hk hN f hlam' A hA x gA
  have ht2 := claim43_term2_bound (by omega) hN f A hA x gA hdp hdp_nn
  have ht3 := claim43_term3_eq hk hN f lam' A hA x gA
  have hper_B : ∀ B ∈ bs.attach,
      zTestPassGivenABX A B.1 f x ≤
      (((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
          approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
            (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩
              (zSample A B.1 x p i.1)))).card : ℝ) +
      ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
              (fun i : B.1 ↦ gA ⟨i.1, (Finset.mem_powersetCard.mp B.2).1 i.2⟩ (y i.1)))).card :
        ℝ) +
      ((cfilter (Finset.univ : Finset (ZPairSpace k N A B.1))
        (fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA)).card : ℝ)) /
      ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10)) := by
    intro B _; have hBAc : B.1 ⊆ Aᶜ := (Finset.mem_powersetCard.mp B.2).1
    have hB : B.1.card = k / 10 := (Finset.mem_powersetCard.mp B.2).2
    rw [zTestPassGivenABX_eq]
    have hden_eq : (N : ℝ) ^ (k - A.card) * (N : ℝ) ^ (k - B.1.card) =
        (N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10) := by rw [hA, hB]
    rw [hden_eq]; simp_rw [cfilter_eq_filter]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    let U := (Finset.univ : Finset (ZPairSpace k N A B.1))
    have hnat_lhs :
        (∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
          if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
            ((Finset.univ : Finset ((B.1ᶜ : Finset (Fin k)) → Fin N)).filter
              (fun u ↦ restrictTuple B.1 (f (glueTuple B.1 (restrictTuple B.1
                (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B.1 (f (glueTuple A (restrictTuple A x) w)))).card
          else 0) =
        (U.filter fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            restrictTuple B.1 (f (zSample A B.1 x p)) = restrictTuple B.1 (f y)).card := by
      have hfib : ∀ w : (Aᶜ : Finset (Fin k)) → Fin N,
          (if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) then
            ((Finset.univ : Finset ((B.1ᶜ : Finset (Fin k)) → Fin N)).filter
              (fun u ↦ restrictTuple B.1 (f (glueTuple B.1 (restrictTuple B.1
                (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B.1 (f (glueTuple A (restrictTuple A x) w)))).card
          else 0) =
          (U.filter fun p ↦ (p.1 = w) ∧
            restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) p.1)) ∧
              restrictTuple B.1 (f (zSample A B.1 x p)) =
                restrictTuple B.1 (f (glueTuple A (restrictTuple A x) p.1))).card := by
        intro w
        by_cases h1 : restrictTuple A (f x) =
            restrictTuple A (f (glueTuple A (restrictTuple A x) w))
        · rw [ite_eq_left h1]
          refine Finset.card_bij (fun u _ ↦ (w, u))
            (fun u hu ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, rfl, h1, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h ↦ congrArg Prod.snd h) (fun ⟨w', u'⟩ hp ↦ ?_)
          obtain ⟨_, hw', _, h2⟩ := Finset.mem_filter.mp hp; subst hw'
          exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
        · rw [ite_eq_right h1, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨w', u'⟩ _ hc; exact h1 (hc.1 ▸ hc.2.1)
      simp_rw [hfib]; symm
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      congr 1; ext ⟨w', u'⟩; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hsub_u :
        (U.filter fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            restrictTuple B.1 (f (zSample A B.1 x p)) = restrictTuple B.1 (f y)) ⊆
        (U.filter fun p ↦ zSample A B.1 x p ∉ consistentInputs lam' f A gA ∧
          approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f (zSample A B.1 x p)))
            (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (zSample A B.1 x p i.1))) ∪
        (U.filter fun p ↦
          let y := glueTuple A (restrictTuple A x) p.1
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            notApproxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
              (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (y i.1))) ∪
        (U.filter fun p ↦ zSample A B.1 x p ∈ consistentInputs lam' f A gA) := by
      intro p hp; obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      set y := glueTuple A (restrictTuple A x) p.1
      by_cases hz : zSample A B.1 x p ∈ consistentInputs lam' f A gA
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      · by_cases h3 : approxEq (lam' * (k : ℝ)) (restrictTuple B.1 (f y))
            (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (y i.1))
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hz, ?_⟩))
          have hfg : (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (zSample A B.1 x p i.1)) =
              (fun i : B.1 ↦ gA ⟨i.1, hBAc i.2⟩ (y i.1)) := by
            funext i; have hzy : zSample A B.1 x p i.1 = y i.1 := by
              rw [zSample, glueTuple_of_mem' i.2]; rfl
            rw [hzy]
          rwa [h2, hfg]
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, h1, (notApproxEq_iff_not _ _ _).mpr h3⟩))
    rw [hnat_lhs]
    exact_mod_cast (Finset.card_le_card hsub_u).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hbound : zTestPassGivenAX (k / 10) A f x ≤
      Real.exp (-lam' * (k : ℝ) / 60) + dpErr +
        ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k := by
    rw [zTestPassGivenAX_eq, ← Finset.sum_attach bs (fun B ↦ zTestPassGivenABX A B f x)]
    have hsum_le := div_le_div_of_nonneg_right (Finset.sum_le_sum hper_B) hbs_pos.le
    simp only [← Finset.sum_div, Finset.sum_add_distrib, add_div, div_div,
      mul_comm ((N : ℝ) ^ (k - k / 10) * (N : ℝ) ^ (k - k / 10))] at hsum_le
    linarith
  linarith

/-- Claim 43: for any `A ∈ goodTupleSets (k / 10) f ε (lam' / 1600) x`, there exists
`gA : Aᶜ → Fin N → Fin M` such that `ε / 4 ≤ |consistentInputs lam' f A gA| / N^k`. -/
theorem claim43 {k N M : ℕ} (hk : 99 ≤ k) (hN : 0 < N) (hM : 0 < M)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' : ℝ} (hlam' : 0 < lam')
    (hαk : (10 ^ 8 : ℝ) ≤ (lam' / 1600) * (k : ℝ))
    (hα_exp : Real.exp (-(lam' / 1600) * (k : ℝ) / 10 ^ 6) ≤ lam' / 1600)
    (hε_dp : Real.exp (-(lam' / 1600) * (k : ℝ) / (2 * 10 ^ 7)) < ε / 24)
    (hε_hg : Real.exp (-lam' * (k : ℝ) / 60) < ε / 24)
    (x : Fin k → Fin N) {A : Finset (Fin k)}
    (hAx : A ∈ goodTupleSets (k / 10) f ε (lam' / 1600) x) :
    ∃ gA : (Aᶜ : Finset (Fin k)) → Fin N → Fin M,
      ε / 4 ≤ ((consistentInputs lam' f A gA).card : ℝ) / (N : ℝ) ^ k := by
  obtain ⟨hA, hpass, hexc⟩ := (mem_goodTupleSets _ _ _ _ _ _).mp hAx
  have hinst : NeZero M := ⟨Nat.ne_of_gt hM⟩
  have hε_107 : Real.exp (-(lam' / 1600) * (k : ℝ) / 10 ^ 7) < ε := by
    have h1 : Real.exp (-(lam' / 1600) * (k : ℝ) / 10 ^ 7) ≤
        Real.exp (-(lam' / 1600) * (k : ℝ) / (2 * 10 ^ 7)) := Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-(lam' / 1600) * (k : ℝ) / (2 * 10 ^ 7))]
  have hdp := @excellent_is_dp_exp k N M (k / 10) (by omega) le_rfl hN hinst f ε lam' hlam'
    hαk hα_exp hε_107 (mkRestriction f A hA x) hexc
  exact ⟨candidateProductFun f (mkRestriction f A hA x),
    claim43_of_dp hk hN f hlam'.le (Real.exp_pos _).le hε_dp hε_hg A hA x hpass _ hdp⟩

/-! ### Claim 44: Cauchy–Schwarz Pair Intersection Bound -/

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i : ι, ∑ j ∈ s, 2 * f i * f j = (2 * f i) * ∑ j ∈ s, f j :=
      fun i ↦ by rw [Finset.mul_sum]
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hid : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have hexp : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun i j ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      hcross]; rw [← Finset.mul_sum]; ring
  linarith

/-- Claim 44: if `Ax` is nonempty and `∀ A ∈ Ax, (ε / 4) * |Ω| ≤ (Z A).card` (`0 ≤ ε`), then
at least an `ε^2 / 32` fraction of pairs `(A₁, A₂) ∈ Ax ×ˢ Ax` satisfy
`(ε^2 / 32) * |Ω| ≤ (Z A₁ ∩ Z A₂).card`. -/
theorem claim44 {ι Ω : Type*} [DecidableEq Ω] [Fintype Ω]
    (hΩ : 0 < Fintype.card Ω) (Ax : Finset ι) (hAx : Ax.Nonempty) (Z : ι → Finset Ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hZ : ∀ A ∈ Ax, (ε / 4) * (Fintype.card Ω : ℝ) ≤ ((Z A).card : ℝ)) :
    ε ^ 2 / 32 ≤
      (((Ax ×ˢ Ax).filter fun p ↦
          (ε ^ 2 / 32) * (Fintype.card Ω : ℝ) ≤ ((Z p.1 ∩ Z p.2).card : ℝ)).card : ℝ) /
        ((Ax ×ˢ Ax).card : ℝ) := by
  classical
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  have hAx2_pos : (0 : ℝ) < ((Ax ×ˢ Ax).card : ℝ) := by
    rw [Finset.card_product, Nat.cast_mul]; positivity
  have hcard_ind : ∀ s : Finset Ω,
      (s.card : ℝ) = ∑ z : Ω, if z ∈ s then (1 : ℝ) else 0 := fun s ↦ by
    have hfilt : (Finset.univ.filter fun z : Ω ↦ z ∈ s) = s := by ext z; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  let c : Ω → ℝ := fun z ↦ ((Ax.filter fun A ↦ z ∈ Z A).card : ℝ)
  have hS_eq : ∑ p ∈ Ax ×ˢ Ax, ((Z p.1 ∩ Z p.2).card : ℝ) = ∑ z : Ω, (c z) ^ 2 := by
    simp_rw [hcard_ind]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [Finset.sum_product]
    have h2 : ∑ A₁ ∈ Ax, ∑ A₂ ∈ Ax, (if z ∈ Z A₁ ∩ Z A₂ then (1 : ℝ) else 0) =
        (∑ A ∈ Ax, if z ∈ Z A then (1 : ℝ) else 0) *
          (∑ A ∈ Ax, if z ∈ Z A then (1 : ℝ) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₂ _ ↦ ?_
      by_cases h1' : z ∈ Z A₁ <;> by_cases h2' : z ∈ Z A₂ <;> simp [h1', h2']
    rw [h2, ← sq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_c : (Ax.card : ℝ) * (ε / 4) * (Fintype.card Ω : ℝ) ≤ ∑ z : Ω, c z := by
    have hswap : ∑ z : Ω, c z = ∑ A ∈ Ax, ((Z A).card : ℝ) := by
      simp_rw [hcard_ind]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hswap]
    calc (Ax.card : ℝ) * (ε / 4) * (Fintype.card Ω : ℝ)
        = ∑ _A ∈ Ax, ((ε / 4) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ A ∈ Ax, ((Z A).card : ℝ) := Finset.sum_le_sum fun A hA ↦ hZ A hA
  have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset Ω) c
  rw [Finset.card_univ, ← hS_eq] at hcs
  have hS_lb : (ε ^ 2 / 16) * (Ax.card : ℝ) ^ 2 * (Fintype.card Ω : ℝ) ≤
      ∑ p ∈ Ax ×ˢ Ax, ((Z p.1 ∩ Z p.2).card : ℝ) := by
    have hsq : ((Ax.card : ℝ) * (ε / 4) * (Fintype.card Ω : ℝ)) ^ 2 ≤ (∑ z : Ω, c z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsum_c 2
    have hmul : (Fintype.card Ω : ℝ) * ((ε ^ 2 / 16) * (Ax.card : ℝ) ^ 2 * (Fintype.card Ω : ℝ)) ≤
        (Fintype.card Ω : ℝ) * ∑ p ∈ Ax ×ˢ Ax, ((Z p.1 ∩ Z p.2).card : ℝ) := by
      linarith [hsq.trans hcs]
    exact le_of_mul_le_mul_left hmul hΩ_pos
  let goodP := (Ax ×ˢ Ax).filter fun p ↦
    (ε ^ 2 / 32) * (Fintype.card Ω : ℝ) ≤ ((Z p.1 ∩ Z p.2).card : ℝ)
  let badP := (Ax ×ˢ Ax).filter fun p ↦
    ¬ (ε ^ 2 / 32) * (Fintype.card Ω : ℝ) ≤ ((Z p.1 ∩ Z p.2).card : ℝ)
  have hS_ub : ∑ p ∈ Ax ×ˢ Ax, ((Z p.1 ∩ Z p.2).card : ℝ) ≤
      (goodP.card : ℝ) * (Fintype.card Ω : ℝ) +
        ((Ax ×ˢ Ax).card : ℝ) * ((ε ^ 2 / 32) * (Fintype.card Ω : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Ax ×ˢ Ax)
      (fun p ↦ (ε ^ 2 / 32) * (Fintype.card Ω : ℝ) ≤ ((Z p.1 ∩ Z p.2).card : ℝ))]
    refine add_le_add ?_ ?_
    · calc ∑ p ∈ goodP, ((Z p.1 ∩ Z p.2).card : ℝ)
          ≤ ∑ _p ∈ goodP, (Fintype.card Ω : ℝ) :=
            Finset.sum_le_sum fun p _ ↦ by exact_mod_cast Finset.card_le_univ (Z p.1 ∩ Z p.2)
        _ = (goodP.card : ℝ) * (Fintype.card Ω : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    · calc ∑ p ∈ badP, ((Z p.1 ∩ Z p.2).card : ℝ)
          ≤ ∑ _p ∈ badP, ((ε ^ 2 / 32) * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun p hp ↦ (not_le.mp (Finset.mem_filter.mp hp).2).le
        _ = (badP.card : ℝ) * ((ε ^ 2 / 32) * (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Ax ×ˢ Ax).card : ℝ) * ((ε ^ 2 / 32) * (Fintype.card Ω : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le (Ax ×ˢ Ax) _)
              (by positivity)
  have hAx_sq : ((Ax ×ˢ Ax).card : ℝ) = (Ax.card : ℝ) ^ 2 := by
    rw [Finset.card_product, Nat.cast_mul, sq]
  rw [hAx_sq] at hS_ub
  have hcancel : (ε ^ 2 / 32) * (Ax.card : ℝ) ^ 2 * (Fintype.card Ω : ℝ) ≤
      (goodP.card : ℝ) * (Fintype.card Ω : ℝ) := by linarith
  have hgood_ge : (ε ^ 2 / 32) * ((Ax ×ˢ Ax).card : ℝ) ≤ (goodP.card : ℝ) := by
    rw [hAx_sq]; exact le_of_mul_le_mul_right hcancel hΩ_pos
  exact (le_div_iff₀ hAx2_pos).mpr hgood_ge

/-! ### Claim 45: Consistency From Large Overlap `Z_{A₁} ∩ Z_{A₂}` -/

/-- Claim 45: if `|A₁| = |A₂| = k / 10` (`20 ≤ k`), `|(Z_{A₁} ∩ Z_{A₂})| ≥ (ε^2 / 32) * N^k`,
and `32 * exp (-lam' * k / 2) < ε^2`, then `ConsistentProductFuns lam' A₁ A₂ g₁ g₂`. -/
theorem claim45 {k N M : ℕ} (hk : 20 ≤ k) (hN : 0 < N)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {ε lam' : ℝ} (hlam' : 0 ≤ lam')
    {A₁ A₂ : Finset (Fin k)} (hA₁ : A₁.card = k / 10) (hA₂ : A₂.card = k / 10)
    (g₁ : (A₁ᶜ : Finset (Fin k)) → Fin N → Fin M)
    (g₂ : (A₂ᶜ : Finset (Fin k)) → Fin N → Fin M)
    (hinter : (ε ^ 2 / 32) * (N : ℝ) ^ k ≤
      ((consistentInputs lam' f A₁ g₁ ∩ consistentInputs lam' f A₂ g₂).card : ℝ))
    (hexp : 32 * Real.exp (-lam' * (k : ℝ) / 2) < ε ^ 2) :
    ConsistentProductFuns lam' A₁ A₂ g₁ g₂ := by
  classical
  by_contra hnot
  let S₁₂ : Finset (Fin k) := (A₁ ∪ A₂)ᶜ
  have hS₁₂_ge : (4 / 5 : ℝ) * (k : ℝ) ≤ (S₁₂.card : ℝ) := by
    have hle : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card := Finset.card_union_le _ _
    have hc : S₁₂.card = k - (A₁ ∪ A₂).card := by rw [Finset.card_compl, Fintype.card_fin]
    have hnat : 4 * k ≤ 5 * S₁₂.card := by omega
    have hreal : (4 * k : ℝ) ≤ 5 * (S₁₂.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hS₁₂_pos : (0 : ℝ) < (S₁₂.card : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    linarith
  have hi1 : ∀ i : S₁₂, i.1 ∈ A₁ᶜ := fun i ↦
    Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp i.2) (Finset.mem_union_left A₂ h)
  have hi2 : ∀ i : S₁₂, i.1 ∈ A₂ᶜ := fun i ↦
    Finset.mem_compl.mpr fun h ↦ (Finset.mem_compl.mp i.2) (Finset.mem_union_right A₁ h)
  let B : S₁₂ → Fin N → Prop := fun i u ↦ g₁ ⟨i.1, hi1 i⟩ u ≠ g₂ ⟨i.1, hi2 i⟩ u
  let p : S₁₂ → ℝ := fun i ↦ ((Finset.univ.filter fun u : Fin N ↦ B i u).card : ℝ) / (N : ℝ)
  have hmean_gt : 48 * lam' * (k : ℝ) < ∑ i : S₁₂, p i := by
    rw [consistentProductFuns_iff] at hnot; push Not at hnot
    have hsum_eq :
        (∑ i ∈ S₁₂.attach, ((Finset.univ.filter fun u : Fin N ↦
          g₁ ⟨i.1, hi1 i⟩ u ≠ g₂ ⟨i.1, hi2 i⟩ u).card : ℝ) / (N : ℝ)) = ∑ i : S₁₂, p i := by
      rw [← Finset.univ_eq_attach]
    change 60 * lam' < _ / (S₁₂.card : ℝ) at hnot
    rw [hsum_eq, lt_div_iff₀ hS₁₂_pos] at hnot; nlinarith
  have hchern := uniformProb_prod_chernoff_lower hN B (δ := 1 / 6) (μ₀ := 48 * lam' * (k : ℝ))
    (by norm_num) (by norm_num) hmean_gt.le
  have hrew_thresh : (1 - (1 / 6 : ℝ)) * (48 * lam' * (k : ℝ)) = 40 * lam' * (k : ℝ) := by ring
  have hrew_exp : -(1 / 6 : ℝ) ^ 2 * (48 * lam' * (k : ℝ)) / 2 ≤ -lam' * (k : ℝ) / 2 := by
    have : (0 : ℝ) ≤ lam' * (k : ℝ) := mul_nonneg hlam' (Nat.cast_nonneg k); linarith
  rw [hrew_thresh] at hchern
  have hprob_w :
      uniformProb (fun w : S₁₂ → Fin N ↦
        ((Finset.univ.filter fun i : S₁₂ ↦ B i (w i)).card : ℝ) ≤ 40 * lam' * (k : ℝ)) ≤
      Real.exp (-lam' * (k : ℝ) / 2) := hchern.trans (Real.exp_le_exp.mpr hrew_exp)
  let goodW := Finset.univ.filter fun w : S₁₂ → Fin N ↦
    ((Finset.univ.filter fun i : S₁₂ ↦ B i (w i)).card : ℝ) ≤ 40 * lam' * (k : ℝ)
  have hgoodW_card : (goodW.card : ℝ) ≤ Real.exp (-lam' * (k : ℝ) / 2) * (N : ℝ) ^ S₁₂.card := by
    rw [uniformProb_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hprob_w
    push_cast at hprob_w; exact (div_le_iff₀ (by positivity)).mp hprob_w
  have hZ_sub : ∀ z ∈ consistentInputs lam' f A₁ g₁ ∩ consistentInputs lam' f A₂ g₂,
      restrictTuple S₁₂ z ∈ goodW := by
    intro z hz
    rw [Finset.mem_inter, mem_consistentInputs, mem_consistentInputs] at hz
    simp only [approxEq_iff'] at hz
    let map1 : S₁₂ → (A₁ᶜ : Finset (Fin k)) := fun i ↦ ⟨i.1, hi1 i⟩
    let map2 : S₁₂ → (A₂ᶜ : Finset (Fin k)) := fun i ↦ ⟨i.1, hi2 i⟩
    have hcard1 : (Finset.univ.filter fun i : S₁₂ ↦ f z i.1 ≠ g₁ ⟨i.1, hi1 i⟩ (z i.1)).card ≤
        (Finset.univ.filter fun i : (A₁ᶜ : Finset (Fin k)) ↦
          restrictTuple A₁ᶜ (f z) i ≠ g₁ i (z i.1)).card :=
      Finset.card_le_card_of_injOn map1
        (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
        (fun _ _ _ _ h ↦ Subtype.ext (by simpa [map1] using congrArg Subtype.val h))
    have hcard2 : (Finset.univ.filter fun i : S₁₂ ↦ f z i.1 ≠ g₂ ⟨i.1, hi2 i⟩ (z i.1)).card ≤
        (Finset.univ.filter fun i : (A₂ᶜ : Finset (Fin k)) ↦
          restrictTuple A₂ᶜ (f z) i ≠ g₂ i (z i.1)).card :=
      Finset.card_le_card_of_injOn map2
        (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩))
        (fun _ _ _ _ h ↦ Subtype.ext (by simpa [map2] using congrArg Subtype.val h))
    have hsub_B : (Finset.univ.filter fun i : S₁₂ ↦ B i (restrictTuple S₁₂ z i)) ⊆
        (Finset.univ.filter fun i : S₁₂ ↦ f z i.1 ≠ g₁ ⟨i.1, hi1 i⟩ (z i.1)) ∪
          (Finset.univ.filter fun i : S₁₂ ↦ f z i.1 ≠ g₂ ⟨i.1, hi2 i⟩ (z i.1)) := by
      intro i hi; have hne := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_contra hnot_u; push Not at hnot_u
      exact hne ((hnot_u.1 (Finset.mem_univ _)).symm.trans (hnot_u.2 (Finset.mem_univ _)))
    have hle_B : ((Finset.univ.filter fun i : S₁₂ ↦ B i (restrictTuple S₁₂ z i)).card : ℝ) ≤
        ((Finset.univ.filter fun i : (A₁ᶜ : Finset (Fin k)) ↦
          restrictTuple A₁ᶜ (f z) i ≠ g₁ i (z i.1)).card : ℝ) +
        ((Finset.univ.filter fun i : (A₂ᶜ : Finset (Fin k)) ↦
          restrictTuple A₂ᶜ (f z) i ≠ g₂ i (z i.1)).card : ℝ) := by
      exact_mod_cast ((Finset.card_le_card hsub_B).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add hcard1 hcard2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hz.1, hz.2]⟩
  have hZ_card : ((consistentInputs lam' f A₁ g₁ ∩ consistentInputs lam' f A₂ g₂).card : ℝ) ≤
      (goodW.card : ℝ) * (N : ℝ) ^ (k - S₁₂.card) := by
    have hsub_prod : consistentInputs lam' f A₁ g₁ ∩ consistentInputs lam' f A₂ g₂ ⊆
        (goodW ×ˢ (Finset.univ : Finset ((S₁₂ᶜ : Finset (Fin k)) → Fin N))).image
          (fun p ↦ glueTuple S₁₂ p.1 p.2) := by
      intro z hz; rw [Finset.mem_image]
      exact ⟨(restrictTuple S₁₂ z, restrictTuple S₁₂ᶜ z),
        Finset.mem_product.mpr ⟨hZ_sub z hz, Finset.mem_univ _⟩, glueTuple_restrictTuple S₁₂ z⟩
    have hnat_le := (Finset.card_le_card hsub_prod).trans Finset.card_image_le
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hnat_le
    exact_mod_cast hnat_le
  have hpow_k : (N : ℝ) ^ S₁₂.card * (N : ℝ) ^ (k - S₁₂.card) = (N : ℝ) ^ k := by
    have hle : S₁₂.card ≤ k := by simpa using Finset.card_le_univ S₁₂
    rw [← pow_add, Nat.add_sub_of_le hle]
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ k := by positivity
  have hfinal : ((consistentInputs lam' f A₁ g₁ ∩ consistentInputs lam' f A₂ g₂).card : ℝ) ≤
      Real.exp (-lam' * (k : ℝ) / 2) * (N : ℝ) ^ k := by
    calc _ ≤ (goodW.card : ℝ) * (N : ℝ) ^ (k - S₁₂.card) := hZ_card
      _ ≤ (Real.exp (-lam' * (k : ℝ) / 2) * (N : ℝ) ^ S₁₂.card) * (N : ℝ) ^ (k - S₁₂.card) :=
          mul_le_mul_of_nonneg_right hgoodW_card (by positivity)
      _ = Real.exp (-lam' * (k : ℝ) / 2) * (N : ℝ) ^ k := by rw [mul_assoc, hpow_k]
  have hlt : Real.exp (-lam' * (k : ℝ) / 2) * (N : ℝ) ^ k < (ε ^ 2 / 32) * (N : ℝ) ^ k :=
    mul_lt_mul_of_pos_right (by linarith) hNk_pos
  linarith

/-! ### Claim 40: Summary of Section 5.2 -/

/-- Explicit-bounds form of Claim 40: produces `x : Fin k → Fin N` and local direct product
functions `gA` for every `A ∈ goodTupleSets (k / 10) f ε (lam' / 1600) x` satisfying density,
per-`A` consistency, and `ε^2 / 32` pairwise consistency. -/
theorem claim40_of_bounds {k N M : ℕ} (hk : 99 ≤ k) (hN : 0 < N) (hM : 0 < M)
    (f : (Fin k → Fin N) → (Fin k → Fin M)) {lam' : ℝ} (hlam' : 0 < lam')
    (hαk : (10 ^ 8 : ℝ) ≤ (lam' / 1600) * (k : ℝ))
    (hα_exp : Real.exp (-(lam' / 1600) * (k : ℝ) / 10 ^ 6) ≤ lam' / 1600)
    (hbad : (k : ℝ) ^ 2 * Real.exp (-(lam' / 1600) * (k : ℝ) / 60) ≤ alphaZ (k / 10) f / 6)
    (hε_dp : Real.exp (-(lam' / 1600) * (k : ℝ) / (2 * 10 ^ 7)) < alphaZ (k / 10) f / 24)
    (hε_hg : Real.exp (-lam' * (k : ℝ) / 60) < alphaZ (k / 10) f / 24)
    (hε_45 : 32 * Real.exp (-lam' * (k : ℝ) / 2) < (alphaZ (k / 10) f) ^ 2) :
    let ε := alphaZ (k / 10) f
    let α := lam' / 1600
    ∃ (x : Fin k → Fin N)
      (gA : ∀ A ∈ goodTupleSets (k / 10) f ε α x, (Aᶜ : Finset (Fin k)) → Fin N → Fin M),
      let Ax := goodTupleSets (k / 10) f ε α x
      ε / 4 ≤ (Ax.card : ℝ) / (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) ∧
      (∀ (A : Finset (Fin k)) (hA : A ∈ Ax),
        ε / 4 ≤ ((consistentInputs lam' f A (gA A hA)).card : ℝ) / (N : ℝ) ^ k) ∧
      ε ^ 2 / 32 ≤
        ((cfilter (Ax.attach ×ˢ Ax.attach) fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
          ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1 p.1.2) (gA p.2.1 p.2.2)).card : ℝ) /
        ((Ax.attach ×ˢ Ax.attach).card : ℝ) := by
  classical
  intro ε α
  have hα_pos : 0 < α := by positivity
  obtain ⟨x, _, hx2⟩ := claim41_strong (by omega) hN f hα_pos.le hbad
  let Ax := goodTupleSets (k / 10) f ε α x
  have hε_pos : 0 < ε := by linarith [Real.exp_pos (-lam' * (k : ℝ) / 60)]
  have hAx_frac : ε / 4 ≤ (Ax.card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) := by linarith
  have hAx_ne : Ax.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : (Ax.card : ℝ) /
        (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) = 0 := by simp [hemp]
    linarith
  have hex_g : ∀ A : {A // A ∈ Ax}, ∃ g : (A.1ᶜ : Finset (Fin k)) → Fin N → Fin M,
      ε / 4 ≤ ((consistentInputs lam' f A.1 g).card : ℝ) / (N : ℝ) ^ k :=
    fun A ↦ claim43 hk hN hM f hlam' hαk hα_exp hε_dp hε_hg x A.2
  choose gA_sub hgA_sub using hex_g
  let gA : ∀ A ∈ Ax, (Aᶜ : Finset (Fin k)) → Fin N → Fin M := fun A hA ↦ gA_sub ⟨A, hA⟩
  have hgA_dens : ∀ (A : Finset (Fin k)) (hA : A ∈ Ax),
      ε / 4 ≤ ((consistentInputs lam' f A (gA A hA)).card : ℝ) / (N : ℝ) ^ k :=
    fun A hA ↦ hgA_sub ⟨A, hA⟩
  refine ⟨x, gA, hAx_frac, hgA_dens, ?_⟩
  let Z : {A // A ∈ Ax} → Finset (Fin k → Fin N) :=
    fun A ↦ consistentInputs lam' f A.1 (gA A.1 A.2)
  have hcardX : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hZ : ∀ A ∈ Ax.attach,
      (ε / 4) * (Fintype.card (Fin k → Fin N) : ℝ) ≤ ((Z A).card : ℝ) := fun A _ ↦ by
    rw [hcardX]; exact (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ k)).mp (hgA_dens A.1 A.2)
  have h44 := claim44 (Ω := Fin k → Fin N)
    (by rw [Fintype.card_fun, Fintype.card_fin]; positivity) Ax.attach hAx_ne.attach Z hε_pos.le hZ
  have hsub : (Ax.attach ×ˢ Ax.attach).filter (fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
        (ε ^ 2 / 32) * (Fintype.card (Fin k → Fin N) : ℝ) ≤ ((Z p.1 ∩ Z p.2).card : ℝ)) ⊆
      cfilter (Ax.attach ×ˢ Ax.attach) (fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
        ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1 p.1.2) (gA p.2.1 p.2.2)) := by
    intro p hp; obtain ⟨hp_mem, hinter⟩ := Finset.mem_filter.mp hp; rw [hcardX] at hinter
    have hA₁ : p.1.1.card = k / 10 := ((mem_goodTupleSets _ _ _ _ _ _).mp p.1.2).1
    have hA₂ : p.2.1.card = k / 10 := ((mem_goodTupleSets _ _ _ _ _ _).mp p.2.2).1
    exact mem_cfilter.mpr
      ⟨hp_mem, claim45 (by omega) hN f hlam'.le hA₁ hA₂ _ _ hinter hε_45⟩
  exact h44.trans (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
    (Nat.cast_nonneg _))

/-- Claim 40: there exists `δ > 0` such that for all `lam' > 0`, for all sufficiently large `k`,
if `exp (-δ * lam' * k) ≤ alphaZ (k / 10) f`, then there exist `x` and local DP functions `gA`
for `A ∈ goodTupleSets (k / 10) f ε (lam' / 1600) x` satisfying density `ε / 4`, per-`A`
consistency `ε / 4`, and pairwise consistency `ε^2 / 32`. -/
theorem claim40 :
    ∃ δ > 0, ∀ lam' > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N M : ℕ, 0 < N → 0 < M →
      ∀ f : (Fin k → Fin N) → (Fin k → Fin M),
        let ε := alphaZ (k / 10) f
        let α := lam' / 1600
        Real.exp (-δ * lam' * (k : ℝ)) ≤ ε →
        ∃ (x : Fin k → Fin N)
          (gA : ∀ A ∈ goodTupleSets (k / 10) f ε α x, (Aᶜ : Finset (Fin k)) → Fin N → Fin M),
          let Ax := goodTupleSets (k / 10) f ε α x
          ε / 4 ≤ (Ax.card : ℝ) /
            (((Finset.univ : Finset (Fin k)).powersetCard (k / 10)).card : ℝ) ∧
          (∀ (A : Finset (Fin k)) (hA : A ∈ Ax),
            ε / 4 ≤ ((consistentInputs lam' f A (gA A hA)).card : ℝ) / (N : ℝ) ^ k) ∧
          ε ^ 2 / 32 ≤
            ((cfilter (Ax.attach ×ˢ Ax.attach) fun p : {A // A ∈ Ax} × {A // A ∈ Ax} ↦
              ConsistentProductFuns lam' p.1.1 p.2.1 (gA p.1.1 p.1.2) (gA p.2.1 p.2.2)).card :
              ℝ) /
            ((Ax.attach ×ˢ Ax.attach).card : ℝ) := by
  refine ⟨1 / 10 ^ 12, by norm_num, fun lam' hlam' ↦ ?_⟩
  let α : ℝ := lam' / 1600; have hα : 0 < α := by positivity
  let k₀ : ℕ := max 99 (max (Nat.ceil ((10 : ℝ) ^ 8 / α))
    (max (Nat.ceil ((10 : ℝ) ^ 6 / α ^ 2))
      (max (Nat.ceil (36 * (10 ^ 5 : ℝ) ^ 3 / lam' ^ 3)) (Nat.ceil (10 ^ 12 / lam')))))
  refine ⟨k₀, fun k hk N M hN hM f hε ↦ ?_⟩
  have hk99 : 99 ≤ k := le_trans (le_max_left _ _) hk
  have hk_m1 : Nat.ceil ((10 : ℝ) ^ 8 / α) ≤ k := by omega
  have hk_m2 : Nat.ceil ((10 : ℝ) ^ 6 / α ^ 2) ≤ k := by omega
  have hk_m3 : Nat.ceil (36 * (10 ^ 5 : ℝ) ^ 3 / lam' ^ 3) ≤ k := by omega
  have hk_m4 : Nat.ceil (10 ^ 12 / lam') ≤ k := by omega
  have hαk : (10 ^ 8 : ℝ) ≤ α * (k : ℝ) := by
    have h1 : (10 ^ 8 / α : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_m1)
    linarith [(div_le_iff₀ hα).mp h1]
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
  have hlamk_12 : (10 ^ 12 : ℝ) ≤ lam' * (k : ℝ) := by
    have h1 : (10 ^ 12 / lam' : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk_m4)
    linarith [(div_le_iff₀ hlam').mp h1]
  have hbad : (k : ℝ) ^ 2 * Real.exp (-α * (k : ℝ) / 60) ≤ alphaZ (k / 10) f / 6 := by
    have hk_ceil : 36 * (10 ^ 5 : ℝ) ^ 3 / lam' ^ 3 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hk_m3)
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ lam' * (k : ℝ) / 10 ^ 5) 4
    have hterm3 : (lam' * (k : ℝ) / 10 ^ 5) ^ 3 / 6 ≤
        ∑ i ∈ Finset.range 4, (lam' * (k : ℝ) / 10 ^ 5) ^ i / (i.factorial : ℝ) := by
      simpa [Nat.factorial] using Finset.single_le_sum
        (f := fun i ↦ (lam' * (k : ℝ) / 10 ^ 5) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (by decide : 3 ∈ Finset.range 4)
    have hpoly : 6 * (k : ℝ) ^ 2 ≤ (lam' * (k : ℝ) / 10 ^ 5) ^ 3 / 6 := by
      have h1 := (div_le_iff₀ (pow_pos hlam' 3)).mp hk_ceil
      have h3 : (lam' * (k : ℝ) / 10 ^ 5) ^ 3 / 6 =
          ((k : ℝ) * lam' ^ 3) * (k : ℝ) ^ 2 / (6 * (10 ^ 5) ^ 3) := by ring
      rw [h3, le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg (k : ℝ)]
    have hk2_exp : 6 * (k : ℝ) ^ 2 ≤ Real.exp (lam' * (k : ℝ) / 10 ^ 5) :=
      hpoly.trans (hterm3.trans hsum)
    have hmul := mul_le_mul_of_nonneg_right hk2_exp (Real.exp_pos (-α * (k : ℝ) / 60)).le
    have hcomb : Real.exp (lam' * (k : ℝ) / 10 ^ 5) * Real.exp (-α * (k : ℝ) / 60) ≤
        Real.exp (-(1 / 10 ^ 12) * lam' * (k : ℝ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by dsimp [α]; linarith)
    linarith
  have hε_dp : Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) < alphaZ (k / 10) f / 24 := by
    have hgap : (24 : ℝ) < Real.exp ((1 / (32 * 10 ^ 9) - 1 / 10 ^ 12) * lam' * (k : ℝ)) := by
      linarith [Real.add_one_le_exp ((1 / (32 * 10 ^ 9) - 1 / 10 ^ 12) * lam' * (k : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hgap (Real.exp_pos (-α * (k : ℝ) / (2 * 10 ^ 7)))
    have hcomb : Real.exp ((1 / (32 * 10 ^ 9) - 1 / 10 ^ 12) * lam' * (k : ℝ)) *
          Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) =
        Real.exp (-(1 / 10 ^ 12) * lam' * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [α]; ring
    rw [hcomb] at hmul; linarith
  have hε_hg : Real.exp (-lam' * (k : ℝ) / 60) < alphaZ (k / 10) f / 24 := by
    have hle : Real.exp (-lam' * (k : ℝ) / 60) ≤ Real.exp (-α * (k : ℝ) / (2 * 10 ^ 7)) := by
      apply Real.exp_le_exp.mpr; dsimp [α]; linarith
    linarith
  have hε_45 : 32 * Real.exp (-lam' * (k : ℝ) / 2) < (alphaZ (k / 10) f) ^ 2 := by
    have hgap : (32 : ℝ) < Real.exp ((1 / 2 - 2 / 10 ^ 12) * lam' * (k : ℝ)) := by
      linarith [Real.add_one_le_exp ((1 / 2 - 2 / 10 ^ 12) * lam' * (k : ℝ))]
    have hmul := mul_lt_mul_of_pos_right hgap (Real.exp_pos (-lam' * (k : ℝ) / 2))
    have hcomb : Real.exp ((1 / 2 - 2 / 10 ^ 12) * lam' * (k : ℝ)) *
          Real.exp (-lam' * (k : ℝ) / 2) =
        (Real.exp (-(1 / 10 ^ 12) * lam' * (k : ℝ))) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    rw [hcomb] at hmul
    have hsq : (Real.exp (-(1 / 10 ^ 12) * lam' * (k : ℝ))) ^ 2 ≤ (alphaZ (k / 10) f) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hε 2
    linarith
  exact claim40_of_bounds hk99 hN hM f hlam' hαk hα_exp hbad hε_dp hε_hg hε_45

end Papers.lipics_ccc_2017_29

end
