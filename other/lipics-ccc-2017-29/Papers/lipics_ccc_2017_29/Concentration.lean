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
public import Mathlib.Data.Fintype.Pi
public import Papers.lipics_ccc_2017_29.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Concentration.AdaptedBernoulli
import PaperLib.Probability.Concentration.HypergeometricConvex

/-!
# Product-Space Concentration Inequalities (`lipics-ccc-2017-29`)

Proves the product-Bernoulli Chernoff bounds (Fact 9), independent `ρ`-subset bounds
(Corollary 10), and finite product Hoeffding bounds (Fact 12) for Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017, DOI
`10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms. Fixed-size subset and permutation
concentration bounds (Claims 11, 52, 54, and Appendix B) live in
`Papers.«lipics-ccc-2017-29».SubsetConcentration`.

## Main results

- **Fact 9 (Chernoff bounds)**: `chernoff_bernoulli_lower`, `chernoff_bernoulli_upper`,
  `chernoff_bernoulli_lower_of_mean_ge`, `chernoff_bernoulli_upper_of_mean_le`, and the Case-1
  counterexample `fact9_literal_mu_sq_counterexample` to the literal `e^{-δ² μ² / 2}` typo.
- **Corollary 10 (`ρ`-subset Chernoff)**: `corollary10_lower`, `corollary10_upper`,
  `corollary10_inter_lower`, `corollary10_inter_upper`, `rhoCorrProb_inter_card_le`,
  `rhoCorrProb_inter_card_ge`, `rhoCorrProb_card_le`, `rhoCorrProb_card_ge`.
- **Fact 12 (Hoeffding bound)**: `hoeffding_one_mgf_le`, `hoeffding_sum_upper`,
  `hoeffding_sum_lower`, `hoeffding_sum_unit_interval`, and the Case-1 counterexample
  `fact12_literal_counterexample` to the literal `2 e^{-t² k}` typo.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

/-! ### 1. Product-Bernoulli Distribution and Fact 9 (Chernoff Bounds) -/

/-- Point mass of `x : ι → Bool` under independent Bernoulli coordinates with means `p i`. -/
@[expose] def bernoulliProdWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∏ i : ι, if x i then p i else 1 - p i

/-- Probability of an event `E` under the product-Bernoulli distribution with means `p`. -/
def bernoulliProdProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (E : (ι → Bool) → Prop) : ℝ :=
  ∑ x : ι → Bool, cite (E x) (bernoulliProdWeight p x) 0

/-- Number of `true` coordinates of `x : ι → Bool`. -/
@[expose] def bernoulliCount {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

theorem bernoulliProdWeight_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : ι → Bool) :
    0 ≤ bernoulliProdWeight p x := by
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases x i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 i]
  · simp only [↓reduceIte]; exact hp0 i

theorem sum_bernoulliProdWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    ∑ x : ι → Bool, bernoulliProdWeight p x = 1 := by
  have h := Fintype.prod_sum (fun i (b : Bool) ↦ if b then p i else 1 - p i)
  simpa [bernoulliProdWeight, Fintype.sum_bool] using h.symm

theorem bernoulliProdProb_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (E : (ι → Bool) → Prop) :
    0 ≤ bernoulliProdProb p E := by
  refine Finset.sum_nonneg fun x _ ↦ ?_
  classical
  rw [cite_eq_ite]
  split_ifs
  · exact bernoulliProdWeight_nonneg hp0 hp1 x
  · exact le_rfl

theorem bernoulliProdProb_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {E₁ E₂ : (ι → Bool) → Prop}
    (h : ∀ x, E₁ x → E₂ x) :
    bernoulliProdProb p E₁ ≤ bernoulliProdProb p E₂ := by
  classical
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [cite_eq_ite, cite_eq_ite]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h x h₁) h₂
  · exact bernoulliProdWeight_nonneg hp0 hp1 x
  · exact le_rfl

theorem bernoulliProdProb_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (E : (ι → Bool) → Prop) :
    bernoulliProdProb p E ≤ 1 := by
  classical
  calc bernoulliProdProb p E
      ≤ ∑ x : ι → Bool, bernoulliProdWeight p x := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [cite_eq_ite]
        split_ifs
        · exact le_rfl
        · exact bernoulliProdWeight_nonneg hp0 hp1 x
    _ = 1 := sum_bernoulliProdWeight p

private lemma bernoulliProd_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (t : ℝ) :
    ∑ x : ι → Bool, bernoulliProdWeight p x * Real.exp (t * (bernoulliCount x : ℝ)) ≤
      Real.exp ((∑ i : ι, p i) * (Real.exp t - 1)) := by
  have hexp_prod : ∀ x : ι → Bool,
      bernoulliProdWeight p x * Real.exp (t * (bernoulliCount x : ℝ)) =
        ∏ i : ι, (if x i then p i * Real.exp t else 1 - p i) := by
    intro x
    have hcount : (bernoulliCount x : ℝ) = ∑ i : ι, if x i then (1 : ℝ) else 0 := by
      simp [bernoulliCount, Finset.sum_boole]
    rw [bernoulliProdWeight, hcount, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> simp
  simp_rw [hexp_prod]
  have hfact := (Fintype.prod_sum (fun i (b : Bool) ↦
    if b then p i * Real.exp t else 1 - p i)).symm
  rw [hfact]
  calc ∏ i : ι, ∑ b : Bool, (if b then p i * Real.exp t else 1 - p i)
      = ∏ i : ι, (1 + p i * (Real.exp t - 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
        ring
    _ ≤ ∏ i : ι, Real.exp (p i * (Real.exp t - 1)) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · have h1 : 0 ≤ p i * Real.exp t := mul_nonneg (hp0 i) (Real.exp_pos t).le
          have h2 : 0 ≤ 1 - p i := by linarith [hp1 i]
          linarith
        · linarith [Real.add_one_le_exp (p i * (Real.exp t - 1))]
    _ = Real.exp ((∑ i : ι, p i) * (Real.exp t - 1)) := by
        rw [← Real.exp_sum, Finset.sum_mul]

/-- Fact 9 (lower tail): multiplicative Chernoff lower-tail bound for independent Bernoulli
variables. -/
theorem chernoff_bernoulli_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ := ∑ i : ι, p i
    bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * μ) ≤
      Real.exp (-δ ^ 2 * μ / 2) := by
  intro μ
  classical
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ hp0 i
  have h1mδ : 0 < 1 - δ := by linarith
  set t : ℝ := Real.log (1 - δ)
  have ht_neg : t < 0 := Real.log_neg h1mδ (by linarith)
  have hexpt : Real.exp t = 1 - δ := Real.exp_log h1mδ
  have hmarkov : bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * μ) *
      Real.exp (t * ((1 - δ) * μ)) ≤
        ∑ x : ι → Bool, bernoulliProdWeight p x * Real.exp (t * (bernoulliCount x : ℝ)) := by
    unfold bernoulliProdProb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [cite_eq_ite]
    split_ifs with hx
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (bernoulliProdWeight_nonneg hp0 hp1 x)
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (bernoulliProdWeight_nonneg hp0 hp1 x) (Real.exp_pos _).le
  have hdiv : bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * μ) ≤
      Real.exp (μ * (Real.exp t - 1) - t * ((1 - δ) * μ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans (bernoulliProd_mgf_le hp0 hp1 t)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hlog : δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ :=
    PaperLib.Probability.chernoff_log_lower_bound hδ0.le hδ1
  rw [hexpt]
  have hmul : μ * (δ ^ 2 / 2) ≤ μ * ((1 - δ) * t + δ) :=
    mul_le_mul_of_nonneg_left hlog hμ0
  linarith

/-- Lower-tail Chernoff bound using a lower bound `μ₀ ≤ ∑ i, p i` on the mean. -/
theorem chernoff_bernoulli_lower_of_mean_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ μ₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hμ : μ₀ ≤ ∑ i : ι, p i) :
    bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * μ₀) ≤
      Real.exp (-δ ^ 2 * μ₀ / 2) := by
  have hmono : bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * μ₀) ≤
      bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * (∑ i : ι, p i)) :=
    bernoulliProdProb_mono hp0 hp1 fun x hx ↦ hx.trans (by nlinarith)
  refine hmono.trans ((chernoff_bernoulli_lower hp0 hp1 hδ0 hδ1).trans (Real.exp_le_exp.mpr ?_))
  nlinarith [sq_nonneg δ]

/-- Upper-tail Chernoff bound using an upper bound `∑ i, p i ≤ μ₀` on the mean. -/
theorem chernoff_bernoulli_upper_of_mean_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ μ₀ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hμ : ∑ i : ι, p i ≤ μ₀) :
    bernoulliProdProb p (fun x ↦ (1 + δ) * μ₀ ≤ (bernoulliCount x : ℝ)) ≤
      Real.exp (-δ ^ 2 * μ₀ / 3) := by
  classical
  have hμ₀ : 0 ≤ μ₀ := (Finset.sum_nonneg fun i _ ↦ hp0 i).trans hμ
  have h1pδ : 0 < 1 + δ := by linarith
  set t : ℝ := Real.log (1 + δ)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hexpt : Real.exp t = 1 + δ := Real.exp_log h1pδ
  have hmarkov : bernoulliProdProb p (fun x ↦ (1 + δ) * μ₀ ≤ (bernoulliCount x : ℝ)) *
      Real.exp (t * ((1 + δ) * μ₀)) ≤
        ∑ x : ι → Bool, bernoulliProdWeight p x * Real.exp (t * (bernoulliCount x : ℝ)) := by
    unfold bernoulliProdProb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [cite_eq_ite]
    split_ifs with hx
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (bernoulliProdWeight_nonneg hp0 hp1 x)
      nlinarith
    · rw [zero_mul]
      exact mul_nonneg (bernoulliProdWeight_nonneg hp0 hp1 x) (Real.exp_pos _).le
  have hmgf : ∑ x : ι → Bool, bernoulliProdWeight p x * Real.exp (t * (bernoulliCount x : ℝ)) ≤
      Real.exp (μ₀ * δ) := by
    refine (bernoulliProd_mgf_le hp0 hp1 t).trans (Real.exp_le_exp.mpr ?_)
    rw [hexpt]
    nlinarith
  have hdiv : bernoulliProdProb p (fun x ↦ (1 + δ) * μ₀ ≤ (bernoulliCount x : ℝ)) ≤
      Real.exp (μ₀ * δ - t * ((1 + δ) * μ₀)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans hmgf
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hbern : δ ^ 2 / (2 * (1 + δ / 3)) ≤ (1 + δ) * t - δ :=
    PaperLib.Probability.bernstein_log_lower_bound hδ0.le
  have h3 : δ ^ 2 / 3 ≤ δ ^ 2 / (2 * (1 + δ / 3)) := by
    have hden : 0 < 2 * (1 + δ / 3) := by linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
    nlinarith [sq_nonneg δ]
  have hmul : μ₀ * (δ ^ 2 / 3) ≤ μ₀ * ((1 + δ) * t - δ) :=
    mul_le_mul_of_nonneg_left (h3.trans hbern) hμ₀
  linarith

/-- Fact 9 (upper tail): multiplicative Chernoff upper-tail bound for independent Bernoulli
variables. -/
theorem chernoff_bernoulli_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ := ∑ i : ι, p i
    bernoulliProdProb p (fun x ↦ (1 + δ) * μ ≤ (bernoulliCount x : ℝ)) ≤
      Real.exp (-δ ^ 2 * μ / 3) :=
  chernoff_bernoulli_upper_of_mean_le hp0 hp1 hδ0 hδ1 le_rfl

/-- Case-1 counterexample to the literal `e^{-δ² μ² / 2}` typo in Fact 9: for `k = 8`,
`p ≡ 1 / 2` (`μ = 4`), and `δ = 1 / 2`, `Pr[X ≤ 2] = 37 / 256 > exp (-2)`. -/
theorem fact9_literal_mu_sq_counterexample :
    ∃ (k : ℕ) (p : Fin k → ℝ) (δ : ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ 0 < δ ∧ δ < 1 ∧
      Real.exp (-δ ^ 2 * (∑ i, p i) ^ 2 / 2) <
        bernoulliProdProb p (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - δ) * (∑ i, p i)) := by
  refine ⟨8, fun _ ↦ (1 / 2 : ℝ), (1 / 2 : ℝ), fun _ ↦ by norm_num, by norm_num, by norm_num, ?_⟩
  have hμ : (∑ _i : Fin 8, (1 / 2 : ℝ)) = 4 := by norm_num
  rw [hμ]
  have hw : ∀ x : Fin 8 → Bool, bernoulliProdWeight (fun _ : Fin 8 ↦ (1 / 2 : ℝ)) x = 1 / 256 := by
    intro x
    unfold bernoulliProdWeight
    have hconst : ∀ i : Fin 8, (if x i then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
      intro i; cases x i <;> norm_num
    simp_rw [hconst]
    norm_num
  have hprob : bernoulliProdProb (fun _ : Fin 8 ↦ (1 / 2 : ℝ))
      (fun x ↦ (bernoulliCount x : ℝ) ≤ (1 - 1 / 2) * 4) = 37 / 256 := by
    unfold bernoulliProdProb
    have hrew : ∀ x : Fin 8 → Bool,
        cite ((bernoulliCount x : ℝ) ≤ (1 - 1 / 2) * 4)
          (bernoulliProdWeight (fun _ : Fin 8 ↦ (1 / 2 : ℝ)) x) 0 =
        if bernoulliCount x ≤ 2 then (1 / 256 : ℝ) else 0 := by
      intro x
      classical
      rw [cite_eq_ite, hw x]
      have hiff : ((bernoulliCount x : ℝ) ≤ (1 - 1 / 2) * 4) ↔ bernoulliCount x ≤ 2 := by
        constructor <;> intro h
        · have : (bernoulliCount x : ℝ) ≤ ((2 : ℕ) : ℝ) := by norm_num at h ⊢; linarith
          exact_mod_cast this
        · have : (bernoulliCount x : ℝ) ≤ (2 : ℕ) := by exact_mod_cast h
          norm_num at this ⊢; linarith
      by_cases h1 : (bernoulliCount x : ℝ) ≤ (1 - 1 / 2) * 4
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
    simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun x : Fin 8 → Bool ↦ bernoulliCount x ≤ 2).card = 37 := by
      let e : (Fin 8 → Bool) ≃ Finset (Fin 8) :=
        { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
          invFun := fun S i ↦ decide (i ∈ S)
          left_inv := fun x ↦ by funext i; cases h : x i <;> simp [h]
          right_inv := fun S ↦ by ext i; simp }
      have hbij : (Finset.univ.filter fun x : Fin 8 → Bool ↦ bernoulliCount x ≤ 2).card =
          (Finset.univ.filter fun S : Finset (Fin 8) ↦ S.card ≤ 2).card := by
        refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h; exact e.injective h
        · intro S hS
          refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          have heq : bernoulliCount (e.symm S) = (e (e.symm S)).card := rfl
          rwa [heq, e.apply_symm_apply]
      rw [hbij]
      have hpart : (Finset.univ.filter fun S : Finset (Fin 8) ↦ S.card ≤ 2) =
          ((Finset.univ : Finset (Fin 8)).powersetCard 0 ∪
            (Finset.univ : Finset (Fin 8)).powersetCard 1) ∪
            (Finset.univ : Finset (Fin 8)).powersetCard 2 := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        omega
      rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · simp [Finset.card_powersetCard, Nat.choose]
      · rw [Finset.disjoint_left]
        intro S h0 h1
        rw [Finset.mem_powersetCard] at h0 h1; omega
      · rw [Finset.disjoint_left]
        intro S h01 h2
        rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at h01
        rw [Finset.mem_powersetCard] at h2
        omega
    rw [hcard]
    norm_num
  rw [hprob]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (2.7 : ℝ) ^ 2 < Real.exp 2 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hnum : (-(1 / 2 : ℝ) ^ 2 * 4 ^ 2 / 2) = -(2 : ℝ) := by norm_num
  rw [hnum, Real.exp_neg]
  rw [inv_lt_comm₀ (Real.exp_pos 2) (by norm_num : (0 : ℝ) < 37 / 256)]
  linarith

/-! ### 2. Corollary 10 (Independent `ρ`-Subset Chernoff) and `rhoCorrProb` Helpers -/

/-- Point mass of `A : Finset ι` when each element of `ι` is included independently w.p. `ρ`. -/
@[expose] def subsetProdWeight {ι : Type*} [Fintype ι] (ρ : ℝ) (A : Finset ι) : ℝ :=
  ρ ^ A.card * (1 - ρ) ^ (Fintype.card ι - A.card)

/-- Probability of an event `E` on subsets `A ⊆ ι` where each element is included independently
w.p. `ρ`. -/
def subsetProdProb {ι : Type*} [Fintype ι] (ρ : ℝ) (E : Finset ι → Prop) : ℝ :=
  ∑ A : Finset ι, cite (E A) (subsetProdWeight ρ A) 0

private lemma subsetProdProb_eq_bernoulliProdProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (E : Finset ι → Prop) :
    subsetProdProb ρ E =
      bernoulliProdProb (fun _ : ι ↦ ρ) (fun x ↦ E (Finset.univ.filter fun i ↦ x i = true)) := by
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun x ↦ Finset.univ.filter fun i ↦ x i = true
      invFun := fun A i ↦ decide (i ∈ A)
      left_inv := fun x ↦ by funext i; cases h : x i <;> simp [h]
      right_inv := fun A ↦ by ext i; simp }
  unfold subsetProdProb bernoulliProdProb
  symm
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hw : bernoulliProdWeight (fun _ : ι ↦ ρ) x = subsetProdWeight ρ (e x) := by
    unfold bernoulliProdWeight subsetProdWeight
    have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι)
      (fun i ↦ x i = true) (fun i ↦ if x i then ρ else 1 - ρ)
    rw [← hsplit]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ x i = true),
        (if x i then ρ else 1 - ρ) = ρ ^ (e x).card := by
      have hcongr : ∏ i ∈ Finset.univ.filter (fun i ↦ x i = true),
          (if x i then ρ else 1 - ρ) =
            ∏ _i ∈ Finset.univ.filter (fun i ↦ x i = true), ρ :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.prod_const]
      rfl
    have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true),
        (if x i then ρ else 1 - ρ) = (1 - ρ) ^ (Fintype.card ι - (e x).card) := by
      have hcongr : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true),
          (if x i then ρ else 1 - ρ) =
            ∏ _i ∈ Finset.univ.filter (fun i ↦ ¬ x i = true), (1 - ρ) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.prod_const]
      congr 1
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (fun i ↦ x i = true)
      rw [Finset.card_univ] at htot
      have hecard : (e x).card = (Finset.univ.filter fun i ↦ x i = true).card := rfl
      omega
    rw [h1, h2]
  dsimp only
  rw [hw]
  rfl

/-- Marginalizing `subsetProdProb` to the intersection `A ∩ D` with a fixed subset `D`. -/
theorem subsetProdProb_inter_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (D : Finset ι) (P : ℕ → Prop) :
    subsetProdProb ρ (fun A ↦ P (A ∩ D).card) =
      subsetProdProb (ι := D) ρ (fun B ↦ P B.card) := by
  let e : Finset ι ≃ Finset D × Finset (Dᶜ : Finset ι) :=
    { toFun := fun A ↦
        (Finset.univ.filter (fun i : D ↦ i.1 ∈ A),
         Finset.univ.filter (fun i : (Dᶜ : Finset ι) ↦ i.1 ∈ A))
      invFun := fun p ↦ p.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        p.2.map ⟨Subtype.val, Subtype.val_injective⟩
      left_inv := fun A ↦ by
        ext i
        by_cases hi : i ∈ D
        · simp [hi]
        · simp [hi]
      right_inv := fun ⟨B, C⟩ ↦ by
        ext ⟨i, hi⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
            exists_eq_right]
          constructor
          · rintro (⟨_, hB⟩ | ⟨hi', _⟩)
            · exact hB
            · exact absurd hi (Finset.mem_compl.mp hi')
          · intro hB; exact Or.inl ⟨hi, hB⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right,
            exists_eq_right]
          constructor
          · rintro (⟨hi', _⟩ | ⟨_, hC⟩)
            · exact absurd hi' (Finset.mem_compl.mp hi)
            · exact hC
          · intro hC; exact Or.inr ⟨hi, hC⟩ }
  unfold subsetProdProb
  rw [Fintype.sum_equiv e _ (fun p ↦ cite (P p.1.card)
      (subsetProdWeight ρ p.1 * subsetProdWeight ρ p.2) 0)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    classical
    simp_rw [cite_eq_ite]
    split_ifs
    · rw [← Finset.mul_sum]
      have hsum : ∑ C : Finset (Dᶜ : Finset ι), subsetProdWeight ρ C = 1 := by
        have h := Fintype.sum_pow_mul_eq_add_pow (ι := (Dᶜ : Finset ι)) ρ (1 - ρ)
        rw [add_sub_cancel, one_pow] at h
        exact h
      rw [hsum, mul_one]
    · simp
  · intro A
    have hcard_inter : (A ∩ D).card = (e A).1.card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_inter.mp hi).1
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hiD⟩ hmem
        simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨i, Finset.mem_inter.mpr ⟨hmem, hiD⟩, rfl⟩
    have hcard_compl : (A ∩ Dᶜ).card = (e A).2.card := by
      refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).2⟩) ?_ ?_ ?_
      · intro i hi
        simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_inter.mp hi).1
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hiDc⟩ hmem
        simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨i, Finset.mem_inter.mpr ⟨hmem, hiDc⟩, rfl⟩
    have hA_card : A.card = (e A).1.card + (e A).2.card := by
      rw [← hcard_inter, ← hcard_compl, ← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp
      · rw [Finset.disjoint_left]
        intro i h1 h2
        exact Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
    have htot_card : Fintype.card ι = Fintype.card D + Fintype.card (Dᶜ : Finset ι) := by
      simp only [Fintype.card_coe, Finset.card_compl]
      have hle : D.card ≤ Fintype.card ι := Finset.card_le_univ D
      omega
    have hle1 : (e A).1.card ≤ Fintype.card D := Finset.card_le_univ _
    have hle2 : (e A).2.card ≤ Fintype.card (Dᶜ : Finset ι) := Finset.card_le_univ _
    have hsub : Fintype.card ι - A.card =
        (Fintype.card D - (e A).1.card) + (Fintype.card (Dᶜ : Finset ι) - (e A).2.card) := by
      omega
    dsimp only
    rw [hcard_inter]
    congr 1
    unfold subsetProdWeight
    rw [hsub, hA_card, pow_add, pow_add]
    ring

/-- Corollary 10 (lower tail): independent `ρ`-subset size lower tail. -/
theorem corollary10_lower {ι : Type*} [Fintype ι]
    {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 < c) (hc1 : c < 1) :
    subsetProdProb ρ (fun A : Finset ι ↦ (A.card : ℝ) ≤ c * ρ * (Fintype.card ι : ℝ)) ≤
      Real.exp (-(1 - c) ^ 2 / 2 * ρ * (Fintype.card ι : ℝ)) := by
  classical
  rw [subsetProdProb_eq_bernoulliProdProb]
  have h := chernoff_bernoulli_lower (p := fun _ : ι ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)
    (δ := 1 - c) (by linarith) (by linarith)
  have hμ : (∑ _i : ι, ρ) = (Fintype.card ι : ℝ) * ρ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  convert h using 2
  · ext x
    have hc : (1 - (1 - c)) * (∑ _i : ι, ρ) = c * ρ * (Fintype.card ι : ℝ) := by
      rw [hμ]; ring
    rw [hc]; rfl
  · rw [hμ]; ring

/-- Corollary 10 (upper tail): independent `ρ`-subset size upper tail. -/
theorem corollary10_upper {ι : Type*} [Fintype ι]
    {ρ c' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc1 : 1 ≤ c') (hc2 : c' ≤ 2) :
    subsetProdProb ρ (fun A : Finset ι ↦ c' * ρ * (Fintype.card ι : ℝ) ≤ (A.card : ℝ)) ≤
      Real.exp (-(c' - 1) ^ 2 / 3 * ρ * (Fintype.card ι : ℝ)) := by
  classical
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · rw [subsetProdProb_eq_bernoulliProdProb]
    have hle := bernoulliProdProb_le_one (p := fun _ : ι ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)
      (fun x ↦ 1 * ρ * (Fintype.card ι : ℝ) ≤ ((Finset.univ.filter fun i ↦ x i = true).card : ℝ))
    simpa using hle
  · rw [subsetProdProb_eq_bernoulliProdProb]
    have h := chernoff_bernoulli_upper (p := fun _ : ι ↦ ρ) (fun _ ↦ hρ0) (fun _ ↦ hρ1)
      (δ := c' - 1) (by linarith) (by linarith)
    have hμ : (∑ _i : ι, ρ) = (Fintype.card ι : ℝ) * ρ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    convert h using 2
    · ext x
      have hc : (1 + (c' - 1)) * (∑ _i : ι, ρ) = c' * ρ * (Fintype.card ι : ℝ) := by
        rw [hμ]; ring
      rw [hc]; rfl
    · rw [hμ]; ring

/-- Corollary 10 (lower tail) restricted to the intersection `A ∩ D` with a fixed subset `D`. -/
theorem corollary10_inter_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 < c) (hc1 : c < 1) (D : Finset ι) :
    subsetProdProb ρ (fun A ↦ ((A ∩ D).card : ℝ) ≤ c * ρ * (D.card : ℝ)) ≤
      Real.exp (-(1 - c) ^ 2 / 2 * ρ * (D.card : ℝ)) := by
  rw [subsetProdProb_inter_card ρ D (fun m ↦ (m : ℝ) ≤ c * ρ * (D.card : ℝ))]
  simpa [Fintype.card_coe] using corollary10_lower (ι := D) hρ0 hρ1 hc0 hc1

/-- Corollary 10 (upper tail) restricted to the intersection `A ∩ D` with a fixed subset `D`. -/
theorem corollary10_inter_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ c' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc1 : 1 ≤ c') (hc2 : c' ≤ 2) (D : Finset ι) :
    subsetProdProb ρ (fun A ↦ c' * ρ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)) ≤
      Real.exp (-(c' - 1) ^ 2 / 3 * ρ * (D.card : ℝ)) := by
  rw [subsetProdProb_inter_card ρ D (fun m ↦ c' * ρ * (D.card : ℝ) ≤ (m : ℝ))]
  simpa [Fintype.card_coe] using corollary10_upper (ι := D) hρ0 hρ1 hc1 hc2

/-- Under `(x, J) ~ N_ρ(y)`, an event depending only on `J` has probability `subsetProdProb ρ P`. -/
theorem rhoCorrProb_eq_subsetProdProb {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) (ρ : ℝ) (y : ι → Fin N) (P : Finset ι → Prop) :
    rhoCorrProb ρ y (fun _ J ↦ P J) = subsetProdProb ρ P := by
  classical
  rw [rhoCorrProb_eq]
  unfold subsetProdProb
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [cite_eq_ite]
  by_cases hJ : P J
  · simp only [hJ, ↓reduceIte]
    exact sum_rhoCorrWeight_x hN ρ y J
  · simp [hJ]

/-- Lower-tail bound on `|J ∩ D|` under `(x, J) ~ N_ρ(y)`. -/
theorem rhoCorrProb_inter_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (y : ι → Fin N) (D : Finset ι) :
    rhoCorrProb ρ y (fun _ J ↦ ((J ∩ D).card : ℝ) ≤ c * ρ * (D.card : ℝ)) ≤
      Real.exp (-(1 - c) ^ 2 / 2 * ρ * (D.card : ℝ)) := by
  rw [rhoCorrProb_eq_subsetProdProb hN]
  exact corollary10_inter_lower hρ0 hρ1 hc0 hc1 D

/-- Upper-tail bound on `|J ∩ D|` under `(x, J) ~ N_ρ(y)`. -/
theorem rhoCorrProb_inter_card_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ c' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc1 : 1 ≤ c') (hc2 : c' ≤ 2)
    (y : ι → Fin N) (D : Finset ι) :
    rhoCorrProb ρ y (fun _ J ↦ c' * ρ * (D.card : ℝ) ≤ ((J ∩ D).card : ℝ)) ≤
      Real.exp (-(c' - 1) ^ 2 / 3 * ρ * (D.card : ℝ)) := by
  rw [rhoCorrProb_eq_subsetProdProb hN]
  exact corollary10_inter_upper hρ0 hρ1 hc1 hc2 D

/-- Lower-tail bound on `|J|` under `(x, J) ~ N_ρ(y)`. -/
theorem rhoCorrProb_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ c : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (y : ι → Fin N) :
    rhoCorrProb ρ y (fun _ J ↦ (J.card : ℝ) ≤ c * ρ * (Fintype.card ι : ℝ)) ≤
      Real.exp (-(1 - c) ^ 2 / 2 * ρ * (Fintype.card ι : ℝ)) := by
  rw [rhoCorrProb_eq_subsetProdProb hN]
  exact corollary10_lower hρ0 hρ1 hc0 hc1

/-- Upper-tail bound on `|J|` under `(x, J) ~ N_ρ(y)`. -/
theorem rhoCorrProb_card_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hN : 0 < N) {ρ c' : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc1 : 1 ≤ c') (hc2 : c' ≤ 2)
    (y : ι → Fin N) :
    rhoCorrProb ρ y (fun _ J ↦ c' * ρ * (Fintype.card ι : ℝ) ≤ (J.card : ℝ)) ≤
      Real.exp (-(c' - 1) ^ 2 / 3 * ρ * (Fintype.card ι : ℝ)) := by
  rw [rhoCorrProb_eq_subsetProdProb hN]
  exact corollary10_upper hρ0 hρ1 hc1 hc2

/-! ### 4. Fact 12 (Hoeffding Bound for Independent `[0, 1]` Random Variables) -/

/-- Point mass of `ω : ∀ i, Ω i` under independent finite distributions `μ i`. -/
@[expose] def prodWeight {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (μ : ∀ i, Ω i → ℝ) (ω : ∀ i, Ω i) : ℝ :=
  ∏ i : ι, μ i (ω i)

/-- Probability of an event `E` under a finite product distribution `μ`. -/
def prodProb {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (E : (∀ i, Ω i) → Prop) : ℝ :=
  ∑ ω : ∀ i, Ω i, cite (E ω) (prodWeight μ ω) 0

/-- Single-variable Hoeffding MGF lemma for a `[0, 1]`-valued random variable on a finite
probability space, proved by convexity from `PaperLib.ProbabilityTheory.bernoulli_centered_mgf_le`.
-/
theorem hoeffding_one_mgf_le {α : Type*} [Fintype α] {q : α → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a = 1)
    {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) (t : ℝ) :
    let m := ∑ a : α, q a * f a
    ∑ a : α, q a * Real.exp (t * (f a - m)) ≤ Real.exp (t ^ 2 / 8) := by
  intro m
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hq0 a) (hf0 a)
  have hm1 : m ≤ 1 := by
    calc m ≤ ∑ a : α, q a * 1 :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hf1 a) (hq0 a)
      _ = 1 := by simp [hq1]
  have hpoint : ∀ a : α, Real.exp (t * (f a - m)) ≤
      (1 - f a) * Real.exp (-t * m) + f a * Real.exp (t * (1 - m)) := by
    intro a
    have hconv := convexOn_exp.2 (Set.mem_univ (-t * m)) (Set.mem_univ (t * (1 - m)))
      (by linarith [hf1 a] : 0 ≤ 1 - f a) (hf0 a) (by ring : (1 - f a) + f a = 1)
    have hlin : (1 - f a) * (-t * m) + f a * (t * (1 - m)) = t * (f a - m) := by ring
    simpa only [smul_eq_mul, hlin] using hconv
  calc ∑ a : α, q a * Real.exp (t * (f a - m))
      ≤ ∑ a : α, q a * ((1 - f a) * Real.exp (-t * m) + f a * Real.exp (t * (1 - m))) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hpoint a) (hq0 a)
    _ = (1 - m) * Real.exp ((-t) * m) + m * Real.exp (-(-t) * (1 - m)) := by
        have h1 : ∑ a : α, q a * ((1 - f a) * Real.exp (-t * m) +
            f a * Real.exp (t * (1 - m))) =
            (∑ a : α, q a * (1 - f a)) * Real.exp (-t * m) +
            (∑ a : α, q a * f a) * Real.exp (t * (1 - m)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        have h2 : ∑ a : α, q a * (1 - f a) = 1 - m := by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hq1]
          rfl
        have hm_eq : ∑ a : α, q a * f a = m := rfl
        rw [h1, h2, hm_eq]
        ring_nf
    _ ≤ Real.exp ((-t) ^ 2 / 8) :=
        PaperLib.ProbabilityTheory.bernoulli_centered_mgf_le hm0 hm1 (-t)
    _ = Real.exp (t ^ 2 / 8) := by ring_nf

private lemma prod_hoeffding_mgf_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ0 : ∀ i a, 0 ≤ μ i a) (hμ1 : ∀ i, ∑ a : Ω i, μ i a = 1)
    {X : ∀ i, Ω i → ℝ} (hX0 : ∀ i a, 0 ≤ X i a) (hX1 : ∀ i a, X i a ≤ 1) (s : ℝ) :
    let m : ℝ := ∑ i : ι, ∑ a : Ω i, μ i a * X i a
    ∑ ω : ∀ i, Ω i, prodWeight μ ω * Real.exp (s * ((∑ i : ι, X i (ω i)) - m)) ≤
      Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8) := by
  intro m
  let mi : ι → ℝ := fun i ↦ ∑ a : Ω i, μ i a * X i a
  have hexp : ∀ ω : ∀ i, Ω i,
      prodWeight μ ω * Real.exp (s * ((∑ i : ι, X i (ω i)) - m)) =
        ∏ i : ι, (μ i (ω i) * Real.exp (s * (X i (ω i) - mi i))) := by
    intro ω
    have hsub : (∑ i : ι, X i (ω i)) - m = ∑ i : ι, (X i (ω i) - mi i) := by
      rw [← Finset.sum_sub_distrib]
    rw [prodWeight, hsub, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [← Fintype.prod_sum (fun i a ↦ μ i a * Real.exp (s * (X i a - mi i)))]
  calc ∏ i : ι, ∑ a : Ω i, μ i a * Real.exp (s * (X i a - mi i))
      ≤ ∏ _i : ι, Real.exp (s ^ 2 / 8) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
        · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hμ0 i a) (Real.exp_pos _).le
        · exact hoeffding_one_mgf_le (hμ0 i) (hμ1 i) (hX0 i) (hX1 i) s
    _ = Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1; ring

/-- Hoeffding upper-tail bound for a sum of independent `[0, 1]` random variables. -/
theorem hoeffding_sum_upper {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ0 : ∀ i a, 0 ≤ μ i a) (hμ1 : ∀ i, ∑ a : Ω i, μ i a = 1)
    {X : ∀ i, Ω i → ℝ} (hX0 : ∀ i a, 0 ≤ X i a) (hX1 : ∀ i a, X i a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let m : ℝ := ∑ i : ι, ∑ a : Ω i, μ i a * X i a
    prodProb μ (fun ω ↦ t ≤ (∑ i : ι, X i (ω i)) - m) ≤
      Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
  intro m
  classical
  have hk_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hι
  set s : ℝ := 4 * t / (Fintype.card ι : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hmarkov : prodProb μ (fun ω ↦ t ≤ (∑ i : ι, X i (ω i)) - m) * Real.exp (s * t) ≤
      ∑ ω : ∀ i, Ω i, prodWeight μ ω * Real.exp (s * ((∑ i : ι, X i (ω i)) - m)) := by
    unfold prodProb
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nn : 0 ≤ prodWeight μ ω := Finset.prod_nonneg fun i _ ↦ hμ0 i (ω i)
    rw [cite_eq_ite]
    split_ifs with hω
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hw_nn
    · rw [zero_mul]; exact mul_nonneg hw_nn (Real.exp_pos _).le
  have hdiv : prodProb μ (fun ω ↦ t ≤ (∑ i : ι, X i (ω i)) - m) ≤
      Real.exp ((Fintype.card ι : ℝ) * s ^ 2 / 8 - s * t) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans (prod_hoeffding_mgf_le hμ0 hμ1 hX0 hX1 s)
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp [s]
  field_simp [hk_pos.ne']
  ring

/-- Hoeffding lower-tail bound for a sum of independent `[0, 1]` random variables. -/
theorem hoeffding_sum_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 0 < Fintype.card ι)
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ0 : ∀ i a, 0 ≤ μ i a) (hμ1 : ∀ i, ∑ a : Ω i, μ i a = 1)
    {X : ∀ i, Ω i → ℝ} (hX0 : ∀ i a, 0 ≤ X i a) (hX1 : ∀ i a, X i a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let m : ℝ := ∑ i : ι, ∑ a : Ω i, μ i a * X i a
    prodProb μ (fun ω ↦ t ≤ m - (∑ i : ι, X i (ω i))) ≤
      Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
  intro m
  have hY0 : ∀ i a, 0 ≤ 1 - X i a := fun i a ↦ by linarith [hX1 i a]
  have hY1 : ∀ i a, 1 - X i a ≤ 1 := fun i a ↦ by linarith [hX0 i a]
  have h := hoeffding_sum_upper hι hμ0 hμ1 hY0 hY1 ht
  convert h using 2
  ext ω
  have hsumY : (∑ i : ι, (1 - X i (ω i))) -
      (∑ i : ι, ∑ a : Ω i, μ i a * (1 - X i a)) = m - ∑ i : ι, X i (ω i) := by
    have h1 : ∑ i : ι, ∑ a : Ω i, μ i a * (1 - X i a) = (Fintype.card ι : ℝ) - m := by
      have hinner : ∀ i : ι, ∑ a : Ω i, μ i a * (1 - X i a) =
          1 - ∑ a : Ω i, μ i a * X i a := by
        intro i
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hμ1 i]
      simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rfl
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h1]
    ring
  rw [hsumY]

/-- Fact 12 (Hoeffding bound): for independent `[0, 1]`-valued random variables `X_i`,
`Pr[|∑ X_i - μ| > t] ≤ 2 * exp (-2 * t ^ 2 / k)`. -/
theorem hoeffding_sum_unit_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 0 < Fintype.card ι) {Ω : ι → Type*} [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}
    (hμ0 : ∀ i a, 0 ≤ μ i a) (hμ1 : ∀ i, ∑ a : Ω i, μ i a = 1)
    {X : ∀ i, Ω i → ℝ} (hX0 : ∀ i a, 0 ≤ X i a) (hX1 : ∀ i a, X i a ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let m : ℝ := ∑ i : ι, ∑ a : Ω i, μ i a * X i a
    prodProb μ (fun ω ↦ t < |(∑ i : ι, X i (ω i)) - m|) ≤
      2 * Real.exp (-2 * t ^ 2 / (Fintype.card ι : ℝ)) := by
  intro m
  classical
  have hunion : prodProb μ (fun ω ↦ t < |(∑ i : ι, X i (ω i)) - m|) ≤
      prodProb μ (fun ω ↦ t ≤ (∑ i : ι, X i (ω i)) - m) +
      prodProb μ (fun ω ↦ t ≤ m - (∑ i : ι, X i (ω i))) := by
    unfold prodProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hw_nn : 0 ≤ prodWeight μ ω := Finset.prod_nonneg fun i _ ↦ hμ0 i (ω i)
    simp only [cite_eq_ite]
    by_cases h : t < |(∑ i : ι, X i (ω i)) - m|
    · simp only [h, ↓reduceIte]
      rcases lt_abs.mp h with h1 | h2
      · have h1' : t ≤ (∑ i : ι, X i (ω i)) - m := h1.le
        simp only [h1', ↓reduceIte]
        split_ifs <;> linarith
      · have h2' : t ≤ m - (∑ i : ι, X i (ω i)) := by linarith
        simp only [h2', ↓reduceIte]
        split_ifs <;> linarith
    · simp only [h, ↓reduceIte]
      split_ifs <;> linarith
  have hup := hoeffding_sum_upper hι hμ0 hμ1 hX0 hX1 ht
  have hlo := hoeffding_sum_lower hι hμ0 hμ1 hX0 hX1 ht
  linarith

/-- Case-1 counterexample to the literal `2 e^{-t² k}` typo in Fact 12: for `k = 4`,
`X_i ~ Bern(1 / 2)` (`μ = 2`), and `t = 1`, `Pr[|X - 2| > 1] = 1 / 8 > 2 * exp (-4)`. -/
theorem fact12_literal_counterexample :
    ∃ (k : ℕ) (μ : Fin k → Bool → ℝ) (X : Fin k → Bool → ℝ) (t : ℝ),
      0 < k ∧ (∀ i a, 0 ≤ μ i a) ∧ (∀ i, ∑ a : Bool, μ i a = 1) ∧
      (∀ i a, 0 ≤ X i a ∧ X i a ≤ 1) ∧ 0 < t ∧
      2 * Real.exp (-t ^ 2 * (k : ℝ)) <
        prodProb μ (fun ω ↦
          t < |(∑ i : Fin k, X i (ω i)) - (∑ i : Fin k, ∑ a : Bool, μ i a * X i a)|) := by
  refine ⟨4, fun _ _ ↦ (1 / 2 : ℝ), fun _ b ↦ if b then 1 else 0, 1, by norm_num,
    fun _ _ ↦ by norm_num, fun _ ↦ by simp,
    fun _ b ↦ by cases b <;> norm_num, by norm_num, ?_⟩
  have hm : (∑ _i : Fin 4, ∑ a : Bool, (1 / 2 : ℝ) * (if a then (1 : ℝ) else 0)) = 2 := by
    simp; norm_num
  rw [hm]
  have hprob : prodProb (fun (_ : Fin 4) (_ : Bool) ↦ (1 / 2 : ℝ))
      (fun ω ↦ 1 < |(∑ i : Fin 4, if ω i then (1 : ℝ) else 0) - 2|) = 1 / 8 := by
    unfold prodProb
    have hw : ∀ ω : Fin 4 → Bool,
        prodWeight (fun (_ : Fin 4) (_ : Bool) ↦ (1 / 2 : ℝ)) ω = 1 / 16 := by
      intro ω; unfold prodWeight; norm_num
    have hrew : ∀ ω : Fin 4 → Bool,
        cite (1 < |(∑ i : Fin 4, if ω i then (1 : ℝ) else 0) - 2|)
          (prodWeight (fun (_ : Fin 4) (_ : Bool) ↦ (1 / 2 : ℝ)) ω) 0 =
        if ω = (fun _ ↦ true) ∨ ω = (fun _ ↦ false) then (1 / 16 : ℝ) else 0 := by
      intro ω
      classical
      rw [cite_eq_ite, hw ω]
      have hcount : (∑ i : Fin 4, if ω i then (1 : ℝ) else 0) = (bernoulliCount ω : ℝ) := by
        simp [bernoulliCount, Finset.sum_boole]
      rw [hcount]
      have hle4 : bernoulliCount ω ≤ 4 := by
        simpa [bernoulliCount] using
          Finset.card_filter_le (Finset.univ : Finset (Fin 4)) (fun i ↦ ω i = true)
      have hiff : (1 < |(bernoulliCount ω : ℝ) - 2|) ↔
          (ω = (fun _ ↦ true) ∨ ω = (fun _ ↦ false)) := by
        constructor
        · intro h
          have hc04 : bernoulliCount ω = 0 ∨ bernoulliCount ω = 4 := by
            by_contra hne
            push Not at hne
            have h13 : 1 ≤ bernoulliCount ω ∧ bernoulliCount ω ≤ 3 := by omega
            have hr1 : (1 : ℝ) ≤ (bernoulliCount ω : ℝ) := by exact_mod_cast h13.1
            have hr3 : (bernoulliCount ω : ℝ) ≤ 3 := by exact_mod_cast h13.2
            have habs : |(bernoulliCount ω : ℝ) - 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          rcases hc04 with h0 | h4
          · right
            funext i
            have hemp : Finset.univ.filter (fun j : Fin 4 ↦ ω j = true) = ∅ :=
              Finset.card_eq_zero.mp h0
            cases hω : ω i
            · rfl
            · exfalso
              have : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ ω j = true) := by simp [hω]
              rw [hemp] at this; exact Finset.notMem_empty i this
          · left
            funext i
            have hall : Finset.univ.filter (fun j : Fin 4 ↦ ω j = true) = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa [bernoulliCount] using h4)
            have : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ ω j = true) := by rw [hall]; simp
            exact (Finset.mem_filter.mp this).2
        · rintro (rfl | rfl)
          · have : bernoulliCount (fun _ : Fin 4 ↦ true) = 4 := by simp [bernoulliCount]
            rw [this]; norm_num
          · have : bernoulliCount (fun _ : Fin 4 ↦ false) = 0 := by simp [bernoulliCount]
            rw [this]; norm_num
      by_cases h1 : 1 < |(bernoulliCount ω : ℝ) - 2|
      · simp [h1, hiff.mp h1]
      · simp [h1, mt hiff.mpr h1]
    simp_rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun ω : Fin 4 → Bool ↦
        ω = (fun _ ↦ true) ∨ ω = (fun _ ↦ false)) =
        {(fun _ : Fin 4 ↦ true), (fun _ : Fin 4 ↦ false)} := by
      ext ω; simp
    rw [hfilt, Finset.card_pair]
    · norm_num
    · intro heq
      have := congrFun heq 0
      simp at this
  rw [hprob]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he4 : (2.7 : ℝ) ^ 4 < Real.exp 4 := by
    have : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hnum : (-(1 : ℝ) ^ 2 * (4 : ℕ)) = -(4 : ℝ) := by norm_num
  rw [hnum, Real.exp_neg]
  have h1 : (Real.exp 4)⁻¹ < (1 / 16 : ℝ) := by
    rw [inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    linarith [show (16 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
  linarith

end Papers.lipics_ccc_2017_29
