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
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Papers.lipics_ccc_2017_29.Defs

import Cslib.Probability.PMF
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Probability.Concentration.AdaptedBernoulli
import PaperLib.Probability.Concentration.HypergeometricConvex
import Papers.lipics_ccc_2017_29.Concentration

/-!
# Subset and Permutation Concentration Inequalities (`lipics-ccc-2017-29`)

Proves fixed-size subset (hypergeometric), weighted subset, coverage, and permutation Chernoff
bounds for Dinur and Livni Navon, *Exponentially Small Soundness for the Direct Product Z-Test*
(LIPIcs CCC 2017, DOI `10.4230/LIPIcs.CCC.2017.29`), under standard Lean axioms, reusing
`PaperLib.Probability.Concentration.HypergeometricConvex` and
`PaperLib.Probability.Concentration.AdaptedBernoulli`.

## Main results

- **Claim 11 (Fixed-size subset Chernoff)**: `hypergeom_mgf_le`, `hypergeom_chernoff_upper`,
  `claim11_upper`, `claim11_upper_quarter`, `claim11_upper_third`, `claim11_lower_general`,
  `claim11_lower`, `claim11_lower_compl`, `claim43_hypergeom_lower`.
- **Claim 52 (Weighted fixed-size subset Chernoff)**: `weighted_hypergeom_upper_hoeffding`,
  `claim52_strong`, `claim52`.
- **Claim 54 (Subset coverage bound)**: `claim54` and `claim54_subtype`.
- **Appendix B permutation Chernoff**: `perm_bad_locations_chernoff`.
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma powersetCard_card_pos {n w : ℕ} (hw : w ≤ n) :
    (0 : ℝ) < (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) := by
  have hmem : Finset.univ.image (Fin.castLE hw) ∈
      (Finset.univ : Finset (Fin n)).powersetCard w := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
  exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩

private lemma convexOn_exp_mul (t : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.exp (t * z)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : t * (a * x + b * y) = a * (t * x) + b * (t * y) := by ring
  simpa only [smul_eq_mul, hlin] using
    convexOn_exp.2 (Set.mem_univ (t * x)) (Set.mem_univ (t * y)) ha hb hab

/-! ### 3. Claim 11 (Fixed-Size Subset Chernoff) and Hypergeometric Bounds -/

/-- Exact Binomial MGF upper bound for hypergeometric intersection size `|A ∩ D|`, derived from
`PaperLib.ProbabilityTheory.expect_powersetCard_inter_convex_le`. -/
theorem hypergeom_mgf_le {n w : ℕ} (hn : 0 < n) (hw : w ≤ n) (D : Finset (Fin n)) (t : ℝ) :
    (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        Real.exp (t * ((A ∩ D).card : ℝ))) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
      ((1 - (w : ℝ) / (n : ℝ)) + ((w : ℝ) / (n : ℝ)) * Real.exp t) ^ D.card := by
  have hconv := PaperLib.ProbabilityTheory.expect_powersetCard_inter_convex_le hw D
    (convexOn_exp_mul t)
  have hlhs : (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
        Real.exp (t * ((A ∩ D).card : ℝ))) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) =
      (1 / (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ)) *
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
          Real.exp (t * ((D ∩ A).card : ℝ)) := by
    rw [one_div_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ by rw [Finset.inter_comm]
  rw [hlhs]
  refine hconv.trans_eq ?_
  have hexp : ∀ u : Fin D.card → Fin n,
      Real.exp (t * ∑ r : Fin D.card, if (u r).1 < w then (1 : ℝ) else 0) =
        ∏ r : Fin D.card, if (u r).1 < w then Real.exp t else 1 := by
    intro u
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> simp
  simp_rw [hexp]
  have hfact := (Fintype.prod_sum (fun (_ : Fin D.card) (x : Fin n) ↦
    if x.1 < w then Real.exp t else (1 : ℝ))).symm
  rw [hfact, Finset.prod_const, Finset.card_fin]
  have hcard_lt : (Finset.univ.filter fun x : Fin n ↦ x.1 < w).card = w := by
    have himg : Finset.univ.filter (fun x : Fin n ↦ x.1 < w) =
        Finset.univ.image (Fin.castLE hw) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, by ext; rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
  have hsum_single : ∑ x : Fin n, (if x.1 < w then Real.exp t else (1 : ℝ)) =
      (w : ℝ) * Real.exp t + ((n - w : ℕ) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n ↦ x.1 < w)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < w),
        (if x.1 < w then Real.exp t else (1 : ℝ)) = (w : ℝ) * Real.exp t := by
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < w),
          (if x.1 < w then Real.exp t else (1 : ℝ)) =
            ∑ _x ∈ Finset.univ.filter (fun x : Fin n ↦ x.1 < w), Real.exp t :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard_lt]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.1 < w),
        (if x.1 < w then Real.exp t else (1 : ℝ)) = ((n - w : ℕ) : ℝ) := by
      have hcongr : ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.1 < w),
          (if x.1 < w then Real.exp t else (1 : ℝ)) =
            ∑ _x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ x.1 < w), (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun x : Fin n ↦ x.1 < w)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      have hcard2 : (Finset.univ.filter fun x : Fin n ↦ ¬ x.1 < w).card = n - w := by omega
      rw [hcard2]
    rw [h1, h2]
  rw [hsum_single, one_div_mul_eq_div, ← div_pow]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hw]
  field_simp [hn_ne]
  ring

/-- General Bernstein-style upper-tail bound for hypergeometric intersection `|A ∩ D|`. -/
theorem hypergeom_chernoff_upper {n w : ℕ} (hn : 0 < n) (hw : w ≤ n)
    (D : Finset (Fin n)) {p₀ δ : ℝ} (hp : (w : ℝ) / (n : ℝ) ≤ p₀) (hδ : 0 ≤ δ) :
    ((((Finset.univ : Finset (Fin n)).powersetCard w).filter fun A ↦
        (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        Real.exp (-(δ ^ 2 / (2 * (1 + δ / 3))) * p₀ * (D.card : ℝ)) := by
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_card_pos hw
  have hp0 : 0 ≤ p₀ := (div_nonneg (Nat.cast_nonneg w) (Nat.cast_nonneg n)).trans hp
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, zero_mul, Real.exp_zero]
    exact (div_le_one hPW_pos).mpr (by exact_mod_cast Finset.card_filter_le PW _)
  · set t : ℝ := Real.log (1 + δ)
    have ht_pos : 0 < t := Real.log_pos (by linarith)
    have hexpt : Real.exp t = 1 + δ := Real.exp_log (by linarith)
    have hmarkov : (((PW.filter fun A ↦
        (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) / (PW.card : ℝ)) *
        Real.exp (t * ((1 + δ) * p₀ * (D.card : ℝ))) ≤
          (∑ A ∈ PW, Real.exp (t * ((A ∩ D).card : ℝ))) / (PW.card : ℝ) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hPW_pos.le
      calc ((PW.filter fun A ↦
              (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) *
              Real.exp (t * ((1 + δ) * p₀ * (D.card : ℝ)))
          = ∑ _A ∈ PW.filter (fun A ↦ (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)),
              Real.exp (t * ((1 + δ) * p₀ * (D.card : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ PW.filter (fun A ↦ (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)),
              Real.exp (t * ((A ∩ D).card : ℝ)) := by
            refine Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_
            have hA' := (Finset.mem_filter.mp hA).2
            nlinarith
        _ ≤ ∑ A ∈ PW, Real.exp (t * ((A ∩ D).card : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ (Real.exp_pos _).le)
    have hbase_nn : 0 ≤ (1 - (w : ℝ) / (n : ℝ)) + ((w : ℝ) / (n : ℝ)) * Real.exp t := by
      have h1 : (w : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hw)
      have h2 : 0 ≤ (w : ℝ) / (n : ℝ) * Real.exp t := by positivity
      linarith
    have hmgf : (∑ A ∈ PW, Real.exp (t * ((A ∩ D).card : ℝ))) / (PW.card : ℝ) ≤
        Real.exp (δ * p₀ * (D.card : ℝ)) := by
      refine (hypergeom_mgf_le hn hw D t).trans ?_
      calc ((1 - (w : ℝ) / (n : ℝ)) + ((w : ℝ) / (n : ℝ)) * Real.exp t) ^ D.card
          ≤ (Real.exp (δ * p₀)) ^ D.card := by
            refine pow_le_pow_left₀ hbase_nn ?_ D.card
            rw [hexpt]
            have h1 : (1 - (w : ℝ) / (n : ℝ)) + ((w : ℝ) / (n : ℝ)) * (1 + δ) ≤
                1 + δ * p₀ := by nlinarith
            exact h1.trans (by linarith [Real.add_one_le_exp (δ * p₀)])
        _ = Real.exp (δ * p₀ * (D.card : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hdiv : ((PW.filter fun A ↦
        (1 + δ) * p₀ * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) / (PW.card : ℝ) ≤
        Real.exp (δ * p₀ * (D.card : ℝ) - t * ((1 + δ) * p₀ * (D.card : ℝ))) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
      exact hmarkov.trans hmgf
    refine hdiv.trans (Real.exp_le_exp.mpr ?_)
    have hbern := PaperLib.Probability.bernstein_log_lower_bound hδ
    have hmul : p₀ * (D.card : ℝ) * (δ ^ 2 / (2 * (1 + δ / 3))) ≤
        p₀ * (D.card : ℝ) * ((1 + δ) * t - δ) :=
      mul_le_mul_of_nonneg_left hbern (mul_nonneg hp0 (Nat.cast_nonneg _))
    linarith

/-- Claim 11 (upper tail, equation (2)): for `10 * t ≤ k` and any `D ⊆ Fin k`,
`Pr_{|A|=t}[|A ∩ D| ≥ |D| / 5] ≤ exp (-|D| / 320)`. -/
theorem claim11_upper {k t : ℕ} (hk : 0 < k) (ht : 10 * t ≤ k) (D : Finset (Fin k)) :
    ((((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
        (1 / 5 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
        Real.exp (-(1 / 320 : ℝ) * (D.card : ℝ)) := by
  have htk : t ≤ k := by omega
  have hp : (t : ℝ) / (k : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
    have : (10 * t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
    linarith
  have h := hypergeom_chernoff_upper hk htk D hp (δ := 1) (by norm_num)
  have hrew : (1 + (1 : ℝ)) * (1 / 10 : ℝ) * (D.card : ℝ) = (1 / 5 : ℝ) * (D.card : ℝ) := by ring
  rw [hrew] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- Claim 11 upper tail at threshold `|D| / 4` (for Claim 57):
`Pr_{|A|=t}[|A ∩ D| ≥ |D| / 4] ≤ exp (-(3 / 40) * |D|)`. -/
theorem claim11_upper_quarter {k t : ℕ} (hk : 0 < k) (ht : 10 * t ≤ k) (D : Finset (Fin k)) :
    ((((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
        (1 / 4 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
        Real.exp (-(3 / 40 : ℝ) * (D.card : ℝ)) := by
  have htk : t ≤ k := by omega
  have hp : (t : ℝ) / (k : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
    have : (10 * t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
    linarith
  have h := hypergeom_chernoff_upper hk htk D hp (δ := 3 / 2) (by norm_num)
  have hrew : (1 + (3 / 2 : ℝ)) * (1 / 10 : ℝ) * (D.card : ℝ) =
      (1 / 4 : ℝ) * (D.card : ℝ) := by ring
  rw [hrew] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  nlinarith

/-- Claim 11 upper tail at threshold `|D| / 3` (for Claim 54):
`Pr_{|A|=t}[|A ∩ D| ≥ |D| / 3] ≤ exp (-|D| / 30)`. -/
theorem claim11_upper_third {k t : ℕ} (hk : 0 < k) (ht : 10 * t ≤ k) (D : Finset (Fin k)) :
    ((((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
        (1 / 3 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
        Real.exp (-(1 / 30 : ℝ) * (D.card : ℝ)) := by
  have htk : t ≤ k := by omega
  have hp : (t : ℝ) / (k : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
    have : (10 * t : ℝ) ≤ (k : ℝ) := by exact_mod_cast ht
    linarith
  have h := hypergeom_chernoff_upper hk htk D hp (δ := 7 / 3) (by norm_num)
  have hrew : (1 + (7 / 3 : ℝ)) * (1 / 10 : ℝ) * (D.card : ℝ) =
      (1 / 3 : ℝ) * (D.card : ℝ) := by ring
  rw [hrew] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  nlinarith

private lemma exp_claim11_lower_key {p : ℝ} (hp : (1999 / 20000 : ℝ) ≤ p) :
    Real.exp (13 / 240 : ℝ) * ((1 - p) + p * Real.exp (-(3 / 4 : ℝ))) ≤ 1 := by
  by_cases h1_nn : 0 ≤ (1 - p) + p * Real.exp (-(3 / 4 : ℝ))
  · have hexp34_ge : (211697 / 100000 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have hexp_neg34 : Real.exp (-(3 / 4 : ℝ)) ≤ 100000 / 211697 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
    have hexp13 : Real.exp (13 / 240 : ℝ) ≤ 105567 / 100000 := by
      have hb := Real.exp_bound (x := (13 / 240 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      rw [abs_le] at hb
      norm_num at hb
      linarith
    have h1 : (1 - p) + p * Real.exp (-(3 / 4 : ℝ)) ≤
        1 - (1999 / 20000 : ℝ) * (1 - 100000 / 211697) := by
      have h2 : (1 - p) + p * Real.exp (-(3 / 4 : ℝ)) ≤
          1 - p * (1 - 100000 / 211697) := by nlinarith
      nlinarith
    have hprod : (105567 / 100000 : ℝ) *
        (1 - (1999 / 20000 : ℝ) * (1 - 100000 / 211697)) ≤ 1 := by norm_num
    calc Real.exp (13 / 240 : ℝ) * ((1 - p) + p * Real.exp (-(3 / 4 : ℝ)))
        ≤ (105567 / 100000 : ℝ) * ((1 - p) + p * Real.exp (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp13 h1_nn
      _ ≤ (105567 / 100000 : ℝ) * (1 - (1999 / 20000 : ℝ) * (1 - 100000 / 211697)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 1 := hprod
  · have hle0 : (1 - p) + p * Real.exp (-(3 / 4 : ℝ)) ≤ 0 := by linarith
    have hmul0 : Real.exp (13 / 240 : ℝ) * ((1 - p) + p * Real.exp (-(3 / 4 : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle0
    linarith

/-- General Claim 11 lower tail: whenever `w / n ≥ 1999 / 20000` (which covers `10 * w ≥ n`,
`w = n / 10` for `n ≥ 20000`, and `w = k / 10` inside `n = k - k / 10` for `k ≥ 99`),
`Pr_{|A|=w}[|A ∩ D| ≤ |D| / 20] ≤ exp (-|D| / 60)`. -/
theorem claim11_lower_general {n w : ℕ} (hn : 0 < n) (hw : w ≤ n)
    (hfrac : (1999 / 20000 : ℝ) ≤ (w : ℝ) / (n : ℝ)) (D : Finset (Fin n)) :
    ((((Finset.univ : Finset (Fin n)).powersetCard w).filter fun A ↦
        ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        Real.exp (-(1 / 60 : ℝ) * (D.card : ℝ)) := by
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_card_pos hw
  have hmarkov : (((PW.filter fun A ↦
      ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) / (PW.card : ℝ)) *
      Real.exp (-(3 / 4 : ℝ) * ((1 / 20 : ℝ) * (D.card : ℝ))) ≤
        (∑ A ∈ PW, Real.exp (-(3 / 4 : ℝ) * ((A ∩ D).card : ℝ))) / (PW.card : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hPW_pos.le
    calc ((PW.filter fun A ↦
            ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) *
            Real.exp (-(3 / 4 : ℝ) * ((1 / 20 : ℝ) * (D.card : ℝ)))
        = ∑ _A ∈ PW.filter (fun A ↦ ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)),
            Real.exp (-(3 / 4 : ℝ) * ((1 / 20 : ℝ) * (D.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ PW.filter (fun A ↦ ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)),
            Real.exp (-(3 / 4 : ℝ) * ((A ∩ D).card : ℝ)) := by
          refine Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_
          have hA' := (Finset.mem_filter.mp hA).2
          nlinarith
      _ ≤ ∑ A ∈ PW, Real.exp (-(3 / 4 : ℝ) * ((A ∩ D).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmgf := hypergeom_mgf_le hn hw D (-(3 / 4 : ℝ))
  have hkey := exp_claim11_lower_key hfrac
  have hbase_nn : 0 ≤ (1 - (w : ℝ) / (n : ℝ)) +
      ((w : ℝ) / (n : ℝ)) * Real.exp (-(3 / 4 : ℝ)) := by
    have h1 : (w : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hw)
    have h2 : 0 ≤ (w : ℝ) / (n : ℝ) * Real.exp (-(3 / 4 : ℝ)) := by positivity
    linarith
  have hbound : ((1 - (w : ℝ) / (n : ℝ)) +
      ((w : ℝ) / (n : ℝ)) * Real.exp (-(3 / 4 : ℝ))) ^ D.card ≤
      Real.exp (-(13 / 240 : ℝ) * (D.card : ℝ)) := by
    calc ((1 - (w : ℝ) / (n : ℝ)) +
            ((w : ℝ) / (n : ℝ)) * Real.exp (-(3 / 4 : ℝ))) ^ D.card
        ≤ (Real.exp (-(13 / 240 : ℝ))) ^ D.card := by
          refine pow_le_pow_left₀ hbase_nn ?_ D.card
          conv_rhs => rw [Real.exp_neg, inv_eq_one_div]
          rw [le_div_iff₀ (Real.exp_pos _)]
          linarith
      _ = Real.exp (-(13 / 240 : ℝ) * (D.card : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv : ((PW.filter fun A ↦
      ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) / (PW.card : ℝ) ≤
      Real.exp (-(13 / 240 : ℝ) * (D.card : ℝ) -
        (-(3 / 4 : ℝ) * ((1 / 20 : ℝ) * (D.card : ℝ)))) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans (hmgf.trans hbound)
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  linarith

/-- Claim 11 (lower tail, equation (3)): for `10 * t = k` (or `1999 / 20000 ≤ t / k`),
`Pr_{|A|=t}[|A ∩ D| ≤ |D| / 20] ≤ exp (-|D| / 60)`. -/
theorem claim11_lower {k t : ℕ} (hk : 0 < k) (ht : t ≤ k)
    (hfrac : (1999 / 20000 : ℝ) ≤ (t : ℝ) / (k : ℝ)) (D : Finset (Fin k)) :
    ((((Finset.univ : Finset (Fin k)).powersetCard t).filter fun A ↦
        ((A ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard t).card : ℝ) ≤
        Real.exp (-(1 / 60 : ℝ) * (D.card : ℝ)) :=
  claim11_lower_general hk ht hfrac D

/-- Claim 11 lower tail inside the complement `Aᶜ` of a fixed subset `A ⊆ Fin k`. -/
theorem claim11_lower_compl {k t : ℕ} (A : Finset (Fin k)) (ht : t ≤ k - A.card)
    (hkA : 0 < k - A.card) (hfrac : (1999 / 20000 : ℝ) ≤ (t : ℝ) / ((k - A.card : ℕ) : ℝ))
    {D : Finset (Fin k)} (hDA : D ⊆ Aᶜ) :
    (((Aᶜ.powersetCard t).filter fun B ↦
        ((B ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) /
      ((Aᶜ.powersetCard t).card : ℝ) ≤
        Real.exp (-(1 / 60 : ℝ) * (D.card : ℝ)) := by
  have hcard_Ac : Fintype.card (Aᶜ : Finset (Fin k)) = k - A.card := by
    simp [Fintype.card_coe]
  let e : (Aᶜ : Finset (Fin k)) ≃ Fin (k - A.card) := Fintype.equivFinOfCardEq hcard_Ac
  let mapSet : Finset (Fin k) → Finset (Fin (k - A.card)) :=
    fun S ↦ (Finset.univ.filter fun i : (Aᶜ : Finset (Fin k)) ↦ i.1 ∈ S).image e
  let D' : Finset (Fin (k - A.card)) := mapSet D
  have hmap_card : ∀ {S : Finset (Fin k)}, S ⊆ Aᶜ → (mapSet S).card = S.card := by
    intro S hSA
    rw [Finset.card_image_of_injective _ e.injective]
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro i hi
    exact ⟨⟨i, hSA hi⟩, by simp [hi], rfl⟩
  have hD'_card : D'.card = D.card := hmap_card hDA
  have hinter : ∀ {S : Finset (Fin k)}, S ⊆ Aᶜ → (mapSet S ∩ D').card = (S ∩ D).card := by
    intro S _
    have heq : mapSet S ∩ D' = mapSet (S ∩ D) := by
      ext j
      simp only [mapSet, D', Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩
        have : a₁ = a₂ := e.injective (h₁.trans h₂.symm)
        subst this
        exact ⟨a₁, ⟨ha₁, ha₂⟩, h₁⟩
      · rintro ⟨a, ⟨ha₁, ha₂⟩, h⟩
        exact ⟨⟨a, ha₁, h⟩, ⟨a, ha₂, h⟩⟩
    rw [heq]
    exact hmap_card (Finset.inter_subset_right.trans hDA)
  have hbij_all : (Aᶜ.powersetCard t).card =
      ((Finset.univ : Finset (Fin (k - A.card))).powersetCard t).card := by
    simp [Finset.card_powersetCard, Finset.card_compl]
  have hbij_filt : ((Aᶜ.powersetCard t).filter fun B ↦
      ((B ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card =
      (((Finset.univ : Finset (Fin (k - A.card))).powersetCard t).filter fun B' ↦
        ((B' ∩ D').card : ℝ) ≤ (1 / 20 : ℝ) * (D'.card : ℝ)).card := by
    refine Finset.card_bij (fun B _ ↦ mapSet B) ?_ ?_ ?_
    · intro B hB
      obtain ⟨hBp, hBcard⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBAc, hBt⟩ := Finset.mem_powersetCard.mp hBp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (hmap_card hBAc).trans hBt⟩, ?_⟩
      rwa [hinter hBAc, hD'_card]
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₁).1).1
      have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB₂).1).1
      ext x
      constructor <;> intro hx
      · have hmem : e ⟨x, h1 hx⟩ ∈ mapSet B₁ :=
          Finset.mem_image.mpr ⟨⟨x, h1 hx⟩, by simp [hx], rfl⟩
        rw [heq] at hmem
        obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hmem
        have : y.1 = x := congrArg Subtype.val (e.injective hey)
        exact this ▸ (Finset.mem_filter.mp hy).2
      · have hmem : e ⟨x, h2 hx⟩ ∈ mapSet B₂ :=
          Finset.mem_image.mpr ⟨⟨x, h2 hx⟩, by simp [hx], rfl⟩
        rw [← heq] at hmem
        obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hmem
        have : y.1 = x := congrArg Subtype.val (e.injective hey)
        exact this ▸ (Finset.mem_filter.mp hy).2
    · intro B' hB'
      obtain ⟨hB'p, hB'card⟩ := Finset.mem_filter.mp hB'
      have hB't : B'.card = t := (Finset.mem_powersetCard.mp hB'p).2
      let B : Finset (Fin k) := B'.image fun j ↦ (e.symm j).1
      have hBAc : B ⊆ Aᶜ := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (e.symm j).2
      have hmapB : mapSet B = B' := by
        ext j
        simp only [mapSet, B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ⟨j', hj', ha⟩, rfl⟩
          have : a = e.symm j' := Subtype.ext ha.symm
          rwa [this, e.apply_symm_apply]
        · intro hj
          exact ⟨e.symm j, ⟨j, hj, rfl⟩, e.apply_symm_apply j⟩
      have hBt : B.card = t := by
        rw [← hmap_card hBAc, hmapB, hB't]
      have hinterB : (B' ∩ D').card = (B ∩ D).card := by
        have h := hinter hBAc
        rwa [hmapB] at h
      refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hBAc, hBt⟩, ?_⟩, hmapB⟩
      rwa [← hinterB, ← hD'_card]
  rw [hbij_filt, hbij_all, ← hD'_card]
  exact claim11_lower_general hkA ht hfrac D'

/-- Direct helper for Claim 43: for `99 ≤ k`, `|A| = k / 10`, `D ⊆ Aᶜ` with
`20 * lam * k ≤ |D|` (`0 ≤ lam`), `Pr_{B ⊆ Aᶜ, |B| =
  k / 10}[|B ∩ D| ≤ lam * k] ≤ exp (-lam * k / 60)`. -/
theorem claim43_hypergeom_lower {k : ℕ} (hk : 99 ≤ k) {A D : Finset (Fin k)}
    (hA : A.card = k / 10) (hDA : D ⊆ Aᶜ) {lam : ℝ} (_hlam : 0 ≤ lam)
    (hD : 20 * lam * (k : ℝ) ≤ (D.card : ℝ)) :
    (((Aᶜ.powersetCard (k / 10)).filter fun B ↦
        ((B ∩ D).card : ℝ) ≤ lam * (k : ℝ)).card : ℝ) /
      ((Aᶜ.powersetCard (k / 10)).card : ℝ) ≤
        Real.exp (-lam * (k : ℝ) / 60) := by
  have ht : k / 10 ≤ k - A.card := by omega
  have hkA : 0 < k - A.card := by omega
  have hfrac : (1999 / 20000 : ℝ) ≤ ((k / 10 : ℕ) : ℝ) / ((k - A.card : ℕ) : ℝ) := by
    have h1 : (1 / 10 : ℝ) ≤ ((k / 10 : ℕ) : ℝ) / ((k - A.card : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 10) (by positivity)]
      have hnat : k - A.card ≤ 10 * (k / 10) := by omega
      have hreal : ((k - A.card : ℕ) : ℝ) ≤ (10 * (k / 10) : ℕ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    linarith
  have hsub : ((Aᶜ.powersetCard (k / 10)).filter fun B ↦
      ((B ∩ D).card : ℝ) ≤ lam * (k : ℝ)) ⊆
      ((Aᶜ.powersetCard (k / 10)).filter fun B ↦
        ((B ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)) := by
    intro B hB
    obtain ⟨hBp, hBle⟩ := Finset.mem_filter.mp hB
    exact Finset.mem_filter.mpr ⟨hBp, hBle.trans (by linarith)⟩
  calc (((Aᶜ.powersetCard (k / 10)).filter fun B ↦
          ((B ∩ D).card : ℝ) ≤ lam * (k : ℝ)).card : ℝ) /
        ((Aᶜ.powersetCard (k / 10)).card : ℝ)
      ≤ (((Aᶜ.powersetCard (k / 10)).filter fun B ↦
            ((B ∩ D).card : ℝ) ≤ (1 / 20 : ℝ) * (D.card : ℝ)).card : ℝ) /
          ((Aᶜ.powersetCard (k / 10)).card : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
    _ ≤ Real.exp (-(1 / 60 : ℝ) * (D.card : ℝ)) :=
        claim11_lower_compl A ht hkA hfrac hDA
    _ ≤ Real.exp (-lam * (k : ℝ) / 60) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-! ### 5. Claim 52 (Weighted Fixed-Size Subset Chernoff) -/

private lemma exists_perm_finset_eq {n : ℕ} {A B : Finset (Fin n)} (hAB : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), A.image σ = B := by
  have h1 : Fintype.card A = Fintype.card B := by simp [Fintype.card_coe, hAB]
  have h2 : Fintype.card (Aᶜ : Finset (Fin n)) = Fintype.card (Bᶜ : Finset (Fin n)) := by
    simp [Fintype.card_coe, hAB]
  let e₁ : A ≃ B := Fintype.equivOfCardEq h1
  let e₂ : (Aᶜ : Finset (Fin n)) ≃ (Bᶜ : Finset (Fin n)) := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
        else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A
        · have hy : (e₁ ⟨x, hx⟩).1 ∈ B := (e₁ ⟨x, hx⟩).2
          simp [hx, hy]
        · have hy : (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ B :=
            Finset.mem_compl.mp (e₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
          simp [hx, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ B
        · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A := (e₁.symm ⟨y, hy⟩).2
          simp [hy, hx]
        · have hx : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ A :=
            Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hx] }
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [σ, Equiv.coe_fn_mk, hx, ↓reduceDIte]
    exact (e₁ ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    simp [σ, (e₁.symm ⟨y, hy⟩).2]

private lemma sum_powersetCard_eq_sum_perm {n w : ℕ} (hw : w ≤ n)
    (g : Finset (Fin n) → ℝ) :
    let I₀ : Finset (Fin n) := Finset.univ.image (Fin.castLE hw)
    (1 / (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ)) *
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard w, g I =
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
        ∑ π : Equiv.Perm (Fin n), g (I₀.image π) := by
  intro I₀
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  have hI₀_card : I₀.card = w := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hw), Finset.card_fin]
  let fib (I : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun π ↦ I₀.image π = I
  have hfib_eq : ∀ I ∈ PW, (fib I).card = (fib I₀).card := by
    intro I hI
    have hIc : I.card = w := (Finset.mem_powersetCard.mp hI).2
    obtain ⟨σ, hσ⟩ := exists_perm_finset_eq (hI₀_card.trans hIc.symm)
    refine Finset.card_bij (fun π _ ↦ σ⁻¹ * π) (fun π hπ ↦ ?_) (fun π₁ _ π₂ _ h ↦ mul_left_cancel h)
      (fun π hπ ↦ ?_)
    · simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : I₀.image (⇑(σ⁻¹ * π)) = (I₀.image ⇑π).image ⇑(σ⁻¹) := by ext x; simp
      rw [himg, hπ, ← hσ]
      ext x; simp
    · refine ⟨σ * π, ?_, by simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have himg : I₀.image (⇑(σ * π)) = (I₀.image ⇑π).image ⇑σ := by ext x; simp
      rw [himg, hπ, hσ]
  have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), I₀.image π ∈ PW := by
    intro π _
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ π.injective, hI₀_card]
  have hpart_sum : ∑ π : Equiv.Perm (Fin n), g (I₀.image π) =
      ((fib I₀).card : ℝ) * ∑ I ∈ PW, g I := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hc : ∑ x ∈ fib I, g (I₀.image x) = ∑ _x ∈ fib I, g I :=
      Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, hfib_eq I hI]
  have hpart_card : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((fib I₀).card : ℝ) * (PW.card : ℝ) := by
    have hnat : Fintype.card (Equiv.Perm (Fin n)) = ∑ I ∈ PW, (fib I).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    rw [hnat]
    push_cast
    have hc : ∑ I ∈ PW, ((fib I).card : ℝ) = ∑ _I ∈ PW, ((fib I₀).card : ℝ) :=
      Finset.sum_congr rfl fun I hI ↦ by exact_mod_cast hfib_eq I hI
    rw [hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfib_pos : (0 : ℝ) < ((fib I₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, by simp [fib]⟩
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨I₀, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hI₀_card⟩⟩
  change (1 / (PW.card : ℝ)) * ∑ I ∈ PW, g I = _
  rw [hpart_sum, hpart_card]
  field_simp

/-- Hoeffding upper-tail bound for weighted sums over uniform `w`-subsets of `Fin n`, reusing
`PaperLib.ProbabilityTheory.sum_perm_convex_le_sum_pi` and `hoeffding_one_mgf_le`. -/
theorem weighted_hypergeom_upper_hoeffding {n w : ℕ} (hw : w ≤ n) (hw_pos : 0 < w)
    {v : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    let mean : ℝ := ((w : ℝ) / (n : ℝ)) * ∑ i : Fin n, v i
    ((((Finset.univ : Finset (Fin n)).powersetCard w).filter fun A ↦
        mean + Δ ≤ ∑ i ∈ A, v i).card : ℝ) /
      (((Finset.univ : Finset (Fin n)).powersetCard w).card : ℝ) ≤
        Real.exp (-2 * Δ ^ 2 / (w : ℝ)) := by
  intro mean
  have hn_pos : 0 < n := lt_of_lt_of_le hw_pos hw
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hw_r : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
  let PW := (Finset.univ : Finset (Fin n)).powersetCard w
  have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_card_pos hw
  set t : ℝ := 4 * Δ / (w : ℝ)
  have ht0 : 0 ≤ t := by positivity
  let μ_v : ℝ := (∑ i : Fin n, v i) / (n : ℝ)
  have hmean_eq : mean = (w : ℝ) * μ_v := by dsimp [mean, μ_v]; ring
  have hmarkov : (((PW.filter fun A ↦ mean + Δ ≤ ∑ i ∈ A, v i).card : ℝ) / (PW.card : ℝ)) *
      Real.exp (t * (mean + Δ)) ≤
        (1 / (PW.card : ℝ)) * ∑ A ∈ PW, Real.exp (t * ∑ i ∈ A, v i) := by
    rw [div_mul_eq_mul_div, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hPW_pos.le
    calc ((PW.filter fun A ↦ mean + Δ ≤ ∑ i ∈ A, v i).card : ℝ) * Real.exp (t * (mean + Δ))
        = ∑ _A ∈ PW.filter (fun A ↦ mean + Δ ≤ ∑ i ∈ A, v i), Real.exp (t * (mean + Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ PW.filter (fun A ↦ mean + Δ ≤ ∑ i ∈ A, v i), Real.exp (t * ∑ i ∈ A, v i) := by
          refine Finset.sum_le_sum fun A hA ↦ Real.exp_le_exp.mpr ?_
          have hA' := (Finset.mem_filter.mp hA).2
          nlinarith
      _ ≤ ∑ A ∈ PW, Real.exp (t * ∑ i ∈ A, v i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ (Real.exp_pos _).le)
  have hdom : (1 / (PW.card : ℝ)) * ∑ A ∈ PW, Real.exp (t * ∑ i ∈ A, v i) ≤
      Real.exp (t * mean + (w : ℝ) * t ^ 2 / 8) := by
    rw [sum_powersetCard_eq_sum_perm hw (fun A ↦ Real.exp (t * ∑ i ∈ A, v i))]
    have hsum_eq : ∀ π : Equiv.Perm (Fin n),
        ∑ i ∈ (Finset.univ.image (Fin.castLE hw)).image π, v i =
          ∑ j : Fin w, v (π (Fin.castLE hw j)) := by
      intro π
      rw [Finset.sum_image (fun a _ b _ h ↦ π.injective h),
        Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hw h)]
    simp_rw [hsum_eq]
    have hhoeff := PaperLib.ProbabilityTheory.sum_perm_convex_le_sum_pi hw v (convexOn_exp_mul t)
    refine hhoeff.trans ?_
    have hexp : ∀ u : Fin w → Fin n,
        Real.exp (t * ∑ r : Fin w, v (u r)) = ∏ r : Fin w, Real.exp (t * v (u r)) := by
      intro u; rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp]
    rw [← Fintype.prod_sum (fun (_ : Fin w) (x : Fin n) ↦ Real.exp (t * v x)),
      Finset.prod_const, Finset.card_fin, one_div_mul_eq_div, ← div_pow]
    have hsingle : (∑ x : Fin n, Real.exp (t * v x)) / (n : ℝ) ≤
        Real.exp (t * μ_v + t ^ 2 / 8) := by
      have h1 : (∑ x : Fin n, Real.exp (t * v x)) / (n : ℝ) =
          Real.exp (t * μ_v) *
            ∑ x : Fin n, (1 / (n : ℝ)) * Real.exp (t * (v x - μ_v)) := by
        rw [Finset.mul_sum]
        have hrew : ∀ x : Fin n,
            Real.exp (t * μ_v) * ((1 / (n : ℝ)) * Real.exp (t * (v x - μ_v))) =
              Real.exp (t * v x) / (n : ℝ) := by
          intro x
          rw [mul_left_comm, ← Real.exp_add]
          have : t * μ_v + t * (v x - μ_v) = t * v x := by ring
          rw [this, one_div_mul_eq_div]
        simp_rw [hrew, ← Finset.sum_div]
      rw [h1, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hq0 : ∀ _x : Fin n, 0 ≤ (1 / (n : ℝ)) := fun _ ↦ by positivity
      have hq1 : ∑ _x : Fin n, (1 / (n : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_r.ne']
      have hm_eq : ∑ x : Fin n, (1 / (n : ℝ)) * v x = μ_v := by
        rw [← Finset.mul_sum, one_div_mul_eq_div]
      simpa only [hm_eq] using hoeffding_one_mgf_le hq0 hq1 hv0 hv1 t
    have hnn : 0 ≤ (∑ x : Fin n, Real.exp (t * v x)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) hn_r.le
    calc ((∑ x : Fin n, Real.exp (t * v x)) / (n : ℝ)) ^ w
        ≤ (Real.exp (t * μ_v + t ^ 2 / 8)) ^ w := pow_le_pow_left₀ hnn hsingle w
      _ = Real.exp (t * mean + (w : ℝ) * t ^ 2 / 8) := by
          rw [← Real.exp_nat_mul, hmean_eq]; congr 1; ring
  have hdiv : ((PW.filter fun A ↦ mean + Δ ≤ ∑ i ∈ A, v i).card : ℝ) / (PW.card : ℝ) ≤
      Real.exp (t * mean + (w : ℝ) * t ^ 2 / 8 - t * (mean + Δ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hmarkov.trans hdom
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp [t]
  field_simp [hw_r.ne']
  ring

/-- Claim 52 (stronger exponent): for `0 ≤ α`, `D ⊆ Fin k`, `d i ∈ [0, 1]` on `D` with
`∑ i ∈ D, d i > 4 * α * k`, and uniform `S` of size `k - k / 10`,
`Pr_S[∑ i ∈ S ∩ D, d i ≤ α * k] ≤ 2 * exp (-16 * α ^ 2 * k)`. -/
theorem claim52_strong {k : ℕ} {α : ℝ} (hα : 0 ≤ α) (D : Finset (Fin k)) (d : Fin k → ℝ)
    (hd0 : ∀ i ∈ D, 0 ≤ d i) (hd1 : ∀ i ∈ D, d i ≤ 1)
    (hsum : 4 * α * (k : ℝ) < ∑ i ∈ D, d i) :
    ((((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).filter fun S ↦
        ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ) ≤
        2 * Real.exp (-16 * α ^ 2 * (k : ℝ)) := by
  let w : ℕ := k / 10
  have hw : w ≤ k := Nat.div_le_self k 10
  rcases Nat.eq_zero_or_pos w with hw0 | hw_pos
  · have hks : k - w = k := by omega
    have hemp : (((Finset.univ : Finset (Fin k)).powersetCard (k - w)).filter fun S ↦
        ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS
      have hScard : S.card = k := by
        rw [hks] at hS; exact (Finset.mem_powersetCard.mp hS).2
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
      rw [hSuniv, Finset.univ_inter]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith [mul_nonneg hα hk0]
    change ((((Finset.univ : Finset (Fin k)).powersetCard (k - w)).filter fun S ↦
      ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)).card : ℝ) / _ ≤ _
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · let v : Fin k → ℝ := fun i ↦ if i ∈ D then d i else 0
    have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by
      dsimp [v]; split_ifs with hi
      · exact hd0 i hi
      · exact le_rfl
    have hv1 : ∀ i, v i ≤ 1 := fun i ↦ by
      dsimp [v]; split_ifs with hi
      · exact hd1 i hi
      · norm_num
    have hM : ∑ i : Fin k, v i = ∑ i ∈ D, d i := by
      dsimp [v]
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    have hcompl_card : ((Finset.univ : Finset (Fin k)).powersetCard (k - w)).card =
        ((Finset.univ : Finset (Fin k)).powersetCard w).card := by
      simp [Finset.card_powersetCard, Nat.choose_symm hw]
    have hfilt_card : (((Finset.univ : Finset (Fin k)).powersetCard (k - w)).filter fun S ↦
        ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)).card =
        (((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
          (∑ i : Fin k, v i) - α * (k : ℝ) ≤ ∑ i ∈ A, v i).card := by
      refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, hSle⟩ := Finset.mem_filter.mp hS
        have hSc : S.card = k - w := (Finset.mem_powersetCard.mp hSp).2
        have hcompl_w : Sᶜ.card = w := by
          rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
        have hsum_split : ∑ i ∈ S, v i + ∑ i ∈ Sᶜ, v i = ∑ i : Fin k, v i :=
          Finset.sum_add_sum_compl S v
        have hsum_S : ∑ i ∈ S, v i = ∑ i ∈ S ∩ D, d i := by
          dsimp [v]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hcompl_w⟩, ?_⟩
        linarith
      · intro S₁ _ S₂ _ h; exact compl_injective h
      · intro A hA
        obtain ⟨hAp, hAge⟩ := Finset.mem_filter.mp hA
        have hAc : A.card = w := (Finset.mem_powersetCard.mp hAp).2
        have hcompl_kw : Aᶜ.card = k - w := by
          rw [Finset.card_compl, Fintype.card_fin, hAc]
        have hsum_split : ∑ i ∈ Aᶜ, v i + ∑ i ∈ A, v i = ∑ i : Fin k, v i := by
          rw [add_comm]; exact Finset.sum_add_sum_compl A v
        have hsum_Ac : ∑ i ∈ Aᶜ, v i = ∑ i ∈ Aᶜ ∩ D, d i := by
          dsimp [v]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hcompl_kw⟩, ?_⟩, compl_compl A⟩
        linarith
    let mean : ℝ := ((w : ℝ) / (k : ℝ)) * ∑ i : Fin k, v i
    let Δ : ℝ := (13 / 5 : ℝ) * α * (k : ℝ)
    have hΔ0 : 0 ≤ Δ := by positivity
    have hwk : (w : ℝ) / (k : ℝ) ≤ 1 / 10 := by
      have hk_pos : 0 < k := lt_of_lt_of_le hw_pos hw
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 10)]
      have : (10 * w : ℕ) ≤ k := Nat.mul_div_le k 10
      have : (10 * w : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hM_nn : 0 ≤ ∑ i : Fin k, v i := Finset.sum_nonneg fun i _ ↦ hv0 i
    have hthresh : mean + Δ ≤ (∑ i : Fin k, v i) - α * (k : ℝ) := by
      have hmean_le : mean ≤ (1 / 10 : ℝ) * ∑ i : Fin k, v i :=
        mul_le_mul_of_nonneg_right hwk hM_nn
      rw [hM] at hmean_le ⊢
      dsimp [Δ]
      linarith
    have hsub : (((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
        (∑ i : Fin k, v i) - α * (k : ℝ) ≤ ∑ i ∈ A, v i) ⊆
        (((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
          mean + Δ ≤ ∑ i ∈ A, v i) := by
      intro A hA
      obtain ⟨hAp, hAge⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAp, hthresh.trans hAge⟩
    change ((((Finset.univ : Finset (Fin k)).powersetCard (k - w)).filter fun S ↦
        ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard (k - w)).card : ℝ) ≤ _
    rw [hfilt_card, hcompl_card]
    calc ((((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
            (∑ i : Fin k, v i) - α * (k : ℝ) ≤ ∑ i ∈ A, v i).card : ℝ) /
          (((Finset.univ : Finset (Fin k)).powersetCard w).card : ℝ)
        ≤ ((((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
            mean + Δ ≤ ∑ i ∈ A, v i).card : ℝ) /
          (((Finset.univ : Finset (Fin k)).powersetCard w).card : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
            (Nat.cast_nonneg _)
      _ ≤ Real.exp (-2 * Δ ^ 2 / (w : ℝ)) :=
          weighted_hypergeom_upper_hoeffding hw hw_pos hv0 hv1 hΔ0
      _ ≤ Real.exp (-16 * α ^ 2 * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hw_le_k10 : (w : ℝ) ≤ (k : ℝ) / 10 := by
            have : (10 * w : ℕ) ≤ k := Nat.mul_div_le k 10
            have : (10 * w : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          have hw_r : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw_pos
          rw [div_le_iff₀ hw_r]
          dsimp [Δ]
          have hsq : 0 ≤ α ^ 2 * (k : ℝ) := mul_nonneg (sq_nonneg α) (Nat.cast_nonneg k)
          nlinarith
      _ ≤ 2 * Real.exp (-16 * α ^ 2 * (k : ℝ)) := by linarith [Real.exp_pos (-16 * α ^ 2 * (k : ℝ))]

/-- Claim 52: weighted fixed-size subset Chernoff bound `≤ 2 * exp (-α ^ 2 * k)`. -/
theorem claim52 {k : ℕ} {α : ℝ} (hα : 0 ≤ α) (D : Finset (Fin k)) (d : Fin k → ℝ)
    (hd0 : ∀ i ∈ D, 0 ≤ d i) (hd1 : ∀ i ∈ D, d i ≤ 1)
    (hsum : 4 * α * (k : ℝ) < ∑ i ∈ D, d i) :
    ((((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).filter fun S ↦
        ∑ i ∈ S ∩ D, d i ≤ α * (k : ℝ)).card : ℝ) /
      (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ) ≤
        2 * Real.exp (-α ^ 2 * (k : ℝ)) := by
  refine (claim52_strong hα D d hd0 hd1 hsum).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith [sq_nonneg α, Nat.cast_nonneg (α := ℝ) k]

/-! ### 6. Claim 54 (Subset Coverage Bound) -/

/-- Claim 54: if `C` is a subset of `powersetCard (k - k / 10)` of density at least `ν / 2` with
`ν > exp (-α * k / 150)` and `24 ≤ α * k`, then at most `4 * α * k` indices `i ∈ Fin k` appear in
at most half of the sets in `C`. -/
theorem claim54 {k : ℕ} {α ν : ℝ} (hα : 0 < α) (hkα : 24 ≤ α * (k : ℝ))
    (hν : Real.exp (-α * (k : ℝ) / 150) < ν)
    {C : Finset (Finset (Fin k))}
    (hC : C ⊆ (Finset.univ : Finset (Fin k)).powersetCard (k - k / 10))
    (hC_card : (ν / 2) * (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ) ≤
      (C.card : ℝ)) :
    ((Finset.univ.filter fun i : Fin k ↦
        ((C.filter fun S ↦ i ∈ S).card : ℝ) / (C.card : ℝ) ≤ 1 / 2).card : ℝ) ≤
      4 * α * (k : ℝ) := by
  let w : ℕ := k / 10
  let PW := (Finset.univ : Finset (Fin k)).powersetCard (k - w)
  let D : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦
      ((C.filter fun S ↦ i ∈ S).card : ℝ) / (C.card : ℝ) ≤ 1 / 2
  change (D.card : ℝ) ≤ 4 * α * (k : ℝ)
  rcases Nat.eq_zero_or_pos D.card with hD0 | hD_pos
  · rw [hD0, Nat.cast_zero]; positivity
  · have hk_pos : 0 < k := by
      have : 0 < (Finset.univ : Finset (Fin k)).card :=
        lt_of_lt_of_le hD_pos (Finset.card_le_univ D)
      simpa using this
    have hw : w ≤ k := Nat.div_le_self k 10
    have hPW_pos : (0 : ℝ) < (PW.card : ℝ) := powersetCard_card_pos (Nat.sub_le k w)
    have hν_pos : 0 < ν := lt_trans (Real.exp_pos _) hν
    have hC_pos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_card
    have hdouble : (∑ S ∈ C, ((S ∩ D).card : ℝ)) ≤ (1 / 2 : ℝ) * (D.card : ℝ) * (C.card : ℝ) := by
      have heq_nat : ∑ S ∈ C, (S ∩ D).card = ∑ i ∈ D, (C.filter fun S ↦ i ∈ S).card := by
        calc ∑ S ∈ C, (S ∩ D).card
            = ∑ S ∈ C, ∑ i ∈ D, if i ∈ S then 1 else 0 := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [← Finset.card_filter]
              congr 1; ext i; simp [Finset.mem_inter, and_comm]
          _ = ∑ i ∈ D, ∑ S ∈ C, if i ∈ S then 1 else 0 := Finset.sum_comm
          _ = ∑ i ∈ D, (C.filter fun S ↦ i ∈ S).card := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.card_filter]
      have heq : ∑ S ∈ C, ((S ∩ D).card : ℝ) =
          ∑ i ∈ D, ((C.filter fun S ↦ i ∈ S).card : ℝ) := by exact_mod_cast heq_nat
      rw [heq]
      calc ∑ i ∈ D, ((C.filter fun S ↦ i ∈ S).card : ℝ)
          ≤ ∑ _i ∈ D, (1 / 2 : ℝ) * (C.card : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := (Finset.mem_filter.mp hi).2
            rwa [div_le_iff₀ hC_pos] at hi'
        _ = (1 / 2 : ℝ) * (D.card : ℝ) * (C.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    let C_small := C.filter fun S ↦ ((S ∩ D).card : ℝ) ≤ (2 / 3 : ℝ) * (D.card : ℝ)
    have hC_small_ge : (1 / 4 : ℝ) * (C.card : ℝ) ≤ (C_small.card : ℝ) := by
      let C_big := C.filter fun S ↦ ¬ (((S ∩ D).card : ℝ) ≤ (2 / 3 : ℝ) * (D.card : ℝ))
      have hpart : (C_small.card : ℝ) + (C_big.card : ℝ) = (C.card : ℝ) := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := C)
          (fun S ↦ ((S ∩ D).card : ℝ) ≤ (2 / 3 : ℝ) * (D.card : ℝ))
      have hbig_le : (2 / 3 : ℝ) * (D.card : ℝ) * (C_big.card : ℝ) ≤
          ∑ S ∈ C, ((S ∩ D).card : ℝ) := by
        calc (2 / 3 : ℝ) * (D.card : ℝ) * (C_big.card : ℝ)
            = ∑ _S ∈ C_big, (2 / 3 : ℝ) * (D.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ S ∈ C_big, ((S ∩ D).card : ℝ) := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hS' := (Finset.mem_filter.mp hS).2
              linarith
          _ ≤ ∑ S ∈ C, ((S ∩ D).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ Nat.cast_nonneg _)
      have hD_r : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD_pos
      nlinarith
    let PW_small := PW.filter fun S ↦ ((S ∩ D).card : ℝ) ≤ (2 / 3 : ℝ) * (D.card : ℝ)
    have hPW_small_le : (PW_small.card : ℝ) / (PW.card : ℝ) ≤
        Real.exp (-(1 / 30 : ℝ) * (D.card : ℝ)) := by
      have hcompl_card : PW.card = ((Finset.univ : Finset (Fin k)).powersetCard w).card := by
        simp [PW, Finset.card_powersetCard, Nat.choose_symm hw]
      have hsplit_inter : ∀ T : Finset (Fin k),
          ((T ∩ D).card : ℝ) + ((Tᶜ ∩ D).card : ℝ) = (D.card : ℝ) := by
        intro T
        have hnat : (T ∩ D).card + (Tᶜ ∩ D).card = D.card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext i; by_cases h : i ∈ T <;> simp [h]
          · rw [Finset.disjoint_left]
            intro i h1 h2
            exact Finset.mem_compl.mp (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h1).1
        exact_mod_cast hnat
      have hfilt_card : PW_small.card =
          (((Finset.univ : Finset (Fin k)).powersetCard w).filter fun A ↦
            (1 / 3 : ℝ) * (D.card : ℝ) ≤ ((A ∩ D).card : ℝ)).card := by
        refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSp, hSle⟩ := Finset.mem_filter.mp hS
          have hSc : S.card = k - w := (Finset.mem_powersetCard.mp hSp).2
          have hAc : Sᶜ.card = w := by rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
          have hsplit_r := hsplit_inter S
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hAc⟩, by linarith⟩
        · intro S₁ _ S₂ _ h; exact compl_injective h
        · intro A hA
          obtain ⟨hAp, hAge⟩ := Finset.mem_filter.mp hA
          have hAc : A.card = w := (Finset.mem_powersetCard.mp hAp).2
          have hSc : Aᶜ.card = k - w := by rw [Finset.card_compl, Fintype.card_fin, hAc]
          have hsplit_r := hsplit_inter Aᶜ
          rw [compl_compl] at hsplit_r
          refine ⟨Aᶜ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, hSc⟩, by linarith⟩, compl_compl A⟩
      rw [hfilt_card, hcompl_card]
      exact claim11_upper_third hk_pos (Nat.mul_div_le k 10) D
    have hC_sub_PW : C_small ⊆ PW_small := Finset.filter_subset_filter _ hC
    have hnu8 : ν / 8 ≤ Real.exp (-(1 / 30 : ℝ) * (D.card : ℝ)) := by
      have h1 : (ν / 8) * (PW.card : ℝ) ≤ (PW_small.card : ℝ) := by
        have hle : (C_small.card : ℝ) ≤ (PW_small.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hC_sub_PW
        nlinarith
      exact ((le_div_iff₀ hPW_pos).mpr h1).trans hPW_small_le
    by_contra hgt
    push Not at hgt
    have hexp_le : Real.exp (-(1 / 30 : ℝ) * (D.card : ℝ)) <
        Real.exp (-(2 / 15 : ℝ) * α * (k : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have h8 : Real.exp ((19 / 150 : ℝ) * α * (k : ℝ)) < 8 := by
      have heq : Real.exp ((19 / 150 : ℝ) * α * (k : ℝ)) *
          Real.exp (-(2 / 15 : ℝ) * α * (k : ℝ)) = Real.exp (-α * (k : ℝ) / 150) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hge3 : (3 : ℝ) ≤ (19 / 150 : ℝ) * α * (k : ℝ) := by linarith
    have he3 : (8 : ℝ) < Real.exp 3 := by
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (8 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have : Real.exp 3 ≤ Real.exp ((19 / 150 : ℝ) * α * (k : ℝ)) := Real.exp_le_exp.mpr hge3
    linarith

/-- Subtype-indexed wrapper of Claim 54 for
`C : Finset {S : Finset (Fin k) // S.card = k - k / 10}`. -/
theorem claim54_subtype {k : ℕ} {α ν : ℝ} (hα : 0 < α) (hkα : 24 ≤ α * (k : ℝ))
    (hν : Real.exp (-α * (k : ℝ) / 150) < ν)
    (C : Finset {S : Finset (Fin k) // S.card = k - k / 10})
    (hC_card : (ν / 2) * (Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} : ℝ) ≤
      (C.card : ℝ)) :
    ((Finset.univ.filter fun i : Fin k ↦
        ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) ≤ 1 / 2).card : ℝ) ≤
      4 * α * (k : ℝ) := by
  let C' : Finset (Finset (Fin k)) := C.image Subtype.val
  have hC'_sub : C' ⊆ (Finset.univ : Finset (Fin k)).powersetCard (k - k / 10) := by
    intro S hS
    obtain ⟨⟨S, hSc⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩
  have hC'_card : C'.card = C.card := Finset.card_image_of_injective C Subtype.val_injective
  have htot : Fintype.card {S : Finset (Fin k) // S.card = k - k / 10} =
      ((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext S; simp [Finset.mem_powersetCard]
  have hC'_ge : (ν / 2) *
      (((Finset.univ : Finset (Fin k)).powersetCard (k - k / 10)).card : ℝ) ≤ (C'.card : ℝ) := by
    rwa [hC'_card, ← htot]
  have hmain := claim54 hα hkα hν hC'_sub hC'_ge
  have hfc : ∀ i : Fin k, (C'.filter fun S ↦ i ∈ S).card = (C.filter fun S ↦ i ∈ S.1).card := by
    intro i
    refine Finset.card_bij (fun S hS ↦ ⟨S, ?_⟩) ?_ ?_ ?_
    · obtain ⟨hS', _⟩ := Finset.mem_filter.mp hS
      obtain ⟨⟨S, hSc⟩, _, rfl⟩ := Finset.mem_image.mp hS'
      exact hSc
    · intro S hS
      obtain ⟨hS', hiS⟩ := Finset.mem_filter.mp hS
      obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.mp hS'
      exact Finset.mem_filter.mpr ⟨hsC, hiS⟩
    · intro S₁ _ S₂ _ h; exact congrArg Subtype.val h
    · intro s hs
      obtain ⟨hsC, his⟩ := Finset.mem_filter.mp hs
      exact ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsC, his⟩, by ext; rfl⟩
  have hfilt : (Finset.univ.filter fun i : Fin k ↦
      ((C.filter fun S ↦ i ∈ S.1).card : ℝ) / (C.card : ℝ) ≤ 1 / 2) =
      Finset.univ.filter fun i : Fin k ↦
        ((C'.filter fun S ↦ i ∈ S).card : ℝ) / (C'.card : ℝ) ≤ 1 / 2 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfc i, hC'_card]
  rwa [hfilt]

/-! ### 7. Appendix B Permutation Chernoff Bound (`perm_bad_locations_chernoff`) -/

/-- For a finite bijection `π : Y ≃ I` chosen uniformly at random, if `B ⊆ Y` has size
`m ≤ |I| / 10` and each `b ∈ B` has a bad target set `Bad b ⊆ I` of size at least `|I| / 2`, then
`Pr_π[|{b ∈ B | π b ∈ Bad b}| ≤ m / 3] ≤ exp (-m / 180)`.
Proved using `PaperLib.Probability.seqRun_flagCount_le_le`. -/
theorem perm_bad_locations_chernoff {Y I : Type*} [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I]
    (hcard : Fintype.card Y = Fintype.card I)
    (B : Finset Y) (hm : 10 * B.card ≤ Fintype.card I)
    (Bad : Y → Finset I) (hBad : ∀ b ∈ B, Fintype.card I ≤ 2 * (Bad b).card) :
    uniformProb (fun π : Y ≃ I ↦
        ((B.filter fun b ↦ π b ∈ Bad b).card : ℝ) ≤ (B.card : ℝ) / 3) ≤
      Real.exp (-(B.card : ℝ) / 180) := by
  classical
  set m : ℕ := B.card
  set n : ℕ := Fintype.card I
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]; simp [uniformProb_le_one]
  · have hn_pos : 0 < n := by omega
    have hmn : m ≤ n := by omega
    have hneI : Nonempty I := Fintype.card_pos_iff.mp hn_pos
    obtain ⟨x₀⟩ := hneI
    let eB : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, m])).symm
    let bAt : Fin m → Y := fun j ↦ (eB j).1
    have hbAt_mem : ∀ j : Fin m, bAt j ∈ B := fun j ↦ (eB j).2
    have hbAt_inj : Function.Injective bAt := fun j₁ j₂ h ↦ eB.injective (Subtype.ext h)
    let avail : ∀ {t : ℕ}, (Fin t → I × Bool) → Finset I :=
      fun h ↦ (Finset.univ.image fun j ↦ (h j).1)ᶜ
    let step : ∀ t : ℕ, (Fin t → I × Bool) → PMF (I × Bool) := fun t h ↦
      if hne : (avail h).Nonempty then
        (Cslib.Probability.PMF.uniformOfFinset (avail h) hne).map fun x ↦
          (x, if ht : t < m then decide (x ∈ Bad (bAt ⟨t, ht⟩)) else false)
      else PMF.pure (x₀, false)
    let IsValid : ∀ {q : ℕ}, q ≤ m → (Fin q → I × Bool) → Prop :=
      fun {q} hq h ↦ Function.Injective (fun j ↦ (h j).1) ∧
        ∀ j : Fin q, (h j).2 = decide ((h j).1 ∈ Bad (bAt ⟨j.1, lt_of_lt_of_le j.2 hq⟩))
    have hseq_apply : ∀ (q : ℕ) (hq : q ≤ m) (h : Fin q → I × Bool),
        PaperLib.Probability.seqRun step q h =
          if IsValid hq h then ((Nat.descFactorial n q : ENNReal))⁻¹ else 0 := by
      intro q
      induction q with
      | zero =>
        intro hq h
        rw [PaperLib.Probability.seqRun_zero]
        have hv : IsValid hq h := ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
        rw [ite_eq_left hv]
        have heq : h = Fin.elim0 := Subsingleton.elim _ _
        subst heq
        simp
      | succ q ih =>
        intro hq h
        have hq' : q ≤ m := Nat.le_of_succ_le hq
        rw [PaperLib.Probability.seqRun_succ, PMF.bind_apply]
        have htsum : (∑' h' : Fin q → I × Bool,
            PaperLib.Probability.seqRun step q h' *
              ((step q h').map (Fin.snoc h')) h) =
            PaperLib.Probability.seqRun step q (Fin.init h) *
              (step q (Fin.init h)) (h (Fin.last q)) := by
          rw [tsum_eq_single (Fin.init h)]
          · congr 1
            rw [PMF.map_apply, tsum_eq_single (h (Fin.last q))]
            · simp [Fin.snoc_init_self]
            · intro a ha
              rw [ite_eq_right]
              intro heq
              apply ha
              have := congrFun heq (Fin.last q)
              simpa using this.symm
          · intro h' hh'
            have hzero : ((step q h').map (Fin.snoc h')) h = 0 := by
              rw [PMF.map_apply]
              rw [tsum_eq_zero_iff]
              intro a
              rw [ite_eq_right]
              intro heq
              apply hh'
              funext j
              have := congrFun heq j.castSucc
              simpa [Fin.init] using this.symm
            rw [hzero, mul_zero]
        rw [htsum, ih hq' (Fin.init h)]
        have hq_lt_m : q < m := hq
        by_cases hv_init : IsValid hq' (Fin.init h)
        · rw [ite_eq_left hv_init]
          have hU_card : (Finset.univ.image fun j : Fin q ↦ (Fin.init h j).1).card = q := by
            rw [Finset.card_image_of_injective _ hv_init.1, Finset.card_fin]
          have havail_card : (avail (Fin.init h)).card = n - q := by
            simp [avail, Finset.card_compl, hU_card, n]
          have havail_ne : (avail (Fin.init h)).Nonempty :=
            Finset.card_pos.mp (by rw [havail_card]; omega)
          have hstep_val : step q (Fin.init h) (h (Fin.last q)) =
              if (h (Fin.last q)).1 ∈ avail (Fin.init h) ∧
                  (h (Fin.last q)).2 = decide ((h (Fin.last q)).1 ∈ Bad (bAt ⟨q, hq_lt_m⟩)) then
                ((n - q : ℕ) : ENNReal)⁻¹
              else 0 := by
            dsimp only [step]
            rw [dite_eq_left havail_ne, PMF.map_apply]
            have hsingle : ∀ x : I,
                (h (Fin.last q) = (x, if ht : q < m then
                  decide (x ∈ Bad (bAt ⟨q, ht⟩)) else false)) ↔
                (x = (h (Fin.last q)).1 ∧
                  (h (Fin.last q)).2 = decide ((h (Fin.last q)).1 ∈ Bad (bAt ⟨q, hq_lt_m⟩))) := by
              intro x
              simp only [hq_lt_m, ↓reduceDIte, Prod.ext_iff]
              constructor
              · rintro ⟨hx1, hx2⟩; exact ⟨hx1.symm, hx1 ▸ hx2⟩
              · rintro ⟨rfl, hx2⟩; exact ⟨rfl, hx2⟩
            by_cases hcond : (h (Fin.last q)).1 ∈ avail (Fin.init h) ∧
                (h (Fin.last q)).2 = decide ((h (Fin.last q)).1 ∈ Bad (bAt ⟨q, hq_lt_m⟩))
            · rw [ite_eq_left hcond, tsum_eq_single (h (Fin.last q)).1]
              · rw [ite_eq_left ((hsingle _).mpr ⟨rfl, hcond.2⟩),
                  Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hcond.1, havail_card]
              · intro x hx
                rw [ite_eq_right]
                intro hpair
                exact hx ((hsingle x).mp hpair).1
            · rw [ite_eq_right hcond, tsum_eq_zero_iff]
              intro x
              by_cases hpair : h (Fin.last q) =
                  (x, if ht : q < m then decide (x ∈ Bad (bAt ⟨q, ht⟩)) else false)
              · rw [ite_eq_left hpair]
                obtain ⟨rfl, hx2⟩ := (hsingle x).mp hpair
                have hnotmem : (h (Fin.last q)).1 ∉ avail (Fin.init h) :=
                  fun hm ↦ hcond ⟨hm, hx2⟩
                rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_right hnotmem]
              · rw [ite_eq_right hpair]
          rw [hstep_val]
          have hv_iff : IsValid hq h ↔
              ((h (Fin.last q)).1 ∈ avail (Fin.init h) ∧
                (h (Fin.last q)).2 = decide ((h (Fin.last q)).1 ∈ Bad (bAt ⟨q, hq_lt_m⟩))) := by
            constructor
            · intro hv
              refine ⟨?_, hv.2 (Fin.last q)⟩
              simp only [avail, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
                not_exists]
              intro j heq
              exact (Fin.castSucc_lt_last j).ne (hv.1 heq)
            · rintro ⟨hmem, hlast⟩
              refine ⟨?_, ?_⟩
              · intro j₁ j₂ heq
                simp only [avail, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
                  not_exists] at hmem
                rcases Fin.eq_castSucc_or_eq_last j₁ with ⟨i₁, rfl⟩ | rfl <;>
                  rcases Fin.eq_castSucc_or_eq_last j₂ with ⟨i₂, rfl⟩ | rfl
                · exact congrArg Fin.castSucc (hv_init.1 heq)
                · exact absurd heq (hmem i₁)
                · exact absurd heq.symm (hmem i₂)
                · rfl
              · intro j
                refine Fin.lastCases hlast (fun i ↦ hv_init.2 i) j
          by_cases hv : IsValid hq h
          · rw [ite_eq_left hv, ite_eq_left (hv_iff.mp hv)]
            have hsub_pos : 0 < n - q := by omega
            rw [Nat.descFactorial_succ, Nat.cast_mul, ENNReal.mul_inv
              (Or.inl (by exact_mod_cast hsub_pos.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
            ring
          · rw [ite_eq_right hv, ite_eq_right (fun hc ↦ hv (hv_iff.mpr hc)), mul_zero]
        · rw [ite_eq_right hv_init, zero_mul]
          have hnv : ¬ IsValid hq h := by
            intro hv
            apply hv_init
            exact ⟨fun i₁ i₂ heq ↦ Fin.castSucc_injective q (hv.1 heq),
              fun i ↦ hv.2 i.castSucc⟩
          rw [ite_eq_right hnv]
    have hstep_ge : ∀ t, t < m → ∀ h ∈ (PaperLib.Probability.seqRun step t).support,
        (2 / 5 : ℝ) ≤ ((step t h).toOuterMeasure {a : I × Bool | a.2 = true}).toReal := by
      intro t ht h _
      have hU_le : (Finset.univ.image fun j : Fin t ↦ (h j).1).card ≤ t := by
        calc (Finset.univ.image fun j : Fin t ↦ (h j).1).card
            ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
          _ = t := Finset.card_fin t
      have havail_card_ge : n - t ≤ (avail h).card := by
        have : (avail h).card = n - (Finset.univ.image fun j : Fin t ↦ (h j).1).card := by
          simp [avail, Finset.card_compl, n]
        omega
      have havail_ne : (avail h).Nonempty := Finset.card_pos.mp (by omega)
      have hbad_inter : ((avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩)).card ≥
          (Bad (bAt ⟨t, ht⟩)).card - t := by
        have hsub : Bad (bAt ⟨t, ht⟩) \ (Finset.univ.image fun j : Fin t ↦ (h j).1) ⊆
            (avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩) := by
          intro x hx
          obtain ⟨hxB, hxU⟩ := Finset.mem_sdiff.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hxU, hxB⟩
        calc (Bad (bAt ⟨t, ht⟩)).card - t
            ≤ (Bad (bAt ⟨t, ht⟩)).card -
                (Finset.univ.image fun j : Fin t ↦ (h j).1).card := Nat.sub_le_sub_left hU_le _
          _ ≤ (Bad (bAt ⟨t, ht⟩) \ (Finset.univ.image fun j : Fin t ↦ (h j).1)).card :=
              Finset.le_card_sdiff _ _
          _ ≤ ((avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩)).card := Finset.card_le_card hsub
      have hmeas : ((step t h).toOuterMeasure {a : I × Bool | a.2 = true}).toReal =
          (((avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩)).card : ℝ) / ((avail h).card : ℝ) := by
        dsimp only [step]
        rw [dite_eq_left havail_ne, PMF.toOuterMeasure_map_apply]
        have hpre : ((fun x ↦ (x, if ht' : t < m then
            decide (x ∈ Bad (bAt ⟨t, ht'⟩)) else false)) ⁻¹' {a : I × Bool | a.2 = true}) =
            {x : I | x ∈ Bad (bAt ⟨t, ht⟩)} := by
          ext x; simp [ht]
        rw [hpre, PMF.toOuterMeasure_apply, tsum_fintype]
        have hterm : ∀ x : I,
            Set.indicator {x : I | x ∈ Bad (bAt ⟨t, ht⟩)}
              (Cslib.Probability.PMF.uniformOfFinset (avail h) havail_ne) x =
            if x ∈ (avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩) then
              ((avail h).card : ENNReal)⁻¹
            else 0 := by
          intro x
          by_cases hbad : x ∈ Bad (bAt ⟨t, ht⟩) <;> by_cases hav : x ∈ avail h <;>
            simp [hbad, hav, Cslib.Probability.PMF.uniformOfFinset_apply]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
          div_eq_mul_inv]
      rw [hmeas]
      have havail_le_n : (avail h).card ≤ n := Finset.card_le_univ _
      have havail_pos : (0 : ℝ) < ((avail h).card : ℝ) := by
        exact_mod_cast havail_ne.card_pos
      have hBad_t : n ≤ 2 * (Bad (bAt ⟨t, ht⟩)).card := hBad _ (hbAt_mem _)
      have hnum_nat : 2 * n ≤ 5 * ((avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩)).card := by
        omega
      have hnum_r : 2 * (n : ℝ) ≤
          5 * (((avail h).filter fun x ↦ x ∈ Bad (bAt ⟨t, ht⟩)).card : ℝ) := by
        exact_mod_cast hnum_nat
      have hden_r : ((avail h).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast havail_le_n
      rw [le_div_iff₀ havail_pos]
      linarith
    have hchernoff := PaperLib.Probability.seqRun_flagCount_le_le step Prod.snd
      (q := m) (p := 2 / 5) (τ := 1 / 15) (by norm_num) (by norm_num) (by norm_num) hstep_ge
    let proj : (Y ≃ I) → (Fin m → I × Bool) :=
      fun π j ↦ (π (bAt j), decide (π (bAt j) ∈ Bad (bAt j)))
    have hflag_eq : ∀ π : Y ≃ I,
        PaperLib.Probability.flagCount Prod.snd (proj π) =
          (B.filter fun b ↦ π b ∈ Bad b).card := by
      intro π
      have hfc_gen : ∀ (q : ℕ) (h : Fin q → I × Bool),
          PaperLib.Probability.flagCount Prod.snd h =
            (Finset.univ.filter fun j : Fin q ↦ (h j).2 = true).card := by
        intro q
        induction q with
        | zero =>
          intro h; simp [PaperLib.Probability.flagCount_zero]
        | succ q ih =>
          intro h
          have hsnoc : h = Fin.snoc (Fin.init h) (h (Fin.last q)) := (Fin.snoc_init_self h).symm
          conv_lhs => rw [hsnoc, PaperLib.Probability.flagCount_snoc]
          rw [ih (Fin.init h)]
          have heq := Fin.sum_univ_castSucc (f := fun j : Fin (q + 1) ↦
            if (h j).2 = true then 1 else 0)
          simp only [Finset.sum_boole, Nat.cast_id] at heq
          exact heq.symm
      rw [hfc_gen m (proj π)]
      refine Finset.card_bij (fun j _ ↦ bAt j) ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        simp only [proj, decide_eq_true_eq] at hj'
        exact Finset.mem_filter.mpr ⟨hbAt_mem j, hj'⟩
      · intro j₁ _ j₂ _ heq; exact hbAt_inj heq
      · intro b hb
        obtain ⟨hbB, hbBad⟩ := Finset.mem_filter.mp hb
        refine ⟨eB.symm ⟨b, hbB⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, proj, bAt,
            Equiv.apply_symm_apply, decide_eq_true_eq]
          exact hbBad
        · simp [bAt]
    let S : Finset (Fin m → I × Bool) :=
      Finset.univ.filter fun h ↦ IsValid le_rfl h ∧
        (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤ (m : ℝ) * (2 / 5 - 1 / 15)
    have hfiber_card : ∀ h ∈ S,
        (Finset.univ.filter fun π : Y ≃ I ↦ proj π = h).card = (n - m).factorial := by
      intro h hh
      have hv : IsValid le_rfl h := (Finset.mem_filter.mp hh).2.1
      let imgH : Finset I := Finset.univ.image fun j : Fin m ↦ (h j).1
      have himgH_card : imgH.card = m := by
        rw [Finset.card_image_of_injective _ hv.1, Finset.card_fin]
      have hcard_Bc : Fintype.card (Bᶜ : Finset Y) = n - m := by
        simp [Fintype.card_coe, hcard, n, m]
      have hcard_Ic : Fintype.card (imgHᶜ : Finset I) = n - m := by
        simp [Fintype.card_coe, himgH_card, n]
      let eFib : {π : Y ≃ I // proj π = h} ≃ ((Bᶜ : Finset Y) ≃ (imgHᶜ : Finset I)) :=
        { toFun := fun ⟨π, hπ⟩ ↦
            { toFun := fun y ↦ ⟨π y.1, by
                rw [Finset.mem_compl]
                intro hmem
                obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
                have hπj : π (bAt j) = (h j).1 := congrArg Prod.fst (congrFun hπ j)
                have : y.1 = bAt j := π.injective (hj.symm.trans hπj.symm)
                exact Finset.mem_compl.mp y.2 (this ▸ hbAt_mem j)⟩
              invFun := fun x ↦ ⟨π.symm x.1, by
                rw [Finset.mem_compl]
                intro hmem
                let j := eB.symm ⟨π.symm x.1, hmem⟩
                have hbj : bAt j = π.symm x.1 := by simp [j, bAt]
                have hπj : π (bAt j) = (h j).1 := congrArg Prod.fst (congrFun hπ j)
                have hx : x.1 = (h j).1 := by rw [← hπj, hbj, π.apply_symm_apply]
                exact Finset.mem_compl.mp x.2 (hx ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
              left_inv := fun y ↦ Subtype.ext (π.symm_apply_apply y.1)
              right_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.1) }
          invFun := fun ψ ↦
            ⟨{ toFun := fun y ↦ if hy : y ∈ B then (h (eB.symm ⟨y, hy⟩)).1
                 else (ψ ⟨y, Finset.mem_compl.mpr hy⟩).1
               invFun := fun x ↦
                 if hx : x ∈ imgH then
                   bAt (Classical.choose (Finset.mem_image.mp hx))
                 else (ψ.symm ⟨x, Finset.mem_compl.mpr hx⟩).1
               left_inv := fun y ↦ by
                 dsimp only
                 by_cases hy : y ∈ B
                 · simp only [hy, ↓reduceDIte]
                   let j := eB.symm ⟨y, hy⟩
                   have hx : (h j).1 ∈ imgH := Finset.mem_image_of_mem _ (Finset.mem_univ j)
                   rw [dite_eq_left hx]
                   have hspec := (Classical.choose_spec (Finset.mem_image.mp hx)).2
                   have hj_eq : Classical.choose (Finset.mem_image.mp hx) = j := hv.1 hspec
                   rw [hj_eq]; simp [j, bAt]
                 · simp only [hy, ↓reduceDIte]
                   have hx : (ψ ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ imgH :=
                     Finset.mem_compl.mp (ψ ⟨y, Finset.mem_compl.mpr hy⟩).2
                   simp [hx]
               right_inv := fun x ↦ by
                 dsimp only
                 by_cases hx : x ∈ imgH
                 · simp only [hx, ↓reduceDIte]
                   let j := Classical.choose (Finset.mem_image.mp hx)
                   have hj_eq : (h j).1 = x := (Classical.choose_spec (Finset.mem_image.mp hx)).2
                   have hy : bAt j ∈ B := hbAt_mem j
                   rw [dite_eq_left hy]
                   have heB_eq : eB.symm ⟨bAt j, hy⟩ = j := by simp [bAt]
                   rw [heB_eq, hj_eq]
                 · simp only [hx, ↓reduceDIte]
                   have hy : (ψ.symm ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ B :=
                     Finset.mem_compl.mp (ψ.symm ⟨x, Finset.mem_compl.mpr hx⟩).2
                   simp [hy] },
             by
               funext j
               have hy : bAt j ∈ B := hbAt_mem j
               have hval : (if h' : bAt j ∈ B then (h (eB.symm ⟨bAt j, h'⟩)).1
                   else (ψ ⟨bAt j, Finset.mem_compl.mpr h'⟩).1) = (h j).1 := by
                 simp [hy, bAt]
               exact Prod.ext hval
                 (by dsimp only [proj]; rw [Equiv.coe_fn_mk, hval]; exact (hv.2 j).symm)⟩
          left_inv := fun ⟨π, hπ⟩ ↦ by
            apply Subtype.ext; ext y
            by_cases hy : y ∈ B
            · rw [Equiv.coe_fn_mk, dite_eq_left hy]
              let j := eB.symm ⟨y, hy⟩
              have hbj : bAt j = y := by simp [j, bAt]
              have := congrArg Prod.fst (congrFun hπ j)
              simpa [proj, hbj] using this.symm
            · simp [hy]
          right_inv := fun ψ ↦ by
            ext ⟨y, hy⟩
            have hny : y ∉ B := Finset.mem_compl.mp hy
            simp [hny] }
      rw [← Fintype.card_subtype, Fintype.card_congr eFib, Fintype.card_equiv
        (Fintype.equivOfCardEq (hcard_Bc.trans hcard_Ic.symm)), hcard_Bc]
    have hprob_eq : uniformProb (fun π : Y ≃ I ↦
        ((B.filter fun b ↦ π b ∈ Bad b).card : ℝ) ≤ (B.card : ℝ) / 3) =
        ((PaperLib.Probability.seqRun step m).toOuterMeasure
          {h | (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
            (m : ℝ) * (2 / 5 - 1 / 15)}).toReal := by
      have hlhs : uniformProb (fun π : Y ≃ I ↦
          ((B.filter fun b ↦ π b ∈ Bad b).card : ℝ) ≤ (B.card : ℝ) / 3) =
          ((S.card : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ) := by
        rw [uniformProb_eq]
        have htot : Fintype.card (Y ≃ I) = n.factorial := by
          rw [Fintype.card_equiv (Fintype.equivOfCardEq hcard), hcard]
        rw [htot]
        congr 1
        have hfilt_eq : (Finset.univ.filter fun π : Y ≃ I ↦
            ((B.filter fun b ↦ π b ∈ Bad b).card : ℝ) ≤ (B.card : ℝ) / 3) =
            Finset.univ.filter fun π : Y ≃ I ↦ proj π ∈ S := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          have hproj_val : IsValid le_rfl (proj π) :=
            ⟨fun j₁ j₂ h ↦ hbAt_inj (π.injective h), fun _ ↦ rfl⟩
          rw [hflag_eq π]
          have hconst : (m : ℝ) * (2 / 5 - 1 / 15) = (B.card : ℝ) / 3 := by
            dsimp [m]; ring
          rw [hconst]
          exact ⟨fun h ↦ ⟨hproj_val, h⟩, fun h ↦ h.2⟩
        rw [hfilt_eq]
        have hnat : (Finset.univ.filter fun π : Y ≃ I ↦ proj π ∈ S).card =
            S.card * (n - m).factorial := by
          have hmaps : ∀ π ∈ Finset.univ.filter (fun π : Y ≃ I ↦ proj π ∈ S), proj π ∈ S :=
            fun _ hπ ↦ (Finset.mem_filter.mp hπ).2
          rw [Finset.card_eq_sum_card_fiberwise hmaps]
          have hcongr' : ∀ h ∈ S,
              ((Finset.univ.filter fun π : Y ≃ I ↦ proj π ∈ S).filter fun π ↦ proj π = h).card =
                (n - m).factorial := by
            intro h hh
            have heq : ((Finset.univ.filter fun π : Y ≃ I ↦ proj π ∈ S).filter
                fun π ↦ proj π = h) = Finset.univ.filter fun π : Y ≃ I ↦ proj π = h := by
              ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h' ▸ hh, h'⟩⟩
            rw [heq]
            exact hfiber_card h hh
          rw [Finset.sum_congr rfl hcongr', Finset.sum_const, smul_eq_mul]
        exact_mod_cast hnat
      have hrhs : ((PaperLib.Probability.seqRun step m).toOuterMeasure
          {h | (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
            (m : ℝ) * (2 / 5 - 1 / 15)}).toReal =
          (S.card : ℝ) / (Nat.descFactorial n m : ℝ) := by
        rw [PMF.toOuterMeasure_apply, tsum_fintype]
        have hne : ∀ h ∈ (Finset.univ : Finset (Fin m → I × Bool)),
            Set.indicator {h | (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
              (m : ℝ) * (2 / 5 - 1 / 15)} (PaperLib.Probability.seqRun step m) h ≠ ⊤ := by
          intro h _
          by_cases hm' : (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
              (m : ℝ) * (2 / 5 - 1 / 15)
          · rw [Set.indicator_of_mem hm']
            exact (PaperLib.Probability.seqRun step m).apply_ne_top h
          · rw [Set.indicator_of_notMem hm']
            exact ENNReal.zero_ne_top
        rw [ENNReal.toReal_sum hne]
        have hrew : ∀ h : Fin m → I × Bool,
            (Set.indicator {h | (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
              (m : ℝ) * (2 / 5 - 1 / 15)} (PaperLib.Probability.seqRun step m) h).toReal =
            if h ∈ S then (Nat.descFactorial n m : ℝ)⁻¹ else 0 := by
          intro h
          by_cases hS : h ∈ S
          · obtain ⟨hv, hfc⟩ := (Finset.mem_filter.mp hS).2
            rw [ite_eq_left hS, Set.indicator_of_mem hfc, hseq_apply m le_rfl h, ite_eq_left hv,
              ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · rw [ite_eq_right hS]
            by_cases hfc : (PaperLib.Probability.flagCount Prod.snd h : ℝ) ≤
                (m : ℝ) * (2 / 5 - 1 / 15)
            · have hnv : ¬ IsValid le_rfl h := fun hv ↦ hS (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hv, hfc⟩)
              rw [Set.indicator_of_mem hfc, hseq_apply m le_rfl h, ite_eq_right hnv,
                ENNReal.toReal_zero]
            · rw [Set.indicator_of_notMem hfc, ENNReal.toReal_zero]
        simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hlhs, hrhs]
      have hfact : n.factorial = Nat.descFactorial n m * (n - m).factorial :=
        (Nat.factorial_mul_descFactorial hmn).symm.trans (mul_comm _ _)
      have hfac_ne : ((n - m).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n - m)).ne'
      have hdesc_ne : (Nat.descFactorial n m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr hmn).ne'
      rw [hfact, Nat.cast_mul]
      field_simp [hfac_ne, hdesc_ne]
    rw [hprob_eq]
    refine hchernoff.trans_eq (congrArg Real.exp ?_)
    dsimp [m]; ring

end Papers.lipics_ccc_2017_29
