module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glencora Borradaile, Morgan Shirley,
   "Time-dependent shortest paths in bounded treewidth graphs", arXiv:1706.01508,
   https://arxiv.org/abs/1706.01508. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1706_01508.PLList

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Linear-Time Piecewise-Linear Minimum and Composition Sweeps (`plMin`, `plComp`)

This module implements the linear-time two-pointer sweep algorithms for pointwise minimum and
composition of sorted piece-list arrival functions (`PLFun`) used in the proof of Theorem
`thm:bounds_on_algorithm` in Borradaile and Shirley (`arXiv:1706.01508`, Section 4.2,
`main.tex:342-345`):

1. **Pointwise-minimum sweep (`plMin`)**: sweeps two sorted piece lists simultaneously, detecting
   affine crossings on each common subinterval and normalizing in `≤ 3 * (|p| + |q|) + 2` steps.
2. **Composition sweep (`plComp`)**: skips initial segments below `f(0)`, then sweeps `g` and `f`
   simultaneously via exact monotone inversion `t* = (g₂.start - f.intercept) / f.slope` and
   normalizes in `≤ 3 * (|g| + |f|) + 2` steps.

## Main definitions

* `Papers.arxiv_1706_01508.plMin`, `Papers.arxiv_1706_01508.plComp`.

## Main results

* `Papers.arxiv_1706_01508.plMin_spec`.
* `Papers.arxiv_1706_01508.plComp_spec`.
-/

public section

namespace Papers.arxiv_1706_01508

open scoped ENNReal

/-! ### Pointwise-Minimum Two-Pointer Sweep (`plMin`) -/

/-- Emit 1 or 2 pieces for `min p q` on a final ray `[t₀, ∞)`. -/
private noncomputable def minTwoRay (t₀ : ℝ) (p q : PLPiece) : List PLPiece :=
  if p.slope ≠ q.slope ∧ t₀ < (q.intercept - p.intercept) / (p.slope - q.slope) then
    let tStar := (q.intercept - p.intercept) / (p.slope - q.slope)
    if p.eval t₀ < q.eval t₀ then
      [⟨t₀, p.slope, p.intercept⟩, ⟨tStar, q.slope, q.intercept⟩]
    else
      [⟨t₀, q.slope, q.intercept⟩, ⟨tStar, p.slope, p.intercept⟩]
  else
    if p.eval t₀ < q.eval t₀ ∨ (p.eval t₀ = q.eval t₀ ∧ p.slope ≤ q.slope) then
      [⟨t₀, p.slope, p.intercept⟩]
    else
      [⟨t₀, q.slope, q.intercept⟩]

/-- Correctness of `minTwoRay` on `[t₀, ∞)`. -/
private theorem minTwoRay_spec {t₀ : ℝ} {p q : PLPiece}
    (hp : ValidPiecesFrom t₀ [p]) (hq : ValidPiecesFrom t₀ [q]) :
    ValidPiecesFrom t₀ (minTwoRay t₀ p q) ∧
    (∀ t : ℝ, t₀ ≤ t → evalPieces (minTwoRay t₀ p q) t = min (p.eval t) (q.eval t)) ∧
    (minTwoRay t₀ p q).length ≤ 2 := by
  obtain ⟨_, hp1, hp0⟩ := hp
  obtain ⟨_, hq1, hq0⟩ := hq
  unfold minTwoRay
  split_ifs with hcross hlt0 hle0
  · set tStar := (q.intercept - p.intercept) / (p.slope - q.slope)
    have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hcross.1
    have heqStar : p.eval tStar = q.eval tStar := by
      simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
    have hpgt : q.slope < p.slope := by
      by_contra hle
      have hneg : p.slope - q.slope < 0 := lt_of_le_of_ne (by linarith) hne
      have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
        simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
      have : (p.slope - q.slope) * (tStar - t₀) < 0 :=
        mul_neg_of_neg_of_pos hneg (by linarith [hcross.2])
      linarith
    have hstar_del : tStar ≤ q.eval tStar := by
      simp only [PLPiece.eval_eq] at hq0 ⊢; nlinarith [hcross.2]
    refine ⟨⟨rfl, by linarith, hcross.2, hp0, heqStar, ⟨rfl, hq1, hstar_del⟩⟩, fun t ht ↦ ?_,
      by simp⟩
    simp only [evalPieces_cons_cons, evalPieces_singleton]
    split_ifs with htStar
    · symm; apply min_eq_left; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
    · symm; apply min_eq_right; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
  · set tStar := (q.intercept - p.intercept) / (p.slope - q.slope)
    have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hcross.1
    have heqStar : q.eval tStar = p.eval tStar := by
      simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
    have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
      simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
    have hqgt : p.slope < q.slope := by
      by_contra hle
      have hpos : 0 < p.slope - q.slope := lt_of_le_of_ne (by linarith) hne.symm
      have : 0 < (p.slope - q.slope) * (tStar - t₀) := mul_pos hpos (by linarith [hcross.2])
      linarith
    have hstar_del : tStar ≤ p.eval tStar := by
      simp only [PLPiece.eval_eq] at hp0 ⊢; nlinarith [hcross.2]
    refine ⟨⟨rfl, by linarith, hcross.2, hq0, heqStar, ⟨rfl, hp1, hstar_del⟩⟩, fun t ht ↦ ?_,
      by simp⟩
    simp only [evalPieces_cons_cons, evalPieces_singleton]
    split_ifs with htStar
    · symm; apply min_eq_right; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
    · symm; apply min_eq_left; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
  · refine ⟨⟨rfl, hp1, hp0⟩, fun t ht ↦ ?_, by simp⟩
    simp only [evalPieces_singleton]
    symm; apply min_eq_left
    have hpq0 : p.eval t₀ ≤ q.eval t₀ := by rcases hle0 with h | ⟨h, _⟩ <;> linarith
    by_cases hsl : p.slope = q.slope
    · simp only [PLPiece.eval_eq] at hpq0 ⊢; nlinarith
    · have hle_star : (q.intercept - p.intercept) / (p.slope - q.slope) ≤ t₀ :=
        le_of_not_gt fun hgt ↦ hcross ⟨hsl, hgt⟩
      have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hsl
      have hdiff : (p.slope - q.slope) * ((q.intercept - p.intercept) / (p.slope - q.slope) - t₀) =
          q.eval t₀ - p.eval t₀ := by
        simp only [PLPiece.eval_eq]; field_simp [hne]; ring
      have hpleq : p.slope ≤ q.slope := by
        rcases hle0 with hlt' | ⟨_, hs⟩
        · by_contra hgt
          have hpos : 0 < p.slope - q.slope := by linarith
          have : (p.slope - q.slope) *
              ((q.intercept - p.intercept) / (p.slope - q.slope) - t₀) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (by linarith)
          linarith
        · exact hs
      simp only [PLPiece.eval_eq] at hpq0 ⊢; nlinarith
  · refine ⟨⟨rfl, hq1, hq0⟩, fun t ht ↦ ?_, by simp⟩
    simp only [evalPieces_singleton]
    symm; apply min_eq_right
    have hge0 : q.eval t₀ ≤ p.eval t₀ := le_of_not_gt fun h ↦ hle0 (Or.inl h)
    by_cases hsl : p.slope = q.slope
    · simp only [PLPiece.eval_eq] at hge0 ⊢; nlinarith
    · have hle_star : (q.intercept - p.intercept) / (p.slope - q.slope) ≤ t₀ :=
        le_of_not_gt fun hgt ↦ hcross ⟨hsl, hgt⟩
      have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hsl
      have hdiff : (p.slope - q.slope) * ((q.intercept - p.intercept) / (p.slope - q.slope) - t₀) =
          q.eval t₀ - p.eval t₀ := by
        simp only [PLPiece.eval_eq]; field_simp [hne]; ring
      have hqlep : q.slope ≤ p.slope := by
        by_contra hgt
        have hneg : p.slope - q.slope < 0 := by linarith
        have : 0 ≤ (p.slope - q.slope) *
            ((q.intercept - p.intercept) / (p.slope - q.slope) - t₀) :=
          mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) (by linarith)
        by_cases heq0 : p.eval t₀ = q.eval t₀
        · exact hle0 (Or.inr ⟨heq0, by linarith⟩)
        · have hlt0' : q.eval t₀ < p.eval t₀ := lt_of_le_of_ne hge0 (Ne.symm heq0)
          linarith
      simp only [PLPiece.eval_eq] at hge0 ⊢; nlinarith

/-- Prepend 1 or 2 pieces for `min p q` on `[t₀, t₁]` onto a valid tail starting at `t₁`. -/
private noncomputable def prependMinSeg (t₀ t₁ : ℝ) (p q : PLPiece) (tail : List PLPiece) :
    List PLPiece :=
  let tStar := (q.intercept - p.intercept) / (p.slope - q.slope)
  if p.slope ≠ q.slope ∧ t₀ < tStar ∧ tStar < t₁ then
    if p.eval t₀ < q.eval t₀ then
      ⟨t₀, p.slope, p.intercept⟩ :: ⟨tStar, q.slope, q.intercept⟩ :: tail
    else
      ⟨t₀, q.slope, q.intercept⟩ :: ⟨tStar, p.slope, p.intercept⟩ :: tail
  else
    if p.eval t₀ < q.eval t₀ ∨ (p.eval t₀ = q.eval t₀ ∧ p.slope ≤ q.slope) then
      ⟨t₀, p.slope, p.intercept⟩ :: tail
    else
      ⟨t₀, q.slope, q.intercept⟩ :: tail

/-- Correctness of `prependMinSeg` on `[t₀, ∞)`. -/
private theorem prependMinSeg_spec {t₀ t₁ : ℝ} {p q : PLPiece} {tail : List PLPiece}
    (hlt : t₀ < t₁) (hp_sl : 0 ≤ p.slope) (hq_sl : 0 ≤ q.slope)
    (hp0 : t₀ ≤ p.eval t₀) (hq0 : t₀ ≤ q.eval t₀)
    (hp1 : t₁ ≤ p.eval t₁) (hq1 : t₁ ≤ q.eval t₁)
    (htail : ValidPiecesFrom t₁ tail)
    (htail_at : evalPieces tail t₁ = min (p.eval t₁) (q.eval t₁)) :
    ValidPiecesFrom t₀ (prependMinSeg t₀ t₁ p q tail) ∧
    (∀ t : ℝ, t₀ ≤ t → t < t₁ →
      evalPieces (prependMinSeg t₀ t₁ p q tail) t = min (p.eval t) (q.eval t)) ∧
    (∀ t : ℝ, t₁ ≤ t →
      evalPieces (prependMinSeg t₀ t₁ p q tail) t = evalPieces tail t) ∧
    (prependMinSeg t₀ t₁ p q tail).length ≤ tail.length + 2 := by
  cases tail with
  | nil => exact htail.elim
  | cons r rest =>
    have hr_st : r.start = t₁ := by cases rest <;> exact htail.1
    have hr_eval : r.eval t₁ = min (p.eval t₁) (q.eval t₁) := by
      rw [← evalPieces_at_start htail]; exact htail_at
    have hdelay_p : ∀ t : ℝ, t₀ ≤ t → t ≤ t₁ → t ≤ p.eval t := fun t h1 h2 ↦ by
      simp only [PLPiece.eval_eq] at hp0 hp1 ⊢
      have : (t₁ - t) * (p.slope * t₀ + p.intercept - t₀) ≥ 0 := by nlinarith
      have : (t - t₀) * (p.slope * t₁ + p.intercept - t₁) ≥ 0 := by nlinarith
      nlinarith
    have hdelay_q : ∀ t : ℝ, t₀ ≤ t → t ≤ t₁ → t ≤ q.eval t := fun t h1 h2 ↦ by
      simp only [PLPiece.eval_eq] at hq0 hq1 ⊢
      have : (t₁ - t) * (q.slope * t₀ + q.intercept - t₀) ≥ 0 := by nlinarith
      have : (t - t₀) * (q.slope * t₁ + q.intercept - t₁) ≥ 0 := by nlinarith
      nlinarith
    unfold prependMinSeg
    dsimp only
    set tStar := (q.intercept - p.intercept) / (p.slope - q.slope)
    split_ifs with hcross hlt0 hle0
    · have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hcross.1
      have heqStar : p.eval tStar = q.eval tStar := by
        simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
      have hpgt : q.slope < p.slope := by
        by_contra hle
        have hneg : p.slope - q.slope < 0 := lt_of_le_of_ne (by linarith) hne
        have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
          simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
        have : (p.slope - q.slope) * (tStar - t₀) < 0 :=
          mul_neg_of_neg_of_pos hneg (by linarith [hcross.2.1])
        linarith
      have hq_min1 : q.eval t₁ = min (p.eval t₁) (q.eval t₁) := by
        symm; apply min_eq_right
        simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith [hcross.2.2]
      refine ⟨⟨rfl, hp_sl, hcross.2.1, hp0, heqStar,
          ⟨rfl, hq_sl, hr_st ▸ hcross.2.2,
            hdelay_q tStar (le_of_lt hcross.2.1) (le_of_lt hcross.2.2),
            by rw [hr_st, hr_eval]; exact hq_min1, hr_st ▸ htail⟩⟩,
        fun t ht0 ht1 ↦ ?_, fun t ht1 ↦ ?_, by simp⟩
      · simp only [evalPieces_cons_cons]
        split_ifs with hts htr
        · symm; apply min_eq_left; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
        · symm; apply min_eq_right; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
        · linarith
      · have hnot1 : ¬ (t < tStar) := not_lt.mpr (le_of_lt (lt_of_lt_of_le hcross.2.2 ht1))
        have hnot2 : ¬ (t < r.start) := not_lt.mpr (hr_st ▸ ht1)
        simp only [evalPieces_cons_cons, hnot1, hnot2, ↓reduceIte]
    · have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hcross.1
      have heqStar : q.eval tStar = p.eval tStar := by
        simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
      have hqgt : p.slope < q.slope := by
        by_contra hle
        have hpos : 0 < p.slope - q.slope := lt_of_le_of_ne (by linarith) hne.symm
        have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
          simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
        have : 0 < (p.slope - q.slope) * (tStar - t₀) := mul_pos hpos (by linarith [hcross.2.1])
        linarith
      have hp_min1 : p.eval t₁ = min (p.eval t₁) (q.eval t₁) := by
        symm; apply min_eq_left
        simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith [hcross.2.2]
      refine ⟨⟨rfl, hq_sl, hcross.2.1, hq0, heqStar,
          ⟨rfl, hp_sl, hr_st ▸ hcross.2.2,
            hdelay_p tStar (le_of_lt hcross.2.1) (le_of_lt hcross.2.2),
            by rw [hr_st, hr_eval]; exact hp_min1, hr_st ▸ htail⟩⟩,
        fun t ht0 ht1 ↦ ?_, fun t ht1 ↦ ?_, by simp⟩
      · simp only [evalPieces_cons_cons]
        split_ifs with hts htr
        · symm; apply min_eq_right; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
        · symm; apply min_eq_left; simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
        · linarith
      · have hnot1 : ¬ (t < tStar) := not_lt.mpr (le_of_lt (lt_of_lt_of_le hcross.2.2 ht1))
        have hnot2 : ¬ (t < r.start) := not_lt.mpr (hr_st ▸ ht1)
        simp only [evalPieces_cons_cons, hnot1, hnot2, ↓reduceIte]
    · have hpleq : ∀ t : ℝ, t₀ ≤ t → t ≤ t₁ → p.eval t ≤ q.eval t := by
        intro t ht0 ht1
        have hpq0 : p.eval t₀ ≤ q.eval t₀ := by rcases hle0 with h | ⟨h, _⟩ <;> linarith
        by_cases hsl : p.slope = q.slope
        · simp only [PLPiece.eval_eq] at hpq0 ⊢; nlinarith
        · have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hsl
          have hnot_mid : tStar ≤ t₀ ∨ t₁ ≤ tStar := by
            by_contra h; push Not at h; exact hcross ⟨hsl, h.1, h.2⟩
          have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
            simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
          have heqStar : p.eval tStar = q.eval tStar := by
            simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
          rcases hle0 with hlt' | ⟨heq0, hs⟩
          · rcases hnot_mid with hlo | hhi
            · have hps : p.slope < q.slope := by
                by_contra hge
                have hpos : 0 < p.slope - q.slope := lt_of_le_of_ne (by linarith) hne.symm
                have : (p.slope - q.slope) * (tStar - t₀) ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (by linarith)
                linarith
              simp only [PLPiece.eval_eq] at hlt' ⊢; nlinarith
            · by_cases hps : p.slope ≤ q.slope
              · simp only [PLPiece.eval_eq] at hlt' ⊢; nlinarith
              · simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
          · simp only [PLPiece.eval_eq] at heq0 ⊢; nlinarith
      refine ⟨⟨rfl, hp_sl, hr_st ▸ hlt, hp0,
          by rw [hr_st, hr_eval, min_eq_left (hpleq t₁ (le_of_lt hlt) le_rfl)]; rfl, hr_st ▸ htail⟩,
        fun t ht0 ht1 ↦ ?_, fun t ht1 ↦ ?_, by simp⟩
      · have htr : t < r.start := hr_st ▸ ht1
        simp only [evalPieces_cons_cons, htr, ↓reduceIte]
        exact (min_eq_left (hpleq t ht0 (le_of_lt ht1))).symm
      · have hnot : ¬ (t < r.start) := not_lt.mpr (hr_st ▸ ht1)
        simp only [evalPieces_cons_cons, hnot, ↓reduceIte]
    · have hqlep : ∀ t : ℝ, t₀ ≤ t → t ≤ t₁ → q.eval t ≤ p.eval t := by
        intro t ht0 ht1
        have hge0 : q.eval t₀ ≤ p.eval t₀ := le_of_not_gt fun h ↦ hle0 (Or.inl h)
        by_cases hsl : p.slope = q.slope
        · simp only [PLPiece.eval_eq] at hge0 ⊢; nlinarith
        · have hne : p.slope - q.slope ≠ 0 := sub_ne_zero.mpr hsl
          have hnot_mid : tStar ≤ t₀ ∨ t₁ ≤ tStar := by
            by_contra h; push Not at h; exact hcross ⟨hsl, h.1, h.2⟩
          have hdiff : (p.slope - q.slope) * (tStar - t₀) = q.eval t₀ - p.eval t₀ := by
            simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
          have heqStar : q.eval tStar = p.eval tStar := by
            simp only [PLPiece.eval_eq, tStar]; field_simp [hne]; ring
          by_cases heq0 : p.eval t₀ = q.eval t₀
          · have hs : q.slope < p.slope := lt_of_not_ge fun h ↦ hle0 (Or.inr ⟨heq0, h⟩)
            simp only [PLPiece.eval_eq] at heq0 ⊢; nlinarith
          · have hlt' : q.eval t₀ < p.eval t₀ := lt_of_le_of_ne hge0 (Ne.symm heq0)
            rcases hnot_mid with hlo | hhi
            · have hqs : q.slope < p.slope := by
                by_contra hge
                have hneg : p.slope - q.slope < 0 := lt_of_le_of_ne (by linarith) hne
                have : 0 ≤ (p.slope - q.slope) * (tStar - t₀) :=
                  mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) (by linarith)
                linarith
              simp only [PLPiece.eval_eq] at hlt' ⊢; nlinarith
            · by_cases hqs : q.slope ≤ p.slope
              · simp only [PLPiece.eval_eq] at hlt' ⊢; nlinarith
              · simp only [PLPiece.eval_eq] at heqStar ⊢; nlinarith
      refine ⟨⟨rfl, hq_sl, hr_st ▸ hlt, hq0,
          by rw [hr_st, hr_eval, min_eq_right (hqlep t₁ (le_of_lt hlt) le_rfl)]; rfl,
          hr_st ▸ htail⟩,
        fun t ht0 ht1 ↦ ?_, fun t ht1 ↦ ?_, by simp⟩
      · have htr : t < r.start := hr_st ▸ ht1
        simp only [evalPieces_cons_cons, htr, ↓reduceIte]
        exact (min_eq_right (hqlep t ht0 (le_of_lt ht1))).symm
      · have hnot : ¬ (t < r.start) := not_lt.mpr (hr_st ▸ ht1)
        simp only [evalPieces_cons_cons, hnot, ↓reduceIte]

/-- Linear two-pointer sweep computing the pointwise minimum of two valid piece lists starting at
the same left endpoint `t₀`, returning the unnormalized piece list and exact step count. -/
private noncomputable def plMinPiecesAux : List PLPiece → List PLPiece → List PLPiece × ℕ
  | [], _ => ([], 1)
  | _, [] => ([], 1)
  | [p], [q] => (minTwoRay p.start p q, 1)
  | p :: p₂ :: ps', [q] =>
      let res := plMinPiecesAux (p₂ :: ps') [⟨p₂.start, q.slope, q.intercept⟩]
      (prependMinSeg p.start p₂.start p q res.1, res.2 + 1)
  | [p], q :: q₂ :: qs' =>
      let res := plMinPiecesAux [⟨q₂.start, p.slope, p.intercept⟩] (q₂ :: qs')
      (prependMinSeg p.start q₂.start p q res.1, res.2 + 1)
  | p :: p₂ :: ps', q :: q₂ :: qs' =>
      if p₂.start < q₂.start then
        let res := plMinPiecesAux (p₂ :: ps') (⟨p₂.start, q.slope, q.intercept⟩ :: q₂ :: qs')
        (prependMinSeg p.start p₂.start p q res.1, res.2 + 1)
      else if q₂.start < p₂.start then
        let res := plMinPiecesAux (⟨q₂.start, p.slope, p.intercept⟩ :: p₂ :: ps') (q₂ :: qs')
        (prependMinSeg p.start q₂.start p q res.1, res.2 + 1)
      else
        let res := plMinPiecesAux (p₂ :: ps') (q₂ :: qs')
        (prependMinSeg p.start p₂.start p q res.1, res.2 + 1)
termination_by ps qs => ps.length + qs.length

/-- Soundness and linear complexity of `plMinPiecesAux`. -/
private theorem plMinPiecesAux_spec :
    ∀ (n : ℕ) {t₀ : ℝ} {ps qs : List PLPiece},
      ps.length + qs.length ≤ n →
      ValidPiecesFrom t₀ ps → ValidPiecesFrom t₀ qs →
      let out := (plMinPiecesAux ps qs).1
      let cost := (plMinPiecesAux ps qs).2
      ValidPiecesFrom t₀ out ∧
      (∀ t : ℝ, t₀ ≤ t → evalPieces out t = min (evalPieces ps t) (evalPieces qs t)) ∧
      out.length ≤ 2 * (ps.length + qs.length) ∧
      cost ≤ ps.length + qs.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t₀ ps qs hlen hps hqs
    cases ps with
    | nil => exact hps.elim
    | cons p ps' =>
      cases qs with
      | nil => exact hqs.elim
      | cons q qs' =>
        cases ps' with
        | nil =>
          cases qs' with
          | nil =>
            have hp_st : p.start = t₀ := hps.1
            obtain ⟨h1, h2, h3⟩ := minTwoRay_spec hps hqs
            refine ⟨?_, ?_, ?_, ?_⟩
            · simpa only [plMinPiecesAux, hp_st] using h1
            · intro t ht; simpa only [plMinPiecesAux, evalPieces_singleton, hp_st] using h2 t ht
            · simp only [plMinPiecesAux, hp_st, List.length_singleton]; omega
            · simp only [plMinPiecesAux, List.length_singleton]; omega
          | cons q₂ qs'' =>
            have hp_st : p.start = t₀ := hps.1
            have hq_sl : 0 ≤ q.slope := hqs.2.1
            have hlt : t₀ < q₂.start := hqs.2.2.1
            have hq0 : t₀ ≤ q.eval t₀ := hqs.2.2.2.1
            have hq_cont : q.eval q₂.start = q₂.eval q₂.start := hqs.2.2.2.2.1
            have hq_tail : ValidPiecesFrom q₂.start (q₂ :: qs'') := hqs.2.2.2.2.2
            obtain ⟨hp_trim, hp_eq⟩ := hps.trimHead (le_of_lt hlt) (fun _ _ h ↦ by cases h)
            have hlt_len : [PLPiece.mk q₂.start p.slope p.intercept].length +
                (q₂ :: qs'').length < n := by
              simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
            obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hp_trim hq_tail
            have hp_at : q₂.start ≤ p.eval q₂.start := hp_trim.2.2
            have hq_at : q₂.start ≤ q.eval q₂.start := by
              rw [hq_cont, ← evalPieces_at_start hq_tail]; exact hq_tail.le_eval_at_start
            have hr_at : evalPieces (plMinPiecesAux [⟨q₂.start, p.slope, p.intercept⟩]
                (q₂ :: qs'')).1 q₂.start = min (p.eval q₂.start) (q.eval q₂.start) := by
              rw [hr_eval q₂.start le_rfl, evalPieces_at_start hq_tail, ← hq_cont]; rfl
            obtain ⟨hs_val, hs_lo, hs_hi, hs_len⟩ := prependMinSeg_spec hlt
              (by linarith [hps.2.1]) hq_sl hps.2.2 hq0 hp_at hq_at hr_val hr_at
            refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
            · simpa only [plMinPiecesAux, hp_st] using hs_val
            · simp only [plMinPiecesAux, hp_st]
              by_cases htq : t < q₂.start
              · rw [hs_lo t ht htq]
                simp only [evalPieces_cons_cons, evalPieces_singleton, htq, ↓reduceIte]
              · rw [hs_hi t (le_of_not_gt htq), hr_eval t (le_of_not_gt htq),
                  hp_eq t (le_of_not_gt htq)]
                simp only [evalPieces_cons_cons, htq, ↓reduceIte]
            · simp only [plMinPiecesAux, hp_st, List.length_cons, List.length_nil]
                  at hs_len hr_len ⊢
              omega
            · simp only [plMinPiecesAux, List.length_cons, List.length_nil] at hr_cost ⊢; omega
        | cons p₂ ps'' =>
          cases qs' with
          | nil =>
            have hp_st : p.start = t₀ := hps.1
            have hp_sl : 0 ≤ p.slope := hps.2.1
            have hlt : t₀ < p₂.start := hps.2.2.1
            have hp0 : t₀ ≤ p.eval t₀ := hps.2.2.2.1
            have hp_cont : p.eval p₂.start = p₂.eval p₂.start := hps.2.2.2.2.1
            have hp_tail : ValidPiecesFrom p₂.start (p₂ :: ps'') := hps.2.2.2.2.2
            obtain ⟨hq_trim, hq_eq⟩ := hqs.trimHead (le_of_lt hlt) (fun _ _ h ↦ by cases h)
            have hlt_len : (p₂ :: ps'').length +
                [PLPiece.mk p₂.start q.slope q.intercept].length < n := by
              simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
            obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hp_tail hq_trim
            have hp_at : p₂.start ≤ p.eval p₂.start := by
              rw [hp_cont, ← evalPieces_at_start hp_tail]; exact hp_tail.le_eval_at_start
            have hq_at : p₂.start ≤ q.eval p₂.start := hq_trim.2.2
            have hr_at : evalPieces (plMinPiecesAux (p₂ :: ps'')
                [⟨p₂.start, q.slope, q.intercept⟩]).1 p₂.start =
                min (p.eval p₂.start) (q.eval p₂.start) := by
              rw [hr_eval p₂.start le_rfl, evalPieces_at_start hp_tail, ← hp_cont]; rfl
            obtain ⟨hs_val, hs_lo, hs_hi, hs_len⟩ := prependMinSeg_spec hlt
              hp_sl (by linarith [hqs.2.1]) hp0 hqs.2.2 hp_at hq_at hr_val hr_at
            refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
            · simpa only [plMinPiecesAux, hp_st] using hs_val
            · simp only [plMinPiecesAux, hp_st]
              by_cases htp : t < p₂.start
              · rw [hs_lo t ht htp]
                simp only [evalPieces_cons_cons, evalPieces_singleton, htp, ↓reduceIte]
              · rw [hs_hi t (le_of_not_gt htp), hr_eval t (le_of_not_gt htp),
                  hq_eq t (le_of_not_gt htp)]
                simp only [evalPieces_cons_cons, htp, ↓reduceIte]
            · simp only [plMinPiecesAux, hp_st, List.length_cons, List.length_nil]
                  at hs_len hr_len ⊢
              omega
            · simp only [plMinPiecesAux, List.length_cons, List.length_nil] at hr_cost ⊢; omega
          | cons q₂ qs'' =>
            have hp_st : p.start = t₀ := hps.1
            have hp_sl : 0 ≤ p.slope := hps.2.1
            have hlt_p : t₀ < p₂.start := hps.2.2.1
            have hp0 : t₀ ≤ p.eval t₀ := hps.2.2.2.1
            have hp_cont : p.eval p₂.start = p₂.eval p₂.start := hps.2.2.2.2.1
            have hp_tail : ValidPiecesFrom p₂.start (p₂ :: ps'') := hps.2.2.2.2.2
            have hq_sl : 0 ≤ q.slope := hqs.2.1
            have hlt_q : t₀ < q₂.start := hqs.2.2.1
            have hq0 : t₀ ≤ q.eval t₀ := hqs.2.2.2.1
            have hq_cont : q.eval q₂.start = q₂.eval q₂.start := hqs.2.2.2.2.1
            have hq_tail : ValidPiecesFrom q₂.start (q₂ :: qs'') := hqs.2.2.2.2.2
            simp only [plMinPiecesAux, hp_st]
            split_ifs with hlt_pq hlt_qp
            · obtain ⟨hq_trim, hq_eq⟩ := hqs.trimHead (le_of_lt hlt_p) fun q' _ h ↦ by
                cases h; exact hlt_pq
              have hlt_len : (p₂ :: ps'').length +
                  (PLPiece.mk p₂.start q.slope q.intercept :: q₂ :: qs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hp_tail hq_trim
              have hp_at : p₂.start ≤ p.eval p₂.start := by
                rw [hp_cont, ← evalPieces_at_start hp_tail]; exact hp_tail.le_eval_at_start
              have hq_at : p₂.start ≤ q.eval p₂.start := hq_trim.2.2.2.1
              have hr_at : evalPieces (plMinPiecesAux (p₂ :: ps'')
                  (⟨p₂.start, q.slope, q.intercept⟩ :: q₂ :: qs'')).1 p₂.start =
                  min (p.eval p₂.start) (q.eval p₂.start) := by
                rw [hr_eval p₂.start le_rfl, evalPieces_at_start hp_tail, ← hp_cont,
                  evalPieces_at_start hq_trim]; rfl
              obtain ⟨hs_val, hs_lo, hs_hi, hs_len⟩ := prependMinSeg_spec hlt_p
                hp_sl hq_sl hp0 hq0 hp_at hq_at hr_val hr_at
              refine ⟨hs_val, fun t ht ↦ ?_, ?_, ?_⟩
              · by_cases htp : t < p₂.start
                · rw [hs_lo t ht htp]
                  have htq : t < q₂.start := lt_trans htp hlt_pq
                  simp only [evalPieces_cons_cons, htp, htq, ↓reduceIte]
                · rw [hs_hi t (le_of_not_gt htp), hr_eval t (le_of_not_gt htp),
                    hq_eq t (le_of_not_gt htp)]
                  simp only [evalPieces_cons_cons, htp, ↓reduceIte]
              · simp only [List.length_cons] at hs_len hr_len ⊢; omega
              · simp only [List.length_cons] at hr_cost ⊢; omega
            · obtain ⟨hp_trim, hp_eq⟩ := hps.trimHead (le_of_lt hlt_q) fun p' _ h ↦ by
                cases h; exact hlt_qp
              have hlt_len : (PLPiece.mk q₂.start p.slope p.intercept :: p₂ :: ps'').length +
                  (q₂ :: qs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hp_trim hq_tail
              have hp_at : q₂.start ≤ p.eval q₂.start := hp_trim.2.2.2.1
              have hq_at : q₂.start ≤ q.eval q₂.start := by
                rw [hq_cont, ← evalPieces_at_start hq_tail]; exact hq_tail.le_eval_at_start
              have hr_at : evalPieces (plMinPiecesAux
                  (⟨q₂.start, p.slope, p.intercept⟩ :: p₂ :: ps'') (q₂ :: qs'')).1 q₂.start =
                  min (p.eval q₂.start) (q.eval q₂.start) := by
                rw [hr_eval q₂.start le_rfl, evalPieces_at_start hp_trim,
                  evalPieces_at_start hq_tail, ← hq_cont]; rfl
              obtain ⟨hs_val, hs_lo, hs_hi, hs_len⟩ := prependMinSeg_spec hlt_q
                hp_sl hq_sl hp0 hq0 hp_at hq_at hr_val hr_at
              refine ⟨hs_val, fun t ht ↦ ?_, ?_, ?_⟩
              · by_cases htq : t < q₂.start
                · rw [hs_lo t ht htq]
                  have htp : t < p₂.start := lt_trans htq hlt_qp
                  simp only [evalPieces_cons_cons, htp, htq, ↓reduceIte]
                · rw [hs_hi t (le_of_not_gt htq), hr_eval t (le_of_not_gt htq),
                    hp_eq t (le_of_not_gt htq)]
                  simp only [evalPieces_cons_cons, htq, ↓reduceIte]
              · simp only [List.length_cons] at hs_len hr_len ⊢; omega
              · simp only [List.length_cons] at hr_cost ⊢; omega
            · have hpeq : p₂.start = q₂.start := le_antisymm (le_of_not_gt hlt_qp)
                (le_of_not_gt hlt_pq)
              have hlt_len : (p₂ :: ps'').length + (q₂ :: qs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ :=
                ih _ hlt_len le_rfl hp_tail (hpeq ▸ hq_tail)
              have hp_at : p₂.start ≤ p.eval p₂.start := by
                rw [hp_cont, ← evalPieces_at_start hp_tail]; exact hp_tail.le_eval_at_start
              have hq_at : p₂.start ≤ q.eval p₂.start := by
                rw [hpeq, hq_cont, ← evalPieces_at_start hq_tail]; exact hq_tail.le_eval_at_start
              have hr_at : evalPieces (plMinPiecesAux (p₂ :: ps'') (q₂ :: qs'')).1 p₂.start =
                  min (p.eval p₂.start) (q.eval p₂.start) := by
                rw [hr_eval p₂.start le_rfl, evalPieces_at_start hp_tail, ← hp_cont,
                  evalPieces_at_start (hpeq ▸ hq_tail), hpeq, ← hq_cont]
              obtain ⟨hs_val, hs_lo, hs_hi, hs_len⟩ := prependMinSeg_spec hlt_p
                hp_sl hq_sl hp0 hq0 hp_at hq_at hr_val hr_at
              refine ⟨hs_val, fun t ht ↦ ?_, ?_, ?_⟩
              · by_cases htp : t < p₂.start
                · rw [hs_lo t ht htp]
                  simp only [evalPieces_cons_cons, htp, ← hpeq, ↓reduceIte]
                · rw [hs_hi t (le_of_not_gt htp), hr_eval t (le_of_not_gt htp)]
                  simp only [evalPieces_cons_cons, htp, ← hpeq, ↓reduceIte]
              · simp only [List.length_cons] at hs_len hr_len ⊢; omega
              · simp only [List.length_cons] at hr_cost ⊢; omega

/-- Linear-time pointwise minimum of two `PLFun`s (sweep + collinear normalization). -/
noncomputable def plMin : PLFun → PLFun → PLFun × ℕ
  | .infty, q => plNormalize q
  | p, .infty => plNormalize p
  | .pieces ps, .pieces qs =>
      let raw := plMinPiecesAux ps qs
      let norm := plNormalizePieces raw.1
      (.pieces norm.1, raw.2 + norm.2)

/-- Specification of `plMin`: preserves validity, computes exact `pointMin`, returns canonical
length `pieceCount`, and runs in `≤ 3 * (p.numPieces + q.numPieces) + 2` steps. -/
theorem plMin_spec {p q : PLFun} (hp : p.Valid) (hq : q.Valid) :
    let res := plMin p q
    res.1.Valid ∧
    res.1.toArrivalFn = p.toArrivalFn.pointMin q.toArrivalFn ∧
    res.1.numPieces = (p.toArrivalFn.pointMin q.toArrivalFn).pieceCount ∧
    res.2 ≤ 3 * (p.numPieces + q.numPieces) + 2 := by
  cases p with
  | infty =>
    obtain ⟨h1, h2, h3, h4⟩ := plNormalize_spec hq
    refine ⟨h1, ?_, ?_, by simp only [plMin, PLFun.numPieces_infty] at h4 ⊢; omega⟩
    · simp only [plMin, PLFun.toArrivalFn_infty, ArrivalFn.infty_pointMin]; exact h2
    · simp only [plMin, PLFun.toArrivalFn_infty, ArrivalFn.infty_pointMin]; exact h3
  | pieces ps =>
    cases q with
    | infty =>
      obtain ⟨h1, h2, h3, h4⟩ := plNormalize_spec hp
      refine ⟨h1, ?_, ?_, by simp only [plMin, PLFun.numPieces_infty] at h4 ⊢; omega⟩
      · simp only [plMin, PLFun.toArrivalFn_infty, ArrivalFn.pointMin_infty]; exact h2
      · simp only [plMin, PLFun.toArrivalFn_infty, ArrivalFn.pointMin_infty]; exact h3
    | pieces qs =>
      obtain ⟨hraw_val, hraw_eval, hraw_len, hraw_cost⟩ := plMinPiecesAux_spec _ le_rfl hp hq
      obtain ⟨hn_val, hn_dist, hn_eval, _, hn_cost⟩ := plNormalizePieces_spec hraw_val
      have hfin_p := PLFun.isFinite_pieces hp
      have hfin_q := PLFun.isFinite_pieces hq
      have hfin_min : ((PLFun.pieces ps).toArrivalFn.pointMin
          (PLFun.pieces qs).toArrivalFn).IsFinite := by
        rw [ArrivalFn.isFinite_iff]
        intro t ht htop
        rw [ArrivalFn.pointMin_apply, min_eq_top] at htop
        exact hfin_p.apply_ofReal_ne_top ht htop.1
      have hEq : (PLFun.pieces (plNormalizePieces (plMinPiecesAux ps qs).1).1).toArrivalFn =
          (PLFun.pieces ps).toArrivalFn.pointMin (PLFun.pieces qs).toArrivalFn := by
        apply arrivalFn_ext_of_isFinite (PLFun.isFinite_pieces hn_val) hfin_min
        intro t ht
        rw [PLFun.toRealFun_pieces hn_val ht, hn_eval t ht, hraw_eval t ht,
          ← PLFun.toRealFun_pieces hp ht, ← PLFun.toRealFun_pieces hq ht]
        rw [ArrivalFn.toRealFun_apply, ArrivalFn.toRealFun_apply, ArrivalFn.toRealFun_apply,
          ArrivalFn.pointMin_apply]
        exact (ENNReal.toReal_min (hfin_p.apply_ofReal_ne_top ht)
          (hfin_q.apply_ofReal_ne_top ht)).symm
      refine ⟨hn_val, hEq, ?_, ?_⟩
      · rw [← hEq]; exact hn_val.distinctAdjSlopes_card_eq hn_dist
      · simp only [plMin, PLFun.numPieces_pieces] at hraw_len hraw_cost hn_cost ⊢; omega

/-! ### Composition Two-Pointer Sweep (`plComp`) -/

/-- Advance `gs` past initial pieces whose right endpoint is `≤ y`, returning the trimmed list and
number of steps taken. -/
private noncomputable def dropBelow : List PLPiece → ℝ → List PLPiece × ℕ
  | [], _ => ([], 1)
  | [g], _ => ([g], 1)
  | g :: g₂ :: rest, y =>
      if y < g₂.start then
        (g :: g₂ :: rest, 1)
      else
        let res := dropBelow (g₂ :: rest) y
        (res.1, res.2 + 1)

/-- Correctness and linear bound of `dropBelow`. -/
private theorem dropBelow_spec :
    ∀ {y₀ y : ℝ} {gs : List PLPiece}, y₀ ≤ y → ValidPiecesFrom y₀ gs →
      let out := (dropBelow gs y).1
      let cost := (dropBelow gs y).2
      (∃ y₁ : ℝ, y₁ ≤ y ∧ ValidPiecesFrom y₁ out) ∧
      (∀ g g₂ r, out = g :: g₂ :: r → y < g₂.start) ∧
      (∀ z : ℝ, y ≤ z → evalPieces out z = evalPieces gs z) ∧
      out.length ≤ gs.length ∧
      cost ≤ gs.length := by
  intro y₀ y gs
  induction gs generalizing y₀ with
  | nil => intro _ hv; exact hv.elim
  | cons g rest ih =>
    cases rest with
    | nil =>
      intro hy hv
      exact ⟨⟨y₀, hy, hv⟩, (fun _ _ _ h ↦ by cases h), fun _ _ ↦ rfl, le_rfl,
        by simp only [dropBelow, List.length_singleton, le_rfl]⟩
    | cons g₂ r =>
      intro hy hv
      simp only [dropBelow]
      split_ifs with hlt
      · refine ⟨⟨y₀, hy, hv⟩, (fun _ _ _ h ↦ by cases h; exact hlt), fun _ _ ↦ rfl,
          le_rfl, by simp⟩
      · have hy2 : g₂.start ≤ y := le_of_not_gt hlt
        obtain ⟨⟨y₁, hy₁, hv₁⟩, hnext, heval, hlen, hcost⟩ := ih hy2 hv.2.2.2.2.2
        refine ⟨⟨y₁, hy₁, hv₁⟩, hnext, fun z hz ↦ ?_,
          by simp only [List.length_cons] at hlen ⊢; omega,
          by simp only [List.length_cons] at hcost ⊢; omega⟩
        have hnot : ¬ (z < g₂.start) := not_lt.mpr (hy2.trans hz)
        simp only [evalPieces_cons_cons, hnot, ↓reduceIte]
        exact heval z hz

/-- Linear two-pointer sweep computing the composition `g ∘ f` of two valid piece lists. -/
private noncomputable def plCompPiecesAux : List PLPiece → List PLPiece → List PLPiece × ℕ
  | [], _ => ([], 1)
  | _, [] => ([], 1)
  | [g], [f] => ([⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩], 1)
  | [g], f :: f₂ :: fs' =>
      let res := plCompPiecesAux [g] (f₂ :: fs')
      (⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩ :: res.1, res.2 + 1)
  | g :: g₂ :: gs', [f] =>
      let tStar := (g₂.start - f.intercept) / f.slope
      let res := plCompPiecesAux (g₂ :: gs') [⟨tStar, f.slope, f.intercept⟩]
      (⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩ :: res.1, res.2 + 1)
  | g :: g₂ :: gs', f :: f₂ :: fs' =>
      let yNext := f.eval f₂.start
      if yNext < g₂.start then
        let res := plCompPiecesAux (g :: g₂ :: gs') (f₂ :: fs')
        (⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩ :: res.1, res.2 + 1)
      else if yNext = g₂.start then
        let res := plCompPiecesAux (g₂ :: gs') (f₂ :: fs')
        (⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩ :: res.1, res.2 + 1)
      else
        let tStar := (g₂.start - f.intercept) / f.slope
        let res := plCompPiecesAux (g₂ :: gs') (⟨tStar, f.slope, f.intercept⟩ :: f₂ :: fs')
        (⟨f.start, g.slope * f.slope, g.slope * f.intercept + g.intercept⟩ :: res.1, res.2 + 1)
termination_by gs fs => gs.length + fs.length

/-- Soundness and linear complexity of `plCompPiecesAux`. -/
private theorem plCompPiecesAux_spec :
    ∀ (n : ℕ) {y₀ t₀ : ℝ} {gs fs : List PLPiece},
      gs.length + fs.length ≤ n →
      ValidPiecesFrom y₀ gs → ValidPiecesFrom t₀ fs →
      y₀ ≤ evalPieces fs t₀ →
      (∀ g g₂ r, gs = g :: g₂ :: r → evalPieces fs t₀ < g₂.start) →
      let out := (plCompPiecesAux gs fs).1
      let cost := (plCompPiecesAux gs fs).2
      ValidPiecesFrom t₀ out ∧
      (∀ t : ℝ, t₀ ≤ t → evalPieces out t = evalPieces gs (evalPieces fs t)) ∧
      out.length ≤ gs.length + fs.length ∧
      cost ≤ gs.length + fs.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y₀ t₀ gs fs hlen hgs hfs hy0 hlt_g2
    cases gs with
    | nil => exact hgs.elim
    | cons g gs' =>
      cases fs with
      | nil => exact hfs.elim
      | cons f fs' =>
        have hf_at : evalPieces (f :: fs') t₀ = f.eval t₀ := evalPieces_at_start hfs
        rw [hf_at] at hy0
        cases gs' with
        | nil =>
          cases fs' with
          | nil =>
            have hg1 : 1 ≤ g.slope := hgs.2.1
            have hf_st : f.start = t₀ := hfs.1
            have hf1 : 1 ≤ f.slope := hfs.2.1
            have hf0 : t₀ ≤ f.eval t₀ := hfs.2.2
            have hcomp_eval : ∀ t, (PLPiece.mk t₀ (g.slope * f.slope)
                (g.slope * f.intercept + g.intercept)).eval t = g.eval (f.eval t) := fun t ↦ by
              simp only [PLPiece.eval_eq]; ring
            have hdel : t₀ ≤ g.eval (f.eval t₀) := hf0.trans (hgs.le_eval hy0)
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [plCompPiecesAux, hf_st]
              exact ⟨rfl, by nlinarith, by rw [hcomp_eval]; exact hdel⟩
            · intro t _
              simp only [plCompPiecesAux, hf_st, evalPieces_singleton]
              exact hcomp_eval t
            · simp only [plCompPiecesAux, List.length_singleton]; omega
            · simp only [plCompPiecesAux, List.length_singleton]; omega
          | cons f₂ fs'' =>
            have hf_st : f.start = t₀ := hfs.1
            have hf_sl : 0 ≤ f.slope := hfs.2.1
            have hlt_f : t₀ < f₂.start := hfs.2.2.1
            have hf0 : t₀ ≤ f.eval t₀ := hfs.2.2.2.1
            have hf_cont : f.eval f₂.start = f₂.eval f₂.start := hfs.2.2.2.2.1
            have hf_tail : ValidPiecesFrom f₂.start (f₂ :: fs'') := hfs.2.2.2.2.2
            have hmono_f : f.eval t₀ ≤ evalPieces (f₂ :: fs'') f₂.start := by
              rw [evalPieces_at_start hf_tail, ← hf_cont]
              simp only [PLPiece.eval_eq]; nlinarith
            have hlt_len : [g].length + (f₂ :: fs'').length < n := by
              simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
            obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ :=
              ih _ hlt_len le_rfl hgs hf_tail (hy0.trans hmono_f) (fun _ _ _ h ↦ by cases h)
            cases hres : (plCompPiecesAux [g] (f₂ :: fs'')).1 with
            | nil => exact (hres ▸ hr_val).elim
            | cons r rest =>
              rw [hres] at hr_val hr_eval hr_len
              have hr_st : r.start = f₂.start := by cases rest <;> exact hr_val.1
              have hcomp_eval : ∀ t, (PLPiece.mk t₀ (g.slope * f.slope)
                  (g.slope * f.intercept + g.intercept)).eval t = g.eval (f.eval t) := fun t ↦ by
                simp only [PLPiece.eval_eq]; ring
              have hcont_c : (PLPiece.mk t₀ (g.slope * f.slope)
                  (g.slope * f.intercept + g.intercept)).eval r.start = r.eval r.start := by
                rw [hr_st, ← evalPieces_at_start hr_val, hr_eval f₂.start le_rfl,
                  evalPieces_at_start hf_tail, ← hf_cont, hcomp_eval]; rfl
              have hdel : t₀ ≤ g.eval (f.eval t₀) := hf0.trans (hgs.le_eval hy0)
              refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
              · simp only [plCompPiecesAux, hf_st, hres]
                exact ⟨rfl, mul_nonneg (by linarith [hgs.2.1]) hf_sl, hr_st ▸ hlt_f,
                  by rw [hcomp_eval]; exact hdel, hcont_c, hr_st ▸ hr_val⟩
              · simp only [plCompPiecesAux, hf_st, hres, evalPieces_cons_cons, hr_st]
                split_ifs with htf
                · exact hcomp_eval t
                · exact hr_eval t (le_of_not_gt htf)
              · simp only [plCompPiecesAux, hf_st, hres, List.length_cons, List.length_nil]
                    at hr_len ⊢
                omega
              · rw [plCompPiecesAux]
                simp only [List.length_cons, List.length_nil] at hr_cost ⊢; omega
        | cons g₂ gs'' =>
          have hfg2 : f.eval t₀ < g₂.start := hf_at ▸ hlt_g2 g g₂ gs'' rfl
          have hg_sl : 0 ≤ g.slope := hgs.2.1
          have hg_cont : g.eval g₂.start = g₂.eval g₂.start := hgs.2.2.2.2.1
          have hg_tail : ValidPiecesFrom g₂.start (g₂ :: gs'') := hgs.2.2.2.2.2
          cases fs' with
          | nil =>
            have hf_st : f.start = t₀ := hfs.1
            have hf1 : 1 ≤ f.slope := hfs.2.1
            have hf0 : t₀ ≤ f.eval t₀ := hfs.2.2
            set tStar := (g₂.start - f.intercept) / f.slope
            have hf_pos : 0 < f.slope := by linarith
            have hf_star : f.eval tStar = g₂.start := by
              simp only [PLPiece.eval_eq, tStar]; field_simp [ne_of_gt hf_pos]; ring
            have hlt_star : t₀ < tStar := by
              simp only [PLPiece.eval_eq] at hfg2 hf_star; nlinarith
            obtain ⟨hf_trim, hf_eq⟩ := hfs.trimHead (le_of_lt hlt_star) (fun _ _ h ↦ by cases h)
            have hlt_len : (g₂ :: gs'').length +
                [PLPiece.mk tStar f.slope f.intercept].length < n := by
              simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
            have hnext_g3 : ∀ g' g₃ r, g₂ :: gs'' = g' :: g₃ :: r →
                evalPieces [⟨tStar, f.slope, f.intercept⟩] tStar < g₃.start := by
              intro g' g₃ r heq; cases heq
              have hlt_23 : g₂.start < g₃.start := hg_tail.2.2.1
              simpa only [evalPieces_singleton, PLPiece.eval_eq, ← hf_star] using hlt_23
            obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hg_tail hf_trim
              (by simpa only [evalPieces_singleton, PLPiece.eval_eq, ← hf_star] using le_rfl)
              hnext_g3
            cases hres : (plCompPiecesAux (g₂ :: gs'') [⟨tStar, f.slope, f.intercept⟩]).1 with
            | nil => exact (hres ▸ hr_val).elim
            | cons r rest =>
              rw [hres] at hr_val hr_eval hr_len
              have hr_st : r.start = tStar := by cases rest <;> exact hr_val.1
              have hcomp_eval : ∀ t, (PLPiece.mk t₀ (g.slope * f.slope)
                  (g.slope * f.intercept + g.intercept)).eval t = g.eval (f.eval t) := fun t ↦ by
                simp only [PLPiece.eval_eq]; ring
              have hcont_c : (PLPiece.mk t₀ (g.slope * f.slope)
                  (g.slope * f.intercept + g.intercept)).eval r.start = r.eval r.start := by
                rw [hr_st, ← evalPieces_at_start hr_val, hr_eval tStar le_rfl, evalPieces_singleton,
                  show (PLPiece.mk tStar f.slope f.intercept).eval tStar = g₂.start from hf_star,
                  evalPieces_at_start hg_tail, ← hg_cont, hcomp_eval, hf_star]
              have hdel : t₀ ≤ g.eval (f.eval t₀) := by
                have h1 := hgs.le_eval hy0
                simpa only [evalPieces_cons_cons, hfg2, ↓reduceIte] using hf0.trans h1
              have hres' : (plCompPiecesAux (g₂ :: gs'')
                  [⟨(g₂.start - f.intercept) / f.slope, f.slope, f.intercept⟩]).1 = r :: rest :=
                hres
              refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
              · rw [plCompPiecesAux, hf_st, hres']
                exact ⟨rfl, mul_nonneg hg_sl (by linarith), hr_st ▸ hlt_star,
                  by rw [hcomp_eval]; exact hdel, hcont_c, hr_st ▸ hr_val⟩
              · rw [plCompPiecesAux, hf_st, hres']
                conv_lhs => simp only [evalPieces_cons_cons, hr_st]
                split_ifs with hts
                · have hft : f.eval t < g₂.start := by
                    simp only [PLPiece.eval_eq] at hf_star ⊢; nlinarith
                  simp only [evalPieces_cons_cons, evalPieces_singleton, hft, ↓reduceIte]
                  exact hcomp_eval t
                · have hft : ¬ (f.eval t < g₂.start) := by
                    simp only [PLPiece.eval_eq] at hf_star ⊢; nlinarith
                  rw [hr_eval t (le_of_not_gt hts), hf_eq t (le_of_not_gt hts)]
                  simp only [evalPieces_cons_cons, evalPieces_singleton, hft, ↓reduceIte]
              · rw [plCompPiecesAux, hf_st, hres']
                simp only [List.length_cons, List.length_nil] at hr_len ⊢
                omega
              · rw [plCompPiecesAux]
                dsimp only [tStar] at hr_cost
                simp only [List.length_cons, List.length_nil] at hr_cost ⊢; omega
          | cons f₂ fs'' =>
            have hf_st : f.start = t₀ := hfs.1
            have hf_sl : 0 ≤ f.slope := hfs.2.1
            have hlt_f : t₀ < f₂.start := hfs.2.2.1
            have hf0 : t₀ ≤ f.eval t₀ := hfs.2.2.2.1
            have hf_cont : f.eval f₂.start = f₂.eval f₂.start := hfs.2.2.2.2.1
            have hf_tail : ValidPiecesFrom f₂.start (f₂ :: fs'') := hfs.2.2.2.2.2
            have hcomp_eval : ∀ t, (PLPiece.mk t₀ (g.slope * f.slope)
                (g.slope * f.intercept + g.intercept)).eval t = g.eval (f.eval t) := fun t ↦ by
              simp only [PLPiece.eval_eq]; ring
            have hdel : t₀ ≤ g.eval (f.eval t₀) := by
              have h1 := hgs.le_eval hy0
              simpa only [evalPieces_cons_cons, hfg2, ↓reduceIte] using hf0.trans h1
            simp only [plCompPiecesAux, hf_st]
            split_ifs with hlt_yn heq_yn
            · have hmono_f : f.eval t₀ ≤ evalPieces (f₂ :: fs'') f₂.start := by
                rw [evalPieces_at_start hf_tail, ← hf_cont]
                simp only [PLPiece.eval_eq]; nlinarith
              have hlt_len : (g :: g₂ :: gs'').length + (f₂ :: fs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ :=
                ih _ hlt_len le_rfl hgs hf_tail (hy0.trans hmono_f)
                  (fun _ _ _ h ↦ by
                    cases h; rw [evalPieces_at_start hf_tail, ← hf_cont]; exact hlt_yn)
              cases hres : (plCompPiecesAux (g :: g₂ :: gs'') (f₂ :: fs'')).1 with
              | nil => exact (hres ▸ hr_val).elim
              | cons r rest =>
                rw [hres] at hr_val hr_eval hr_len
                have hr_st : r.start = f₂.start := by cases rest <;> exact hr_val.1
                have hcont_c : (PLPiece.mk t₀ (g.slope * f.slope)
                    (g.slope * f.intercept + g.intercept)).eval r.start = r.eval r.start := by
                  rw [hr_st, ← evalPieces_at_start hr_val, hr_eval f₂.start le_rfl,
                    evalPieces_at_start hf_tail, ← hf_cont]
                  simp only [evalPieces_cons_cons, hlt_yn, ↓reduceIte]; exact hcomp_eval f₂.start
                dsimp only
                refine ⟨⟨rfl, mul_nonneg hg_sl hf_sl, hr_st ▸ hlt_f,
                    by rw [hcomp_eval]; exact hdel, hcont_c, hr_st ▸ hr_val⟩,
                  fun t ht ↦ ?_, ?_, ?_⟩
                · conv_lhs => simp only [evalPieces_cons_cons, hr_st]
                  split_ifs with htf
                  · have hft : f.eval t < g₂.start := by
                      have : f.eval t ≤ f.eval f₂.start := by simp only [PLPiece.eval_eq]; nlinarith
                      linarith
                    simp only [evalPieces_cons_cons, htf, hft, ↓reduceIte]; exact hcomp_eval t
                  · have hft : evalPieces (f :: f₂ :: fs'') t = evalPieces (f₂ :: fs'') t := by
                      simp only [evalPieces_cons_cons, htf, ↓reduceIte]
                    rw [hr_eval t (le_of_not_gt htf), hft]
                · simp only [List.length_cons] at hr_len ⊢; omega
                · simp only [List.length_cons] at hr_cost ⊢; omega
            · have hlt_len : (g₂ :: gs'').length + (f₂ :: fs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              have hnext_g3 : ∀ g' g₃ r, g₂ :: gs'' = g' :: g₃ :: r →
                  evalPieces (f₂ :: fs'') f₂.start < g₃.start := by
                intro g' g₃ r heq; cases heq
                rw [evalPieces_at_start hf_tail, ← hf_cont, heq_yn]
                exact hg_tail.2.2.1
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ :=
                ih _ hlt_len le_rfl hg_tail hf_tail
                  (by rw [evalPieces_at_start hf_tail, ← hf_cont, heq_yn]) hnext_g3
              cases hres : (plCompPiecesAux (g₂ :: gs'') (f₂ :: fs'')).1 with
              | nil => exact (hres ▸ hr_val).elim
              | cons r rest =>
                rw [hres] at hr_val hr_eval hr_len
                have hr_st : r.start = f₂.start := by cases rest <;> exact hr_val.1
                have hcont_c : (PLPiece.mk t₀ (g.slope * f.slope)
                    (g.slope * f.intercept + g.intercept)).eval r.start = r.eval r.start := by
                  rw [hr_st, ← evalPieces_at_start hr_val, hr_eval f₂.start le_rfl,
                    evalPieces_at_start hf_tail, ← hf_cont, heq_yn,
                    evalPieces_at_start hg_tail, ← hg_cont, hcomp_eval, heq_yn]
                dsimp only
                refine ⟨⟨rfl, mul_nonneg hg_sl hf_sl, hr_st ▸ hlt_f,
                    by rw [hcomp_eval]; exact hdel, hcont_c, hr_st ▸ hr_val⟩,
                  fun t ht ↦ ?_, ?_, ?_⟩
                · conv_lhs => simp only [evalPieces_cons_cons, hr_st]
                  split_ifs with htf
                  · by_cases hf_pos : 0 < f.slope
                    · have hft : f.eval t < g₂.start := by
                        simp only [PLPiece.eval_eq] at heq_yn ⊢; nlinarith
                      simp only [evalPieces_cons_cons, htf, hft, ↓reduceIte]; exact hcomp_eval t
                    · have hf0' : f.slope = 0 := le_antisymm (le_of_not_gt hf_pos) hf_sl
                      have : f.eval t₀ = f.eval f₂.start := by
                        simp only [PLPiece.eval_eq]; rw [hf0']; ring
                      linarith
                  · have hge : g₂.start ≤ evalPieces (f₂ :: fs'') t := by
                      rw [← heq_yn, hf_cont, ← evalPieces_at_start hf_tail]
                      exact hf_tail.monotoneOn le_rfl (le_of_not_gt htf) (le_of_not_gt htf)
                    have hnot : ¬ (evalPieces (f₂ :: fs'') t < g₂.start) := not_lt.mpr hge
                    rw [hr_eval t (le_of_not_gt htf)]
                    simp only [evalPieces_cons_cons, htf, hnot, ↓reduceIte]
                · simp only [List.length_cons] at hr_len ⊢; omega
                · simp only [List.length_cons] at hr_cost ⊢; omega
            · have hgt_yn : g₂.start < f.eval f₂.start :=
                lt_of_le_of_ne (le_of_not_gt hlt_yn) (Ne.symm heq_yn)
              have hf_pos : 0 < f.slope := by
                by_contra hle
                have hf0' : f.slope = 0 := le_antisymm (le_of_not_gt hle) hf_sl
                have : f.eval t₀ = f.eval f₂.start := by
                  simp only [PLPiece.eval_eq]; rw [hf0']; ring
                linarith
              set tStar := (g₂.start - f.intercept) / f.slope
              have hf_star : f.eval tStar = g₂.start := by
                simp only [PLPiece.eval_eq, tStar]; field_simp [ne_of_gt hf_pos]; ring
              have hlt_star1 : t₀ < tStar := by
                simp only [PLPiece.eval_eq] at hfg2 hf_star; nlinarith
              have hlt_star2 : tStar < f₂.start := by
                simp only [PLPiece.eval_eq] at hgt_yn hf_star; nlinarith
              obtain ⟨hf_trim, hf_eq⟩ := hfs.trimHead (le_of_lt hlt_star1) fun f' _ h ↦ by
                cases h; exact hlt_star2
              have hlt_len : (g₂ :: gs'').length +
                  (PLPiece.mk tStar f.slope f.intercept :: f₂ :: fs'').length < n := by
                simp only [List.length_cons] at hlen ⊢; omega
              have hnext_g3 : ∀ g' g₃ r, g₂ :: gs'' = g' :: g₃ :: r →
                  evalPieces (⟨tStar, f.slope, f.intercept⟩ :: f₂ :: fs'') tStar < g₃.start := by
                intro g' g₃ r heq; cases heq
                rw [evalPieces_at_start hf_trim]
                exact (show f.eval tStar = g₂.start from hf_star).symm ▸ hg_tail.2.2.1
              obtain ⟨hr_val, hr_eval, hr_len, hr_cost⟩ := ih _ hlt_len le_rfl hg_tail hf_trim
                (by rw [evalPieces_at_start hf_trim]; exact le_of_eq hf_star.symm) hnext_g3
              cases hres : (plCompPiecesAux (g₂ :: gs'')
                  (⟨tStar, f.slope, f.intercept⟩ :: f₂ :: fs'')).1 with
              | nil => exact (hres ▸ hr_val).elim
              | cons r rest =>
                rw [hres] at hr_val hr_eval hr_len
                have hr_st : r.start = tStar := by cases rest <;> exact hr_val.1
                have hcont_c : (PLPiece.mk t₀ (g.slope * f.slope)
                    (g.slope * f.intercept + g.intercept)).eval r.start = r.eval r.start := by
                  rw [hr_st, ← evalPieces_at_start hr_val, hr_eval tStar le_rfl,
                    evalPieces_at_start hf_trim, show (PLPiece.mk tStar f.slope f.intercept).eval
                      tStar = g₂.start from hf_star,
                    evalPieces_at_start hg_tail, ← hg_cont, hcomp_eval, hf_star]
                dsimp only
                refine ⟨⟨rfl, mul_nonneg hg_sl hf_sl, hr_st ▸ hlt_star1,
                    by rw [hcomp_eval]; exact hdel, hcont_c, hr_st ▸ hr_val⟩,
                  fun t ht ↦ ?_, ?_, ?_⟩
                · conv_lhs => simp only [evalPieces_cons_cons, hr_st]
                  split_ifs with hts
                  · have htf : t < f₂.start := lt_trans hts hlt_star2
                    have hft : f.eval t < g₂.start := by
                      simp only [PLPiece.eval_eq] at hf_star ⊢; nlinarith
                    simp only [evalPieces_cons_cons, htf, hft, ↓reduceIte]; exact hcomp_eval t
                  · have hge : g₂.start ≤ evalPieces (f :: f₂ :: fs'') t := by
                      have h1 := hfs.monotoneOn (le_of_lt hlt_star1) ht (le_of_not_gt hts)
                      have h2 : evalPieces (f :: f₂ :: fs'') tStar = g₂.start := by
                        simp only [evalPieces_cons_cons, hlt_star2, ↓reduceIte]; exact hf_star
                      linarith
                    have hnot : ¬ (evalPieces (f :: f₂ :: fs'') t < g₂.start) := not_lt.mpr hge
                    rw [hr_eval t (le_of_not_gt hts), hf_eq t (le_of_not_gt hts)]
                    conv_rhs => rw [evalPieces_cons_cons]; simp only [hnot, ↓reduceIte]
                · simp only [List.length_cons] at hr_len ⊢; omega
                · simp only [List.length_cons] at hr_cost ⊢; omega

/-- Linear-time composition `g ∘ f` of two `PLFun`s (skip + sweep + collinear normalization). -/
noncomputable def plComp : PLFun → PLFun → PLFun × ℕ
  | .infty, _ => (.infty, 1)
  | _, .infty => (.infty, 1)
  | .pieces gs, .pieces fs =>
      let y0 := evalPieces fs 0
      let dropped := dropBelow gs y0
      let raw := plCompPiecesAux dropped.1 fs
      let norm := plNormalizePieces raw.1
      (.pieces norm.1, dropped.2 + raw.2 + norm.2)

/-- Specification of `plComp`: preserves validity, computes exact `g.comp f`, returns canonical
length `pieceCount`, and runs in `≤ 3 * (g.numPieces + f.numPieces) + 2` steps. -/
theorem plComp_spec {g f : PLFun} (hg : g.Valid) (hf : f.Valid) :
    let res := plComp g f
    res.1.Valid ∧
    res.1.toArrivalFn = g.toArrivalFn.comp f.toArrivalFn ∧
    res.1.numPieces = (g.toArrivalFn.comp f.toArrivalFn).pieceCount ∧
    res.2 ≤ 3 * (g.numPieces + f.numPieces) + 2 := by
  cases g with
  | infty =>
    refine ⟨PLFun.valid_infty, ?_, ?_, by simp only [plComp, PLFun.numPieces_infty]; omega⟩
    · simp only [plComp, PLFun.toArrivalFn_infty, ArrivalFn.infty_comp]
    · simp only [plComp, PLFun.toArrivalFn_infty, ArrivalFn.infty_comp, PLFun.numPieces_infty,
        ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]
  | pieces gs =>
    cases f with
    | infty =>
      refine ⟨PLFun.valid_infty, ?_, ?_, by simp only [plComp, PLFun.numPieces_infty]; omega⟩
      · simp only [plComp, PLFun.toArrivalFn_infty, ArrivalFn.comp_infty]
      · simp only [plComp, PLFun.toArrivalFn_infty, ArrivalFn.comp_infty, PLFun.numPieces_infty,
          ArrivalFn.pieceCount_eq, ArrivalFn.breakpointCount_infty]
    | pieces fs =>
      have hy0_nonneg : 0 ≤ evalPieces fs 0 := hf.le_eval_at_start
      obtain ⟨⟨y₁, hy₁, hdrop_val⟩, hdrop_next, hdrop_eval, hdrop_len, hdrop_cost⟩ :=
        dropBelow_spec hy0_nonneg hg
      obtain ⟨hraw_val, hraw_eval, hraw_len, hraw_cost⟩ :=
        plCompPiecesAux_spec _ le_rfl hdrop_val hf hy₁ hdrop_next
      obtain ⟨hn_val, hn_dist, hn_eval, _, hn_cost⟩ := plNormalizePieces_spec hraw_val
      have hfin_f := PLFun.isFinite_pieces hf
      have hfin_g := PLFun.isFinite_pieces hg
      have hEq : (PLFun.pieces (plNormalizePieces
          (plCompPiecesAux (dropBelow gs (evalPieces fs 0)).1 fs).1).1).toArrivalFn =
          (PLFun.pieces gs).toArrivalFn.comp (PLFun.pieces fs).toArrivalFn := by
        apply arrivalFn_ext_of_isFinite (PLFun.isFinite_pieces hn_val) (hfin_g.comp hfin_f)
        intro t ht
        rw [PLFun.toRealFun_pieces hn_val ht, hn_eval t ht, hraw_eval t ht]
        have hft_ge : evalPieces fs 0 ≤ evalPieces fs t := hf.monotoneOn le_rfl ht ht
        rw [hdrop_eval (evalPieces fs t) hft_ge, ArrivalFn.toRealFun_comp hfin_f ht,
          PLFun.toRealFun_pieces hf ht, PLFun.toRealFun_pieces hg (hy0_nonneg.trans hft_ge)]
      refine ⟨hn_val, hEq, ?_, ?_⟩
      · rw [← hEq]; exact hn_val.distinctAdjSlopes_card_eq hn_dist
      · simp only [plComp, PLFun.numPieces_pieces]
            at hdrop_len hdrop_cost hraw_len hraw_cost hn_cost ⊢
        omega

end Papers.arxiv_1706_01508
