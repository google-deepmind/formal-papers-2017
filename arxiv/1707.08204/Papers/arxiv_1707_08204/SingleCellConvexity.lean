module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin
   Pan, Ming Chen, Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal
   Multiple Access", arXiv:1707.08204 (v2), https://arxiv.org/abs/1707.08204. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_1707_08204.SystemModel

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Cell Subchannel Problem Formulation and Convexity (Theorem 3)

Formalization of the single-cell subchannel sum-rate maximization formulation, telescoping
logarithmic decomposition, and convexity results (Section IV-A, eqs. (15)–(16), Theorem 3
convexity part, and Appendix C) from Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan, Ming Chen,
and Maged Elkashlan, "Power Control for Multi-Cell Networks with Non-Orthogonal Multiple Access"
(`arXiv:1707.08204v2`).

## Main declarations

- `singleCellNegSumRate`, `singleCellNegSumRate_def`: negative sum rate
  `-∑ j, B * log_2(1 + p_j / (∑_{l > j} p_l + H_j))` on a single cell-subchannel.
- `IsSingleCellFeasible`, `isSingleCellFeasible_def`, `isSingleCellFeasible_iff`: feasibility
  predicate for the single-cell subchannel power allocation subproblem (`p ≥ 0`, `∑ j, p_j = q`,
  and individual linear SINR/rate demands).
- `singleCellMinPowerThreshold`, `singleCellMinPowerThreshold_def`: minimum total subchannel
  power threshold `∑ j, (2 ^ (R_j / B) - 1) * 2 ^ (∑_{s < j} R_s / B) * H_j`.
- `singleCellNegSumRate_telescoping`: telescoping logarithmic decomposition of the single-cell
  negative sum rate.
- `singleCellNegSumRate_convexOn`, `isSingleCellFeasible_convex`, `theorem3_singleCell_convexOn`:
  convexity of the single-cell objective on the nonnegative orthant (for antitone positive `H`)
  and convexity of the single-cell feasible region.

## Source correspondence

- Section IV-A (eq. (15), Theorem 3, eq. (16)):
  - Single-cell problem formulation: `singleCellNegSumRate`, `IsSingleCellFeasible`,
    `singleCellMinPowerThreshold`.
  - Convexity of objective and feasible set: `singleCellNegSumRate_convexOn`,
    `isSingleCellFeasible_convex`, `theorem3_singleCell_convexOn`.
- Appendix C (Proof of Theorem 3):
  - Telescoping identity: `singleCellNegSumRate_telescoping`.
  - Second-derivative convexity argument: `singleCellNegSumRate_convexOn`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_1707_08204

/-! ### Private Finset Helpers -/

private lemma filter_le_eq_insert_lt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun l : Fin n ↦ j ≤ l) =
      insert j (Finset.univ.filter (fun l : Fin n ↦ j < l)) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (eq_or_lt_of_le h).imp_left Eq.symm, fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩

private lemma sum_ge_eq_self_add_gt {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    (∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), f l) =
      f j + ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), f l := by
  rw [filter_le_eq_insert_lt, Finset.sum_insert]
  simp

/-! ### Single-Cell Problem Formulation and Feasibility Threshold -/

/-- Negative sum rate `-∑ j, B * Real.logb 2 (1 + p j / (∑ l > j, p l + H j))` for a single
cell-subchannel with bandwidth `B`, normalized effective interference sequence `H`, and user
power allocation `p`. -/
def singleCellNegSumRate {n : ℕ} (B : ℝ) (H p : Fin n → ℝ) : ℝ :=
  -∑ j : Fin n, B * Real.logb 2
    (1 + p j / ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j))

/-- Definitional unfolding of `singleCellNegSumRate`. -/
theorem singleCellNegSumRate_def {n : ℕ} (B : ℝ) (H p : Fin n → ℝ) :
    singleCellNegSumRate B H p =
      -∑ j : Fin n, B * Real.logb 2
        (1 + p j / ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j)) :=
  rfl

/-- Feasibility predicate for the single-cell subchannel power allocation problem: nonnegative
user powers `p ≥ 0`, total subchannel power equality `∑ j, p j = q`, and linear SINR/rate demand
inequalities `(2 ^ (R j / B) - 1) * (∑ l > j, p l + H j) ≤ p j`. -/
def IsSingleCellFeasible {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧
  (∑ j, p j = q) ∧
  (∀ j, (2 ^ (R j / B) - 1) * ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j) ≤ p j)

/-- Definitional unfolding of `IsSingleCellFeasible`. -/
theorem isSingleCellFeasible_def {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (p : Fin n → ℝ) :
    IsSingleCellFeasible B R H q p =
      ((∀ j, 0 ≤ p j) ∧
       (∑ j, p j = q) ∧
       (∀ j, (2 ^ (R j / B) - 1) *
         ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j) ≤ p j)) :=
  rfl

/-- Componentwise characterization of `IsSingleCellFeasible`. -/
@[simp, grind =]
theorem isSingleCellFeasible_iff {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) (p : Fin n → ℝ) :
    IsSingleCellFeasible B R H q p ↔
      (∀ j, 0 ≤ p j) ∧
      (∑ j, p j = q) ∧
      (∀ j, (2 ^ (R j / B) - 1) * ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l) + H j) ≤ p j) :=
  Iff.rfl

/-- Minimum total subchannel power threshold
`∑ j, (2 ^ (R j / B) - 1) * 2 ^ (∑ s < j, R s / B) * H j` required for feasibility on a single
cell-subchannel. -/
def singleCellMinPowerThreshold {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (2 ^ (R j / B) - 1) *
    2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R s / B) * H j

/-- Definitional unfolding of `singleCellMinPowerThreshold`. -/
theorem singleCellMinPowerThreshold_def {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) :
    singleCellMinPowerThreshold B R H =
      ∑ j : Fin n, (2 ^ (R j / B) - 1) *
        2 ^ (∑ s ∈ Finset.univ.filter (fun s ↦ s < j), R s / B) * H j :=
  rfl

/-! ### Telescoping Decomposition and Convexity (Theorem 3, Appendix C) -/

private lemma singleCellNegSumRate_telescoping_succ (m : ℕ) (B : ℝ) {H p : Fin (m + 1) → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hH : ∀ j, 0 < H j) :
    singleCellNegSumRate B H p =
      -B * Real.logb 2 ((∑ l, p l) + H ⟨0, Nat.zero_lt_succ m⟩) +
      (∑ j : Fin m, B *
        (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
         Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ))) +
      B * Real.logb 2 (H ⟨m, Nat.lt_succ_self m⟩) := by
  let T : Fin (m + 1) → ℝ := fun j ↦ ∑ l ∈ Finset.univ.filter (fun l ↦ j ≤ l), p l
  let T' : Fin (m + 1) → ℝ := fun j ↦ ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p l
  have hT_eq : ∀ j : Fin (m + 1), T j = p j + T' j := fun j ↦ sum_ge_eq_self_add_gt p j
  have hT'_nonneg : ∀ j : Fin (m + 1), 0 ≤ T' j :=
    fun j ↦ Finset.sum_nonneg (fun l _ ↦ hp l)
  have hterm : ∀ j : Fin (m + 1),
      B * Real.logb 2 (1 + p j / (T' j + H j)) =
        B * (Real.logb 2 (T j + H j) - Real.logb 2 (T' j + H j)) := by
    intro j
    have hden_pos : 0 < T' j + H j := add_pos_of_nonneg_of_pos (hT'_nonneg j) (hH j)
    have hnum_pos : 0 < T j + H j := by
      rw [hT_eq j]
      linarith [hp j]
    have hfrac : 1 + p j / (T' j + H j) = (T j + H j) / (T' j + H j) := by
      rw [hT_eq j]
      field_simp [hden_pos.ne']
      ring
    rw [hfrac, Real.logb_div hnum_pos.ne' hden_pos.ne']
  have hsum_split :
      (∑ j : Fin (m + 1), B * (Real.logb 2 (T j + H j) - Real.logb 2 (T' j + H j))) =
        B * ((∑ j : Fin (m + 1), Real.logb 2 (T j + H j)) -
          (∑ j : Fin (m + 1), Real.logb 2 (T' j + H j))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hT_succ :
      (∑ j : Fin (m + 1), Real.logb 2 (T j + H j)) =
        Real.logb 2 (T 0 + H 0) + ∑ k : Fin m, Real.logb 2 (T k.succ + H k.succ) :=
    Fin.sum_univ_succ (fun j : Fin (m + 1) ↦ Real.logb 2 (T j + H j))
  have hT'_cast :
      (∑ j : Fin (m + 1), Real.logb 2 (T' j + H j)) =
        (∑ k : Fin m, Real.logb 2 (T' k.castSucc + H k.castSucc)) +
          Real.logb 2 (T' (Fin.last m) + H (Fin.last m)) :=
    Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ Real.logb 2 (T' j + H j))
  have hT'_eq_T : ∀ k : Fin m, T' k.castSucc = T k.succ := by
    intro k
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ]
    omega
  have hT'_last : T' (Fin.last m) = 0 := by
    dsimp only [T']
    have hempty : Finset.univ.filter (fun l : Fin (m + 1) ↦ Fin.last m < l) = ∅ := by
      ext l
      have hl : l.val < m + 1 := l.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      change ¬ (m < l.val)
      omega
    rw [hempty, Finset.sum_empty]
  have hT_zero : T 0 = ∑ l, p l := by
    dsimp only [T]
    have huniv :
        Finset.univ.filter (fun l : Fin (m + 1) ↦ (0 : Fin (m + 1)) ≤ l) = Finset.univ := by
      ext l
      simp
    rw [huniv]
  rw [singleCellNegSumRate_def]
  change -∑ j : Fin (m + 1), B * Real.logb 2 (1 + p j / (T' j + H j)) = _
  simp_rw [hterm]
  rw [hsum_split, hT_succ, hT'_cast, hT'_last, zero_add, hT_zero]
  simp_rw [hT'_eq_T]
  have hmid :
      (∑ k : Fin m, B *
        (Real.logb 2 (T k.succ + H k.castSucc) - Real.logb 2 (T k.succ + H k.succ))) =
        B * ((∑ k : Fin m, Real.logb 2 (T k.succ + H k.castSucc)) -
          (∑ k : Fin m, Real.logb 2 (T k.succ + H k.succ))) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hmid]
  have h0_eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
  have hlast_eq : Fin.last m = ⟨m, Nat.lt_succ_self m⟩ := rfl
  rw [← h0_eq, ← hlast_eq]
  ring

/-- Telescoping logarithmic decomposition of `singleCellNegSumRate` for nonnegative power
allocations `p ≥ 0` and strictly positive interference sequence `H > 0`. -/
theorem singleCellNegSumRate_telescoping {n : ℕ} (hn : 0 < n) (B : ℝ) {H p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hH : ∀ j, 0 < H j) :
    singleCellNegSumRate B H p =
      -B * Real.logb 2 ((∑ l, p l) + H ⟨0, hn⟩) +
      (∑ j : Fin (n - 1), B *
        (Real.logb 2
            ((∑ l ∈ Finset.univ.filter (fun l ↦ Fin.cast (Nat.sub_add_cancel hn) j.succ ≤ l),
              p l) + H (Fin.cast (Nat.sub_add_cancel hn) j.castSucc)) -
         Real.logb 2
            ((∑ l ∈ Finset.univ.filter (fun l ↦ Fin.cast (Nat.sub_add_cancel hn) j.succ ≤ l),
              p l) + H (Fin.cast (Nat.sub_add_cancel hn) j.succ)))) +
      B * Real.logb 2 (H ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact singleCellNegSumRate_telescoping_succ m B hp hH

private lemma hasDerivAt_neg_mul_logb_add {B c t : ℝ} (hc : 0 < t + c) :
    HasDerivAt (fun x ↦ -B * Real.logb 2 (x + c)) (-B / (Real.log 2 * (t + c))) t := by
  have h1 : HasDerivAt (fun x ↦ x + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 : HasDerivAt (fun x ↦ Real.log (x + c)) (1 / (t + c)) t := h1.log hc.ne'
  have h3 : HasDerivAt (fun x ↦ Real.log (x + c) / Real.log 2)
      ((1 / (t + c)) / Real.log 2) t := h2.div_const (Real.log 2)
  have h4 : HasDerivAt (fun x ↦ -B * (Real.log (x + c) / Real.log 2))
      (-B * ((1 / (t + c)) / Real.log 2)) t := h3.const_mul (-B)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert h4 using 1
  · ext x
    simp [Real.logb]
  · field_simp [hlog2, hc.ne']

private lemma hasDerivAt_neg_mul_logb_add_deriv {B c t : ℝ} (hc : 0 < t + c) :
    HasDerivAt (fun x ↦ -B / (Real.log 2 * (x + c))) (B / (Real.log 2 * (t + c) ^ 2)) t := by
  have h1 : HasDerivAt (fun x ↦ x + c) 1 t := (hasDerivAt_id t).add_const c
  have h2 : HasDerivAt (fun x ↦ (x + c)⁻¹) (-1 / (t + c) ^ 2) t := h1.inv hc.ne'
  have h3 : HasDerivAt (fun x ↦ (-B / Real.log 2) * (x + c)⁻¹)
      ((-B / Real.log 2) * (-1 / (t + c) ^ 2)) t := h2.const_mul (-B / Real.log 2)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert h3 using 1
  · ext x
    field_simp [hlog2]
  · field_simp [hlog2, hc.ne']

private lemma convexOn_neg_mul_logb_add {B c : ℝ} (hB : 0 < B) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ -B * Real.logb 2 (t + c)) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (f' := fun t ↦ -B / (Real.log 2 * (t + c)))
    (f'' := fun t ↦ B / (Real.log 2 * (t + c) ^ 2)) ?_ ?_ ?_ ?_
  · intro t ht
    have h0 : 0 ≤ t := ht
    exact ((hasDerivAt_neg_mul_logb_add (by linarith)).continuousAt).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 < t := ht
    exact (hasDerivAt_neg_mul_logb_add (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 < t := ht
    exact (hasDerivAt_neg_mul_logb_add_deriv (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    exact div_nonneg hB.le (mul_nonneg hlog2.le (sq_nonneg _))

private lemma hasDerivAt_mul_logb_sub_logb {B c₁ c₂ t : ℝ} (hc₁ : 0 < t + c₁) (hc₂ : 0 < t + c₂) :
    HasDerivAt (fun x ↦ B * (Real.logb 2 (x + c₁) - Real.logb 2 (x + c₂)))
      (B / (Real.log 2 * (t + c₁)) - B / (Real.log 2 * (t + c₂))) t := by
  have hd1 := hasDerivAt_neg_mul_logb_add (B := -B) hc₁
  have hd2 := hasDerivAt_neg_mul_logb_add (B := B) hc₂
  convert hd1.add hd2 using 1
  · ext x
    simp only [Pi.add_apply]
    ring
  · ring

private lemma hasDerivAt_mul_logb_sub_logb_deriv {B c₁ c₂ t : ℝ}
    (hc₁ : 0 < t + c₁) (hc₂ : 0 < t + c₂) :
    HasDerivAt (fun x ↦ B / (Real.log 2 * (x + c₁)) - B / (Real.log 2 * (x + c₂)))
      (B / (Real.log 2 * (t + c₂) ^ 2) - B / (Real.log 2 * (t + c₁) ^ 2)) t := by
  have hd1 := hasDerivAt_neg_mul_logb_add_deriv (B := -B) hc₁
  have hd2 := hasDerivAt_neg_mul_logb_add_deriv (B := B) hc₂
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  convert hd1.add hd2 using 1
  · ext x
    simp only [Pi.add_apply]
    field_simp [hlog2]
    ring
  · field_simp [hlog2, hc₁.ne', hc₂.ne']
    ring

private lemma convexOn_mul_logb_sub_logb {B c₁ c₂ : ℝ}
    (hB : 0 < B) (hc₂ : 0 < c₂) (hle : c₂ ≤ c₁) :
    ConvexOn ℝ (Set.Ici 0) (fun t ↦ B * (Real.logb 2 (t + c₁) - Real.logb 2 (t + c₂))) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0)
    (f' := fun t ↦ B / (Real.log 2 * (t + c₁)) - B / (Real.log 2 * (t + c₂)))
    (f'' := fun t ↦ B / (Real.log 2 * (t + c₂) ^ 2) - B / (Real.log 2 * (t + c₁) ^ 2)) ?_ ?_ ?_ ?_
  · intro t ht
    have h0 : 0 ≤ t := ht
    exact
      ((hasDerivAt_mul_logb_sub_logb (by linarith) (by linarith)).continuousAt).continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 < t := ht
    exact (hasDerivAt_mul_logb_sub_logb (by linarith) (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 < t := ht
    exact (hasDerivAt_mul_logb_sub_logb_deriv (by linarith) (by linarith)).hasDerivWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have h0 : 0 < t := ht
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc₂' : 0 < t + c₂ := by linarith
    have hsq : Real.log 2 * (t + c₂) ^ 2 ≤ Real.log 2 * (t + c₁) ^ 2 := by
      gcongr
    have hden_pos : 0 < Real.log 2 * (t + c₂) ^ 2 := mul_pos hlog2 (sq_pos_of_pos hc₂')
    have hdiv :
        B / (Real.log 2 * (t + c₁) ^ 2) ≤ B / (Real.log 2 * (t + c₂) ^ 2) :=
      div_le_div_of_nonneg_left hB.le hden_pos hsq
    linarith

private lemma convex_nonnegOrthant (n : ℕ) : Convex ℝ {p : Fin n → ℝ | ∀ j, 0 ≤ p j} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _ j
  exact add_nonneg (mul_nonneg ha (hp₁ j)) (mul_nonneg hb (hp₂ j))

private lemma convexOn_comp_sum {n : ℕ} (s : Finset (Fin n)) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g) :
    ConvexOn ℝ {p : Fin n → ℝ | ∀ j, 0 ≤ p j} (fun p ↦ g (∑ l ∈ s, p l)) := by
  refine ⟨convex_nonnegOrthant n, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  have hs₁ : (∑ l ∈ s, p₁ l) ∈ Set.Ici 0 := Finset.sum_nonneg (fun l _ ↦ hp₁ l)
  have hs₂ : (∑ l ∈ s, p₂ l) ∈ Set.Ici 0 := Finset.sum_nonneg (fun l _ ↦ hp₂ l)
  have hlin : (∑ l ∈ s, (a • p₁ + b • p₂) l) = a * (∑ l ∈ s, p₁ l) + b * (∑ l ∈ s, p₂ l) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlin]
  exact hg.2 hs₁ hs₂ ha hb hab

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (I : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa using convexOn_const 0 hs
  | insert i I hi ih =>
    have h1 := hf i (Finset.mem_insert_self i I)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext x
    simp [Finset.sum_insert hi]

/-- Convexity of the single-cell negative sum rate `singleCellNegSumRate B H` on the nonnegative
orthant `{p : Fin n → ℝ | ∀ j, 0 ≤ p j}` when `2 ≤ n`, `0 < B`, `∀ j, 0 < H j`, and
`Antitone H`. -/
theorem singleCellNegSumRate_convexOn {n : ℕ} {B : ℝ} {H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hH : ∀ j, 0 < H j) (hH_anti : Antitone H) :
    ConvexOn ℝ {p : Fin n → ℝ | ∀ j, 0 ≤ p j} (singleCellNegSumRate B H) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let fTele : (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    -B * Real.logb 2 ((∑ l, p l) + H ⟨0, Nat.zero_lt_succ m⟩) +
    (∑ j : Fin m, B *
      (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
       Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ))) +
    B * Real.logb 2 (H ⟨m, Nat.lt_succ_self m⟩)
  have hconv_fTele : ConvexOn ℝ {p : Fin (m + 1) → ℝ | ∀ j, 0 ≤ p j} fTele := by
    have h1 :=
      convexOn_comp_sum (n := m + 1) Finset.univ
        (convexOn_neg_mul_logb_add hB (hH ⟨0, Nat.zero_lt_succ m⟩))
    have h2 :
        ConvexOn ℝ {p : Fin (m + 1) → ℝ | ∀ j, 0 ≤ p j}
          (fun p ↦ ∑ j : Fin m, B *
            (Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.castSucc) -
             Real.logb 2 ((∑ l ∈ Finset.univ.filter (fun l ↦ j.succ ≤ l), p l) + H j.succ))) := by
      refine convexOn_finset_sum (convex_nonnegOrthant (m + 1)) Finset.univ _ (fun j _ ↦ ?_)
      have hle : H j.succ ≤ H j.castSucc := hH_anti (Fin.castSucc_le_succ j)
      exact convexOn_comp_sum (n := m + 1) (Finset.univ.filter (fun l ↦ j.succ ≤ l))
        (convexOn_mul_logb_sub_logb hB (hH j.succ) hle)
    have h3 :=
      convexOn_const (B * Real.logb 2 (H ⟨m, Nat.lt_succ_self m⟩))
        (convex_nonnegOrthant (m + 1))
    convert (h1.add h2).add h3 using 1
  refine ⟨convex_nonnegOrthant (m + 1), fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hpab : a • p₁ + b • p₂ ∈ {p : Fin (m + 1) → ℝ | ∀ j, 0 ≤ p j} :=
    convex_nonnegOrthant (m + 1) hp₁ hp₂ ha hb hab
  rw [singleCellNegSumRate_telescoping_succ m B hpab hH,
    singleCellNegSumRate_telescoping_succ m B hp₁ hH,
    singleCellNegSumRate_telescoping_succ m B hp₂ hH]
  exact hconv_fTele.2 hp₁ hp₂ ha hb hab

/-- Convexity of the single-cell feasible set `{p : Fin n → ℝ | IsSingleCellFeasible B R H q p}`. -/
theorem isSingleCellFeasible_convex {n : ℕ} (B : ℝ) (R H : Fin n → ℝ) (q : ℝ) :
    Convex ℝ {p : Fin n → ℝ | IsSingleCellFeasible B R H q p} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rcases hp₁ with ⟨hp₁_nn, hp₁_sum, hp₁_rate⟩
  rcases hp₂ with ⟨hp₂_nn, hp₂_sum, hp₂_rate⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact add_nonneg (mul_nonneg ha (hp₁_nn j)) (mul_nonneg hb (hp₂_nn j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp₁_sum, hp₂_sum]
    calc
      a * q + b * q = (a + b) * q := by ring
      _ = q := by rw [hab, one_mul]
  · intro j
    let c : ℝ := 2 ^ (R j / B) - 1
    let S₁ : ℝ := ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p₁ l
    let S₂ : ℝ := ∑ l ∈ Finset.univ.filter (fun l ↦ j < l), p₂ l
    have hS :
        (∑ l ∈ Finset.univ.filter (fun l ↦ j < l), (a • p₁ + b • p₂) l) = a * S₁ + b * S₂ := by
      simp only [S₁, S₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
    change c * ((∑ l ∈ Finset.univ.filter (fun l ↦ j < l), (a • p₁ + b • p₂) l) + H j) ≤
      a * p₁ j + b * p₂ j
    rw [hS]
    have hlin :
        c * (a * S₁ + b * S₂ + H j) =
          a * (c * (S₁ + H j)) + b * (c * (S₂ + H j)) := by
      calc
        c * (a * S₁ + b * S₂ + H j) = c * (a * S₁ + b * S₂ + 1 * H j) := by ring
        _ = c * (a * S₁ + b * S₂ + (a + b) * H j) := by rw [hab]
        _ = a * (c * (S₁ + H j)) + b * (c * (S₂ + H j)) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp₁_rate j) ha)
      (mul_le_mul_of_nonneg_left (hp₂_rate j) hb)

/-- Theorem 3 (convexity part): for `2 ≤ n`, `0 < B`, `∀ j, 0 < H j`, and `Antitone H`, the
single-cell negative sum rate `singleCellNegSumRate B H` is convex on the nonnegative orthant and
the feasible region `{p | IsSingleCellFeasible B R H q p}` is convex. -/
theorem theorem3_singleCell_convexOn {n : ℕ} {B q : ℝ} {R H : Fin n → ℝ}
    (hn : 2 ≤ n) (hB : 0 < B) (hH : ∀ j, 0 < H j) (hH_anti : Antitone H) :
    ConvexOn ℝ {p : Fin n → ℝ | ∀ j, 0 ≤ p j} (singleCellNegSumRate B H) ∧
      Convex ℝ {p : Fin n → ℝ | IsSingleCellFeasible B R H q p} :=
  ⟨singleCellNegSumRate_convexOn hn hB hH hH_anti, isSingleCellFeasible_convex B R H q⟩

end Papers.arxiv_1707_08204
