/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Pritish Kamath, Toniann Pitassi,
   Thomas Watson, "Query-to-Communication Lifting for P^{NP}", lipics-ccc-2017-12, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.12. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Powerset
public import Papers.lipics_ccc_2017_12.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bob-Side Sequential Entropy and Pinsker Bounds (Claim 18)

This module formalizes the Bob-side sequential coordinate-sampling argument from Section 3.4 of
Göös, Kamath, Pitassi, and Watson (CCC 2017):
* `fixedBitSet`: the subcube `V(U, z)` of `m`-bit strings fixed to `z` on `U`.
* `claim18_bob_side_one` and `claim18_bob_side_succ`: Bob-side Pinsker / binary-entropy
  subadditivity bounds showing a random `u`-subset restriction preserves nonemptiness and increases
  deficiency by at most `1` with probability at least `1 - 60 m^(-0.28)`.
* `bob_side_iterated`: iterated union bound across `k` coordinates.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset

/-! ### Fixed-bit sets -/

/-- The set `V(U, z)` of `m`-bit strings whose coordinates in `U` are all equal to `z`. -/
def fixedBitSet {m : ℕ} (U : Finset (Fin m)) (z : Bool) : Set (Fin m → Bool) :=
  { y | ∀ j ∈ U, y j = z }

@[simp]
theorem mem_fixedBitSet {m : ℕ} (U : Finset (Fin m)) (z : Bool) (y : Fin m → Bool) :
    y ∈ fixedBitSet U z ↔ ∀ j ∈ U, y j = z :=
  Iff.rfl

/-! ### Binary entropy and Pinsker inequality -/

/-- Binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)` (with `0 log 0 = 0`). -/
private noncomputable def binEnt (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

private theorem binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

private theorem binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

private theorem binEnt_eq_negMulLog (p : ℝ) :
    binEnt p = (Real.negMulLog p + Real.negMulLog (1 - p)) / Real.log 2 := by
  simp only [binEnt, Real.logb, Real.negMulLog]
  ring

private theorem binEnt_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) binEnt := by
  have hconv : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun p => Real.negMulLog p + Real.negMulLog (1 - p)) := by
    have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
      Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)
    have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.negMulLog (1 - p)) := by
      refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
      have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hx.2]
      have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith [hy.2]
      have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
      simpa [smul_eq_mul, hcomb] using Real.concaveOn_negMulLog.2 hx' hy' ha hb hab
    exact h1.add h2
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hsmul := hconv.smul hlog2
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hsmul.2 hx hy ha hb hab
  simpa only [Pi.smul_apply, smul_eq_mul, binEnt_eq_negMulLog, div_eq_inv_mul] using h

/-- Elementary Pinsker inequality in base 2: `2 (p - 1/2)^2 ≤ 1 - h(p)` for `p ∈ [0, 1]`. -/
private theorem pinsker_binEnt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ 1 - binEnt p := by
  by_cases h0 : p = 0
  · subst h0; rw [binEnt_zero]; norm_num
  by_cases h1 : p = 1
  · subst h1; rw [binEnt_one]; norm_num
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hp1' : p < 1 := lt_of_le_of_ne hp1 h1
  set g : ℝ → ℝ := fun t =>
    ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) - t ^ 2 / 2
  set g' : ℝ → ℝ := fun t => (1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - t
  have hg_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x => (1 + x) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const 2
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p.ne'
      simpa [one_div] using this
    have hd3 : HasDerivAt (fun x => (1 - x) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2
    have hd4 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m.ne'
      simpa [neg_div] using this
    have hd5 : HasDerivAt (fun x => x ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      simpa using this
    have hall := ((hd1.mul hd2).add (hd3.mul hd4)).sub hd5
    convert hall using 1
    simp only [g']
    field_simp [h1p.ne', h1m.ne']
    ring
  have hg'_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g' (t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hd2 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1p.ne'
      simpa [one_div] using this
    have hd4 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h1m.ne'
      simpa [neg_div] using this
    have hall : HasDerivAt g' ((1 / 2 : ℝ) * (1 / (1 + t) - -1 / (1 - t)) - 1) t := by
      have h := ((hd2.sub hd4).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id t)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [g'])
    convert hall using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [h1p.ne', h1m.ne', hsq]
    ring
  have hg'_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g' t := by
    intro t ht
    have hmono : MonotoneOn g' (Set.Ico (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun x hx => (hg'_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg'_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hg'_deriv x hx').deriv]
        exact div_nonneg (sq_nonneg x) (by nlinarith [hx'.1, hx'.2])
    have h0' : g' 0 = 0 := by simp [g']
    rw [← h0']
    exact hmono (by simp) ht ht.1
  have hg_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    have hmono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
        rw [(hg_deriv x hx').deriv]
        exact hg'_nonneg x hx'
    have h0' : g 0 = 0 := by simp [g]
    rw [← h0']
    exact hmono (by simp) ht ht.1
  have hgnat : 2 * (p - 1 / 2) ^ 2 ≤
      p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) := by
    set t := |2 * p - 1|
    have ht0 : 0 ≤ t := abs_nonneg _
    have ht1 : t < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hgt := hg_nonneg t ⟨ht0, ht1⟩
    have hge : g t = p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p)) -
        2 * (p - 1 / 2) ^ 2 := by
      simp only [g, t]
      by_cases h2p : 0 ≤ 2 * p - 1
      · rw [abs_of_nonneg h2p]
        have h1 : (1 + (2 * p - 1)) / 2 = p := by ring
        have h2 : 1 + (2 * p - 1) = 2 * p := by ring
        have h3 : (1 - (2 * p - 1)) / 2 = 1 - p := by ring
        have h4 : 1 - (2 * p - 1) = 2 * (1 - p) := by ring
        have h5 : (2 * p - 1) ^ 2 / 2 = 2 * (p - 1 / 2) ^ 2 := by ring
        rw [h1, h2, h3, h4, h5]
      · rw [abs_of_neg (lt_of_not_ge h2p)]
        have h1 : (1 + -(2 * p - 1)) / 2 = 1 - p := by ring
        have h2 : 1 + -(2 * p - 1) = 2 * (1 - p) := by ring
        have h3 : (1 - -(2 * p - 1)) / 2 = p := by ring
        have h4 : 1 - -(2 * p - 1) = 2 * p := by ring
        have h5 : (-(2 * p - 1)) ^ 2 / 2 = 2 * (p - 1 / 2) ^ 2 := by ring
        rw [h1, h2, h3, h4, h5]; ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hident : 1 - binEnt p =
      (p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))) / Real.log 2 := by
    have h1 : Real.log (2 * p) = Real.log 2 + Real.log p :=
      Real.log_mul two_pos.ne' hp0'.ne'
    have h2 : Real.log (2 * (1 - p)) = Real.log 2 + Real.log (1 - p) :=
      Real.log_mul two_pos.ne' (sub_pos.mpr hp1').ne'
    rw [h1, h2]
    simp only [binEnt, Real.logb]
    field_simp [hlog2_pos.ne']
    ring
  rw [hident, le_div_iff₀ hlog2_pos]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-! ### Subadditivity of binary entropy -/

private theorem binEnt_concavity_step {m : ℕ} {S S₁ S₀ : Finset (Fin m → Bool)}
    (hSpos : (0 : ℝ) < (S.card : ℝ)) (hS₁pos : (0 : ℝ) < (S₁.card : ℝ))
    (hS₀pos : (0 : ℝ) < (S₀.card : ℝ))
    (hdisj : Disjoint S₁ S₀) (hunion : S₁ ∪ S₀ = S)
    (hcard_sum : S₁.card + S₀.card = S.card) (z : Bool) (i : Fin m) :
    ((S₁.card : ℝ) / (S.card : ℝ)) *
        binEnt (((S₁.filter fun y => y i = z).card : ℝ) / (S₁.card : ℝ)) +
      ((S₀.card : ℝ) / (S.card : ℝ)) *
        binEnt (((S₀.filter fun y => y i = z).card : ℝ) / (S₀.card : ℝ)) ≤
      binEnt (((S.filter fun y => y i = z).card : ℝ) / (S.card : ℝ)) := by
  classical
  let p : ℝ := (S₁.card : ℝ) / (S.card : ℝ)
  let q₁ : ℝ := ((S₁.filter fun y => y i = z).card : ℝ) / (S₁.card : ℝ)
  let q₀ : ℝ := ((S₀.filter fun y => y i = z).card : ℝ) / (S₀.card : ℝ)
  have h1mp : 1 - p = (S₀.card : ℝ) / (S.card : ℝ) := by
    have hc : (S₁.card : ℝ) + (S₀.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard_sum
    simp only [p]; field_simp [hSpos.ne']; linarith
  have hp0 : 0 ≤ p := div_nonneg hS₁pos.le hSpos.le
  have h1mp0 : 0 ≤ 1 - p := by rw [h1mp]; exact div_nonneg hS₀pos.le hSpos.le
  have hq₁ : q₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one hS₁pos]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)⟩
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_le_one hS₀pos]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)⟩
  have hconc := binEnt_concaveOn.2 hq₁ hq₀ hp0 h1mp0 (by ring)
  simp only [smul_eq_mul] at hconc
  rw [← h1mp]
  refine hconc.trans_eq ?_
  congr 1
  have hdisjF : Disjoint (S₁.filter fun y => y i = z) (S₀.filter fun y => y i = z) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hfsum : (S₁.filter fun y => y i = z).card + (S₀.filter fun y => y i = z).card =
      (S.filter fun y => y i = z).card := by
    rw [← Finset.card_union_of_disjoint hdisjF, ← Finset.filter_union, hunion]
  have hfsum' : ((S₁.filter fun y => y i = z).card : ℝ) +
      ((S₀.filter fun y => y i = z).card : ℝ) =
      ((S.filter fun y => y i = z).card : ℝ) := by exact_mod_cast hfsum
  simp only [p, q₁, q₀, h1mp]
  field_simp [hSpos.ne', hS₁pos.ne', hS₀pos.ne']
  linarith

private theorem logb_card_le_sum_binEnt_split {m : ℕ} (R : Finset (Fin m)) (z : Bool)
    {S S₁ S₀ : Finset (Fin m → Bool)}
    (hS : S.Nonempty) (hS₁ : S₁.Nonempty) (hS₀ : S₀.Nonempty)
    (hdisj : Disjoint S₁ S₀) (hunion : S₁ ∪ S₀ = S)
    (hcard_sum : S₁.card + S₀.card = S.card)
    (ih1 : Real.logb 2 (S₁.card : ℝ) ≤
      ∑ i ∈ R, binEnt (((S₁.filter fun y => y i = z).card : ℝ) / (S₁.card : ℝ)))
    (ih0 : Real.logb 2 (S₀.card : ℝ) ≤
      ∑ i ∈ R, binEnt (((S₀.filter fun y => y i = z).card : ℝ) / (S₀.card : ℝ))) :
    Real.logb 2 (S.card : ℝ) ≤
      binEnt ((S₁.card : ℝ) / (S.card : ℝ)) +
        ∑ i ∈ R, binEnt (((S.filter fun y => y i = z).card : ℝ) / (S.card : ℝ)) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hS₁pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr hS₁.card_pos
  have hS₀pos : (0 : ℝ) < (S₀.card : ℝ) := Nat.cast_pos.mpr hS₀.card_pos
  set p : ℝ := (S₁.card : ℝ) / (S.card : ℝ)
  have h1mp : 1 - p = (S₀.card : ℝ) / (S.card : ℝ) := by
    have hc : (S₁.card : ℝ) + (S₀.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard_sum
    simp only [p]; field_simp [hSpos.ne']; linarith
  have hp0 : 0 ≤ p := div_nonneg hS₁pos.le hSpos.le
  have h1mp0 : 0 ≤ 1 - p := by rw [h1mp]; exact div_nonneg hS₀pos.le hSpos.le
  have hchain : Real.logb 2 (S.card : ℝ) =
      binEnt p + p * Real.logb 2 (S₁.card : ℝ) + (1 - p) * Real.logb 2 (S₀.card : ℝ) := by
    have hl1 : Real.logb 2 p = Real.logb 2 (S₁.card : ℝ) - Real.logb 2 (S.card : ℝ) :=
      Real.logb_div hS₁pos.ne' hSpos.ne'
    have hl0 : Real.logb 2 (1 - p) = Real.logb 2 (S₀.card : ℝ) - Real.logb 2 (S.card : ℝ) := by
      rw [h1mp]; exact Real.logb_div hS₀pos.ne' hSpos.ne'
    simp only [binEnt, hl1, hl0]
    ring
  have hcomb : p * Real.logb 2 (S₁.card : ℝ) + (1 - p) * Real.logb 2 (S₀.card : ℝ) ≤
      ∑ i ∈ R, binEnt (((S.filter fun y => y i = z).card : ℝ) / (S.card : ℝ)) := by
    calc p * Real.logb 2 (S₁.card : ℝ) + (1 - p) * Real.logb 2 (S₀.card : ℝ)
        ≤ p * (∑ i ∈ R, binEnt (((S₁.filter fun y => y i = z).card : ℝ) / (S₁.card : ℝ))) +
          (1 - p) * (∑ i ∈ R, binEnt (((S₀.filter fun y => y i = z).card : ℝ) /
            (S₀.card : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left ih1 hp0)
            (mul_le_mul_of_nonneg_left ih0 h1mp0)
      _ = ∑ i ∈ R, (p * binEnt (((S₁.filter fun y => y i = z).card : ℝ) / (S₁.card : ℝ)) +
          (1 - p) * binEnt (((S₀.filter fun y => y i = z).card : ℝ) / (S₀.card : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ i ∈ R, binEnt (((S.filter fun y => y i = z).card : ℝ) / (S.card : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [h1mp]
          exact binEnt_concavity_step hSpos hS₁pos hS₀pos hdisj hunion hcard_sum z i
  linarith

/-- Subadditivity of binary entropy on a subset `S ⊆ {0, 1}^m` that is fixed outside `R`. -/
private theorem logb_card_le_sum_binEnt {m : ℕ} (R : Finset (Fin m)) (z : Bool) :
    ∀ {S : Finset (Fin m → Bool)}, S.Nonempty →
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ j ∉ R, y₁ j = y₂ j) →
      Real.logb 2 (S.card : ℝ) ≤
        ∑ j ∈ R, binEnt (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ)) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    intro S hS hfix
    have hle1 : S.card ≤ 1 := Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ =>
      funext fun j => hfix y₁ hy₁ y₂ hy₂ j (Finset.notMem_empty j)
    have hpos : 1 ≤ S.card := hS.card_pos
    have heq1 : S.card = 1 := le_antisymm hle1 hpos
    simp [heq1]
  | @insert j R hj ih =>
    intro S hS hfix
    rw [Finset.sum_insert hj]
    set S₁ := S.filter fun y => y j = z
    set S₀ := S.filter fun y => y j ≠ z
    have hdisj : Disjoint S₁ S₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S₁ ∪ S₀ = S := Finset.filter_union_filter_not_eq _ S
    have hcard_sum : S₁.card + S₀.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hfix1 : ∀ y₁ ∈ S₁, ∀ y₂ ∈ S₁, ∀ i ∉ R, y₁ i = y₂ i := by
      intro y₁ hy₁ y₂ hy₂ i hiR
      by_cases hij : i = j
      · subst hij
        rw [(Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2]
      · exact hfix y₁ (Finset.filter_subset _ _ hy₁) y₂ (Finset.filter_subset _ _ hy₂) i
          (by simp [hij, hiR])
    have hfix0 : ∀ y₁ ∈ S₀, ∀ y₂ ∈ S₀, ∀ i ∉ R, y₁ i = y₂ i := by
      intro y₁ hy₁ y₂ hy₂ i hiR
      by_cases hij : i = j
      · subst hij
        have h1 : y₁ i ≠ z := (Finset.mem_filter.mp hy₁).2
        have h2 : y₂ i ≠ z := (Finset.mem_filter.mp hy₂).2
        cases hz : z <;> cases h1' : y₁ i <;> cases h2' : y₂ i <;> simp_all
      · exact hfix y₁ (Finset.filter_subset _ _ hy₁) y₂ (Finset.filter_subset _ _ hy₂) i
          (by simp [hij, hiR])
    by_cases hS₁ : S₁.Nonempty
    · by_cases hS₀ : S₀.Nonempty
      · exact logb_card_le_sum_binEnt_split R z hS hS₁ hS₀ hdisj hunion hcard_sum
          (ih hS₁ hfix1) (ih hS₀ hfix0)
      · rw [Finset.not_nonempty_iff_eq_empty] at hS₀
        have hS₁eq : S₁ = S := by rw [← hunion, hS₀, Finset.union_empty]
        have hp1 : ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) = 1 := by
          change (S₁.card : ℝ) / (S.card : ℝ) = 1
          rw [hS₁eq, div_self (Nat.cast_pos.mpr hS.card_pos).ne']
        rw [hp1, binEnt_one, zero_add]
        exact ih hS (hS₁eq ▸ hfix1)
    · rw [Finset.not_nonempty_iff_eq_empty] at hS₁
      have hS₀eq : S₀ = S := by rw [← hunion, hS₁, Finset.empty_union]
      have hp0 : ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) = 0 := by
        change (S₁.card : ℝ) / (S.card : ℝ) = 0
        rw [hS₁, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hp0, binEnt_zero, zero_add]
      exact ih hS (hS₀eq ▸ hfix0)

/-- Number of biased coordinates `j ∈ R` (fraction `< 1/4` taking value `z`) is at most `8 d`. -/
private theorem card_biased_coords_le {m : ℕ} (R : Finset (Fin m)) (z : Bool)
    {S : Finset (Fin m → Bool)} (hS : S.Nonempty)
    (hfix : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ j ∉ R, y₁ j = y₂ j) :
    ((R.filter fun j =>
        ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) < 1 / 4).card : ℝ) ≤
      8 * ((R.card : ℝ) - Real.logb 2 (S.card : ℝ)) := by
  classical
  set Bad := R.filter fun j => ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) < 1 / 4
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 : (1 / 8 : ℝ) * (Bad.card : ℝ) ≤
      ∑ j ∈ R, (1 - binEnt (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ))) := by
    calc (1 / 8 : ℝ) * (Bad.card : ℝ)
        = ∑ _j ∈ Bad, (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ Bad, 2 * (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) - 1 / 2) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hlt : ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) < 1 / 4 :=
            (Finset.mem_filter.mp hj).2
          nlinarith
      _ ≤ ∑ j ∈ R, 2 * (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) - 1 / 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            by positivity
      _ ≤ ∑ j ∈ R, (1 - binEnt (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => pinsker_binEnt (by positivity) ?_
          rw [div_le_one hSpos]
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : ∑ j ∈ R, (1 - binEnt (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ))) ≤
      (R.card : ℝ) - Real.logb 2 (S.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith [logb_card_le_sum_binEnt R z hS hfix]
  linarith

/-! ### Sequential coordinate sampling -/

/-- Double-counting identity for `(u + 1)`-subsets of `R`:
`(u + 1) · #{U ∈ powersetCard (u + 1) R | P U}` equals
`∑ j ∈ R, #{U' ∈ powersetCard u (R.erase j) | P (insert j U')}`. -/
private theorem mul_card_powersetCard_filter_eq_sum {m u : ℕ} (R : Finset (Fin m))
    (P : Finset (Fin m) → Prop) [DecidablePred P] :
    (u + 1) * ((Finset.powersetCard (u + 1) R).filter P).card =
      ∑ j ∈ R, ((Finset.powersetCard u (R.erase j)).filter fun U' => P (insert j U')).card := by
  classical
  have hlhs : (u + 1) * ((Finset.powersetCard (u + 1) R).filter P).card =
      ∑ U ∈ (Finset.powersetCard (u + 1) R).filter P, U.card := by
    rw [Finset.sum_congr rfl fun U hU => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hlhs]
  have hswap : ∑ U ∈ (Finset.powersetCard (u + 1) R).filter P, U.card =
      ∑ j ∈ R, (((Finset.powersetCard (u + 1) R).filter P).filter fun U => j ∈ U).card := by
    calc ∑ U ∈ (Finset.powersetCard (u + 1) R).filter P, U.card
        = ∑ U ∈ (Finset.powersetCard (u + 1) R).filter P,
            ∑ j ∈ R, if j ∈ U then 1 else 0 := by
          refine Finset.sum_congr rfl fun U hU => ?_
          have hUR : U ⊆ R := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).1
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUR]
      _ = ∑ j ∈ R, ∑ U ∈ (Finset.powersetCard (u + 1) R).filter P, if j ∈ U then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ R, (((Finset.powersetCard (u + 1) R).filter P).filter fun U => j ∈ U).card := by
          refine Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.card_nbij' (fun U => U.erase j) (fun U' => insert j U') ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU ⊢
    refine ⟨⟨Finset.erase_subset_erase j hU.1.1.1, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hU.2, hU.1.1.2]; omega
    · rw [Finset.insert_erase hU.2]; exact hU.1.2
  · intro U' hU'
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU' ⊢
    have hjU' : j ∉ U' := fun h => (Finset.notMem_erase j R) (hU'.1.1 h)
    refine ⟨⟨⟨Finset.insert_subset_iff.mpr ⟨hj, hU'.1.1.trans (Finset.erase_subset j R)⟩, ?_⟩,
      hU'.2⟩, Finset.mem_insert_self j U'⟩
    rw [Finset.card_insert_of_notMem hjU', hU'.1.2]
  · intro U hU
    simp only [mem_coe, mem_filter] at hU
    exact Finset.insert_erase hU.2
  · intro U' hU'
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU'
    have hjU' : j ∉ U' := fun h => (Finset.notMem_erase j R) (hU'.1.1 h)
    exact Finset.erase_insert hjU'

/-- Nonnegativity of local deficiency `(R.card : ℝ) - log₂ |S|` for `S` fixed outside `R`. -/
private theorem local_deficiency_nonneg {m : ℕ} (R : Finset (Fin m))
    {S : Finset (Fin m → Bool)} (hS : S.Nonempty)
    (hfix : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ j ∉ R, y₁ j = y₂ j) :
    0 ≤ (R.card : ℝ) - Real.logb 2 (S.card : ℝ) := by
  have hinj : Set.InjOn (fun y : Fin m → Bool => fun j : R => y j.1) (S : Set (Fin m → Bool)) := by
    intro y₁ hy₁ y₂ hy₂ h
    funext j
    by_cases hj : j ∈ R
    · exact congrFun h ⟨j, hj⟩
    · exact hfix y₁ hy₁ y₂ hy₂ j hj
  have hle : S.card ≤ 2 ^ R.card := by
    calc S.card ≤ (Finset.univ : Finset (R → Bool)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 ^ R.card := by simp
  have hle' : (S.card : ℝ) ≤ (2 : ℝ) ^ (R.card : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hle
  have hlog := Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hS.card_pos) hle'
  rw [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)] at hlog
  linarith

/-- Sequential entropy bound for a single block `S ⊆ {0, 1}^m` fixed outside `R`:
the probability that a random `u`-subset `U ⊆ R` empties `S ∩ V(U, z)` is at most
`∑_{t < u} 8 (d + t) / (|R| - t)`. -/
private theorem prob_empty_restrict_le {m : ℕ} (z : Bool) :
    ∀ (u : ℕ) (R : Finset (Fin m)), u ≤ R.card →
    ∀ {S : Finset (Fin m → Bool)}, S.Nonempty →
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ j ∉ R, y₁ j = y₂ j) →
      (((Finset.powersetCard u R).filter fun U =>
          (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) /
        ((Finset.powersetCard u R).card : ℝ) ≤
        ∑ t ∈ Finset.range u,
          8 * (((R.card : ℝ) - Real.logb 2 (S.card : ℝ)) + (t : ℝ)) /
            ((R.card : ℝ) - (t : ℝ)) := by
  classical
  intro u
  induction u with
  | zero =>
    intro R _ S hS _
    have hemp : ((Finset.powersetCard 0 R).filter fun U =>
        (S.filter fun y => ∀ j ∈ U, y j = z) = ∅) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro U hU
      have hU0 : U = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hU).2
      subst hU0
      simpa using Finset.nonempty_iff_ne_empty.mp hS
    rw [hemp]
    simp
  | succ u ih =>
    intro R huR S hS hfix
    set d : ℝ := (R.card : ℝ) - Real.logb 2 (S.card : ℝ)
    have hd0 : 0 ≤ d := local_deficiency_nonneg R hS hfix
    have hRpos : (0 : ℝ) < (R.card : ℝ) := by
      have : 1 ≤ R.card := by omega
      exact_mod_cast this
    have hchoose_pos : (0 : ℝ) < (R.card.choose (u + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos huR)
    have hchoose_er_pos : (0 : ℝ) < ((R.card - 1).choose u : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hdc := mul_card_powersetCard_filter_eq_sum (u := u) R
      (fun U => (S.filter fun y => ∀ j ∈ U, y j = z) = ∅)
    have hdc' : ((u + 1 : ℕ) : ℝ) *
        (((Finset.powersetCard (u + 1) R).filter fun U =>
          (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) =
        ∑ j ∈ R, (((Finset.powersetCard u (R.erase j)).filter fun U' =>
          ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) := by
      have h1 : ((u + 1 : ℕ) : ℝ) *
          (((Finset.powersetCard (u + 1) R).filter fun U =>
            (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) =
          ∑ j ∈ R, (((Finset.powersetCard u (R.erase j)).filter fun U' =>
            (S.filter fun y => ∀ i ∈ insert j U', y i = z) = ∅).card : ℝ) := by
        exact_mod_cast hdc
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2; ext U'
      simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, Finset.filter_filter]
    have hchoose_id : ((u + 1 : ℕ) : ℝ) * (R.card.choose (u + 1) : ℝ) =
        (R.card : ℝ) * ((R.card - 1).choose u : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (R.card - 1) u
      have hR1 : R.card - 1 + 1 = R.card := by omega
      rw [hR1] at h
      have hnat : (u + 1) * R.card.choose (u + 1) = R.card * (R.card - 1).choose u := by
        linarith
      exact_mod_cast hnat
    have havg :
        (((Finset.powersetCard (u + 1) R).filter fun U =>
            (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) /
          ((Finset.powersetCard (u + 1) R).card : ℝ) =
        (1 / (R.card : ℝ)) * ∑ j ∈ R,
          (((Finset.powersetCard u (R.erase j)).filter fun U' =>
              ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
            ((Finset.powersetCard u (R.erase j)).card : ℝ) := by
      have hcard_er : ∀ j ∈ R, ((Finset.powersetCard u (R.erase j)).card : ℝ) =
          ((R.card - 1).choose u : ℝ) := by
        intro j hj
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hj]
      rw [Finset.card_powersetCard, Finset.sum_congr rfl fun j hj => by rw [hcard_er j hj],
        ← Finset.sum_div, ← hdc']
      have hu1_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
      calc (((Finset.powersetCard (u + 1) R).filter fun U =>
              (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) /
            (R.card.choose (u + 1) : ℝ)
          = (((u + 1 : ℕ) : ℝ) * (((Finset.powersetCard (u + 1) R).filter fun U =>
              (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ)) /
            (((u + 1 : ℕ) : ℝ) * (R.card.choose (u + 1) : ℝ)) := by
            rw [mul_div_mul_left _ _ hu1_pos.ne']
        _ = (1 / (R.card : ℝ)) *
            ((((u + 1 : ℕ) : ℝ) * (((Finset.powersetCard (u + 1) R).filter fun U =>
              (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ)) /
              ((R.card - 1).choose u : ℝ)) := by
            rw [hchoose_id]; field_simp [hRpos.ne', hchoose_er_pos.ne']
    rw [havg]
    set Bad := R.filter fun j =>
      ((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) < 1 / 4
    set Good := R.filter fun j =>
      ¬ (((S.filter fun y => y j = z).card : ℝ) / (S.card : ℝ) < 1 / 4)
    have hsplit : ∑ j ∈ R,
        (((Finset.powersetCard u (R.erase j)).filter fun U' =>
            ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
          ((Finset.powersetCard u (R.erase j)).card : ℝ) =
        (∑ j ∈ Bad,
          (((Finset.powersetCard u (R.erase j)).filter fun U' =>
              ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
            ((Finset.powersetCard u (R.erase j)).card : ℝ)) +
        (∑ j ∈ Good,
          (((Finset.powersetCard u (R.erase j)).filter fun U' =>
              ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
            ((Finset.powersetCard u (R.erase j)).card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not R _ _).symm
    rw [hsplit, mul_add]
    have hBad_sum : (1 / (R.card : ℝ)) * (∑ j ∈ Bad,
        (((Finset.powersetCard u (R.erase j)).filter fun U' =>
            ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
          ((Finset.powersetCard u (R.erase j)).card : ℝ)) ≤ 8 * d / (R.card : ℝ) := by
      have hle1 : ∑ j ∈ Bad,
          (((Finset.powersetCard u (R.erase j)).filter fun U' =>
              ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
            ((Finset.powersetCard u (R.erase j)).card : ℝ) ≤ (Bad.card : ℝ) := by
        calc _ ≤ ∑ _j ∈ Bad, (1 : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjR : j ∈ R := (Finset.mem_filter.mp hj).1
              have hpos : (0 : ℝ) < ((Finset.powersetCard u (R.erase j)).card : ℝ) := by
                rw [Finset.card_powersetCard, Finset.card_erase_of_mem hjR]
                exact hchoose_er_pos
              rw [div_le_one hpos]
              exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          _ = (Bad.card : ℝ) := by simp
      have hbad_le : (Bad.card : ℝ) ≤ 8 * d := card_biased_coords_le R z hS hfix
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hle1.trans hbad_le) hRpos.le
    set tailSum : ℝ := ∑ t ∈ Finset.range u,
      8 * (d + ((t + 1 : ℕ) : ℝ)) / ((R.card : ℝ) - ((t + 1 : ℕ) : ℝ))
    have htail_nonneg : 0 ≤ tailSum := by
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_lt : t < u := Finset.mem_range.mp ht
      have hdenom : 0 < (R.card : ℝ) - ((t + 1 : ℕ) : ℝ) := by
        have : t + 1 < R.card := by omega
        have : ((t + 1 : ℕ) : ℝ) < (R.card : ℝ) := by exact_mod_cast this
        linarith
      exact div_nonneg (by positivity) hdenom.le
    have hGood_sum : (1 / (R.card : ℝ)) * (∑ j ∈ Good,
        (((Finset.powersetCard u (R.erase j)).filter fun U' =>
            ((S.filter fun y => y j = z).filter fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
          ((Finset.powersetCard u (R.erase j)).card : ℝ)) ≤ tailSum := by
      have hgood_each : ∀ j ∈ Good,
          (((Finset.powersetCard u (Finset.erase R j)).filter fun U' =>
              ((S.filter fun y => y j = z).filter
                fun y => ∀ i ∈ U', y i = z) = ∅).card : ℝ) /
            ((Finset.powersetCard u (Finset.erase R j)).card : ℝ) ≤ tailSum := by
        intro j hj
        obtain ⟨hjR, hge⟩ := Finset.mem_filter.mp hj
        push Not at hge
        set S_j := S.filter fun y => y j = z
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
        have hSj_pos : (0 : ℝ) < (S_j.card : ℝ) := by
          have := (le_div_iff₀ hSpos).mp hge
          linarith
        have hSj_ne : S_j.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hSj_pos)
        have hSj_fix : ∀ y₁ ∈ S_j, ∀ y₂ ∈ S_j, ∀ i ∉ R.erase j, y₁ i = y₂ i := by
          intro y₁ hy₁ y₂ hy₂ i hi
          by_cases hij : i = j
          · subst hij
            rw [(Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2]
          · have hiR : i ∉ R := fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩)
            exact hfix y₁ (Finset.filter_subset _ _ hy₁) y₂ (Finset.filter_subset _ _ hy₂) i hiR
        have hu_er : u ≤ (R.erase j).card := by
          rw [Finset.card_erase_of_mem hjR]; omega
        have hih := ih (R.erase j) hu_er hSj_ne hSj_fix
        refine hih.trans ?_
        have hcard_er : ((R.erase j).card : ℝ) = (R.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hjR, Nat.cast_sub (by omega : 1 ≤ R.card)]
          simp
        have hdj : ((R.erase j).card : ℝ) - Real.logb 2 (S_j.card : ℝ) ≤ d + 1 := by
          have hlog_ge : (-2 : ℝ) ≤ Real.logb 2 ((S_j.card : ℝ) / (S.card : ℝ)) := by
            have h14 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by norm_num
            rw [← h14] at hge
            have := Real.logb_le_logb_of_le one_lt_two (by positivity) hge
            rwa [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)] at this
          rw [Real.logb_div hSj_pos.ne' hSpos.ne'] at hlog_ge
          rw [hcard_er]
          simp only [d]
          linarith
        refine Finset.sum_le_sum fun t ht => ?_
        have ht_lt : t < u := Finset.mem_range.mp ht
        have hdenom_eq : ((R.erase j).card : ℝ) - (t : ℝ) = (R.card : ℝ) - ((t + 1 : ℕ) : ℝ) := by
          rw [hcard_er]; push_cast; ring
        have hdenom_pos : 0 < (R.card : ℝ) - ((t + 1 : ℕ) : ℝ) := by
          have : t + 1 < R.card := by omega
          have : ((t + 1 : ℕ) : ℝ) < (R.card : ℝ) := by exact_mod_cast this
          linarith
        rw [hdenom_eq]
        refine div_le_div_of_nonneg_right ?_ hdenom_pos.le
        push_cast
        linarith
      calc (1 / (R.card : ℝ)) * ∑ j ∈ Good, _
          ≤ (1 / (R.card : ℝ)) * ∑ _j ∈ Good, tailSum :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgood_each) (by positivity)
        _ = ((Good.card : ℝ) / (R.card : ℝ)) * tailSum := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * tailSum := by
            refine mul_le_mul_of_nonneg_right ?_ htail_nonneg
            rw [div_le_one hRpos]
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        _ = tailSum := one_mul _
    calc (1 / (R.card : ℝ)) * _ + (1 / (R.card : ℝ)) * _
        ≤ 8 * d / (R.card : ℝ) + tailSum := add_le_add hBad_sum hGood_sum
      _ = ∑ t ∈ Finset.range (u + 1), 8 * (d + (t : ℝ)) / ((R.card : ℝ) - (t : ℝ)) := by
          rw [Finset.sum_range_succ']
          simp [tailSum, add_comm]

/-- Numerical simplification of the single-block failure probability to `≤ 20 * m^(-0.28)`. -/
private theorem prob_empty_block_le {m u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m)
    (hu3 : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1) (hm60 : 60 * (m : ℝ) ^ (-0.28 : ℝ) < 1)
    (z : Bool) {S : Finset (Fin m → Bool)} (hS : S.Nonempty)
    (hdef : (m : ℝ) - Real.logb 2 (S.card : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) + 2) :
    (((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter fun U =>
        (S.filter fun y => ∀ j ∈ U, y j = z) = ∅).card : ℝ) /
      ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) ≤
      20 * (m : ℝ) ^ (-0.28 : ℝ) := by
  have hm1 : 1 ≤ m := hu1.trans hu2
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm28 : 60 < (m : ℝ) ^ (0.28 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hm60 (Real.rpow_pos_of_pos hm0 (0.28 : ℝ))
    rw [mul_assoc, ← Real.rpow_add hm0] at h
    norm_num at h
    linarith
  have hm_ge400 : (400 : ℝ) ≤ (m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h1 : (m : ℝ) ^ (0.28 : ℝ) ≤ (400 : ℝ) ^ (0.28 : ℝ) :=
      Real.rpow_le_rpow hm0.le hlt.le (by norm_num)
    have h2 : (60 : ℝ) ^ (25 : ℝ) < ((400 : ℝ) ^ (0.28 : ℝ)) ^ (25 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (lt_of_lt_of_le hm28 h1) (by norm_num)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 400)] at h2
    norm_num at h2
  have hm_sqrt : (m : ℝ) ^ (0.5 : ℝ) ≤ (m : ℝ) / 20 := by
    rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hm36_le_50 : (m : ℝ) ^ (0.36 : ℝ) ≤ (m : ℝ) ^ (0.5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have _ : (u : ℝ) ≤ (m : ℝ) / 10 := by linarith
  have hmu_ge : (9 / 10 : ℝ) * (m : ℝ) ≤ (m : ℝ) - (u : ℝ) := by linarith
  have hmu_pos : 0 < (m : ℝ) - (u : ℝ) := by linarith
  have hprob := prob_empty_restrict_le z u Finset.univ
    (by simp [hu2]) hS (fun _ _ _ _ j hj => absurd (Finset.mem_univ j) hj)
  refine hprob.trans ?_
  set d := (m : ℝ) - Real.logb 2 (S.card : ℝ)
  have hd0 : 0 ≤ d := by
    have := local_deficiency_nonneg Finset.univ hS
      (fun _ _ _ _ j hj => absurd (Finset.mem_univ j) hj)
    simpa [d] using this
  have hsum_le : ∑ t ∈ Finset.range u,
      8 * (((Finset.univ : Finset (Fin m)).card : ℝ) - Real.logb 2 (S.card : ℝ) + (t : ℝ)) /
        (((Finset.univ : Finset (Fin m)).card : ℝ) - (t : ℝ)) ≤
      (8 / ((m : ℝ) - (u : ℝ))) * ((u : ℝ) * d + (u : ℝ) * (u : ℝ) / 2) := by
    have hterm : ∀ t ∈ Finset.range u,
        8 * (((Finset.univ : Finset (Fin m)).card : ℝ) - Real.logb 2 (S.card : ℝ) + (t : ℝ)) /
          (((Finset.univ : Finset (Fin m)).card : ℝ) - (t : ℝ)) ≤
        (8 / ((m : ℝ) - (u : ℝ))) * (d + (t : ℝ)) := by
      intro t ht
      have ht_lt : (t : ℝ) < (u : ℝ) := by exact_mod_cast Finset.mem_range.mp ht
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) hmu_pos (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_t : ∑ t ∈ Finset.range u, (t : ℝ) ≤ (u : ℝ) * (u : ℝ) / 2 := by
      have h2 : 2 * ∑ t ∈ Finset.range u, t = u * (u - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two u
      have h2r : ((2 * ∑ t ∈ Finset.range u, t : ℕ) : ℝ) = ((u * (u - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2
      push_cast [Nat.cast_sub hu1] at h2r
      nlinarith
    linarith
  refine hsum_le.trans ?_
  have hm36_gt60 : 60 < (m : ℝ) ^ (0.36 : ℝ) :=
    lt_of_lt_of_le hm28 (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num))
  have hm31_le36 : (m : ℝ) ^ (0.31 : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
  have hu_bd : (u : ℝ) ≤ (61 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ) := by linarith
  have hd_bd : d ≤ (62 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ) := by linarith
  have hnum : (u : ℝ) * d + (u : ℝ) * (u : ℝ) / 2 ≤ 1.6 * (m : ℝ) ^ (0.72 : ℝ) := by
    have hsq : (m : ℝ) ^ (0.36 : ℝ) * (m : ℝ) ^ (0.36 : ℝ) = (m : ℝ) ^ (0.72 : ℝ) := by
      rw [← Real.rpow_add hm0]; norm_num
    have h1 : (u : ℝ) * d ≤ ((61 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ)) *
        ((62 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ)) :=
      mul_le_mul hu_bd hd_bd hd0 (by positivity)
    have h2 : (u : ℝ) * (u : ℝ) ≤ ((61 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ)) *
        ((61 / 60 : ℝ) * (m : ℝ) ^ (0.36 : ℝ)) :=
      mul_le_mul hu_bd hu_bd (Nat.cast_nonneg u) (by positivity)
    have _ : 0 ≤ (m : ℝ) ^ (0.72 : ℝ) := by positivity
    nlinarith
  have hden : 8 / ((m : ℝ) - (u : ℝ)) ≤ 8 / ((9 / 10 : ℝ) * (m : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hmu_ge
  calc (8 / ((m : ℝ) - (u : ℝ))) * ((u : ℝ) * d + (u : ℝ) * (u : ℝ) / 2)
      ≤ (8 / ((9 / 10 : ℝ) * (m : ℝ))) * (1.6 * (m : ℝ) ^ (0.72 : ℝ)) :=
        mul_le_mul hden hnum (by positivity) (by positivity)
    _ = (8 / (9 / 10) * 1.6) * ((m : ℝ) ^ (0.72 : ℝ) / (m : ℝ)) := by ring
    _ = (8 / (9 / 10) * 1.6) * (m : ℝ) ^ (-0.28 : ℝ) := by
        congr 1
        rw [show (m : ℝ) ^ (-0.28 : ℝ) = (m : ℝ) ^ ((0.72 : ℝ) - 1) by norm_num,
          Real.rpow_sub hm0, Real.rpow_one]
    _ ≤ 20 * (m : ℝ) ^ (-0.28 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-! ### Claim 18: Bob-side probability bounds -/

/-- Claim 18 (Bob side, `n = 1` case): for nonempty `B ⊆ ({0, 1}^m)^1` with `D_∞(B) ≤ m^0.31`,
a random `u`-subset `U` leaves `B^{0, V(U, z)}` nonempty with probability at least
`1 - 60 m^(-0.28)`. -/
theorem claim18_bob_side_one {m u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m)
    (hu3 : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1) (z : Bool)
    {B : Finset (Fin 1 → Fin m → Bool)} (hB : B.Nonempty)
    (hdef : deficiency B ≤ (m : ℝ) ^ (0.31 : ℝ)) :
    1 - 60 * (m : ℝ) ^ (-0.28 : ℝ) ≤
      (((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
          fun U => (restrictCoord B 0 (fixedBitSet U z)).Nonempty).card : ℝ) /
      ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) := by
  classical
  by_cases htriv : 1 ≤ 60 * (m : ℝ) ^ (-0.28 : ℝ)
  · exact le_trans (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  push Not at htriv
  set P := Finset.powersetCard u (Finset.univ : Finset (Fin m))
  set S : Finset (Fin m → Bool) := B.image fun y => y 0
  have hS_card : S.card = B.card := by
    refine Finset.card_image_of_injOn fun y₁ _ y₂ _ h => ?_
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  have hS_ne : S.Nonempty := hB.image _
  have hS_def : (m : ℝ) - Real.logb 2 (S.card : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) + 2 := by
    rw [hS_card]
    have hdef' : (m : ℝ) - Real.logb 2 (B.card : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) := by
      simpa [deficiency_eq_sub_logb] using hdef
    linarith
  have hfail := prob_empty_block_le hu1 hu2 hu3 htriv z hS_ne hS_def
  have hiff : ∀ U ∈ P, (restrictCoord B 0 (fixedBitSet U z)).Nonempty ↔
      (S.filter fun w => ∀ j ∈ U, w j = z) ≠ ∅ := by
    intro U _
    rw [← Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨hyB, hyV⟩ := Finset.mem_filter.mp hy
      exact ⟨y 0, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hyB, hyV⟩⟩
    · rintro ⟨w, hw⟩
      obtain ⟨hwS, hwV⟩ := Finset.mem_filter.mp hw
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hwS
      exact ⟨y, Finset.mem_filter.mpr ⟨hyB, hwV⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := P)
    (fun U => (S.filter fun w => ∀ j ∈ U, w j = z) = ∅)
  have hfilt_eq : P.filter (fun U => (restrictCoord B 0 (fixedBitSet U z)).Nonempty) =
      P.filter (fun U => ¬ ((S.filter fun w => ∀ j ∈ U, w j = z) = ∅)) :=
    Finset.filter_congr hiff
  rw [hfilt_eq]
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
  have hsum_r : ((P.filter fun U => (S.filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ) +
      ((P.filter fun U => ¬ ((S.filter fun w => ∀ j ∈ U, w j = z) = ∅)).card : ℝ) =
      (P.card : ℝ) := by exact_mod_cast hsum
  have hcomp : ((P.filter fun U => ¬ ((S.filter fun w => ∀ j ∈ U, w j = z) = ∅)).card : ℝ) /
      (P.card : ℝ) =
      1 - ((P.filter fun U => (S.filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ) /
        (P.card : ℝ) := by
    field_simp [hPpos.ne']; linarith
  rw [hcomp]
  have hpos : (0 : ℝ) ≤ (m : ℝ) ^ (-0.28 : ℝ) := by positivity
  linarith

/-- Claim 18 (Bob side, `n + 1 ≥ 2` case): for nonempty `B ⊆ ({0, 1}^m)^(n + 1)` with
`D_∞(B) ≤ m^0.31`, a random `u`-subset `U` leaves the prefix projection of
`B^{last, V(U, z)}` nonempty with deficiency at most `D_∞(B) + 1`, with probability at least
`1 - 60 m^(-0.28)`. -/
theorem claim18_bob_side_succ {n m u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u) (hu2 : u ≤ m)
    (hu3 : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1) (z : Bool)
    {B : Finset (Fin (n + 1) → Fin m → Bool)} (hB : B.Nonempty)
    (hdef : deficiency B ≤ (m : ℝ) ^ (0.31 : ℝ)) :
    1 - 60 * (m : ℝ) ^ (-0.28 : ℝ) ≤
      (((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter fun U =>
          (projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))).Nonempty ∧
          deficiency (projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))) ≤
            deficiency B + 1).card : ℝ) /
      ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) := by
  classical
  have _ := hn
  by_cases htriv : 1 ≤ 60 * (m : ℝ) ^ (-0.28 : ℝ)
  · exact le_trans (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  push Not at htriv
  set P := Finset.powersetCard u (Finset.univ : Finset (Fin m))
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
  set d := deficiency B
  set fiber : (Fin n → Fin m → Bool) → Finset (Fin m → Bool) := fun y' =>
    (B.filter fun y => (fun i : Fin n => y i.castSucc) = y').image (fun y => y (Fin.last n))
  have hfiber_card : ∀ y' : Fin n → Fin m → Bool,
      (fiber y').card = (B.filter fun y => (fun i : Fin n => y i.castSucc) = y').card := by
    intro y'
    refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ hlast => ?_
    have h1 := (Finset.mem_filter.mp hy₁).2
    have h2 := (Finset.mem_filter.mp hy₂).2
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    exact congrFun (h1.trans h2.symm) j
  have hsum_fibers : ∑ y' ∈ projInit B, ((fiber y').card : ℝ) = (B.card : ℝ) := by
    have hnat : ∑ y' ∈ projInit B, (fiber y').card = B.card := by
      rw [Finset.sum_congr rfl fun y' _ => hfiber_card y']
      exact (Finset.card_eq_sum_card_image
        (fun (y : Fin (n + 1) → Fin m → Bool) (i : Fin n) => y i.castSucc) B).symm
    exact_mod_cast hnat
  set Good := (projInit B).filter fun y' => (2 : ℝ) ^ ((m : ℝ) - d - 2) ≤ ((fiber y').card : ℝ)
  set Small := (projInit B).filter fun y' => ¬ ((2 : ℝ) ^ ((m : ℝ) - d - 2) ≤ ((fiber y').card : ℝ))
  have hBcard_eq : (B.card : ℝ) = (2 : ℝ) ^ ((m * (n + 1) : ℝ) - d) := by
    have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
    have hexp : (m * (n + 1) : ℝ) - d = Real.logb 2 (B.card : ℝ) := by
      simp only [d, deficiency_eq_sub_logb]; push_cast; ring
    rw [hexp, Real.rpow_logb two_pos one_lt_two.ne' hBpos]
  have hSmall_sum : ∑ y' ∈ Small, ((fiber y').card : ℝ) ≤ (B.card : ℝ) / 4 := by
    have h1 : ∑ y' ∈ Small, ((fiber y').card : ℝ) ≤
        (Small.card : ℝ) * (2 : ℝ) ^ ((m : ℝ) - d - 2) := by
      calc ∑ y' ∈ Small, ((fiber y').card : ℝ)
          ≤ ∑ _y' ∈ Small, (2 : ℝ) ^ ((m : ℝ) - d - 2) := by
            refine Finset.sum_le_sum fun y' hy' => ?_
            have hlt := (Finset.mem_filter.mp hy').2
            linarith
        _ = (Small.card : ℝ) * (2 : ℝ) ^ ((m : ℝ) - d - 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hSmall_le : (Small.card : ℝ) ≤ (2 : ℝ) ^ (m * n : ℝ) := by
      have hnat : Small.card ≤ (Finset.univ : Finset (Fin n → Fin m → Bool)).card :=
        Finset.card_le_univ Small
      have hcard : (Finset.univ : Finset (Fin n → Fin m → Bool)).card = 2 ^ (m * n) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, ← pow_mul, Fintype.card_fin, mul_comm]
      rw [hcard] at hnat
      have : (Small.card : ℝ) ≤ (2 : ℝ) ^ (m * n : ℕ) := by exact_mod_cast hnat
      rwa [← Real.rpow_natCast, Nat.cast_mul] at this
    refine h1.trans ?_
    calc (Small.card : ℝ) * (2 : ℝ) ^ ((m : ℝ) - d - 2)
        ≤ (2 : ℝ) ^ (m * n : ℝ) * (2 : ℝ) ^ ((m : ℝ) - d - 2) :=
          mul_le_mul_of_nonneg_right hSmall_le (by positivity)
      _ = (2 : ℝ) ^ ((m * (n + 1) : ℝ) - d - 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ = (2 : ℝ) ^ ((m * (n + 1) : ℝ) - d) / 4 := by
          rw [Real.rpow_sub two_pos]; norm_num
      _ = (B.card : ℝ) / 4 := by rw [← hBcard_eq]
  have hGood_sum : (3 / 4 : ℝ) * (B.card : ℝ) ≤ ∑ y' ∈ Good, ((fiber y').card : ℝ) := by
    have hadd : ∑ y' ∈ Good, ((fiber y').card : ℝ) + ∑ y' ∈ Small, ((fiber y').card : ℝ) =
        (B.card : ℝ) := by
      rw [← hsum_fibers]
      exact Finset.sum_filter_add_sum_filter_not (projInit B) _ _
    linarith
  have hGood_card : (3 / 4 : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - d) ≤ (Good.card : ℝ) := by
    have hupper : ∑ y' ∈ Good, ((fiber y').card : ℝ) ≤ (Good.card : ℝ) * (2 : ℝ) ^ (m : ℝ) := by
      calc ∑ y' ∈ Good, ((fiber y').card : ℝ)
          ≤ ∑ _y' ∈ Good, (2 : ℝ) ^ (m : ℝ) := by
            refine Finset.sum_le_sum fun y' _ => ?_
            have hle : (fiber y').card ≤ 2 ^ m := by
              calc (fiber y').card ≤ (Finset.univ : Finset (Fin m → Bool)).card :=
                    Finset.card_le_univ _
                _ = 2 ^ m := by simp
            rw [Real.rpow_natCast]; exact_mod_cast hle
        _ = (Good.card : ℝ) * (2 : ℝ) ^ (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (3 / 4 : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - d) * (2 : ℝ) ^ (m : ℝ) ≤
        (Good.card : ℝ) * (2 : ℝ) ^ (m : ℝ) := by
      have heq : (3 / 4 : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - d) * (2 : ℝ) ^ (m : ℝ) =
          (3 / 4 : ℝ) * (B.card : ℝ) := by
        rw [hBcard_eq, mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
      rw [heq]; exact hGood_sum.trans hupper
    exact le_of_mul_le_mul_right h2 (Real.rpow_pos_of_pos two_pos _)
  have hGood_pos : (0 : ℝ) < (Good.card : ℝ) :=
    lt_of_lt_of_le (by positivity) hGood_card
  have hfiber_fail : ∀ y' ∈ Good,
      ((P.filter fun U => ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ) ≤
        20 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ) := by
    intro y' hy'
    have hge := (Finset.mem_filter.mp hy').2
    have hne : (fiber y').Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hge))
    have hdef_f : (m : ℝ) - Real.logb 2 ((fiber y').card : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) + 2 := by
      have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hge
      rw [Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)] at hlog
      linarith
    exact (div_le_iff₀ hPpos).mp (prob_empty_block_le hu1 hu2 hu3 htriv z hne hdef_f)
  set fail : Finset (Fin m) → ℝ := fun U =>
    ((Good.filter fun y' => ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ)
  have hsum_fail : ∑ U ∈ P, fail U ≤
      (Good.card : ℝ) * (20 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ)) := by
    have hswap : ∑ U ∈ P, fail U = ∑ y' ∈ Good,
        ((P.filter fun U => ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ) := by
      simp only [fail, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ y' ∈ Good, _
        ≤ ∑ _y' ∈ Good, (20 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ)) :=
          Finset.sum_le_sum hfiber_fail
      _ = (Good.card : ℝ) * (20 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  set BadU := P.filter fun U => (Good.card : ℝ) / 3 < fail U
  have hBadU_card : (BadU.card : ℝ) ≤ 60 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ) := by
    have hmarkov : (BadU.card : ℝ) * ((Good.card : ℝ) / 3) ≤ ∑ U ∈ P, fail U := by
      calc (BadU.card : ℝ) * ((Good.card : ℝ) / 3)
          = ∑ _U ∈ BadU, ((Good.card : ℝ) / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ U ∈ BadU, fail U :=
            Finset.sum_le_sum fun U hU => le_of_lt (Finset.mem_filter.mp hU).2
        _ ≤ ∑ U ∈ P, fail U :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Nat.cast_nonneg _
    have h1 : (BadU.card : ℝ) * (Good.card : ℝ) ≤
        (60 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ)) * (Good.card : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right h1 hGood_pos
  set TargetU := P.filter fun U =>
    (projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))).Nonempty ∧
    deficiency (projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))) ≤ deficiency B + 1
  have hsub : P \ BadU ⊆ TargetU := by
    intro U hU
    obtain ⟨hUP, hUnot⟩ := Finset.mem_sdiff.mp hU
    have hfail_le : fail U ≤ (Good.card : ℝ) / 3 := by
      by_contra hgt
      push Not at hgt
      exact hUnot (Finset.mem_filter.mpr ⟨hUP, hgt⟩)
    set GoodSurv := Good.filter fun y' =>
      ¬ (((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅)
    have hsurv_sub : GoodSurv ⊆ projInit (restrictCoord B (Fin.last n) (fixedBitSet U z)) := by
      intro y' hy'
      have hne : ((fiber y').filter fun w => ∀ j ∈ U, w j = z).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hy').2
      obtain ⟨w, hw⟩ := hne
      obtain ⟨hwf, hwV⟩ := Finset.mem_filter.mp hw
      obtain ⟨y, hyfilt, hylast⟩ := Finset.mem_image.mp hwf
      obtain ⟨hyB, hyinit⟩ := Finset.mem_filter.mp hyfilt
      refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyB, ?_⟩, hyinit⟩
      rw [mem_fixedBitSet, hylast]
      exact hwV
    have hsurv_card : (Good.card : ℝ) - fail U = (GoodSurv.card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := Good)
        (fun y' => ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅)
      have hr : (Good.filter fun y' => ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅).card +
          GoodSurv.card = Good.card := h
      have hr' : fail U + (GoodSurv.card : ℝ) = (Good.card : ℝ) := by
        change (((Good.filter fun y' =>
          ((fiber y').filter fun w => ∀ j ∈ U, w j = z) = ∅).card : ℝ) +
          (GoodSurv.card : ℝ)) = (Good.card : ℝ)
        exact_mod_cast hr
      linarith
    have hproj_card : (2 : ℝ) ^ ((m * n : ℝ) - (d + 1)) ≤
        ((projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))).card : ℝ) := by
      have hle : (GoodSurv.card : ℝ) ≤
          ((projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsurv_sub
      calc (2 : ℝ) ^ ((m * n : ℝ) - (d + 1))
          = (1 / 2 : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - d) := by
            rw [show (m * n : ℝ) - (d + 1) = ((m * n : ℝ) - d) - 1 by ring,
              Real.rpow_sub two_pos, Real.rpow_one]; ring
        _ = (2 / 3 : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - d)) := by ring
        _ ≤ (2 / 3 : ℝ) * (Good.card : ℝ) := mul_le_mul_of_nonneg_left hGood_card (by norm_num)
        _ ≤ (Good.card : ℝ) - fail U := by linarith
        _ = (GoodSurv.card : ℝ) := hsurv_card
        _ ≤ _ := hle
    have hproj_ne : (projInit (restrictCoord B (Fin.last n) (fixedBitSet U z))).Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp
        (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hproj_card))
    refine Finset.mem_filter.mpr ⟨hUP, hproj_ne, ?_⟩
    exact (deficiency_le_iff hproj_ne).mpr hproj_card
  have hTarget_card : (P.card : ℝ) - (BadU.card : ℝ) ≤ (TargetU.card : ℝ) := by
    have h1 : (P \ BadU).card ≤ TargetU.card := Finset.card_le_card hsub
    have h2 : (P \ BadU).card = P.card - BadU.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h3 : BadU.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h1r : ((P \ BadU).card : ℝ) ≤ (TargetU.card : ℝ) := by exact_mod_cast h1
    rw [h2, Nat.cast_sub h3] at h1r
    exact h1r
  rw [le_div_iff₀ hPpos]
  linarith

/-! ### Iterated Bob-side union bound -/

private theorem bob_side_step {n m u : ℕ} (hn : 1 ≤ n) (hu1 : 1 ≤ u) (hu2 : u ≤ m)
    (hu3 : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1)
    (ih : ∀ (B' : Finset (Fin n → Fin m → Bool)) (z' : Fin n → Bool),
      B'.Nonempty → deficiency B' + ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) →
      let Ωn := Fintype.piFinset fun _ : Fin n =>
        Finset.powersetCard u (Finset.univ : Finset (Fin m))
      ((Ωn.filter fun (U : Fin n → Finset (Fin m)) =>
          ¬ ∃ y ∈ B', ∀ i, ∀ j ∈ U i, y i j = z' i).card : ℝ) ≤
        (n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ωn.card : ℝ))
    (B : Finset (Fin (n + 1) → Fin m → Bool)) (z : Fin (n + 1) → Bool)
    (hB : B.Nonempty) (hdef : deficiency B + (n : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ)) :
    let Ωs := Fintype.piFinset fun _ : Fin (n + 1) =>
      Finset.powersetCard u (Finset.univ : Finset (Fin m))
    ((Ωs.filter fun (U : Fin (n + 1) → Finset (Fin m)) =>
        ¬ ∃ y ∈ B, ∀ i, ∀ j ∈ U i, y i j = z i).card : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ωs.card : ℝ) := by
  classical
  set P := Finset.powersetCard u (Finset.univ : Finset (Fin m))
  have hPpos : (0 : ℝ) < (P.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
  set Ω_n := Fintype.piFinset fun _ : Fin n => P
  set Ω_s := Fintype.piFinset fun _ : Fin (n + 1) => P
  have hΩ_prod : (Ω_s.card : ℝ) = (Ω_n.card : ℝ) * (P.card : ℝ) := by
    simp only [Ω_s, Ω_n, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_succ, Nat.cast_mul, Nat.cast_pow]
  have hdef_B : deficiency B ≤ (m : ℝ) ^ (0.31 : ℝ) := by
    have _ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h18 := claim18_bob_side_succ hn hu1 hu2 hu3 (z (Fin.last n)) hB hdef_B
  set GoodLast := P.filter fun U_last =>
    (projInit (restrictCoord B (Fin.last n) (fixedBitSet U_last (z (Fin.last n))))).Nonempty ∧
    deficiency (projInit (restrictCoord B (Fin.last n) (fixedBitSet U_last (z (Fin.last n))))) ≤
      deficiency B + 1
  set BadLast := P.filter fun U_last => ¬ ((projInit
    (restrictCoord B (Fin.last n) (fixedBitSet U_last (z (Fin.last n))))).Nonempty ∧
    deficiency (projInit (restrictCoord B (Fin.last n) (fixedBitSet U_last (z (Fin.last n))))) ≤
      deficiency B + 1)
  have hBadLast_card : (BadLast.card : ℝ) ≤ 60 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := P)
      (fun U_last => (projInit (restrictCoord B (Fin.last n)
        (fixedBitSet U_last (z (Fin.last n))))).Nonempty ∧
      deficiency (projInit (restrictCoord B (Fin.last n)
        (fixedBitSet U_last (z (Fin.last n))))) ≤ deficiency B + 1)
    have hsum_r : (GoodLast.card : ℝ) + (BadLast.card : ℝ) = (P.card : ℝ) := by
      exact_mod_cast hsum
    rw [le_div_iff₀ hPpos] at h18
    linarith
  set Fail := Ω_s.filter fun U => ¬ ∃ y ∈ B, ∀ i, ∀ j ∈ U i, y i j = z i
  let split : (Fin (n + 1) → Finset (Fin m)) →
      (Fin n → Finset (Fin m)) × Finset (Fin m) :=
    fun U => (fun i => U i.castSucc, U (Fin.last n))
  have hFail_card : (Fail.card : ℝ) ≤
      (BadLast.card : ℝ) * (Ω_n.card : ℝ) +
      ∑ U_last ∈ GoodLast,
        ((Ω_n.filter fun U_init =>
          ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n) (fixedBitSet U_last (z (Fin.last n)))),
            ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).card : ℝ) := by
    set RHS : Finset ((Fin n → Finset (Fin m)) × Finset (Fin m)) :=
      (Ω_n ×ˢ BadLast) ∪ GoodLast.biUnion fun U_last =>
        (Ω_n.filter fun U_init =>
          ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n)
            (fixedBitSet U_last (z (Fin.last n)))),
            ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).image
          fun U_init => (U_init, U_last)
    have hinj : Set.InjOn split (Fail : Set (Fin (n + 1) → Finset (Fin m))) := by
      intro U₁ _ U₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext i
      refine Fin.lastCases h2 (fun j => congrFun h1 j) i
    have hmaps : ∀ U ∈ Fail, split U ∈ RHS := by
      intro U hU
      obtain ⟨hUΩ, hUno⟩ := Finset.mem_filter.mp hU
      have hUinit : (fun i : Fin n => U i.castSucc) ∈ Ω_n :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hUΩ i.castSucc
      have hUlast : U (Fin.last n) ∈ P := Fintype.mem_piFinset.mp hUΩ (Fin.last n)
      by_cases hgood : U (Fin.last n) ∈ GoodLast
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U (Fin.last n), hgood, ?_⟩)
        refine Finset.mem_image.mpr ⟨fun i => U i.castSucc, Finset.mem_filter.mpr ⟨hUinit, ?_⟩,
          rfl⟩
        rintro ⟨y', hy', hy'V⟩
        obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hy'
        obtain ⟨hyB, hylast⟩ := Finset.mem_filter.mp hyR
        exact hUno ⟨y, hyB, fun i => Fin.lastCases hylast (fun j => hy'V j) i⟩
      · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hUinit, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hUlast, fun h => hgood (Finset.mem_filter.mpr ⟨hUlast, h⟩)⟩
    have hle1 : Fail.card ≤ RHS.card := Finset.card_le_card_of_injOn split hmaps hinj
    have hle2 : RHS.card ≤ (Ω_n ×ˢ BadLast).card +
        ∑ U_last ∈ GoodLast,
          ((Ω_n.filter fun U_init =>
            ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n)
              (fixedBitSet U_last (z (Fin.last n)))),
              ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).image
            fun U_init => (U_init, U_last)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hcast : (Fail.card : ℝ) ≤ ((Ω_n ×ˢ BadLast).card : ℝ) +
        ∑ U_last ∈ GoodLast,
          (((Ω_n.filter fun U_init =>
            ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n)
              (fixedBitSet U_last (z (Fin.last n)))),
              ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).image
            fun U_init => (U_init, U_last)).card : ℝ) := by
      exact_mod_cast hle1.trans hle2
    refine hcast.trans ?_
    rw [Finset.card_product, Nat.cast_mul, mul_comm (Ω_n.card : ℝ) (BadLast.card : ℝ)]
    gcongr with U_last _
    exact_mod_cast Finset.card_image_le
  have hGood_ih : ∀ U_last ∈ GoodLast,
      ((Ω_n.filter fun U_init =>
        ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n)
          (fixedBitSet U_last (z (Fin.last n)))),
          ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).card : ℝ) ≤
      (n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ) := by
    intro U_last hU
    obtain ⟨-, hB'ne, hB'def⟩ := Finset.mem_filter.mp hU
    have hdef' : deficiency (projInit (restrictCoord B (Fin.last n)
        (fixedBitSet U_last (z (Fin.last n))))) + ((n - 1 : ℕ) : ℝ) ≤
        (m : ℝ) ^ (0.31 : ℝ) := by
      have h2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub hn]; simp
      linarith
    exact ih _ (fun i => z i.castSucc) hB'ne hdef'
  have hGood_sum : ∑ U_last ∈ GoodLast,
      ((Ω_n.filter fun U_init =>
        ¬ ∃ y' ∈ projInit (restrictCoord B (Fin.last n)
          (fixedBitSet U_last (z (Fin.last n)))),
          ∀ i : Fin n, ∀ j ∈ U_init i, y' i j = z i.castSucc).card : ℝ) ≤
      (P.card : ℝ) * ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) := by
    calc ∑ U_last ∈ GoodLast, _
        ≤ ∑ _U_last ∈ GoodLast, ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) :=
          Finset.sum_le_sum hGood_ih
      _ = (GoodLast.card : ℝ) * ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.card : ℝ) * ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  calc (Fail.card : ℝ)
      ≤ (BadLast.card : ℝ) * (Ω_n.card : ℝ) +
          (P.card : ℝ) * ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) := by
        linarith
    _ ≤ (60 * (m : ℝ) ^ (-0.28 : ℝ) * (P.card : ℝ)) * (Ω_n.card : ℝ) +
          (P.card : ℝ) * ((n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_n.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hBadLast_card (Nat.cast_nonneg Ω_n.card)
        linarith
    _ = ((n + 1 : ℕ) : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω_s.card : ℝ) := by
        rw [hΩ_prod]; push_cast; ring

/-- Iterated Bob-side failure bound across `k` independent coordinates using Claim 18. -/
theorem bob_side_iterated {m u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m)
    (hu3 : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1) :
    ∀ (k : ℕ), 1 ≤ k →
    ∀ (B : Finset (Fin k → Fin m → Bool)) (z : Fin k → Bool),
      B.Nonempty → deficiency B + ((k - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) →
      let Ω := Fintype.piFinset fun _ : Fin k =>
        Finset.powersetCard u (Finset.univ : Finset (Fin m))
      ((Ω.filter fun (U : Fin k → Finset (Fin m)) =>
          ¬ ∃ y ∈ B, ∀ i, ∀ j ∈ U i, y i j = z i).card : ℝ) ≤
        (k : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω.card : ℝ) := by
  classical
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ B z hB hdef
    cases k with
    | zero =>
      dsimp only
      set P := Finset.powersetCard u (Finset.univ : Finset (Fin m))
      set Ω₁ := Fintype.piFinset fun _ : Fin 1 => P
      have hPpos : (0 : ℝ) < (P.card : ℝ) := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
      have hdef' : deficiency B ≤ (m : ℝ) ^ (0.31 : ℝ) := by simpa using hdef
      have h18 := claim18_bob_side_one hu1 hu2 hu3 (z 0) hB hdef'
      have hΩ_card : Ω₁.card = P.card := by simp [Ω₁]
      have hbij : (Ω₁.filter fun U =>
            ¬ ∃ y ∈ B, ∀ i : Fin 1, ∀ j ∈ U i, y i j = z i).card =
          (P.filter fun U₀ => ¬ (restrictCoord B 0 (fixedBitSet U₀ (z 0))).Nonempty).card := by
        refine Finset.card_nbij' (fun U => U 0) (fun U₀ _ => U₀) ?_ ?_ ?_ ?_
        · intro U hU
          simp only [Ω₁, mem_coe, mem_filter, Fintype.mem_piFinset] at hU ⊢
          refine ⟨hU.1 0, fun hne => hU.2 ?_⟩
          obtain ⟨y, hy⟩ := hne
          obtain ⟨hyB, hyV⟩ := Finset.mem_filter.mp hy
          exact ⟨y, hyB, fun i => by
            rw [Subsingleton.elim i 0]; exact (mem_fixedBitSet _ _ _).mp hyV⟩
        · intro U₀ hU₀
          simp only [Ω₁, mem_coe, mem_filter, Fintype.mem_piFinset] at hU₀ ⊢
          refine ⟨fun _ => hU₀.1, fun ⟨y, hyB, hyV⟩ =>
            hU₀.2 ⟨y, Finset.mem_filter.mpr ⟨hyB, (mem_fixedBitSet _ _ _).mpr (hyV 0)⟩⟩⟩
        · intro U _; funext i; rw [Subsingleton.elim i 0]
        · intro _ _; rfl
      rw [hbij, hΩ_card]
      have hsum := Finset.card_filter_add_card_filter_not (s := P)
        (fun U₀ => (restrictCoord B 0 (fixedBitSet U₀ (z 0))).Nonempty)
      have hsum_r : ((P.filter fun U₀ =>
            (restrictCoord B 0 (fixedBitSet U₀ (z 0))).Nonempty).card : ℝ) +
          ((P.filter fun U₀ =>
            ¬ (restrictCoord B 0 (fixedBitSet U₀ (z 0))).Nonempty).card : ℝ) =
          (P.card : ℝ) := by exact_mod_cast hsum
      rw [le_div_iff₀ hPpos] at h18
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
      linarith
    | succ k' =>
      have hn : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
      have hdef' : deficiency B + ((k' + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) := by
        simpa using hdef
      exact bob_side_step hn hu1 hu2 hu3 (ih hn) B z hB hdef'

end Papers.lipics_ccc_2017_12
