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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_ccc_2017_29.Concentration

/-!
# Section 1 Illustrative Examples (`lipics-ccc-2017-29`)

Formalizes Section 1 illustrative examples (Examples 2 and 4) for Dinur and Livni Navon,
*Exponentially Small Soundness for the Direct Product Z-Test* (LIPIcs CCC 2017,
DOI `10.4230/LIPIcs.CCC.2017.29`), along with the helper `card_fun_subtype_on`.

## Main results

- `card_fun_subtype_on`: probability that a uniformly random function `D → C` satisfies a
  predicate depending only on its restriction to `S : Finset D`.
- `example2_random_function_expected_alphaZ`, `example2_random_function_expected_alphaZ_bounds`,
  `example2_random_function_expected_alphaZ_gt`: exact expected Z-test acceptance probability
  `((1 / N ^ (k - t)) + (1 - 1 / N ^ (k - t)) * (1 / 2) ^ t) ^ 2` and two-sided bounds around
  `(1 / 2) ^ (2 * t)` for a uniformly random function `[N]^k → {0, 1}^k` (Section 1, Example 2).
- `example2_random_function_far`: a uniformly random function `[N]^k → {0, 1}^k` is
  `(ε, λ)`-far from every direct product function with probability at least `1 - exp (-k)` for
  all `0 ≤ λ < 1 / 2`, `ε ≥ exp (-c * k)`, `N ≥ 2`, and `k ≥ k₀` (Section 1, Example 2).
- `localizedDP`, `example4_localized_dp_alphaV_lower`: lower bound `t / k ^ 2` on the expected
  V-test acceptance probability of the localized direct product construction (Section 1, Example 4).
-/

public section

noncomputable section

namespace Papers.lipics_ccc_2017_29

open Finset

private lemma uniformAvg_def' {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) :
    uniformAvg φ = (∑ x : Ω, φ x) / (Fintype.card Ω : ℝ) := rfl

private lemma glueTuple_eq_of_mem {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (r : A → α) (w : (Aᶜ : Finset (Fin k)) → α) {j : Fin k} (hj : j ∈ A) :
    glueTuple A r w j = r ⟨j, hj⟩ :=
  congrFun (restrictTuple_glueTuple_left A r w) ⟨j, hj⟩

/-- Fraction of functions `f : D → C` satisfying a predicate `P` depending only on `f|_S`. -/
theorem card_fun_subtype_on {D C : Type*} [Fintype D] [DecidableEq D] [Fintype C]
    (hC : 0 < Fintype.card C) (S : Finset D) (P : (S → C) → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun f : D → C ↦ P (fun d : S ↦ f d.1)).card : ℝ) /
        (Fintype.card (D → C) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card C : ℝ) ^ S.card := by
  let e : {f : D → C // P (fun d : S ↦ f d.1)} ≃
      {p : S → C // P p} × ((Sᶜ : Finset D) → C) :=
    { toFun := fun ⟨f, hf⟩ ↦ (⟨fun d ↦ f d.1, hf⟩, fun d ↦ f d.1)
      invFun := fun ⟨p, q⟩ ↦
        ⟨fun d ↦ if hd : d ∈ S then p.1 ⟨d, hd⟩ else q ⟨d, Finset.mem_compl.mpr hd⟩,
         by convert p.2 using 1; funext ⟨d, hd⟩; simp [hd]⟩
      left_inv := fun ⟨f, _⟩ ↦ by
        apply Subtype.ext; funext d
        by_cases hd : d ∈ S <;> simp [hd]
      right_inv := fun ⟨p, q⟩ ↦ by
        refine Prod.ext (Subtype.ext (by funext ⟨d, hd⟩; simp [hd])) ?_
        funext ⟨d, hd⟩
        simp [Finset.mem_compl.mp hd] }
  have hnum : (Finset.univ.filter fun f : D → C ↦ P (fun d : S ↦ f d.1)).card =
      (Finset.univ.filter P).card * (Fintype.card C) ^ (Fintype.card D - S.card) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_fun, Fintype.card_coe, Finset.card_compl]
  have hden : Fintype.card (D → C) =
      (Fintype.card C) ^ S.card * (Fintype.card C) ^ (Fintype.card D - S.card) := by
    rw [Fintype.card_fun, ← pow_add, Nat.add_sub_of_le (Finset.card_le_univ S)]
  rw [hnum, hden]; push_cast
  have hpow : (0 : ℝ) < (Fintype.card C : ℝ) ^ (Fintype.card D - S.card) := by
    have : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast hC
    positivity
  rw [mul_div_mul_right _ _ hpow.ne']

/-! ### Section 1 Illustrative Examples (Examples 2 and 4) -/

private lemma eq_glueTuple_iff {k : ℕ} {α : Type*} (A : Finset (Fin k))
    (v : Fin k → α) (w : (Aᶜ : Finset (Fin k)) → α) :
    v = glueTuple A (restrictTuple A v) w ↔ w = restrictTuple Aᶜ v := by
  constructor
  · intro h; rw [h, restrictTuple_glueTuple_right]
  · rintro rfl; rw [glueTuple_restrictTuple]

private lemma sum_ite_eq_one_else {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (a₀ : α) (q : ℝ) :
    ∑ a : α, (if a = a₀ then (1 : ℝ) else q) = 1 + ((Fintype.card α : ℝ) - 1) * q := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
  simp only [↓reduceIte]
  have hsum : ∑ a ∈ Finset.univ.erase a₀, (if a = a₀ then (1 : ℝ) else q) =
      ∑ _a ∈ Finset.univ.erase a₀, q :=
    Finset.sum_congr rfl fun a ha ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase ha)
  rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a₀),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hα), Nat.cast_one]

private lemma mem_disjointPairs' {k t₁ t₂ : ℕ} {p : Finset (Fin k) × Finset (Fin k)} :
    p ∈ disjointPairs k t₁ t₂ ↔ p.1.card = t₁ ∧ p.2.card = t₂ ∧ Disjoint p.1 p.2 := by
  change p ∈ (((Finset.univ : Finset (Fin k)).powersetCard t₁) ×ˢ
    ((Finset.univ : Finset (Fin k)).powersetCard t₂)).filter (fun p ↦ Disjoint p.1 p.2) ↔ _
  simp [Finset.mem_powersetCard, and_assoc]

private lemma alphaZ_eq' {k N M : ℕ} (t : ℕ) (f : (Fin k → Fin N) → (Fin k → Fin M)) :
    alphaZ t f = alphaZTwo t t f := rfl

private lemma approxEq_iff' {ι α : Type*} [Fintype ι] [DecidableEq α]
    (t : ℝ) (x y : ι → α) :
    approxEq t x y ↔ (hammingDist x y : ℝ) ≤ t := Iff.rfl

private lemma disjointPairs_nonempty {k t : ℕ} (ht : 2 * t ≤ k) :
    (disjointPairs k t t).Nonempty := by
  let A : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < t
  let B : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ t ≤ i.1 ∧ i.1 < 2 * t
  have hA : A.card = t := by
    have e : A ≃ Fin t :=
      { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        invFun := fun j ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hB : B.card = t := by
    have e : B ≃ Fin t :=
      { toFun := fun i ↦ ⟨i.1.1 - t, by have := (Finset.mem_filter.mp i.2).2; omega⟩
        invFun := fun j ↦ ⟨⟨t + j.1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
            by simpa only [Nat.two_mul] using Nat.add_lt_add_left j.2 t⟩⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
          have := (Finset.mem_filter.mp hi).2; simp only; omega))
        right_inv := fun j ↦ Fin.ext (by simp) }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    omega
  exact ⟨(A, B), mem_disjointPairs'.mpr ⟨hA, hB, hdisj⟩⟩

private lemma random_pair_agree_prob {k N t : ℕ}
    {S : Finset (Fin k)} (hS : S.card = t) {u v : Fin k → Fin N} (huv : u ≠ v) :
    uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      restrictTuple S (f u) = restrictTuple S (f v)) = (1 / 2 : ℝ) ^ t := by
  classical
  rw [uniformProb_eq]
  let T : Finset (Fin k → Fin N) := {u, v}
  have huT : u ∈ T := Finset.mem_insert_self _ _
  have hvT : v ∈ T := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let P : (T → Fin k → Fin 2) → Prop := fun p ↦
    restrictTuple S (p ⟨u, huT⟩) = restrictTuple S (p ⟨v, hvT⟩)
  let eP : {p : T → Fin k → Fin 2 // P p} ≃
      ((Fin k → Fin 2) × ((Sᶜ : Finset (Fin k)) → Fin 2)) :=
    { toFun := fun ⟨p, _⟩ ↦ (p ⟨v, hvT⟩, restrictTuple Sᶜ (p ⟨u, huT⟩))
      invFun := fun ⟨pv, qu⟩ ↦
        ⟨fun d ↦ if d.1 = u then glueTuple S (restrictTuple S pv) qu else pv,
         by simp [P, huv.symm]⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
        have h1 := hp.symm
        rcases (by simpa [T] using hd : d = u ∨ d = v) with rfl | rfl
        · simp [h1, glueTuple_restrictTuple]
        · simp [huv.symm])
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp [huv.symm]) (by simp) }
  have hCpos : 0 < Fintype.card (Fin k → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hTc : T.card = 2 := Finset.card_pair huv
  have hPcard : (Finset.univ.filter P).card = 2 ^ k * 2 ^ (k - t) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eP]
    simp [Fintype.card_prod, Fintype.card_fin, hS]
  have hsub := card_fun_subtype_on hCpos T P
  change ((Finset.univ.filter fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      restrictTuple S (f u) = restrictTuple S (f v)).card : ℝ) /
      (Fintype.card ((Fin k → Fin N) → (Fin k → Fin 2)) : ℝ) = _ at hsub
  rw [hsub, hPcard, hTc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have htS : t ≤ k := by rw [← hS]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  push_cast
  rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - t) * (2 : ℝ) ^ t by
    rw [← pow_add, Nat.sub_add_cancel htS]]
  have h2kt : ((2 : ℝ) ^ (k - t)) ≠ 0 := by positivity
  have h2t : ((2 : ℝ) ^ t) ≠ 0 := by positivity
  rw [div_eq_iff (by positivity), one_div_pow]
  field_simp [h2kt, h2t]

private lemma random_distinct_triple_prob {k N t : ℕ}
    {A B : Finset (Fin k)} (hA : A.card = t) (hB : B.card = t)
    {x y z : Fin k → Fin N} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      restrictTuple A (f x) = restrictTuple A (f y) ∧
        restrictTuple B (f z) = restrictTuple B (f y)) = (1 / 2 : ℝ) ^ (2 * t) := by
  classical
  rw [uniformProb_eq]
  let S : Finset (Fin k → Fin N) := {x, y, z}
  have hxS : x ∈ S := Finset.mem_insert_self _ _
  have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hzS : z ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let P : (S → Fin k → Fin 2) → Prop := fun p ↦
    restrictTuple A (p ⟨x, hxS⟩) = restrictTuple A (p ⟨y, hyS⟩) ∧
      restrictTuple B (p ⟨z, hzS⟩) = restrictTuple B (p ⟨y, hyS⟩)
  let eP : {p : S → Fin k → Fin 2 // P p} ≃
      (((Aᶜ : Finset (Fin k)) → Fin 2) × (Fin k → Fin 2) ×
        ((Bᶜ : Finset (Fin k)) → Fin 2)) :=
    { toFun := fun ⟨p, _⟩ ↦
        (restrictTuple Aᶜ (p ⟨x, hxS⟩), p ⟨y, hyS⟩, restrictTuple Bᶜ (p ⟨z, hzS⟩))
      invFun := fun ⟨wx, vy, wz⟩ ↦
        ⟨fun d ↦ if d.1 = x then glueTuple A (restrictTuple A vy) wx
            else if d.1 = y then vy else glueTuple B (restrictTuple B vy) wz,
         by simp [P, hxy.symm, hxz.symm, hyz.symm]⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
        have h1 := hp.1.symm; have h2 := hp.2.symm
        rcases (by simpa [S] using hd : d = x ∨ d = y ∨ d = z) with rfl | rfl | rfl
        · simp [h1, glueTuple_restrictTuple]
        · simp [hxy.symm]
        · simp [hxz.symm, hyz.symm, h2, glueTuple_restrictTuple])
      right_inv := fun ⟨_, _, _⟩ ↦
        Prod.ext (by simp) (Prod.ext (by simp [hxy.symm]) (by simp [hxz.symm, hyz.symm])) }
  have hCpos : 0 < Fintype.card (Fin k → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hSc : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hPcard : (Finset.univ.filter P).card = 2 ^ (k - t) * 2 ^ k * 2 ^ (k - t) := by
    rw [← Fintype.card_subtype, Fintype.card_congr eP]
    simp [Fintype.card_prod, Fintype.card_fin, hA, hB, mul_assoc]
  have hsub := card_fun_subtype_on hCpos S P
  change ((Finset.univ.filter fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      restrictTuple A (f x) = restrictTuple A (f y) ∧
        restrictTuple B (f z) = restrictTuple B (f y)).card : ℝ) /
      (Fintype.card ((Fin k → Fin N) → (Fin k → Fin 2)) : ℝ) = _ at hsub
  rw [hsub, hPcard, hSc, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have htA : t ≤ k := by rw [← hA]; exact (Finset.card_le_univ A).trans_eq (Fintype.card_fin k)
  push_cast
  rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - t) * (2 : ℝ) ^ t by
    rw [← pow_add, Nat.sub_add_cancel htA]]
  have h2kt : ((2 : ℝ) ^ (k - t)) ≠ 0 := by positivity
  have h2t : ((2 : ℝ) ^ t) ≠ 0 := by positivity
  rw [div_eq_iff (by positivity)]
  calc ((2 : ℝ) ^ (k - t) * ((2 : ℝ) ^ (k - t) * (2 : ℝ) ^ t) * (2 : ℝ) ^ (k - t))
      = ((2 : ℝ) ^ (k - t) * (2 : ℝ) ^ t) ^ 3 * ((1 / 2 : ℝ) ^ 2) ^ t := by
        rw [show ((1 / 2 : ℝ) ^ 2) ^ t = (1 / (2 : ℝ) ^ t) ^ 2 by
          rw [← pow_mul, mul_comm 2 t, pow_mul, one_div_pow]]; field_simp [h2kt, h2t]
    _ = (1 / 2 : ℝ) ^ (2 * t) * ((2 : ℝ) ^ (k - t) * (2 : ℝ) ^ t) ^ 3 := by
        rw [← pow_mul, mul_comm]

private lemma random_zTest_event_prob {k N t : ℕ}
    {A B : Finset (Fin k)} (hAB : Disjoint A B) (hA : A.card = t) (hB : B.card = t)
    (x y z : Fin k → Fin N) :
    uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      restrictTuple A (f x) = restrictTuple A (f y) ∧
        restrictTuple B (f z) = restrictTuple B (f y)) =
      (if x = y then (1 : ℝ) else (1 / 2 : ℝ) ^ t) *
        (if y = z then (1 : ℝ) else (1 / 2 : ℝ) ^ t) := by
  by_cases hxy : x = y <;> by_cases hyz : y = z
  · subst hxy hyz
    have htrue : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        restrictTuple A (f x) = restrictTuple A (f x) ∧
          restrictTuple B (f x) = restrictTuple B (f x)) = fun _ ↦ True := by
      funext f; simp
    rw [htrue]
    simp only [↓reduceIte, mul_one]
    classical
    rw [uniformProb_eq, Finset.filter_true, Finset.card_univ]
    have hpos : (0 : ℝ) < (Fintype.card ((Fin k → Fin N) → (Fin k → Fin 2)) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]; positivity
    exact div_self hpos.ne'
  · subst hxy
    have hsimp : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        restrictTuple A (f x) = restrictTuple A (f x) ∧
          restrictTuple B (f z) = restrictTuple B (f x)) =
        fun f ↦ restrictTuple B (f z) = restrictTuple B (f x) := by
      funext f; simp
    rw [hsimp]
    simp only [↓reduceIte, hyz, one_mul]
    exact random_pair_agree_prob hB (Ne.symm hyz)
  · subst hyz
    have hsimp : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        restrictTuple A (f x) = restrictTuple A (f y) ∧
          restrictTuple B (f y) = restrictTuple B (f y)) =
        fun f ↦ restrictTuple A (f x) = restrictTuple A (f y) := by
      funext f; simp
    rw [hsimp]
    simp only [hxy, ↓reduceIte, mul_one]
    exact random_pair_agree_prob hA hxy
  · simp only [hxy, hyz, ↓reduceIte]
    rw [← pow_add, ← two_mul]
    by_cases hxz : x = z
    · subst hxz
      have hAB_card : (A ∪ B).card = 2 * t := by
        rw [Finset.card_union_of_disjoint hAB, hA, hB, two_mul]
      have heqv : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
          restrictTuple A (f x) = restrictTuple A (f y) ∧
            restrictTuple B (f x) = restrictTuple B (f y)) =
          fun f ↦ restrictTuple (A ∪ B) (f x) = restrictTuple (A ∪ B) (f y) := by
        funext f; apply propext; constructor
        · rintro ⟨h1, h2⟩; funext ⟨j, hj⟩
          rcases Finset.mem_union.mp hj with hjA | hjB
          · exact congrFun h1 ⟨j, hjA⟩
          · exact congrFun h2 ⟨j, hjB⟩
        · intro h
          refine ⟨funext fun ⟨j, hj⟩ ↦ congrFun h ⟨j, Finset.mem_union_left B hj⟩,
            funext fun ⟨j, hj⟩ ↦ congrFun h ⟨j, Finset.mem_union_right A hj⟩⟩
      rw [heqv]
      exact random_pair_agree_prob hAB_card hxy
    · exact random_distinct_triple_prob hA hB hxy hxz hyz

private lemma random_zTestPassGivenABX_avg {k N t : ℕ} (hN : 0 < N)
    {A B : Finset (Fin k)} (hAB : Disjoint A B) (hA : A.card = t) (hB : B.card = t)
    (x : Fin k → Fin N) :
    uniformAvg (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ zTestPassGivenABX A B f x) =
      ((1 / (N : ℝ) ^ (k - t)) +
        (1 - 1 / (N : ℝ) ^ (k - t)) * (1 / 2 : ℝ) ^ t) ^ 2 := by
  classical
  have hinner : ∀ f : (Fin k → Fin N) → (Fin k → Fin 2),
      zTestPassGivenABX A B f x =
        (∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
          ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
            let y := glueTuple A (restrictTuple A x) w
            let z := glueTuple B (restrictTuple B y) u
            if restrictTuple A (f x) = restrictTuple A (f y) ∧
                restrictTuple B (f z) = restrictTuple B (f y)
            then (1 : ℝ) else 0) /
          ((N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)) := fun f ↦ by
    rw [zTestPassGivenABX_eq, hA, hB]
    congr 1
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only
    split_ifs with hxy
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [hxy, true_and]
      split_ifs <;> simp
    · simp [hxy]
  let Ω := (Fin k → Fin N) → (Fin k → Fin 2)
  have hNt_pos : (0 : ℝ) < (N : ℝ) ^ (k - t) := by positivity
  simp_rw [uniformAvg_def', hinner]
  rw [← Finset.sum_div, div_right_comm]
  have hswap :
      (∑ f : Ω, ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
          if restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) ∧
              restrictTuple B (f (glueTuple B (restrictTuple B
                (glueTuple A (restrictTuple A x) w)) u)) =
              restrictTuple B (f (glueTuple A (restrictTuple A x) w))
          then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) =
        ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
          uniformProb (fun f : Ω ↦
            restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) ∧
              restrictTuple B (f (glueTuple B (restrictTuple B
                (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B (f (glueTuple A (restrictTuple A x) w))) := by
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ f : Ω, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
            (if restrictTuple A (f x) =
                  restrictTuple A (f (glueTuple A (restrictTuple A x) w)) ∧
                restrictTuple B (f (glueTuple B (restrictTuple B
                  (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B (f (glueTuple A (restrictTuple A x) w))
            then (1 : ℝ) else 0) =
          ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N, ∑ f : Ω,
            (if restrictTuple A (f x) =
                  restrictTuple A (f (glueTuple A (restrictTuple A x) w)) ∧
                restrictTuple B (f (glueTuple B (restrictTuple B
                  (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B (f (glueTuple A (restrictTuple A x) w))
            then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap2, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← uniformAvg_def', ← uniformProb_eq_uniformAvg]
  rw [hswap]
  have hprob :
      ∑ w : (Aᶜ : Finset (Fin k)) → Fin N, ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
          uniformProb (fun f : Ω ↦
            restrictTuple A (f x) = restrictTuple A (f (glueTuple A (restrictTuple A x) w)) ∧
              restrictTuple B (f (glueTuple B (restrictTuple B
                (glueTuple A (restrictTuple A x) w)) u)) =
                restrictTuple B (f (glueTuple A (restrictTuple A x) w))) =
        (∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
          if w = restrictTuple Aᶜ x then (1 : ℝ) else (1 / 2 : ℝ) ^ t) *
        (1 + ((N : ℝ) ^ (k - t) - 1) * (1 / 2 : ℝ) ^ t) := by
    have hcardB : Fintype.card ((Bᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
      simp [Fintype.card_fin, hB]
    have hcardB_pos : 0 < Fintype.card ((Bᶜ : Finset (Fin k)) → Fin N) := by
      rw [hcardB]; exact Nat.pow_pos hN
    calc _ = ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
            (if x = glueTuple A (restrictTuple A x) w then (1 : ℝ) else (1 / 2 : ℝ) ^ t) *
              ∑ u : (Bᶜ : Finset (Fin k)) → Fin N,
                (if glueTuple A (restrictTuple A x) w =
                    glueTuple B (restrictTuple B (glueTuple A (restrictTuple A x) w)) u
                 then (1 : ℝ) else (1 / 2 : ℝ) ^ t) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          exact random_zTest_event_prob hAB hA hB x _ _
      _ = ∑ w : (Aᶜ : Finset (Fin k)) → Fin N,
            (if w = restrictTuple Aᶜ x then (1 : ℝ) else (1 / 2 : ℝ) ^ t) *
              (1 + ((N : ℝ) ^ (k - t) - 1) * (1 / 2 : ℝ) ^ t) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          congr 1
          · simp_rw [eq_glueTuple_iff]
          · have hrew : ∀ u : (Bᶜ : Finset (Fin k)) → Fin N,
                (if glueTuple A (restrictTuple A x) w =
                    glueTuple B (restrictTuple B (glueTuple A (restrictTuple A x) w)) u
                 then (1 : ℝ) else (1 / 2 : ℝ) ^ t) =
                (if u = restrictTuple Bᶜ (glueTuple A (restrictTuple A x) w)
                 then (1 : ℝ) else (1 / 2 : ℝ) ^ t) := fun u ↦ by
              simp_rw [eq_glueTuple_iff]
            simp_rw [hrew, sum_ite_eq_one_else hcardB_pos, hcardB, Nat.cast_pow]
      _ = _ := by rw [← Finset.sum_mul]
  have hcardA : Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
    simp [Fintype.card_fin, hA]
  have hcardA_pos : 0 < Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) := by
    rw [hcardA]; exact Nat.pow_pos hN
  rw [hprob, sum_ite_eq_one_else hcardA_pos, hcardA, Nat.cast_pow]
  field_simp [hNt_pos.ne']

/-- Section 1, Example 2: For any `0 < N` and `2 * t ≤ k`, the expected Z-test acceptance
probability `alphaZ t f` of a uniformly random function `f : [N]^k → {0, 1}^k` equals
`((1 / N ^ (k - t)) + (1 - 1 / N ^ (k - t)) * (1 / 2) ^ t) ^ 2`. -/
theorem example2_random_function_expected_alphaZ {k N t : ℕ}
    (hN : 0 < N) (ht : 2 * t ≤ k) :
    uniformAvg (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ alphaZ t f) =
      ((1 / (N : ℝ) ^ (k - t)) +
        (1 - 1 / (N : ℝ) ^ (k - t)) * (1 / 2 : ℝ) ^ t) ^ 2 := by
  let Ω := (Fin k → Fin N) → (Fin k → Fin 2)
  let val : ℝ :=
    ((1 / (N : ℝ) ^ (k - t)) + (1 - 1 / (N : ℝ) ^ (k - t)) * (1 / 2 : ℝ) ^ t) ^ 2
  have hpairs_pos : (0 : ℝ) < ((disjointPairs k t t).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (disjointPairs_nonempty ht)
  have hX_pos : (0 : ℝ) < (Fintype.card (Fin k → Fin N) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  simp_rw [alphaZ_eq', alphaZTwo_eq, uniformAvg_def']
  rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
  have hinner : ∀ p ∈ disjointPairs k t t,
      (∑ f : Ω, (∑ x : Fin k → Fin N, zTestPassGivenABX p.1 p.2 f x) /
          (Fintype.card (Fin k → Fin N) : ℝ)) / (Fintype.card Ω : ℝ) = val := by
    intro p hp
    obtain ⟨hp1, hp2, hdisj⟩ := mem_disjointPairs'.mp hp
    rw [← Finset.sum_div, div_right_comm, Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ x : Fin k → Fin N,
        (∑ f : Ω, zTestPassGivenABX p.1 p.2 f x) / (Fintype.card Ω : ℝ) = val :=
      fun x ↦ random_zTestPassGivenABX_avg hN hdisj hp1 hp2 x
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ hX_pos.ne']
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hpairs_pos.ne']

/-- Section 1, Example 2 (two-sided bounds): For any `0 < N` and `2 * t ≤ k`, the expected
Z-test acceptance probability of a uniformly random function `f : [N]^k → {0, 1}^k` satisfies
`(1 / 2) ^ (2 * t) ≤ E_f[alphaZ t f] ≤ ((1 / 2) ^ t + 1 / N ^ (k - t)) ^ 2`. -/
theorem example2_random_function_expected_alphaZ_bounds {k N t : ℕ}
    (hN : 0 < N) (ht : 2 * t ≤ k) :
    (1 / 2 : ℝ) ^ (2 * t) ≤
        uniformAvg (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ alphaZ t f) ∧
      uniformAvg (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ alphaZ t f) ≤
        ((1 / 2 : ℝ) ^ t + 1 / (N : ℝ) ^ (k - t)) ^ 2 := by
  rw [example2_random_function_expected_alphaZ hN ht]
  set p : ℝ := 1 / (N : ℝ) ^ (k - t)
  set q : ℝ := (1 / 2 : ℝ) ^ t
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlo : q ≤ p + (1 - p) * q := by nlinarith
  have hhi : p + (1 - p) * q ≤ q + p := by nlinarith
  constructor
  · calc (1 / 2 : ℝ) ^ (2 * t) = q ^ 2 := by rw [mul_comm, pow_mul]
      _ ≤ (p + (1 - p) * q) ^ 2 := pow_le_pow_left₀ hq0 hlo 2
  · exact pow_le_pow_left₀ (by nlinarith) hhi 2

/-- Section 1, Example 2 (strict lower bound for `0 < t`): For `0 < N`, `0 < t`, and `2 * t ≤ k`,
the expected Z-test acceptance probability of a uniformly random function strictly exceeds
`(1 / 2) ^ (2 * t)`. -/
theorem example2_random_function_expected_alphaZ_gt {k N t : ℕ}
    (hN : 0 < N) (ht0 : 0 < t) (ht : 2 * t ≤ k) :
    (1 / 2 : ℝ) ^ (2 * t) <
      uniformAvg (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ alphaZ t f) := by
  rw [example2_random_function_expected_alphaZ hN ht]
  set p : ℝ := 1 / (N : ℝ) ^ (k - t)
  set q : ℝ := (1 / 2 : ℝ) ^ t
  have hp0 : 0 < p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := pow_lt_one₀ (by norm_num) (by norm_num) ht0.ne'
  have hlo : q < p + (1 - p) * q := by nlinarith
  calc (1 / 2 : ℝ) ^ (2 * t) = q ^ 2 := by rw [mul_comm, pow_mul]
    _ < (p + (1 - p) * q) ^ 2 := by nlinarith

private lemma uniformProb_approxEq_le {k : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2) (y₀ : Fin k → Fin 2) :
    uniformProb (fun y : Fin k → Fin 2 ↦ approxEq (lam * (k : ℝ)) y y₀) ≤
      Real.exp (-(1 - 2 * lam) ^ 2 * (k : ℝ) / 4) := by
  classical
  rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
  · have hfilt : (Finset.univ.filter fun y : Fin k → Fin 2 ↦
        approxEq (0 * (k : ℝ)) y y₀) = {y₀} := by
      ext y
      rw [Finset.mem_filter, Finset.mem_singleton, approxEq_iff', zero_mul]
      constructor
      · rintro ⟨_, h⟩
        have hnat : hammingDist y y₀ = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
        exact hammingDist_eq_zero.mp hnat
      · rintro rfl; exact ⟨Finset.mem_univ _, by simp⟩
    rw [uniformProb_eq, hfilt, Finset.card_singleton, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← one_div_pow]
    have hexp4 : Real.exp (1 / 4 : ℝ) < 2 := by
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [← Real.exp_nat_mul]
      have h4 : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 := by norm_num
      rw [h4]
      linarith [Real.exp_one_lt_d9]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hexp4.le
    calc (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 4 : ℝ))) ^ k :=
          pow_le_pow_left₀ (by norm_num) hhalf k
      _ = Real.exp (-(1 - 2 * 0) ^ 2 * (k : ℝ) / 4) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  · let e : (Fin k → Fin 2) ≃ Finset (Fin k) :=
      { toFun := fun y ↦ Finset.univ.filter fun i : Fin k ↦ y i ≠ y₀ i
        invFun := fun J i ↦ if i ∈ J then ⟨1 - (y₀ i).1, by omega⟩ else y₀ i
        left_inv := fun y ↦ funext fun i ↦ by
          dsimp only
          by_cases h : y i = y₀ i
          · have hni : i ∉ Finset.univ.filter (fun j : Fin k ↦ y j ≠ y₀ j) := by
              rw [Finset.mem_filter]; exact fun ⟨_, hn⟩ ↦ hn h
            rw [ite_eq_right_iff.mpr fun hi ↦ absurd hi hni, h]
          · have hi : i ∈ Finset.univ.filter (fun j : Fin k ↦ y j ≠ y₀ j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
            rw [ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
            apply Fin.ext
            have hy := (y i).isLt
            have hy0 := (y₀ i).isLt
            have hne : (y i).1 ≠ (y₀ i).1 := fun heq ↦ h (Fin.ext heq)
            dsimp; omega
        right_inv := fun J ↦ by
          ext i
          rw [Finset.mem_filter]
          by_cases hi : i ∈ J
          · refine ⟨fun _ ↦ hi, fun _ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
            dsimp only
            rw [ite_eq_left_iff.mpr fun hni ↦ absurd hi hni]
            intro heq
            have hv := congrArg Fin.val heq
            dsimp at hv; omega
          · refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun h ↦ absurd h hi⟩
            dsimp only at hne
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hne
            exact absurd rfl hne }
    have hcard_e : ∀ y : Fin k → Fin 2, (e y).card = hammingDist y y₀ := fun y ↦ by
      change (Finset.univ.filter fun i : Fin k ↦ y i ≠ y₀ i).card =
        (Finset.univ.filter fun i : Fin k ↦ y i ≠ y₀ i).card
      congr 1
    let y₁ : Fin k → Fin 1 := fun _ ↦ 0
    have hrho_eq : rhoCorrProb (1 / 2 : ℝ) y₁
        (fun _ J ↦ (J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (Fintype.card (Fin k) : ℝ)) =
        uniformProb (fun y : Fin k → Fin 2 ↦ approxEq (lam * (k : ℝ)) y y₀) := by
      rw [rhoCorrProb_eq, uniformProb_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hterm : ∀ J : Finset (Fin k),
          (∑ x : Fin k → Fin 1,
            if (J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (k : ℝ) then
              rhoCorrWeight (1 / 2 : ℝ) y₁ x J else 0) =
            if (J.card : ℝ) ≤ lam * (k : ℝ) then 1 / (2 : ℝ) ^ k else 0 := fun J ↦ by
        have hcond : ((J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (k : ℝ)) ↔
            ((J.card : ℝ) ≤ lam * (k : ℝ)) := by
          constructor <;> intro h <;> linarith
        by_cases hJ : (J.card : ℝ) ≤ lam * (k : ℝ)
        · have hJ' : (J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (k : ℝ) := hcond.mpr hJ
          simp only [hJ, hJ', ↓reduceIte]
          rw [sum_rhoCorrWeight_x (by decide) (1 / 2 : ℝ) y₁ J]
          have hsub : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
          rw [hsub, Fintype.card_fin, ← pow_add,
            Nat.add_sub_of_le ((Finset.card_le_univ J).trans_eq (Fintype.card_fin k)), one_div_pow]
        · have hJ' : ¬ (J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (k : ℝ) :=
            fun h ↦ hJ (hcond.mp h)
          simp only [hJ, hJ', ↓reduceIte, Finset.sum_const_zero]
      have hsum_eq :
          (∑ J : Finset (Fin k), ∑ x : Fin k → Fin 1,
            if (J.card : ℝ) ≤ (2 * lam) * (1 / 2) * (k : ℝ) then
              rhoCorrWeight (1 / 2 : ℝ) y₁ x J else 0) =
            ∑ J : Finset (Fin k),
              if (J.card : ℝ) ≤ lam * (k : ℝ) then 1 / (2 : ℝ) ^ k else 0 :=
        Finset.sum_congr rfl fun J _ ↦ hterm J
      rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hbij : (Finset.univ.filter fun J : Finset (Fin k) ↦ (J.card : ℝ) ≤ lam * (k : ℝ)).card =
          (Finset.univ.filter fun y : Fin k → Fin 2 ↦ approxEq (lam * (k : ℝ)) y y₀).card := by
        refine Finset.card_bij (fun J _ ↦ e.symm J) ?_ ?_ ?_
        · intro J hJ
          rw [Finset.mem_filter] at hJ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [approxEq_iff', ← hcard_e (e.symm J), e.apply_symm_apply]
          exact hJ.2
        · intro J₁ _ J₂ _ h; exact e.symm.injective h
        · intro y hy
          refine ⟨e y, ?_, e.symm_apply_apply y⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [hcard_e y]
          exact (approxEq_iff' _ _ _).mp hy.2
      rw [hbij, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hrho_eq]
    have hbd := rhoCorrProb_card_le (ι := Fin k) (N := 1) (by decide)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by linarith : (0 : ℝ) < 2 * lam) (by linarith : 2 * lam < 1) y₁
    refine hbd.trans_eq (congrArg Real.exp ?_)
    rw [Fintype.card_fin]; ring

private lemma prod_uniformProb_event_le {D C : Type*}
    [Fintype D] [DecidableEq D] [Fintype C]
    (hD : 0 < Fintype.card D) (hC : 0 < Fintype.card C)
    (A : D → Finset C) {p₀ : ℝ} (hp₀ : ∀ x : D, ((A x).card : ℝ) / (Fintype.card C : ℝ) ≤ p₀)
    (ε : ℝ) :
    uniformProb (fun f : D → C ↦ ε ≤ uniformProb (fun x : D ↦ f x ∈ A x)) ≤
      Real.exp ((Fintype.card D : ℝ) * ((Real.exp 1 - 1) * p₀ - ε)) := by
  classical
  let K : (D → C) → ℕ := fun f ↦ (Finset.univ.filter fun x : D ↦ f x ∈ A x).card
  have hD_pos : (0 : ℝ) < (Fintype.card D : ℝ) := by exact_mod_cast hD
  have hC_pos : (0 : ℝ) < (Fintype.card C : ℝ) := by exact_mod_cast hC
  have hDC_pos : (0 : ℝ) < (Fintype.card (D → C) : ℝ) := by rw [Fintype.card_fun]; positivity
  have hmarkov : uniformProb (fun f : D → C ↦ ε ≤ uniformProb (fun x : D ↦ f x ∈ A x)) *
      Real.exp (ε * (Fintype.card D : ℝ)) ≤
      (∑ f : D → C, Real.exp ((K f : ℝ))) / (Fintype.card (D → C) : ℝ) := by
    rw [uniformProb_eq, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hDC_pos.le
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    split_ifs with hf
    · rw [one_mul, Real.exp_le_exp]
      rw [uniformProb_eq, le_div_iff₀ hD_pos] at hf
      exact hf
    · exact (Real.exp_pos _).le
  have hfact : ∑ f : D → C, Real.exp ((K f : ℝ)) =
      ∏ x : D, ((Fintype.card C : ℝ) + ((A x).card : ℝ) * (Real.exp 1 - 1)) := by
    have hexp : ∀ f : D → C, Real.exp ((K f : ℝ)) =
        ∏ x : D, (if f x ∈ A x then Real.exp 1 else 1) := fun f ↦ by
      have hKf : (K f : ℝ) = ∑ x : D, (if f x ∈ A x then (1 : ℝ) else 0) := by
        simp [K, Finset.sum_boole]
      rw [hKf, Real.exp_sum]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hexp]
    rw [← Fintype.prod_sum (fun x (y : C) ↦ if y ∈ A x then Real.exp 1 else 1)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hc1 : (Finset.univ.filter fun y : C ↦ y ∈ A x).card = (A x).card := by
      congr 1; ext y; simp
    have hc2 : (Finset.univ.filter fun y : C ↦ y ∉ A x).card = Fintype.card C - (A x).card := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C))
        (fun y ↦ y ∈ A x)
      rw [Finset.card_univ, hc1] at htot
      omega
    have hsum : ∑ y : C, (if y ∈ A x then Real.exp 1 else 1) =
        ∑ _y ∈ Finset.univ.filter (fun y : C ↦ y ∈ A x), Real.exp 1 +
        ∑ _y ∈ Finset.univ.filter (fun y : C ↦ y ∉ A x), (1 : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset C) (fun y ↦ y ∈ A x)]
      congr 1
      · refine Finset.sum_congr rfl fun y hy ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hy).2 h
      · refine Finset.sum_congr rfl fun y hy ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hy).2
    rw [hsum, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Finset.card_le_univ _)]
    ring
  have hmgf : (∑ f : D → C, Real.exp ((K f : ℝ))) / (Fintype.card (D → C) : ℝ) ≤
      Real.exp ((Fintype.card D : ℝ) * ((Real.exp 1 - 1) * p₀)) := by
    rw [hfact, Fintype.card_fun, Nat.cast_pow]
    have hden : (Fintype.card C : ℝ) ^ (Fintype.card D) =
        ∏ _x : D, (Fintype.card C : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ]
    rw [hden, ← Finset.prod_div_distrib]
    have hexp1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc ∏ x : D, ((Fintype.card C : ℝ) + ((A x).card : ℝ) * (Real.exp 1 - 1)) /
            (Fintype.card C : ℝ)
        = ∏ x : D, (1 + (((A x).card : ℝ) / (Fintype.card C : ℝ)) * (Real.exp 1 - 1)) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          field_simp [hC_pos.ne']
      _ ≤ ∏ _x : D, Real.exp (p₀ * (Real.exp 1 - 1)) := by
          refine Finset.prod_le_prod₀ (fun x _ ↦ ?_) (fun x _ ↦ ?_)
          · positivity
          · calc 1 + (((A x).card : ℝ) / (Fintype.card C : ℝ)) * (Real.exp 1 - 1)
                ≤ 1 + p₀ * (Real.exp 1 - 1) :=
                  add_le_add_right (mul_le_mul_of_nonneg_right (hp₀ x) hexp1) 1
              _ ≤ Real.exp (p₀ * (Real.exp 1 - 1)) := by
                  linarith [Real.add_one_le_exp (p₀ * (Real.exp 1 - 1))]
      _ = Real.exp ((Fintype.card D : ℝ) * ((Real.exp 1 - 1) * p₀)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          congr 1; ring
  have hcomb := hmarkov.trans hmgf
  rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at hcomb
  refine hcomb.trans_eq (congrArg Real.exp ?_)
  ring

private lemma uniformProb_not {Ω : Type*} [Fintype Ω] (hΩ : 0 < Fintype.card Ω)
    (P : Ω → Prop) :
    uniformProb (fun ω ↦ ¬ P ω) = 1 - uniformProb P := by
  classical
  rw [uniformProb_eq, uniformProb_eq]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) P
  rw [Finset.card_univ] at htot
  have hcast : ((Finset.univ.filter fun ω : Ω ↦ ¬ P ω).card : ℝ) +
      ((Finset.univ.filter P).card : ℝ) = (Fintype.card Ω : ℝ) := by
    exact_mod_cast (by omega : (Finset.univ.filter fun ω : Ω ↦ ¬ P ω).card +
      (Finset.univ.filter P).card = Fintype.card Ω)
  have hpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  field_simp [hpos.ne']
  linarith

private lemma uniformProb_exists_le {Ω G : Type*} [Fintype Ω] [Fintype G]
    (Q : G → Ω → Prop) :
    uniformProb (fun ω ↦ ∃ g : G, Q g ω) ≤ ∑ g : G, uniformProb (fun ω ↦ Q g ω) := by
  classical
  simp_rw [uniformProb_eq]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun ω : Ω ↦ ∃ g : G, Q g ω) ⊆
      Finset.univ.biUnion (fun g : G ↦ Finset.univ.filter (fun ω : Ω ↦ Q g ω)) := by
    intro ω hω
    obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hω).2
    exact Finset.mem_biUnion.mpr
      ⟨g, Finset.mem_univ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

/-- Section 1, Example 2 (random function farness): For any `0 ≤ lam < 1 / 2`, there exist
`c > 0` and `k₀` such that for all `k ≥ k₀`, `N ≥ 2`, and `ε ≥ exp (-c * k)`, a uniformly random
function `f : [N]^k → {0, 1}^k` is `(ε, lam)`-far from every direct product function with
probability at least `1 - exp (-k)`. -/
theorem example2_random_function_far {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1 / 2) :
    ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ N ≥ 2, ∀ ε : ℝ,
      Real.exp (-c * (k : ℝ)) ≤ ε →
        1 - Real.exp (-(k : ℝ)) ≤
          uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
            IsEpsDeltaFar ε lam f) := by
  classical
  let a : ℝ := (1 - 2 * lam) ^ 2 / 4
  have h12 : 0 < 1 - 2 * lam := by linarith
  let c : ℝ := min (a / 2) (1 / 10)
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  let k₀ : ℕ := max 128 (Nat.ceil (3 / (a / 2)) + 1)
  refine ⟨c, hc0, k₀, fun k hk N hN ε hε ↦ ?_⟩
  have hk128 : 128 ≤ k := (le_max_left _ _).trans hk
  have hk_pos : 0 < k := by omega
  have hN_pos : 0 < N := by omega
  have hka : 3 ≤ (a / 2) * (k : ℝ) := by
    have hkceil : 3 / (a / 2) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (by omega) ((le_max_right _ _).trans hk)))
    linarith [(div_le_iff₀ (show (0 : ℝ) < a / 2 by positivity)).mp hkceil]
  let p₀ : ℝ := Real.exp (-a * (k : ℝ))
  have hc_a : c ≤ a / 2 := min_le_left _ _
  have hc_10 : c ≤ 1 / 10 := min_le_right _ _
  have hp₀_ε : 4 * p₀ ≤ ε := by
    have hac : 3 ≤ (a - c) * (k : ℝ) := by
      have : (a / 2) * (k : ℝ) ≤ (a - c) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
      linarith
    have h4 : 4 ≤ Real.exp ((a - c) * (k : ℝ)) := by
      linarith [Real.add_one_le_exp ((a - c) * (k : ℝ))]
    calc 4 * p₀ ≤ Real.exp ((a - c) * (k : ℝ)) * Real.exp (-a * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (-c * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ ε := hε
  have hD_pos : 0 < Fintype.card (Fin k → Fin N) := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos hN_pos
  have hC_pos : 0 < Fintype.card (Fin k → Fin 2) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have hΩ_pos : 0 < Fintype.card ((Fin k → Fin N) → (Fin k → Fin 2)) := by
    rw [Fintype.card_fun]; exact Nat.pow_pos hC_pos
  have hclose_g : ∀ g : Fin k → Fin N → Fin 2,
      uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        IsEpsDeltaClose ε lam f (evalDirectProduct g)) ≤
        Real.exp (-(1 / 2) * ε * (N : ℝ) ^ k) := fun g ↦ by
    let A : (Fin k → Fin N) → Finset (Fin k → Fin 2) := fun x ↦
      Finset.univ.filter fun y : Fin k → Fin 2 ↦ approxEq (lam * (k : ℝ)) y (evalDirectProduct g x)
    have hp₀ : ∀ x : Fin k → Fin N,
        ((A x).card : ℝ) / (Fintype.card (Fin k → Fin 2) : ℝ) ≤ p₀ := fun x ↦ by
      have hsub := uniformProb_approxEq_le hlam0 hlam1 (evalDirectProduct g x)
      rw [uniformProb_eq] at hsub
      have hcard_eq : (A x).card =
          (Finset.univ.filter fun y : Fin k → Fin 2 ↦
            approxEq (lam * (k : ℝ)) y (evalDirectProduct g x)).card := rfl
      rw [hcard_eq]
      exact hsub.trans_eq (congrArg Real.exp (by dsimp only [a]; ring))
    have hle := prod_uniformProb_event_le hD_pos hC_pos A hp₀ ε
    have heqv : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        IsEpsDeltaClose ε lam f (evalDirectProduct g)) =
        (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
          ε ≤ uniformProb (fun x : Fin k → Fin N ↦ f x ∈ A x)) := by
      funext f
      apply propext
      rw [isEpsDeltaClose_iff]
      have hmem : (fun x : Fin k → Fin N ↦ approxEq (lam * (k : ℝ)) (f x) (evalDirectProduct g x)) =
          (fun x : Fin k → Fin N ↦ f x ∈ A x) := by
        funext x; simp [A]
      rw [hmem]
    rw [heqv]
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    have hcardD : (Fintype.card (Fin k → Fin N) : ℝ) = (N : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    rw [hcardD]
    have hexp_sub : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hterm : (Real.exp 1 - 1) * p₀ - ε ≤ -(1 / 2) * ε := by
      have : (Real.exp 1 - 1) * p₀ ≤ 2 * p₀ :=
        mul_le_mul_of_nonneg_right hexp_sub (Real.exp_pos _).le
      linarith
    nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ k by positivity]
  have hfar_eq : uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      IsEpsDeltaFar ε lam f) =
      1 - uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
        ∃ g : Fin k → Fin N → Fin 2, IsEpsDeltaClose ε lam f (evalDirectProduct g)) := by
    have hpred : (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦ IsEpsDeltaFar ε lam f) =
        fun f ↦ ¬ ∃ g : Fin k → Fin N → Fin 2, IsEpsDeltaClose ε lam f (evalDirectProduct g) := by
      funext f; apply propext; rw [isEpsDeltaFar_iff, not_exists]
    rw [hpred, uniformProb_not hΩ_pos]
  have hunion : uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
      ∃ g : Fin k → Fin N → Fin 2, IsEpsDeltaClose ε lam f (evalDirectProduct g)) ≤
      Real.exp (-(k : ℝ)) := by
    calc uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
          ∃ g : Fin k → Fin N → Fin 2, IsEpsDeltaClose ε lam f (evalDirectProduct g))
        ≤ ∑ g : Fin k → Fin N → Fin 2,
            uniformProb (fun f : (Fin k → Fin N) → (Fin k → Fin 2) ↦
              IsEpsDeltaClose ε lam f (evalDirectProduct g)) :=
          uniformProb_exists_le _
      _ ≤ ∑ _g : Fin k → Fin N → Fin 2, Real.exp (-(1 / 2) * ε * (N : ℝ) ^ k) :=
          Finset.sum_le_sum fun g _ ↦ hclose_g g
      _ = (2 : ℝ) ^ (k * N) * Real.exp (-(1 / 2) * ε * (N : ℝ) ^ k) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm N k,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ Real.exp (-(k : ℝ)) := by
          have h2exp : (2 : ℝ) ^ (k * N) = Real.exp (((k * N : ℕ) : ℝ) * Real.log 2) := by
            conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_nat_mul]
          have hlog_lo : (1 / 2 : ℝ) ≤ Real.log 2 - c := by linarith [Real.log_two_gt_d9]
          have hlog_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hk_sq : 8 * (k : ℝ) ≤ (2 : ℝ) ^ k * ε := by
            have hk_r : (128 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk128
            have hhalf_k : (k : ℝ) ^ 2 / 16 ≤ Real.exp ((1 / 2 : ℝ) * (k : ℝ)) := by
              have h1 : (k : ℝ) / 4 + 1 ≤ Real.exp ((k : ℝ) / 4) :=
                Real.add_one_le_exp ((k : ℝ) / 4)
              have hsq : ((k : ℝ) / 4 + 1) ^ 2 ≤ (Real.exp ((k : ℝ) / 4)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h1 2
              have hexp_sq : (Real.exp ((k : ℝ) / 4)) ^ 2 = Real.exp ((1 / 2 : ℝ) * (k : ℝ)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
              nlinarith
            have h2k_exp : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
              conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              rw [← Real.exp_nat_mul]
            have hexp_dom : Real.exp ((1 / 2 : ℝ) * (k : ℝ)) ≤
                Real.exp ((Real.log 2 - c) * (k : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog_lo (Nat.cast_nonneg k))
            calc 8 * (k : ℝ) ≤ (k : ℝ) ^ 2 / 16 := by nlinarith
              _ ≤ Real.exp ((Real.log 2 - c) * (k : ℝ)) := hhalf_k.trans hexp_dom
              _ = (2 : ℝ) ^ k * Real.exp (-c * (k : ℝ)) := by
                  rw [h2k_exp, ← Real.exp_add]; congr 1; ring
              _ ≤ (2 : ℝ) ^ k * ε := mul_le_mul_of_nonneg_left hε (by positivity)
          have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hpow_ge : (N : ℝ) * (2 : ℝ) ^ (k - 1) ≤ (N : ℝ) ^ k := by
            have hN_pow : (N : ℝ) ^ k = (N : ℝ) * (N : ℝ) ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_add, pow_one, mul_comm]
            rw [hN_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hN_r _) (by positivity)
          have h2k_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_add, pow_one, mul_comm]
          have hε_pos : 0 ≤ ε := (Real.exp_pos _).le.trans hε
          have hmain : ((k * N : ℕ) : ℝ) * Real.log 2 + (k : ℝ) ≤ (1 / 2) * ε * (N : ℝ) ^ k := by
            have h1 : ((k * N : ℕ) : ℝ) * Real.log 2 + (k : ℝ) ≤ 2 * (k : ℝ) * (N : ℝ) := by
              rw [Nat.cast_mul]
              have hkN_nn : 0 ≤ (k : ℝ) * (N : ℝ) := by positivity
              have hmul : (k : ℝ) * (N : ℝ) * Real.log 2 ≤ (k : ℝ) * (N : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hlog_hi hkN_nn
              nlinarith
            have h2 : 2 * (k : ℝ) * (N : ℝ) ≤
                (1 / 2) * ε * ((N : ℝ) * (2 : ℝ) ^ (k - 1)) := by
              rw [h2k_split] at hk_sq
              nlinarith
            have h3 : (1 / 2) * ε * ((N : ℝ) * (2 : ℝ) ^ (k - 1)) ≤ (1 / 2) * ε * (N : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
            exact h1.trans (h2.trans h3)
          rw [h2exp, ← Real.exp_add, Real.exp_le_exp]
          linarith
  linarith [hfar_eq, hunion]

/-- Localized direct product construction from Section 1, Example 4:
`f x j = g (x (i x)) j (x j)`. -/
@[expose] def localizedDP {k N M : ℕ}
    (g : Fin N → Fin k → Fin N → Fin M)
    (i : (Fin k → Fin N) → Fin k) (x : Fin k → Fin N) : Fin k → Fin M :=
  fun j ↦ g (x (i x)) j (x j)

/-- Section 1, Example 4: For `0 < k`, `t ≤ k`, `0 < N`, and `g : Fin N → Fin k → Fin N → Fin M`,
averaging `alphaV t (localizedDP g i)` over uniform `i : (Fin k → Fin N) → Fin k` yields
at least `t / k ^ 2`. -/
theorem example4_localized_dp_alphaV_lower {k N M t : ℕ}
    (hk : 0 < k) (ht : t ≤ k) (hN : 0 < N)
    (g : Fin N → Fin k → Fin N → Fin M) :
    (t : ℝ) / (k : ℝ) ^ 2 ≤
      uniformAvg (fun i : (Fin k → Fin N) → Fin k ↦ alphaV t (localizedDP g i)) := by
  classical
  let Ω := (Fin k → Fin N) → Fin k
  let sets := (Finset.univ : Finset (Fin k)).powersetCard t
  have hsets_pos : (0 : ℝ) < (sets.card : ℝ) := by
    have : 0 < sets.card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos ht
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t) := by positivity
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : Nonempty Ω := ⟨fun _ ↦ ⟨0, hk⟩⟩; exact_mod_cast Fintype.card_pos (α := Ω)
  have hpoint : ∀ (A : Finset (Fin k)) (_hA : A.card = t) (r : A → Fin N)
      (w₁ w₂ : (Aᶜ : Finset (Fin k)) → Fin N),
      (t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ) ≤
        ∑ i : Ω,
          if restrictTuple A (localizedDP g i (glueTuple A r w₁)) =
              restrictTuple A (localizedDP g i (glueTuple A r w₂))
          then (1 : ℝ) else 0 := by
    intro A hA r w₁ w₂
    let x := glueTuple A r w₁; let y := glueTuple A r w₂
    have hxyA : ∀ j ∈ A, x j = y j := fun j hj ↦ by
      rw [show x j = r ⟨j, hj⟩ from glueTuple_eq_of_mem A r w₁ hj,
        show y j = r ⟨j, hj⟩ from glueTuple_eq_of_mem A r w₂ hj]
    let goodI := Finset.univ.filter fun i : Ω ↦ i x ∈ A ∧ i y = i x
    have hsub : ∀ i ∈ goodI,
        restrictTuple A (localizedDP g i x) = restrictTuple A (localizedDP g i y) := by
      intro i hi; obtain ⟨hiA, hiy⟩ := (Finset.mem_filter.mp hi).2; funext ⟨j, hj⟩
      change g (x (i x)) j (x j) = g (y (i y)) j (y j)
      rw [show x (i x) = y (i y) by rw [hiy]; exact hxyA (i x) hiA, hxyA j hj]
    have hcard_good : (t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ) ≤ (goodI.card : ℝ) := by
      rw [← le_div_iff₀ hΩ_pos]
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_card : 0 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
      by_cases hxy : x = y
      · let S : Finset (Fin k → Fin N) := {x}
        have hxS : x ∈ S := Finset.mem_singleton_self _
        let P : (S → Fin k) → Prop := fun p ↦ p ⟨x, hxS⟩ ∈ A
        let eP : {p : S → Fin k // P p} ≃ A :=
          { toFun := fun ⟨p, hp⟩ ↦ ⟨p ⟨x, hxS⟩, hp⟩, invFun := fun a ↦ ⟨fun _ ↦ a.1, a.2⟩
            left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun ⟨_, hd⟩ ↦ by
              obtain rfl := Finset.mem_singleton.mp hd; rfl)
            right_inv := fun _ ↦ rfl }
        have hPcard : (Finset.univ.filter P).card = t := by
          rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_coe, hA]
        rw [show goodI = Finset.univ.filter fun i : Ω ↦ P (fun d : S ↦ i d.1) by
            ext i; simp [goodI, P, hxy],
          card_fun_subtype_on hk_card S P, hPcard, Finset.card_singleton, Fintype.card_fin, pow_one]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg t) hkpos
          (by exact_mod_cast (show k ≤ k ^ 2 by nlinarith))
      · let S : Finset (Fin k → Fin N) := {x, y}
        have hxS : x ∈ S := Finset.mem_insert_self _ _
        have hyS : y ∈ S := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        let P : (S → Fin k) → Prop := fun p ↦ p ⟨x, hxS⟩ ∈ A ∧ p ⟨y, hyS⟩ = p ⟨x, hxS⟩
        let eP : {p : S → Fin k // P p} ≃ A :=
          { toFun := fun ⟨p, hp⟩ ↦ ⟨p ⟨x, hxS⟩, hp.1⟩, invFun := fun a ↦ ⟨fun _ ↦ a.1, a.2, rfl⟩
            left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (funext fun ⟨d, hd⟩ ↦ by
              rcases (by simpa [S] using hd : d = x ∨ d = y) with rfl | rfl
              · rfl
              · exact hp.2.symm)
            right_inv := fun _ ↦ rfl }
        have hPcard : (Finset.univ.filter P).card = t := by
          rw [← Fintype.card_subtype, Fintype.card_congr eP, Fintype.card_coe, hA]
        rw [show goodI = Finset.univ.filter fun i : Ω ↦ P (fun d : S ↦ i d.1) from rfl,
          card_fun_subtype_on hk_card S P, hPcard, Finset.card_pair hxy, Fintype.card_fin]
    refine hcard_good.trans (calc (goodI.card : ℝ) = ∑ _i ∈ goodI, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ goodI, if restrictTuple A (localizedDP g i x) =
              restrictTuple A (localizedDP g i y) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun i hi ↦ by
            split_ifs with h
            · exact le_rfl
            · exact (h (hsub i hi)).elim
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ goodI)
            (fun _ _ _ ↦ by split_ifs <;> norm_num))
  have hsum_A : ∀ A ∈ sets,
      ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)) *
        ((t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ)) ≤
      ∑ i : Ω, ((∑ r : A → Fin N,
          ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
              ((Aᶜ : Finset (Fin k)) → Fin N))).filter
            (fun p ↦ restrictTuple A (localizedDP g i (glueTuple A r p.1)) =
              restrictTuple A (localizedDP g i (glueTuple A r p.2)))).card : ℕ) : ℝ) := by
    intro A hA_mem; have hA : A.card = t := (Finset.mem_powersetCard.mp hA_mem).2
    have hrewrite :
        ∑ i : Ω, ((∑ r : A → Fin N,
            ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
                ((Aᶜ : Finset (Fin k)) → Fin N))).filter
              (fun p ↦ restrictTuple A (localizedDP g i (glueTuple A r p.1)) =
                restrictTuple A (localizedDP g i (glueTuple A r p.2)))).card : ℕ) : ℝ) =
        ∑ r : A → Fin N, ∑ w₁ : (Aᶜ : Finset (Fin k)) → Fin N,
          ∑ w₂ : (Aᶜ : Finset (Fin k)) → Fin N, ∑ i : Ω,
            if restrictTuple A (localizedDP g i (glueTuple A r w₁)) =
                restrictTuple A (localizedDP g i (glueTuple A r w₂))
            then (1 : ℝ) else 0 := by
      simp_rw [Nat.cast_sum, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Fintype.sum_prod_type]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrewrite]
    have hcr : Fintype.card (A → Fin N) = N ^ t := by
      rw [Fintype.card_fun, Fintype.card_coe, hA, Fintype.card_fin]
    have hcAc : Fintype.card ((Aᶜ : Finset (Fin k)) → Fin N) = N ^ (k - t) := by
      rw [Fintype.card_fun, Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        Fintype.card_fin, hA]
    calc ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)) *
            ((t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ))
        = ∑ _r : A → Fin N, ∑ _w₁ : (Aᶜ : Finset (Fin k)) → Fin N,
            ∑ _w₂ : (Aᶜ : Finset (Fin k)) → Fin N,
              ((t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ)) := by
          simp_rw [Finset.sum_const, Finset.card_univ, hcAc, hcr, nsmul_eq_mul, Nat.cast_pow]; ring
      _ ≤ _ := Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun w₁ _ ↦
          Finset.sum_le_sum fun w₂ _ ↦ hpoint A hA r w₁ w₂
  rw [uniformAvg_def']; simp_rw [alphaV_eq]
  rw [← Finset.sum_div, div_div, Finset.sum_comm, le_div_iff₀ (mul_pos hsets_pos hΩ_pos)]
  calc (t : ℝ) / (k : ℝ) ^ 2 * ((sets.card : ℝ) * (Fintype.card Ω : ℝ))
      = ∑ _A ∈ sets, ((t : ℝ) / (k : ℝ) ^ 2 * (Fintype.card Ω : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ A ∈ sets, (∑ i : Ω,
          ((∑ r : A → Fin N,
            ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
                ((Aᶜ : Finset (Fin k)) → Fin N))).filter
              (fun p ↦ restrictTuple A (localizedDP g i (glueTuple A r p.1)) =
                restrictTuple A (localizedDP g i (glueTuple A r p.2)))).card : ℕ) : ℝ)) /
          ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)) :=
        Finset.sum_le_sum fun A hA ↦ by
          rw [le_div_iff₀ hden_pos, mul_comm]; exact hsum_A A hA
    _ = ∑ A ∈ sets, ∑ i : Ω,
          ((∑ r : A → Fin N,
            ((Finset.univ : Finset (((Aᶜ : Finset (Fin k)) → Fin N) ×
                ((Aᶜ : Finset (Fin k)) → Fin N))).filter
              (fun p ↦ restrictTuple A (localizedDP g i (glueTuple A r p.1)) =
                restrictTuple A (localizedDP g i (glueTuple A r p.2)))).card : ℕ) : ℝ) /
          ((N : ℝ) ^ t * (N : ℝ) ^ (k - t) * (N : ℝ) ^ (k - t)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _

end Papers.lipics_ccc_2017_29

end
