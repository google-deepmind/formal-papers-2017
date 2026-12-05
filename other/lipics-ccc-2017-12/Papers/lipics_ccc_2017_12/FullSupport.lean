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
public import Papers.lipics_ccc_2017_12.BobEntropy
public import Papers.lipics_ccc_2017_12.Defs
import CslibFrontier.Foundations.Combinatorics.Janson
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blockwise-Density Extraction and the Full Support Lemma

This module formalizes Section 3.2 and Section 3.4 of Göös, Kamath, Pitassi, and Watson (CCC 2017):
* `claim15_density_extraction` (Claim 15): extracting a nonempty `0.9`-blockwise-dense subcube fiber
  from any large subset `A ⊆ [m]^n` while fixing at most `t / (0.1 · log₂ m)` coordinates.
* `claim17_alice_side` (Claim 17): Alice-side second-moment bound showing a random `u`-subset tuple
  hits a `0.9`-dense set `A` with probability at least `1 - 2 m^(-0.01)`.
* `lemma14_fullSupport_of_large`, `fullSupport_on_compl`, and `lemma14_fullSupport` (Lemmas 14 and
  16): the full-support lemma `IND_m^n(A × B) = {0, 1}^n` for `0.9`-dense `A` and `D_∞(B) ≤ m^0.3`,
  both via Claims 17–18 for `n ≥ 2^150` and in sharp form for all `n ≥ 8`, together with the
  boundary counterexample `not_fullSupport_at_one` at `n = m = 1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open Cslib.Communication.Lifting

/-! ### Claim 15: Blockwise-density extraction (Section 3.2) -/

/-- Claim 15 (Blockwise-density extraction): every subset `A ⊆ [m]^n` of size at least
`m^n / 2^t` contains a nonempty fiber `A' ⊆ A` fixed on a coordinate set `I` of size
`|I| ≤ t / (0.1 · log₂ m)` and `0.9`-blockwise-dense on `[n] \ I`. -/
theorem claim15_density_extraction {n m : ℕ} (hm : 2 ≤ m) {A : Finset (Fin n → Fin m)} {t : ℝ}
    (hA : (m : ℝ) ^ n / (2 : ℝ) ^ t ≤ (A.card : ℝ)) :
    ∃ (I : Finset (Fin n)) (α : Fin n → Fin m) (A' : Finset (Fin n → Fin m)),
      A'.Nonempty ∧ A' ⊆ A ∧ (∀ x ∈ A', ∀ i ∈ I, x i = α i) ∧
      IsDense ((m : ℝ) ^ (0.9 : ℝ)) (Finset.univ \ I) A' ∧
      (I.card : ℝ) * (0.1 : ℝ) * Real.logb 2 m ≤ t := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have _ : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hAne : A.Nonempty := by
    refine Finset.card_pos.mp ?_
    exact_mod_cast lt_of_lt_of_le (div_pos (pow_pos hm0 n) (Real.rpow_pos_of_pos two_pos t)) hA
  have hτ : (0 : ℝ) < (m : ℝ) ^ (0.9 : ℝ) := Real.rpow_pos_of_pos hm0 _
  obtain ⟨I, α, -, hA'ne, hA'sub, hA'fix, hA'dense, hcard⟩ :=
    exists_dense_agreeOn hτ Finset.univ hAne
  refine ⟨I, α, agreeOn A I α, hA'ne, hA'sub, hA'fix, hA'dense, ?_⟩
  have hA'le_nat : (agreeOn A I α).card ≤ m ^ Iᶜ.card :=
    card_le_pow_of_fixed fun x hx x' hx' i hi => by rw [hA'fix x hx i hi, hA'fix x' hx' i hi]
  have hI_le : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  have hIc : Iᶜ.card = n - I.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hA'le : ((agreeOn A I α).card : ℝ) ≤ (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ)) := by
    have h1 : ((agreeOn A I α).card : ℝ) ≤ (m : ℝ) ^ (n - I.card) := by
      rw [hIc] at hA'le_nat
      exact_mod_cast hA'le_nat
    rwa [← Real.rpow_natCast, Nat.cast_sub hI_le] at h1
  have hτpow : ((m : ℝ) ^ (0.9 : ℝ)) ^ I.card = (m : ℝ) ^ ((0.9 : ℝ) * (I.card : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
  have hAle : (A.card : ℝ) ≤ (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ) * (0.1 : ℝ)) := by
    calc (A.card : ℝ) ≤ ((agreeOn A I α).card : ℝ) * ((m : ℝ) ^ (0.9 : ℝ)) ^ I.card := hcard
      _ ≤ (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ)) * (m : ℝ) ^ ((0.9 : ℝ) * (I.card : ℝ)) := by
        rw [hτpow]; exact mul_le_mul_of_nonneg_right hA'le (by positivity)
      _ = (m : ℝ) ^ (((n : ℝ) - (I.card : ℝ)) + (0.9 : ℝ) * (I.card : ℝ)) := by
        rw [← Real.rpow_add hm0]
      _ = (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ) * (0.1 : ℝ)) := by congr 1; ring
  have hpow_le : (m : ℝ) ^ ((I.card : ℝ) * (0.1 : ℝ)) ≤ (2 : ℝ) ^ t := by
    have h1 : (m : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ t ≤
        (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ) * (0.1 : ℝ)) := by
      have hn' : (m : ℝ) ^ n = (m : ℝ) ^ (n : ℝ) := (Real.rpow_natCast (m : ℝ) n).symm
      rw [← hn']
      exact hA.trans hAle
    have h2 : (m : ℝ) ^ (n : ℝ) ≤
        (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ) * (0.1 : ℝ)) * (2 : ℝ) ^ t :=
      (div_le_iff₀ (Real.rpow_pos_of_pos two_pos t)).mp h1
    have h3 : (m : ℝ) ^ (n : ℝ) =
        (m : ℝ) ^ ((n : ℝ) - (I.card : ℝ) * (0.1 : ℝ)) * (m : ℝ) ^ ((I.card : ℝ) * (0.1 : ℝ)) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    rw [h3] at h2
    exact le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos hm0 _)
  have hlog := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos hm0 _) hpow_le
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hm0, Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)]
    at hlog

/-! ### Claim 17: Alice-side second moment bound (Section 3.4) -/

private theorem finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) :=
            Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ _y ∈ s, (f x) ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul]
      have : ∑ x ∈ s, 2 * f x = 2 * ∑ x ∈ s, f x := (Finset.mul_sum s f 2).symm
      rw [this]; ring
    rw [h2]; ring
  linarith

private theorem card_powersetCard_filter_mem {m u : ℕ} (hu : 1 ≤ u) (a : Fin m) :
    ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter fun S => a ∈ S).card =
      (m - 1).choose (u - 1) := by
  have hbij : ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
      fun S => a ∈ S).card =
      (Finset.powersetCard (u - 1) ((Finset.univ : Finset (Fin m)).erase a)).card := by
    refine Finset.card_nbij' (fun S => S.erase a) (fun T => insert a T) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
        mem_coe] at hS ⊢
      refine ⟨Finset.erase_subset_erase a (subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1]
    · intro T hT
      simp only [mem_coe, mem_powersetCard, coe_filter, subset_univ, true_and,
        Set.mem_ofPred_eq] at hT ⊢
      have haT : a ∉ T := fun h => (Finset.notMem_erase a Finset.univ) (hT.1 h)
      refine ⟨?_, Finset.mem_insert_self a T⟩
      rw [Finset.card_insert_of_notMem haT, hT.2]
      omega
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS
      exact Finset.insert_erase hS.2
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      have haT : a ∉ T := fun h => (Finset.notMem_erase a Finset.univ) (hT.1 h)
      exact Finset.erase_insert haT
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

private theorem card_powersetCard_filter_mem_pair {m u : ℕ} (hu : 2 ≤ u) {a b : Fin m}
    (hab : a ≠ b) :
    ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
      fun S => a ∈ S ∧ b ∈ S).card = (m - 2).choose (u - 2) := by
  have hbij : ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
      fun S => a ∈ S ∧ b ∈ S).card =
      (Finset.powersetCard (u - 2) (((Finset.univ : Finset (Fin m)).erase a).erase b)).card := by
    refine Finset.card_nbij' (fun S => (S.erase a).erase b) (fun T => insert a (insert b T))
      ?_ ?_ ?_ ?_
    · intro S hS
      simp only [coe_filter, mem_powersetCard, subset_univ, true_and, Set.mem_ofPred_eq,
        mem_coe] at hS ⊢
      refine ⟨Finset.erase_subset_erase b (Finset.erase_subset_erase a (subset_univ S)), ?_⟩
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS.2.2⟩
      rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem hS.2.1, hS.1]
      omega
    · intro T hT
      simp only [mem_coe, mem_powersetCard, coe_filter, subset_univ, true_and,
        Set.mem_ofPred_eq] at hT ⊢
      have hbT : b ∉ T := fun h => (Finset.notMem_erase b _) (hT.1 h)
      have haT : a ∉ T := fun h =>
        (Finset.notMem_erase a Finset.univ) (Finset.erase_subset b _ (hT.1 h))
      have ha_ins : a ∉ insert b T := by simp [hab, haT]
      refine ⟨?_, Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b T)⟩
      rw [Finset.card_insert_of_notMem ha_ins, Finset.card_insert_of_notMem hbT, hT.2]
      omega
    · intro S hS
      simp only [coe_filter, Set.mem_ofPred_eq] at hS
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hS.2.2⟩
      dsimp only
      rw [Finset.insert_erase hb', Finset.insert_erase hS.2.1]
    · intro T hT
      simp only [mem_coe, mem_powersetCard] at hT
      have hbT : b ∉ T := fun h => (Finset.notMem_erase b _) (hT.1 h)
      have haT : a ∉ T := fun h =>
        (Finset.notMem_erase a Finset.univ) (Finset.erase_subset b _ (hT.1 h))
      have ha_ins : a ∉ insert b T := by simp [hab, haT]
      dsimp only
      rw [Finset.erase_insert ha_ins, Finset.erase_insert hbT]
  have hcard_er : (((Finset.univ : Finset (Fin m)).erase a).erase b).card = m - 2 := by
    have hb : b ∈ (Finset.univ : Finset (Fin m)).erase a :=
      Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [hbij, Finset.card_powersetCard, hcard_er]

private theorem ratio_powersetCard_mem {m u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m) (a : Fin m) :
    (((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter fun S => a ∈ S).card : ℝ) /
      ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) = (u : ℝ) / (m : ℝ) := by
  rw [card_powersetCard_filter_mem hu1 a, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  have hm1 : 1 ≤ m := hu1.trans hu2
  have hchoose_pos : (0 : ℝ) < (m.choose u : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hu2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [div_eq_div_iff hchoose_pos.ne' hm_pos.ne']
  have hnat : m * (m - 1).choose (u - 1) = u * m.choose u := by
    have h := Nat.add_one_mul_choose_eq (m - 1) (u - 1)
    have hm' : m - 1 + 1 = m := by omega
    have hu' : u - 1 + 1 = u := by omega
    rw [hm', hu'] at h
    linarith
  have hreal : (m : ℝ) * ((m - 1).choose (u - 1) : ℝ) = (u : ℝ) * (m.choose u : ℝ) := by
    exact_mod_cast hnat
  linarith

private theorem ratio_powersetCard_mem_pair {m u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m) (hm : 2 ≤ m)
    {a b : Fin m} (hab : a ≠ b) :
    (((Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
      fun S => a ∈ S ∧ b ∈ S).card : ℝ) /
      ((Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) =
      ((u : ℝ) / (m : ℝ)) * (((u : ℝ) - 1) / ((m : ℝ) - 1)) := by
  by_cases hu : u = 1
  · subst hu
    have hempty : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin m))).filter
        fun S => a ∈ S ∧ b ∈ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hmem
      have hcard := (Finset.mem_powersetCard.mp hS).2
      have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact hmem.1; exact hmem.2]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hab, hcard] at hle
      omega
    rw [hempty, Finset.card_empty]
    simp
  · have hu2' : 2 ≤ u := by omega
    rw [card_powersetCard_filter_mem_pair hu2' hab, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
    have hchoose_pos : (0 : ℝ) < (m.choose u : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hu2)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hnat1 : m * (m - 1).choose (u - 1) = u * m.choose u := by
      have h := Nat.add_one_mul_choose_eq (m - 1) (u - 1)
      have hm' : m - 1 + 1 = m := by omega
      have hu' : u - 1 + 1 = u := by omega
      rw [hm', hu'] at h
      linarith
    have hnat2 : (m - 1) * (m - 2).choose (u - 2) = (u - 1) * (m - 1).choose (u - 1) := by
      have h := Nat.add_one_mul_choose_eq (m - 2) (u - 2)
      have hm' : m - 2 + 1 = m - 1 := by omega
      have hu' : u - 2 + 1 = u - 1 := by omega
      rw [hm', hu'] at h
      linarith
    have hnat : m * (m - 1) * (m - 2).choose (u - 2) = u * (u - 1) * m.choose u := by
      calc m * (m - 1) * (m - 2).choose (u - 2)
          = m * ((m - 1) * (m - 2).choose (u - 2)) := by ring
        _ = m * ((u - 1) * (m - 1).choose (u - 1)) := by rw [hnat2]
        _ = (u - 1) * (m * (m - 1).choose (u - 1)) := by ring
        _ = (u - 1) * (u * m.choose u) := by rw [hnat1]
        _ = u * (u - 1) * m.choose u := by ring
    have hreal : (m : ℝ) * ((m : ℝ) - 1) * ((m - 2).choose (u - 2) : ℝ) =
        (u : ℝ) * ((u : ℝ) - 1) * (m.choose u : ℝ) := by
      have hm1 : (1 : ℕ) ≤ m := by omega
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      have hcastu : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by rw [Nat.cast_sub hu1, Nat.cast_one]
      rw [← hcast, ← hcastu]
      exact_mod_cast hnat
    field_simp [hchoose_pos.ne', hm_pos.ne', hm1_pos.ne']
    linarith

private theorem nat_choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
        linarith [Nat.add_one_mul_choose_eq n k]
      have h2 : (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := by
        calc (n + 1).choose (k + 1) ≤ (k + 1) * (n + 1).choose (k + 1) :=
              Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
          _ = (n + 1) * n.choose k := h1.symm
      calc (n + 1).choose (k + 1) ≤ (n + 1) * n.choose k := h2
        _ ≤ (n + 1) * n ^ k := Nat.mul_le_mul_left _ (ih k)
        _ ≤ (n + 1) * (n + 1) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) k)
        _ = (n + 1) ^ (k + 1) := by rw [pow_succ']

private theorem sum_pow_card_nonempty_subsets_le {n : ℕ} {r q : ℝ} (hr : 0 ≤ r)
    (hnr : (n : ℝ) * r ≤ q) (hq : q < 1 / 2) :
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, r ^ I.card ≤ 2 * q := by
  have hq0 : 0 ≤ q := le_trans (mul_nonneg (Nat.cast_nonneg n) hr) hnr
  have hsplit : ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, r ^ I.card =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * r ^ k := by
    have hmap : ∀ I ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        I.card ∈ Finset.Icc 1 n := by
      intro I hI
      rw [Finset.mem_Icc]
      have hne : I ≠ ∅ := (Finset.mem_erase.mp hI).1
      exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        by simpa using Finset.card_le_univ I⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hfilt : ((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun I => I.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext I
      simp only [mem_filter, mem_erase, mem_powerset, subset_univ, and_true, mem_powersetCard,
        true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨fun hemp => by rw [hemp, card_empty] at h; omega, h⟩
    rw [Finset.sum_congr rfl fun I hI => by rw [(Finset.mem_filter.mp hI).2], Finset.sum_const,
      hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsplit]
  have h1 : ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * r ^ k ≤
      ∑ k ∈ Finset.Icc 1 n, q ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hch : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast nat_choose_le_pow n k
    calc (n.choose k : ℝ) * r ^ k ≤ (n : ℝ) ^ k * r ^ k :=
          mul_le_mul_of_nonneg_right hch (pow_nonneg hr k)
      _ = ((n : ℝ) * r) ^ k := (mul_pow _ _ _).symm
      _ ≤ q ^ k := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hr) hnr k
  have hgeom : ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ 2 * q := by
    have hsum : (1 - q) * ∑ k ∈ Finset.Icc 1 n, q ^ k ≤ q := by
      have hshift : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext k; simp only [mem_Icc, mem_image, mem_range]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hshift, Finset.sum_image (by intro a _ b _ h; dsimp only at h; omega)]
      have hmul : ∑ x ∈ Finset.range n, q ^ (x + 1) = q * ∑ x ∈ Finset.range n, q ^ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by rw [pow_succ']
      rw [hmul, ← mul_assoc, mul_comm (1 - q) q, mul_assoc]
      have hgeo := geom_sum_mul_neg q n
      have hgeo' : (1 - q) * ∑ x ∈ Finset.range n, q ^ x = 1 - q ^ n := by linarith
      rw [hgeo']
      have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
      nlinarith
    have _ : (1 / 2 : ℝ) < 1 - q := by linarith
    nlinarith
  exact h1.trans hgeom

/-- Claim 17 (Alice side): for a `0.9`-blockwise-dense set `A ⊆ [m]^n` with `m ≥ n^4` and
`m^0.36 ≤ u ≤ m`, a uniformly random tuple `U ∈ (powersetCard u [m])^n` contains some `x ∈ A`
with probability at least `1 - 2 m^(-0.01)`. -/
theorem claim17_alice_side {n m u : ℕ} (hn : 1 ≤ n) (hm : n ^ 4 ≤ m)
    (hu1 : (m : ℝ) ^ (0.36 : ℝ) ≤ (u : ℝ)) (hu2 : u ≤ m)
    {A : Finset (Fin n → Fin m)} (hA : IsBlockwiseDense (0.9 : ℝ) A) :
    1 - 2 * (m : ℝ) ^ (-0.01 : ℝ) ≤
      (((Fintype.piFinset fun _ : Fin n =>
          Finset.powersetCard u (Finset.univ : Finset (Fin m))).filter
          fun U => ∃ x ∈ A, ∀ i, x i ∈ U i).card : ℝ) /
      ((Fintype.piFinset fun _ : Fin n =>
          Finset.powersetCard u (Finset.univ : Finset (Fin m))).card : ℝ) := by
  classical
  set P : Finset (Finset (Fin m)) := Finset.powersetCard u (Finset.univ : Finset (Fin m))
  set Ω : Finset (Fin n → Finset (Fin m)) := Fintype.piFinset fun _ : Fin n => P
  set Ω₁ := Ω.filter fun U => ∃ x ∈ A, ∀ i, x i ∈ U i
  by_cases htriv : 1 ≤ 2 * (m : ℝ) ^ (-0.01 : ℝ)
  · exact le_trans (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  push Not at htriv
  have hm1 : 1 ≤ m := le_trans (by have := Nat.one_le_pow 4 n hn; exact this) hm
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm_eq : m = 1 := by omega
    subst hm_eq
    norm_num at htriv
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hu1_nat : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
    have : (1 : ℝ) ≤ (u : ℝ) := h1.trans hu1
    exact_mod_cast this
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
  have hΩ_card : (Ω.card : ℝ) = (P.card : ℝ) ^ n := by
    simp only [Ω, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by rw [hΩ_card]; positivity
  set δ : ℝ := ((u : ℝ) / (m : ℝ)) ^ n
  have hδ_pos : 0 < δ := by positivity
  have hPpow : (P.card : ℝ) ^ n = ∏ _i : Fin n, (P.card : ℝ) := by simp
  have hprob1 : ∀ x : Fin n → Fin m,
      ((Ω.filter fun U => ∀ i, x i ∈ U i).card : ℝ) / (Ω.card : ℝ) = δ := by
    intro x
    have hfilt : Ω.filter (fun U => ∀ i, x i ∈ U i) =
        Fintype.piFinset fun i : Fin n => P.filter fun S => x i ∈ S := by
      ext U
      simp only [Ω, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    rw [hfilt, Fintype.card_piFinset, hΩ_card, Nat.cast_prod, hPpow, ← Finset.prod_div_distrib]
    have : ∀ i : Fin n, ((P.filter fun S => x i ∈ S).card : ℝ) / (P.card : ℝ) =
        (u : ℝ) / (m : ℝ) := fun i => ratio_powersetCard_mem hu1_nat hu2 (x i)
    simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin, δ, div_pow]
  have hprob2 : ∀ x₁ x₂ : Fin n → Fin m,
      let I := Finset.univ.filter fun i : Fin n => x₁ i = x₂ i
      ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ) =
        δ * (((u : ℝ) - 1) / ((m : ℝ) - 1)) ^ (n - I.card) := by
    intro x₁ x₂
    dsimp only
    set I := Finset.univ.filter fun i : Fin n => x₁ i = x₂ i
    have hfilt : Ω.filter (fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)) =
        Fintype.piFinset fun i : Fin n => P.filter fun S => x₁ i ∈ S ∧ x₂ i ∈ S := by
      ext U
      simp only [Ω, mem_filter, Fintype.mem_piFinset]
      exact ⟨fun ⟨h1, h2, h3⟩ i => ⟨h1 i, h2 i, h3 i⟩,
        fun h => ⟨fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2⟩⟩
    rw [hfilt, Fintype.card_piFinset, hΩ_card, Nat.cast_prod, hPpow, ← Finset.prod_div_distrib]
    have hterm : ∀ i : Fin n,
        ((P.filter fun S => x₁ i ∈ S ∧ x₂ i ∈ S).card : ℝ) / (P.card : ℝ) =
          ((u : ℝ) / (m : ℝ)) * (if i ∈ I then 1 else ((u : ℝ) - 1) / ((m : ℝ) - 1)) := by
      intro i
      by_cases hi : i ∈ I
      · have heq : x₁ i = x₂ i := (Finset.mem_filter.mp hi).2
        simp only [hi, ite_true, mul_one, heq, and_self]
        exact ratio_powersetCard_mem hu1_nat hu2 (x₂ i)
      · have hne : x₁ i ≠ x₂ i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        simp only [hi, ite_false]
        exact ratio_powersetCard_mem_pair hu1_nat hu2 hm2 hne
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hcard_c : (Finset.univ.filter fun i : Fin n => i ∉ I).card = n - I.card := by
      have : Finset.univ.filter (fun i : Fin n => i ∉ I) = Iᶜ := by ext i; simp
      rw [this, Finset.card_compl, Fintype.card_fin]
    rw [hcard_c]
  set s : (Fin n → Finset (Fin m)) → ℝ := fun U =>
    ((A.filter fun x => ∀ i, x i ∈ U i).card : ℝ)
  set E1 : ℝ := (∑ U ∈ Ω, s U) / (Ω.card : ℝ)
  set E2 : ℝ := (∑ U ∈ Ω, (s U) ^ 2) / (Ω.card : ℝ)
  have hE1 : E1 = (A.card : ℝ) * δ := by
    have hsum : ∑ U ∈ Ω, s U = ∑ x ∈ A, ((Ω.filter fun U => ∀ i, x i ∈ U i).card : ℝ) := by
      simp only [s, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm
    rw [show E1 = (∑ U ∈ Ω, s U) / (Ω.card : ℝ) from rfl, hsum, Finset.sum_div]
    rw [Finset.sum_congr rfl fun x _ => hprob1 x, Finset.sum_const, nsmul_eq_mul]
  have hE1_pos : 0 < E1 := by
    rw [hE1]
    exact mul_pos (Nat.cast_pos.mpr hA.1.card_pos) hδ_pos
  have hCS : E1 ^ 2 ≤ ((Ω₁.card : ℝ) / (Ω.card : ℝ)) * E2 := by
    have hsum_eq : ∑ U ∈ Ω, s U = ∑ U ∈ Ω₁, s U := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun U hU hU1 => ?_).symm
      have hno : ¬ ∃ x ∈ A, ∀ i, x i ∈ U i := fun h => hU1 (Finset.mem_filter.mpr ⟨hU, h⟩)
      have hemp : A.filter (fun x => ∀ i, x i ∈ U i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx hxi; exact hno ⟨x, hx, hxi⟩
      simp [s, hemp]
    have hsq := finset_sq_sum_le_card_mul_sum_sq Ω₁ s
    have hle_sum : ∑ U ∈ Ω₁, (s U) ^ 2 ≤ ∑ U ∈ Ω, (s U) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have h1 : (∑ U ∈ Ω, s U) ^ 2 ≤ (Ω₁.card : ℝ) * ∑ U ∈ Ω, (s U) ^ 2 := by
      rw [hsum_eq]
      exact hsq.trans (mul_le_mul_of_nonneg_left hle_sum (Nat.cast_nonneg _))
    change ((∑ U ∈ Ω, s U) / (Ω.card : ℝ)) ^ 2 ≤
      ((Ω₁.card : ℝ) / (Ω.card : ℝ)) * ((∑ U ∈ Ω, (s U) ^ 2) / (Ω.card : ℝ))
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hE2_eq : E2 = ∑ x₁ ∈ A, ∑ x₂ ∈ A,
      ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ) := by
    have hsq : ∀ U ∈ Ω, (s U) ^ 2 = ∑ x₁ ∈ A, ∑ x₂ ∈ A,
        if (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i) then (1 : ℝ) else 0 := by
      intro U _
      simp only [s, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      by_cases h1 : ∀ i, x₁ i ∈ U i <;> by_cases h2 : ∀ i, x₂ i ∈ U i <;> simp [h1, h2]
    have hsum : ∑ U ∈ Ω, (s U) ^ 2 = ∑ x₁ ∈ A, ∑ x₂ ∈ A,
        ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) := by
      rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.card_filter]
      simp
    change (∑ U ∈ Ω, (s U) ^ 2) / (Ω.card : ℝ) = _
    rw [hsum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_div _ _ _
  have hratio_le : ((u : ℝ) - 1) / ((m : ℝ) - 1) ≤ (u : ℝ) / (m : ℝ) := by
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    rw [div_le_div_iff₀ hm1_pos hm0]
    have hum : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hu2
    nlinarith
  have hratio_nonneg : 0 ≤ ((u : ℝ) - 1) / ((m : ℝ) - 1) := by
    have hu1' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1_nat
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact div_nonneg (by linarith) hm1_pos.le
  have hpair_le : ∀ x₁ x₂ : Fin n → Fin m,
      let I := Finset.univ.filter fun i : Fin n => x₁ i = x₂ i
      ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ) ≤
        δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^ I.card := by
    intro x₁ x₂
    dsimp only
    set I := Finset.univ.filter fun i : Fin n => x₁ i = x₂ i
    rw [hprob2 x₁ x₂]
    have h1 : (((u : ℝ) - 1) / ((m : ℝ) - 1)) ^ (n - I.card) ≤
        ((u : ℝ) / (m : ℝ)) ^ (n - I.card) :=
      pow_le_pow_left₀ hratio_nonneg hratio_le _
    have hI_le : I.card ≤ n := by simpa using Finset.card_le_univ I
    have h2 : ((u : ℝ) / (m : ℝ)) ^ (n - I.card) =
        δ * ((m : ℝ) / (u : ℝ)) ^ I.card := by
      have _ : (0 : ℝ) < (u : ℝ) := by positivity
      have hmul : ((u : ℝ) / (m : ℝ)) ^ (n - I.card) * ((u : ℝ) / (m : ℝ)) ^ I.card = δ := by
        rw [← pow_add, Nat.sub_add_cancel hI_le]
      have hinv : ((u : ℝ) / (m : ℝ)) ^ I.card * ((m : ℝ) / (u : ℝ)) ^ I.card = 1 := by
        rw [← mul_pow]; field_simp; exact one_pow _
      calc ((u : ℝ) / (m : ℝ)) ^ (n - I.card)
          = ((u : ℝ) / (m : ℝ)) ^ (n - I.card) *
              (((u : ℝ) / (m : ℝ)) ^ I.card * ((m : ℝ) / (u : ℝ)) ^ I.card) := by rw [hinv, mul_one]
        _ = (((u : ℝ) / (m : ℝ)) ^ (n - I.card) * ((u : ℝ) / (m : ℝ)) ^ I.card) *
              ((m : ℝ) / (u : ℝ)) ^ I.card := by ring
        _ = δ * ((m : ℝ) / (u : ℝ)) ^ I.card := by rw [hmul]
    have hmu : (m : ℝ) / (u : ℝ) ≤ (m : ℝ) ^ (0.64 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ = (m : ℝ) ^ ((0.64 : ℝ) + (0.36 : ℝ)) := by norm_num
        _ = (m : ℝ) ^ (0.64 : ℝ) * (m : ℝ) ^ (0.36 : ℝ) := Real.rpow_add hm0 _ _
        _ ≤ (m : ℝ) ^ (0.64 : ℝ) * (u : ℝ) :=
            mul_le_mul_of_nonneg_left hu1 (Real.rpow_nonneg hm0.le _)
    calc δ * (((u : ℝ) - 1) / ((m : ℝ) - 1)) ^ (n - I.card)
        ≤ δ * ((u : ℝ) / (m : ℝ)) ^ (n - I.card) := mul_le_mul_of_nonneg_left h1 hδ_pos.le
      _ = δ ^ 2 * ((m : ℝ) / (u : ℝ)) ^ I.card := by rw [h2]; ring
      _ ≤ δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^ I.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmu _) (sq_nonneg δ)
  set ε : ℝ := 2 * (m : ℝ) ^ (-0.01 : ℝ)
  have hE2_le : E2 ≤ E1 ^ 2 * (1 + ε) := by
    rw [hE2_eq]
    have hinner : ∀ x₁ ∈ A, ∑ x₂ ∈ A,
        ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ) ≤
        (A.card : ℝ) * δ ^ 2 * (1 + ε) := by
      intro x₁ _
      have h1 : ∑ x₂ ∈ A,
          ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ) ≤
          ∑ x₂ ∈ A, δ ^ 2 *
            ((m : ℝ) ^ (0.64 : ℝ)) ^ (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i).card :=
        Finset.sum_le_sum fun x₂ _ => hpair_le x₁ x₂
      refine h1.trans ?_
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x₂ => Finset.univ.filter fun i : Fin n => x₁ i = x₂ i)
        (t := (Finset.univ : Finset (Fin n)).powerset)
        (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset Finset.univ)]
      have hzero : ∑ x₂ ∈ A with (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i) = ∅,
          δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^
            (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i).card ≤ (A.card : ℝ) * δ ^ 2 := by
        have hzero_term : ∀ x₂ ∈ A.filter (fun x₂ =>
            (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i) = ∅),
            δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^
              (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i).card = δ ^ 2 := by
          intro x₂ hx₂
          rw [(Finset.mem_filter.mp hx₂).2]
          simp
        rw [Finset.sum_congr rfl hzero_term, Finset.sum_const, nsmul_eq_mul]
        have hle : ((A.filter fun x₂ => (Finset.univ.filter fun i => x₁ i = x₂ i) = ∅).card : ℝ) ≤
            (A.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg δ)
      have hnonempty : ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          ∑ x₂ ∈ A with (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i) = I,
          δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^
            (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i).card ≤
          (A.card : ℝ) * δ ^ 2 * ε := by
        have hterm_I : ∀ I ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
            ∑ x₂ ∈ A with (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i) = I,
              δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^
                (Finset.univ.filter fun i : Fin n => x₁ i = x₂ i).card ≤
              (A.card : ℝ) * δ ^ 2 * ((m : ℝ) ^ (-0.26 : ℝ)) ^ I.card := by
          intro I hI
          have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
          rw [Finset.sum_congr rfl fun x₂ hx₂ => by rw [(Finset.mem_filter.mp hx₂).2],
            Finset.sum_const, nsmul_eq_mul]
          have hsub : A.filter (fun x₂ => (Finset.univ.filter fun i => x₁ i = x₂ i) = I) ⊆
              A.filter (fun x₂ => ∀ i ∈ I, x₂ i = x₁ i) := by
            intro x₂ hx₂
            obtain ⟨hx₂A, hIeq⟩ := Finset.mem_filter.mp hx₂
            refine Finset.mem_filter.mpr ⟨hx₂A, fun i hi => ?_⟩
            rw [← hIeq] at hi
            exact (Finset.mem_filter.mp hi).2.symm
          have hcard_le : ((A.filter fun x₂ =>
              (Finset.univ.filter fun i => x₁ i = x₂ i) = I).card : ℝ) ≤
              ((A.filter fun x₂ => ∀ i ∈ I, x₂ i = x₁ i).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hdense := hA.2 I (Finset.subset_univ I) hIne x₁
          have hpow_mul : ((m : ℝ) ^ (0.64 : ℝ)) ^ I.card =
              ((m : ℝ) ^ (0.9 : ℝ)) ^ I.card * ((m : ℝ) ^ (-0.26 : ℝ)) ^ I.card := by
            rw [← mul_pow, ← Real.rpow_add hm0]; norm_num
          calc ((A.filter fun x₂ =>
                (Finset.univ.filter fun i => x₁ i = x₂ i) = I).card : ℝ) *
                (δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^ I.card)
              ≤ ((A.filter fun x₂ => ∀ i ∈ I, x₂ i = x₁ i).card : ℝ) *
                  (δ ^ 2 * ((m : ℝ) ^ (0.64 : ℝ)) ^ I.card) :=
                mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (((A.filter fun x₂ => ∀ i ∈ I, x₂ i = x₁ i).card : ℝ) *
                  ((m : ℝ) ^ (0.9 : ℝ)) ^ I.card) *
                  (δ ^ 2 * ((m : ℝ) ^ (-0.26 : ℝ)) ^ I.card) := by rw [hpow_mul]; ring
            _ ≤ (A.card : ℝ) * (δ ^ 2 * ((m : ℝ) ^ (-0.26 : ℝ)) ^ I.card) :=
                mul_le_mul_of_nonneg_right hdense (by positivity)
            _ = (A.card : ℝ) * δ ^ 2 * ((m : ℝ) ^ (-0.26 : ℝ)) ^ I.card := by ring
        refine (Finset.sum_le_sum hterm_I).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnr : (n : ℝ) * (m : ℝ) ^ (-0.26 : ℝ) ≤ (m : ℝ) ^ (-0.01 : ℝ) := by
          have hn_le : (n : ℝ) ≤ (m : ℝ) ^ (0.25 : ℝ) := by
            have h4 : (n : ℝ) ^ (4 : ℝ) ≤ (m : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact_mod_cast hm
            calc (n : ℝ) = ((n : ℝ) ^ (4 : ℝ)) ^ (0.25 : ℝ) := by
                  rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
              _ ≤ (m : ℝ) ^ (0.25 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
          calc (n : ℝ) * (m : ℝ) ^ (-0.26 : ℝ)
              ≤ (m : ℝ) ^ (0.25 : ℝ) * (m : ℝ) ^ (-0.26 : ℝ) :=
                mul_le_mul_of_nonneg_right hn_le (by positivity)
            _ = (m : ℝ) ^ (-0.01 : ℝ) := by rw [← Real.rpow_add hm0]; norm_num
        have hlt_half : (m : ℝ) ^ (-0.01 : ℝ) < 1 / 2 := by
          have h2m : 2 * (m : ℝ) ^ (-0.01 : ℝ) < 1 := htriv
          linarith
        exact sum_pow_card_nonempty_subsets_le (by positivity) hnr hlt_half
      linarith
    calc ∑ x₁ ∈ A, ∑ x₂ ∈ A,
          ((Ω.filter fun U => (∀ i, x₁ i ∈ U i) ∧ (∀ i, x₂ i ∈ U i)).card : ℝ) / (Ω.card : ℝ)
        ≤ ∑ _x₁ ∈ A, (A.card : ℝ) * δ ^ 2 * (1 + ε) := Finset.sum_le_sum hinner
      _ = E1 ^ 2 * (1 + ε) := by rw [Finset.sum_const, nsmul_eq_mul, hE1]; ring
  have hE2_pos : 0 < E2 := by
    have hle1 : ((Ω₁.card : ℝ) / (Ω.card : ℝ)) ≤ 1 := by
      rw [div_le_one hΩ_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hE2_ge : E1 ^ 2 ≤ E2 := by
      have hnonneg : 0 ≤ E2 :=
        div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hΩ_pos.le
      nlinarith
    nlinarith [sq_pos_of_pos hE1_pos]
  have h1 : (1 - ε) * E2 ≤ ((Ω₁.card : ℝ) / (Ω.card : ℝ)) * E2 := by
    have h1m : 0 ≤ 1 - ε := by linarith
    calc (1 - ε) * E2 ≤ (1 - ε) * (E1 ^ 2 * (1 + ε)) := mul_le_mul_of_nonneg_left hE2_le h1m
      _ = (1 - ε ^ 2) * E1 ^ 2 := by ring
      _ ≤ 1 * E1 ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) (sq_nonneg E1)
      _ = E1 ^ 2 := one_mul _
      _ ≤ ((Ω₁.card : ℝ) / (Ω.card : ℝ)) * E2 := hCS
  exact le_of_mul_le_mul_right h1 hE2_pos

/-! ### Lemmas 14 and 16: Full Support Lemma (Section 3.2 & 3.4) -/

/-- Lemma 14 / Lemma 16 (Full Support Lemma, via Claims 17 and 18): for `n ≥ 2^150`, `m = n^4`,
any `0.9`-blockwise-dense `A ⊆ [m]^n` and nonempty `B ⊆ ({0, 1}^m)^n` with `D_∞(B) ≤ m^0.3`
satisfy `IND_m^n(A × B) = {0, 1}^n`. -/
theorem lemma14_fullSupport_of_large {n m : ℕ} (hn : 2 ^ 150 ≤ n) (hm : m = n ^ 4)
    {A : Finset (Fin n → Fin m)} {B : Finset (Fin n → Fin m → Bool)}
    (hA : IsBlockwiseDense (0.9 : ℝ) A) (hB : B.Nonempty)
    (hdef : deficiency B ≤ (m : ℝ) ^ (0.3 : ℝ)) :
    ∀ z : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ B, ind x y = z := by
  classical
  intro z
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have hm_nat : 2 ^ 600 ≤ m := by
    rw [hm]
    calc 2 ^ 600 = (2 ^ 150) ^ 4 := by rw [← pow_mul]
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn 4
  have hm_ge : (2 : ℝ) ^ (600 : ℝ) ≤ (m : ℝ) := by
    rw [show (600 : ℝ) = ((600 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hm_nat
  have hm0 : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) :=
    le_trans (Real.one_le_rpow (by norm_num) (by norm_num)) hm_ge
  set u : ℕ := Nat.ceil ((m : ℝ) ^ (0.36 : ℝ))
  have hu1_r : (m : ℝ) ^ (0.36 : ℝ) ≤ (u : ℝ) := Nat.le_ceil _
  have hu3_r : (u : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg hm0.le _)).le
  have hu1 : 1 ≤ u := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (0.36 : ℝ) := Real.one_le_rpow hm_ge1 (by norm_num)
    exact_mod_cast h1.trans hu1_r
  have hu2 : u ≤ m := by
    have h1 : (m : ℝ) ^ (0.36 : ℝ) + 1 ≤ (m : ℝ) := by
      have h36 : (m : ℝ) ^ (0.36 : ℝ) ≤ (m : ℝ) ^ (0.5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
      have hhalf : (m : ℝ) ^ (0.5 : ℝ) ≤ (m : ℝ) / 2 := by
        rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        have hn2 : 2 ≤ n :=
          le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by norm_num : 1 ≤ 150)) hn
        have hm4_nat : 4 ≤ m := by
          rw [hm]
          calc 4 ≤ 2 ^ 4 := by norm_num
            _ ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
        have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4_nat
        have hm4' : (1 : ℝ) ≤ (m : ℝ) / 4 := by
          rw [le_div_iff₀ (by norm_num)]
          linarith only [hm4]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
          _ ≤ (m : ℝ) * ((m : ℝ) / 4) := mul_le_mul_of_nonneg_left hm4' hm0.le
          _ = ((m : ℝ) / 2) ^ 2 := by ring
      have hn2 : 2 ≤ n :=
        le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by norm_num : 1 ≤ 150)) hn
      have hm2_nat : 2 ≤ m := by
        rw [hm]
        calc 2 ≤ 2 ^ 4 := by norm_num
          _ ≤ n ^ 4 := Nat.pow_le_pow_left hn2 4
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2_nat
      have hm2' : (m : ℝ) / 2 + 1 ≤ (m : ℝ) := by linarith only [hm2]
      linarith only [h36, hhalf, hm2']
    exact_mod_cast hu3_r.trans h1
  set P := Finset.powersetCard u (Finset.univ : Finset (Fin m))
  set Ω := Fintype.piFinset fun _ : Fin n => P
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    simp only [Ω, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow]
    have hPpos : (0 : ℝ) < (P.card : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.choose_pos hu2)
    exact pow_pos hPpos n
  have h17 := claim17_alice_side hn1 (le_of_eq hm.symm) hu1_r hu2 hA
  set FailA := Ω.filter fun U => ¬ ∃ x ∈ A, ∀ i, x i ∈ U i
  have hFailA : (FailA.card : ℝ) ≤ 2 * (m : ℝ) ^ (-0.01 : ℝ) * (Ω.card : ℝ) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Ω) (fun U => ∃ x ∈ A, ∀ i, x i ∈ U i)
    have hsum_r : ((Ω.filter fun U => ∃ x ∈ A, ∀ i, x i ∈ U i).card : ℝ) + (FailA.card : ℝ) =
        (Ω.card : ℝ) := by exact_mod_cast hsum
    rw [le_div_iff₀ hΩ_pos] at h17
    linarith
  have hn_eq : (n : ℝ) = (m : ℝ) ^ (0.25 : ℝ) := by
    have hm_r : (m : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
      rw [hm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    rw [hm_r, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hdef_bob : deficiency B + ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) := by
    have hm01 : (2 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) := by
      calc (2 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (600 : ℝ)) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ (m : ℝ) ^ (0.01 : ℝ) := Real.rpow_le_rpow (by positivity) hm_ge (by norm_num)
    have hle : (n : ℝ) ≤ (m : ℝ) ^ (0.3 : ℝ) := by
      rw [hn_eq]; exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hmul : 2 * (m : ℝ) ^ (0.3 : ℝ) ≤ (m : ℝ) ^ (0.31 : ℝ) := by
      calc 2 * (m : ℝ) ^ (0.3 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) * (m : ℝ) ^ (0.3 : ℝ) :=
            mul_le_mul_of_nonneg_right hm01 (by positivity)
        _ = (m : ℝ) ^ (0.31 : ℝ) := by rw [← Real.rpow_add hm0]; norm_num
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    linarith
  set FailB := Ω.filter fun U => ¬ ∃ y ∈ B, ∀ i, ∀ j ∈ U i, y i j = z i
  have hFailB : (FailB.card : ℝ) ≤ (n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) * (Ω.card : ℝ) :=
    bob_side_iterated hu1 hu2 hu3_r n hn1 B z hB hdef_bob
  have hlt1 : 2 * (m : ℝ) ^ (-0.01 : ℝ) + (n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ)) < 1 := by
    have hm01 : (64 : ℝ) ≤ (m : ℝ) ^ (0.01 : ℝ) := by
      calc (64 : ℝ) = ((2 : ℝ) ^ (600 : ℝ)) ^ (0.01 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ (m : ℝ) ^ (0.01 : ℝ) := Real.rpow_le_rpow (by positivity) hm_ge (by norm_num)
    have hm03 : (262144 : ℝ) ≤ (m : ℝ) ^ (0.03 : ℝ) := by
      calc (262144 : ℝ) = ((2 : ℝ) ^ (600 : ℝ)) ^ (0.03 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        _ ≤ (m : ℝ) ^ (0.03 : ℝ) := Real.rpow_le_rpow (by positivity) hm_ge (by norm_num)
    have hA_term : (m : ℝ) ^ (-0.01 : ℝ) ≤ 1 / 64 := by
      rw [Real.rpow_neg hm0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm01
    have hB_eq : (n : ℝ) * (m : ℝ) ^ (-0.28 : ℝ) = (m : ℝ) ^ (-0.03 : ℝ) := by
      rw [hn_eq, ← Real.rpow_add hm0]; norm_num
    have hB_term : (m : ℝ) ^ (-0.03 : ℝ) ≤ 1 / 262144 := by
      rw [Real.rpow_neg hm0.le, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hm03
    calc 2 * (m : ℝ) ^ (-0.01 : ℝ) + (n : ℝ) * (60 * (m : ℝ) ^ (-0.28 : ℝ))
        = 2 * (m : ℝ) ^ (-0.01 : ℝ) + 60 * ((n : ℝ) * (m : ℝ) ^ (-0.28 : ℝ)) := by ring
      _ = 2 * (m : ℝ) ^ (-0.01 : ℝ) + 60 * (m : ℝ) ^ (-0.03 : ℝ) := by rw [hB_eq]
      _ ≤ 2 * (1 / 64) + 60 * (1 / 262144) := by linarith
      _ < 1 := by norm_num
  have hgood_ne : (Ω \ (FailA ∪ FailB)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hunion_le : (FailA ∪ FailB).card ≤ FailA.card + FailB.card := Finset.card_union_le _ _
    have hlt_r : ((FailA ∪ FailB).card : ℝ) < (Ω.card : ℝ) := by
      have h1 : ((FailA ∪ FailB).card : ℝ) ≤ (FailA.card : ℝ) + (FailB.card : ℝ) := by
        exact_mod_cast hunion_le
      nlinarith
    have hlt_nat : (FailA ∪ FailB).card < Ω.card := by exact_mod_cast hlt_r
    have hsub : FailA ∪ FailB ⊆ Ω :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨U, hU⟩ := hgood_ne
  obtain ⟨hUΩ, hUnot⟩ := Finset.mem_sdiff.mp hU
  have hUnotA : U ∉ FailA := fun h => hUnot (Finset.mem_union_left _ h)
  have hUnotB : U ∉ FailB := fun h => hUnot (Finset.mem_union_right _ h)
  have hexA : ∃ x ∈ A, ∀ i, x i ∈ U i := by
    by_contra h; exact hUnotA (Finset.mem_filter.mpr ⟨hUΩ, h⟩)
  have hexB : ∃ y ∈ B, ∀ i, ∀ j ∈ U i, y i j = z i := by
    by_contra h; exact hUnotB (Finset.mem_filter.mpr ⟨hUΩ, h⟩)
  obtain ⟨x, hxA, hxU⟩ := hexA
  obtain ⟨y, hyB, hyU⟩ := hexB
  exact ⟨x, hxA, y, hyB, funext fun i => hyU i (x i) (hxU i)⟩

/-- Helper for sharp full support: Janson / spread argument with exponential threshold
`exp (-k) < 2^(-d)` (using `Cslib.card_filter_avoidsPatterns_le_of_spread`). -/
private theorem exists_forall_eq_of_isDense_exp {n m : ℕ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} {Y : Finset (Fin n → Fin m → Bool)}
    {r d : ℝ} {k : ℕ} (hr : 0 < r) (hk : 1 ≤ k) (hX : X.Nonempty)
    (hXfix : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∉ F, x i = x' i) (hdense : IsDense r F X)
    (hYfix : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i ∉ F, y i = y' i)
    (hY : (2 : ℝ) ^ ((F.card * m : ℕ) : ℝ) / (2 : ℝ) ^ d ≤ (Y.card : ℝ))
    (hrk : 16 * (F.card : ℝ) * (k : ℝ) ≤ r) (hkd : Real.exp (-(k : ℝ)) < (2 : ℝ) ^ (-d))
    (β : (Fin n → Fin m) → Fin n → Bool) :
    ∃ x ∈ X, ∃ y ∈ Y, ∀ i ∈ F, y i (x i) = β x i := by
  classical
  by_contra hcon
  push Not at hcon
  let pGraph : (Fin n → Fin m) → Finset (F × Fin m) := fun x =>
    Finset.univ.map ⟨fun i => (i, x i), fun _ _ h => (Prod.mk.inj h).1⟩
  have hmem_pG : ∀ (x : Fin n → Fin m) (p : F × Fin m), p ∈ pGraph x ↔ x p.1 = p.2 := by
    intro x p
    simp only [pGraph, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => by cases hi; rfl, fun h => ⟨p.1, Prod.ext rfl h⟩⟩
  have hcard_pG : ∀ x, (pGraph x).card = F.card := fun x => by simp [pGraph]
  have hGinj : Set.InjOn pGraph (X : Set (Fin n → Fin m)) := by
    intro x hx x' hx' h
    funext i
    by_cases hi : i ∈ F
    · have : (⟨i, hi⟩, x i) ∈ pGraph x' := h ▸ (hmem_pG x _).mpr rfl
      exact ((hmem_pG x' _).mp this).symm
    · exact hXfix x hx x' hx' i hi
  set Xh := X.image pGraph
  have hXh_card : Xh.card = X.card := Finset.card_image_of_injOn hGinj
  have hcardXh : ∀ s ∈ Xh, s.card = F.card :=
    Finset.forall_mem_image.2 fun x _ => hcard_pG x
  have hspread : ∀ T : Finset (F × Fin m), T.Nonempty →
      ((Xh.filter (T ⊆ ·)).card : ℝ) * r ^ T.card ≤ (Xh.card : ℝ) := by
    intro T hT
    by_cases hex : ∃ x₀ ∈ X, T ⊆ pGraph x₀
    · obtain ⟨x₀, _hx₀, hTx₀⟩ := hex
      set I : Finset (Fin n) := T.image fun p => p.1.1
      have hIF : I ⊆ F := Finset.forall_mem_image.2 fun p _ => p.1.2
      have hIT : I.card = T.card := by
        refine Finset.card_image_of_injOn fun p hp q hq h => ?_
        have hp' := (hmem_pG x₀ p).mp (hTx₀ hp)
        have hq' := (hmem_pG x₀ q).mp (hTx₀ hq)
        have h1 : p.1 = q.1 := Subtype.ext h
        exact Prod.ext h1 (by rw [← hp', ← hq', h1])
      have hfilt : Xh.filter (T ⊆ ·) ⊆
          (X.filter fun x => ∀ i ∈ I, x i = x₀ i).image pGraph := by
        intro s hs
        obtain ⟨hsXh, hTs⟩ := Finset.mem_filter.mp hs
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hsXh
        refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, fun i hi => ?_⟩, rfl⟩
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
        rw [(hmem_pG x p).mp (hTs hp), (hmem_pG x₀ p).mp (hTx₀ hp)]
      have h1 : ((Xh.filter (T ⊆ ·)).card : ℝ) ≤
          ((X.filter fun x => ∀ i ∈ I, x i = x₀ i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hfilt).trans Finset.card_image_le
      have h2 := hdense I hIF (hT.image _) x₀
      rw [hIT] at h2
      rw [hXh_card]
      nlinarith [pow_pos hr T.card]
    · push Not at hex
      have : Xh.filter (T ⊆ ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr <| Finset.forall_mem_image.2 hex
      rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  set K := 2 ^ (F.card + 1) * k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hNr : 2 / r * (F.card : ℝ) ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith [(Nat.cast_nonneg F.card : (0 : ℝ) ≤ F.card)]
  have hgrow := Cslib.one_add_pow_le_one_add_two_mul (by positivity) hNr
  have hK : (K : ℝ) * ((1 + 2 / r) ^ F.card - 1) ≤ (2 : ℝ) ^ F.card / 2 := by
    calc (K : ℝ) * ((1 + 2 / r) ^ F.card - 1)
        ≤ (K : ℝ) * (2 * (2 / r) * (F.card : ℝ)) := by gcongr; linarith
      _ = (2 : ℝ) ^ F.card * (8 * (F.card : ℝ) * (k : ℝ) / r) := by
          simp only [K]; push_cast; rw [pow_succ]; field_simp; ring
      _ ≤ (2 : ℝ) ^ F.card * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hr]; linarith
      _ = (2 : ℝ) ^ F.card / 2 := by ring
  set βh : Finset (F × Fin m) → F × Fin m → Bool := fun s p =>
    if h : ∃ x ∈ X, pGraph x = s then β h.choose p.1.1 else false
  have hβh : ∀ x ∈ X, ∀ p, βh (pGraph x) p = β x p.1.1 := by
    intro x hx p
    have h : ∃ x' ∈ X, pGraph x' = pGraph x := ⟨x, hx, rfl⟩
    simp only [βh]
    rw [dite_eq_left_of_eq_true (eq_true h), hGinj h.choose_spec.1 hx h.choose_spec.2]
  have hmain := Cslib.card_filter_avoidsPatterns_le_of_spread hr hspread hcardXh (hX.image _) hK βh
  have hexp_le : (1 - (1 / 2 : ℝ) ^ (F.card + 1)) ^ K ≤ Real.exp (-(k : ℝ)) := by
    have h1 : (1 - (1 / 2 : ℝ) ^ (F.card + 1)) ^ (2 ^ (F.card + 1)) ≤ Real.exp (-1) := by
      have := Real.one_sub_div_pow_le_exp_neg (n := 2 ^ (F.card + 1)) (t := 1)
        (by exact_mod_cast Nat.one_le_two_pow)
      simpa [one_div_pow, one_div] using this
    simp only [K, pow_mul]
    calc ((1 - (1 / 2 : ℝ) ^ (F.card + 1)) ^ (2 ^ (F.card + 1))) ^ k
        ≤ (Real.exp (-1)) ^ k :=
          pow_le_pow_left₀ (pow_nonneg (by
            have : (1 / 2 : ℝ) ^ (F.card + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith) _) h1 k
      _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let onesF : (Fin n → Fin m → Bool) → Finset (F × Fin m) := fun y =>
    Finset.univ.filter fun p => y p.1 p.2 = true
  have hones_inj : Set.InjOn onesF (Y : Set (Fin n → Fin m → Bool)) := by
    intro y hy y' hy' h
    funext i a
    by_cases hi : i ∈ F
    · have := congrArg (fun s => (⟨i, hi⟩, a) ∈ s) h
      simp only [onesF, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
      cases hya : y i a <;> cases hya' : y' i a <;> simp_all
    · rw [hYfix y hy y' hy' i hi]
  have hmaps : Y.image onesF ⊆
      (Finset.univ : Finset (Finset (F × Fin m))).filter (Cslib.AvoidsPatterns Xh id βh) := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i, hi, hne⟩ := hcon x hx y hy
    refine ⟨(⟨i, hi⟩, x i), (hmem_pG x _).mpr rfl, ?_⟩
    rw [hβh x hx]
    simpa [onesF] using hne
  have hY_le : (Y.card : ℝ) ≤
      (((Finset.univ : Finset (Finset (F × Fin m))).filter
        (Cslib.AvoidsPatterns Xh id βh)).card : ℝ) := by
    rw [← Finset.card_image_of_injOn hones_inj]
    exact_mod_cast Finset.card_le_card hmaps
  have hU : Fintype.card (F × Fin m) = F.card * m := by simp
  rw [hU] at hmain
  have hlt : (Y.card : ℝ) < (2 : ℝ) ^ ((F.card * m : ℕ) : ℝ) / (2 : ℝ) ^ d := by
    calc (Y.card : ℝ)
        ≤ (2 : ℝ) ^ (F.card * m) * (1 - (1 / 2 : ℝ) ^ (F.card + 1)) ^ K := hY_le.trans hmain
      _ ≤ (2 : ℝ) ^ (F.card * m) * Real.exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ < (2 : ℝ) ^ (F.card * m) * (2 : ℝ) ^ (-d) :=
          mul_lt_mul_of_pos_left hkd (by positivity)
      _ = (2 : ℝ) ^ ((F.card * m : ℕ) : ℝ) / (2 : ℝ) ^ d := by
          rw [Real.rpow_natCast, Real.rpow_neg two_pos.le, div_eq_mul_inv]
  linarith

/-- Sharp sub-coordinate full-support lemma (Section 3.3): for `n ≥ 8`, `m = n^4`, a nonempty
`A' ⊆ [m]^n` fixed to `α` on `I` and `0.9`-dense on `[n] \ I`, and a nonempty `B ⊆ ({0, 1}^m)^n`
with `D_∞(B) ≤ m^0.3` such that `y i (α i) = γ i` on `I`, every `z` extending `γ|_I` lies in
`IND_m^n(A' × B)`. -/
theorem fullSupport_on_compl {n m : ℕ} (hn : 8 ≤ n) (hm : m = n ^ 4)
    {I : Finset (Fin n)} {α : Fin n → Fin m} {A' : Finset (Fin n → Fin m)}
    {B : Finset (Fin n → Fin m → Bool)}
    (hA'ne : A'.Nonempty) (hA'fix : ∀ x ∈ A', ∀ i ∈ I, x i = α i)
    (hA'dense : IsDense ((m : ℝ) ^ (0.9 : ℝ)) (Finset.univ \ I) A')
    (hBne : B.Nonempty) (hBdef : deficiency B ≤ (m : ℝ) ^ (0.3 : ℝ))
    (γ : Fin n → Bool) (hBfix : ∀ y ∈ B, ∀ i ∈ I, y i (α i) = γ i) :
    ∀ z : Fin n → Bool, (∀ i ∈ I, z i = γ i) →
      ∃ x ∈ A', ∃ y ∈ B, ind x y = z := by
  classical
  intro z hz
  set F : Finset (Fin n) := Finset.univ \ I
  let projF : (Fin n → Fin m → Bool) → (Fin n → Fin m → Bool) :=
    fun y i => if i ∈ F then y i else (fun _ => false)
  set Btilde : Finset (Fin n → Fin m → Bool) := B.image projF
  have hBtilde_fix : ∀ y ∈ Btilde, ∀ y' ∈ Btilde, ∀ i ∉ F, y i = y' i := by
    intro y hy y' hy' i hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hy'
    simp [projF, hi]
  have hfiber_le : ∀ yt ∈ Btilde, (B.filter fun y => projF y = yt).card ≤ 2 ^ (m * I.card) := by
    intro yt _
    have hinj : Set.InjOn (fun y : Fin n → Fin m → Bool => fun i : I => y i.1)
        ((B.filter fun y => projF y = yt) : Set (Fin n → Fin m → Bool)) := by
      intro y₁ hy₁ y₂ hy₂ h
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext i
      by_cases hi : i ∈ I
      · exact congrFun h ⟨i, hi⟩
      · have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        have heq := congrFun (h1.trans h2.symm) i
        simpa [projF, hiF] using heq
    calc (B.filter fun y => projF y = yt).card
        ≤ (Finset.univ : Finset (I → Fin m → Bool)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 ^ (m * I.card) := by simp [Fintype.card_pi, pow_mul]
  have hB_le : (B.card : ℝ) ≤ (Btilde.card : ℝ) * (2 : ℝ) ^ (m * I.card) := by
    have hnat : B.card ≤ Btilde.card * 2 ^ (m * I.card) := by
      rw [Finset.card_eq_sum_card_image projF B]
      calc ∑ yt ∈ Btilde, (B.filter fun y => projF y = yt).card
          ≤ ∑ _yt ∈ Btilde, 2 ^ (m * I.card) := Finset.sum_le_sum hfiber_le
        _ = Btilde.card * 2 ^ (m * I.card) := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hFI : F.card + I.card = n := by
    have : F = Iᶜ := by ext i; simp [F]
    rw [this, Finset.card_compl, Fintype.card_fin,
      Nat.sub_add_cancel (by simpa using Finset.card_le_univ I)]
  have hBtilde_card : (2 : ℝ) ^ ((F.card * m : ℕ) : ℝ) / (2 : ℝ) ^ ((m : ℝ) ^ (0.3 : ℝ)) ≤
      (Btilde.card : ℝ) := by
    have hBcard := (deficiency_le_iff hBne).mp hBdef
    have hmul : (2 : ℝ) ^ ((m * n : ℝ) - (m : ℝ) ^ (0.3 : ℝ)) ≤
        (Btilde.card : ℝ) * (2 : ℝ) ^ (m * I.card) := hBcard.trans hB_le
    have hsplit : (2 : ℝ) ^ ((m * n : ℝ) - (m : ℝ) ^ (0.3 : ℝ)) =
        ((2 : ℝ) ^ ((F.card * m : ℕ) : ℝ) / (2 : ℝ) ^ ((m : ℝ) ^ (0.3 : ℝ))) *
          (2 : ℝ) ^ (m * I.card) := by
      rw [div_mul_eq_mul_div, ← Real.rpow_natCast (2 : ℝ) (m * I.card),
        ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
      congr 1
      have hFI' : (F.card : ℝ) + (I.card : ℝ) = (n : ℝ) := by exact_mod_cast hFI
      push_cast
      nlinarith
    rw [hsplit] at hmul
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) := by rw [hm]; positivity
  set d : ℝ := (m : ℝ) ^ (0.3 : ℝ)
  set k : ℕ := Nat.ceil ((7 / 10 : ℝ) * d) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  have hkd : Real.exp (-(k : ℝ)) < (2 : ℝ) ^ (-d) := by
    have hd_pos : 0 < d := Real.rpow_pos_of_pos hm0 _
    have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hk_gt : d * Real.log 2 < (k : ℝ) := by
      have hceil : (7 / 10 : ℝ) * d ≤ (Nat.ceil ((7 / 10 : ℝ) * d) : ℝ) := Nat.le_ceil _
      have hk_eq : (k : ℝ) = (Nat.ceil ((7 / 10 : ℝ) * d) : ℝ) + 1 := by simp [k]
      nlinarith
    rw [Real.rpow_def_of_pos two_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hrk : 16 * (F.card : ℝ) * (k : ℝ) ≤ (m : ℝ) ^ (0.9 : ℝ) := by
    have hn_r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hF_le : (F.card : ℝ) ≤ (n : ℝ) := by
      have : F.card ≤ n := by omega
      exact_mod_cast this
    have hd_eq : d = (n : ℝ) ^ (1.2 : ℝ) := by
      have hm_r : (m : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
        rw [hm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      simp only [d, hm_r, ← Real.rpow_mul hn0.le]; norm_num
    have hm9_eq : (m : ℝ) ^ (0.9 : ℝ) = (n : ℝ) ^ (3.6 : ℝ) := by
      have hm_r : (m : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
        rw [hm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
      rw [hm_r, ← Real.rpow_mul hn0.le]; norm_num
    have hk_le : (k : ℝ) ≤ (7 / 10 : ℝ) * d + 2 := by
      have hceil : (Nat.ceil ((7 / 10 : ℝ) * d) : ℝ) < (7 / 10 : ℝ) * d + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hk_eq : (k : ℝ) = (Nat.ceil ((7 / 10 : ℝ) * d) : ℝ) + 1 := by simp [k]
      linarith
    have hn12 : (12 : ℝ) ≤ (n : ℝ) ^ (1.2 : ℝ) := by
      have h1 : (12 : ℝ) ^ (5 : ℝ) ≤ ((8 : ℝ) ^ (1.2 : ℝ)) ^ (5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
      have h2 : (12 : ℝ) ≤ (8 : ℝ) ^ (1.2 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
        convert h using 1 <;> norm_num
      exact h2.trans (Real.rpow_le_rpow (by norm_num) hn_r (by norm_num))
    have hn14 : (14 : ℝ) ≤ (n : ℝ) ^ (1.4 : ℝ) := by
      have h1 : (14 : ℝ) ^ (5 : ℝ) ≤ ((8 : ℝ) ^ (1.4 : ℝ)) ^ (5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
      have h2 : (14 : ℝ) ≤ (8 : ℝ) ^ (1.4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at h
        convert h using 1 <;> norm_num
      exact h2.trans (Real.rpow_le_rpow (by norm_num) hn_r (by norm_num))
    have hmul_pow :
        (n : ℝ) ^ (1.4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1.2 : ℝ)) = (n : ℝ) ^ (3.6 : ℝ) := by
      calc (n : ℝ) ^ (1.4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1.2 : ℝ))
          = (n : ℝ) ^ (1.4 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1.2 : ℝ)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1.4 : ℝ) + ((1 : ℝ) + 1.2)) := by
            rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
        _ = (n : ℝ) ^ (3.6 : ℝ) := by norm_num
    rw [hm9_eq]
    calc 16 * (F.card : ℝ) * (k : ℝ)
        ≤ 16 * (n : ℝ) * ((7 / 10 : ℝ) * (n : ℝ) ^ (1.2 : ℝ) + 2) := by
          rw [← hd_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hF_le (by norm_num)) hk_le (by positivity)
            (by positivity)
      _ ≤ 14 * ((n : ℝ) * (n : ℝ) ^ (1.2 : ℝ)) := by nlinarith
      _ ≤ (n : ℝ) ^ (1.4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1.2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hn14 (by positivity)
      _ = (n : ℝ) ^ (3.6 : ℝ) := hmul_pow
  have hA'fix' : ∀ x ∈ A', ∀ x' ∈ A', ∀ i ∉ F, x i = x' i := by
    intro x hx x' hx' i hi
    have hiI : i ∈ I := by
      by_contra h; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, h⟩)
    rw [hA'fix x hx i hiI, hA'fix x' hx' i hiI]
  obtain ⟨x, hxA', yt, hyt, hmatch⟩ := exists_forall_eq_of_isDense_exp
    (Real.rpow_pos_of_pos hm0 _) hk1 hA'ne hA'fix' hA'dense hBtilde_fix hBtilde_card hrk hkd
    (fun _ => z)
  obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hyt
  refine ⟨x, hxA', y, hyB, funext fun i => ?_⟩
  by_cases hiI : i ∈ I
  · rw [ind_apply, hA'fix x hxA' i hiI, hBfix y hyB i hiI, hz i hiI]
  · have hiF : i ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiI⟩
    have hm_i := hmatch i hiF
    simpa [ind_apply, projF, hiF] using hm_i

/-- Lemma 14 / Lemma 16 (Sharp Full Support Lemma): for all `n ≥ 8` and `m = n^4`, any
`0.9`-blockwise-dense `A ⊆ [m]^n` and nonempty `B ⊆ ({0, 1}^m)^n` with `D_∞(B) ≤ m^0.3` satisfy
`IND_m^n(A × B) = {0, 1}^n`. -/
theorem lemma14_fullSupport {n m : ℕ} (hn : 8 ≤ n) (hm : m = n ^ 4)
    {A : Finset (Fin n → Fin m)} {B : Finset (Fin n → Fin m → Bool)}
    (hA : IsBlockwiseDense (0.9 : ℝ) A) (hB : B.Nonempty)
    (hdef : deficiency B ≤ (m : ℝ) ^ (0.3 : ℝ)) :
    ∀ z : Fin n → Bool, ∃ x ∈ A, ∃ y ∈ B, ind x y = z := by
  intro z
  have hm0 : 0 < m := by rw [hm]; exact pow_pos (by omega) 4
  have hdense : IsDense ((m : ℝ) ^ (0.9 : ℝ)) (Finset.univ \ (∅ : Finset (Fin n))) A := by
    simpa using hA.2
  exact fullSupport_on_compl hn hm (α := fun _ => ⟨0, hm0⟩) hA.1 (by simp) hdense hB hdef
    (fun _ => false) (by simp) z (by simp)

/-- Boundary remark: the full-support property fails at `n = 1, m = 1` (where `m^0.3 = 1` allows
Bob's set `B` to be a singleton). -/
theorem not_fullSupport_at_one :
    ¬ (∀ (A : Finset (Fin 1 → Fin 1)) (B : Finset (Fin 1 → Fin 1 → Bool)),
      IsBlockwiseDense (0.9 : ℝ) A → B.Nonempty → deficiency B ≤ (1 : ℝ) ^ (0.3 : ℝ) →
      ∀ z : Fin 1 → Bool, ∃ x ∈ A, ∃ y ∈ B, ind x y = z) := by
  intro h
  have hA : IsBlockwiseDense (0.9 : ℝ) (Finset.univ : Finset (Fin 1 → Fin 1)) := by
    refine ⟨Finset.univ_nonempty, ?_⟩
    simpa using isDense_univ (n := 1) (m := 1) (τ := (1 : ℝ) ^ (0.9 : ℝ))
      (by norm_num) (by norm_num) Finset.univ
  set B : Finset (Fin 1 → Fin 1 → Bool) := {fun _ _ => false}
  have hB : B.Nonempty := Finset.singleton_nonempty _
  have hdef : deficiency B ≤ (1 : ℝ) ^ (0.3 : ℝ) := by
    simp [B, deficiency_eq_sub_logb]
  obtain ⟨x, _, y, hy, hxy⟩ := h Finset.univ B hA hB hdef (fun _ => true)
  have hy_eq : y = fun _ _ => false := Finset.mem_singleton.mp hy
  have h0 := congrFun hxy 0
  simp [hy_eq] at h0

end Papers.lipics_ccc_2017_12
