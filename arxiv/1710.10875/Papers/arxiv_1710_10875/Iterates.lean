module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehal Shekatkar, Tian An Wong, "Shifts of
   the prime divisor function of Alladi and Erd\H{o}s", arXiv:1710.10875,
   https://arxiv.org/abs/1710.10875. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_10875.Defs
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Dynamics and Iterates of Shifted Prime Divisor Functions: Core Setup and Local Results

This module formalizes the dynamical definitions, Lemma 3.1, Proposition 3.2 (`a = 1`), and
Proposition 3.4 (`\label{amicable}`) of Shekatkar and Wong, *Shifts of the prime divisor function
of Alladi and Erdős* (`arXiv:1710.10875v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Theorem 3.6 / Theorem 1.1, Table 1, Corollary 3.7, and
Remark 3.8 live in `Papers/arxiv_1710_10875/CyclesAndExtensions.lean`.

## Main declarations

* Dynamics: `shiftedSumPrimeFactorsEndo`, `IsEventuallyPeriodicPt`, `IsPeriodicShifted`,
  `IsEventuallyPeriodicShifted`, `IsPeriodicShiftedInt`, `IsEventuallyPeriodicShiftedInt`,
  `IsTrivialShiftedCycle`, `IsShiftedCycle`, `stoppingTime`, `totalStoppingTime`.
* Lemma 3.1: `shiftedSumPrimeFactors_eq_self_iff_of_ne_zero`,
  `shiftedSumPrimeFactorsNat_eq_self_iff_of_ne_zero`.
* Proposition 3.2 (`a = 1`): `stoppingTime_one_prime`, `stoppingTime_one_small_primes`,
  `stoppingTime_one_composite`, `stoppingTime_one_four`, `eventually_mem_four_or_five_six`,
  `eventually_mem_zero_four_five_six`, `eventually_periodic_shiftedSumPrimeFactorsNat_one`,
  `periodicPts_shiftedSumPrimeFactorsNat_one`, `eq_of_isShiftedCycle_one`,
  `remark_250_witnesses`.
* Proposition 3.4 (`\label{amicable}`): `exists_composite_sumPrimeFactors_eq_prime`,
  `exists_shift_amicable_pair`, `exists_shift_amicable_pair_int`,
  `smallest_composite_sumPrimeFactors_eq_37`, `remark_3_5_largest_prime_lt_37`.

## Source correspondence and statement notes

* Section 3.1 & Lemma 3.1 (`AlladiErdos.tex`, lines 223–235), Proposition 3.2 (237–251),
  Proposition 3.4 (256–268).
* Remark 3.5 erratum: at `p = 37`, `31 * 3^2 = 279` exceeds `31 * 2^3 = 248`
  (`smallest_composite_sumPrimeFactors_eq_37`).
-/

public section

namespace Papers.arxiv_1710_10875

open ArithmeticFunction Finset

/-! ### Periodic Points, Cycles, and Stopping Times -/

section DynamicsDefs

/-- Endomorphism on `ℤ` extending `shiftedSumPrimeFactors a`, sending nonpositive inputs to `0`. -/
def shiftedSumPrimeFactorsEndo (a n : ℤ) : ℤ :=
  if 0 ≤ n then shiftedSumPrimeFactors a n.toNat else 0

/-- Definitional unfolding of `shiftedSumPrimeFactorsEndo`. -/
theorem shiftedSumPrimeFactorsEndo_def (a n : ℤ) :
    shiftedSumPrimeFactorsEndo a n =
      if 0 ≤ n then shiftedSumPrimeFactors a n.toNat else 0 := by rfl

@[simp, grind =] theorem shiftedSumPrimeFactorsEndo_natCast (a : ℤ) (n : ℕ) :
    shiftedSumPrimeFactorsEndo a (n : ℤ) = shiftedSumPrimeFactors a n := by
  rw [shiftedSumPrimeFactorsEndo_def, ite_eq_left_iff.mpr fun h ↦ absurd (Int.natCast_nonneg n) h,
    Int.toNat_natCast]

@[simp, grind =] theorem shiftedSumPrimeFactorsEndo_of_nonpos (a : ℤ) {n : ℤ} (hn : n ≤ 0) :
    shiftedSumPrimeFactorsEndo a n = 0 := by
  rw [shiftedSumPrimeFactorsEndo_def]; split_ifs with h0
  · obtain rfl : n = 0 := le_antisymm hn h0; simp
  · rfl

theorem shiftedSumPrimeFactorsEndo_natCast_of_nonneg (a n : ℕ) :
    shiftedSumPrimeFactorsEndo (a : ℤ) (n : ℤ) = (shiftedSumPrimeFactorsNat a n : ℤ) := by
  rw [shiftedSumPrimeFactorsEndo_natCast, coe_shiftedSumPrimeFactorsNat]

theorem iterate_shiftedSumPrimeFactorsEndo_natCast (a n k : ℕ) :
    (shiftedSumPrimeFactorsEndo (a : ℤ))^[k] (n : ℤ) =
      ((shiftedSumPrimeFactorsNat a)^[k] n : ℤ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      shiftedSumPrimeFactorsEndo_natCast_of_nonneg, ih]

/-- A point `x` is eventually periodic under `f` if some forward iterate is periodic. -/
def IsEventuallyPeriodicPt {α : Type*} (f : α → α) (x : α) : Prop :=
  ∃ k : ℕ, f^[k] x ∈ Function.periodicPts f

/-- Definitional unfolding of `IsEventuallyPeriodicPt`. -/
theorem isEventuallyPeriodicPt_def {α : Type*} (f : α → α) (x : α) :
    IsEventuallyPeriodicPt f x = (∃ k : ℕ, f^[k] x ∈ Function.periodicPts f) := by rfl

theorem isEventuallyPeriodicPt_iff_exists_add {α : Type*} (f : α → α) (x : α) :
    IsEventuallyPeriodicPt f x ↔ ∃ k l : ℕ, 0 < l ∧ f^[k + l] x = f^[k] x := by
  rw [isEventuallyPeriodicPt_def]; constructor
  · rintro ⟨k, hk⟩; rcases Function.mem_periodicPts.mp hk with ⟨l, hl0, hl⟩
    exact ⟨k, l, hl0, by rw [add_comm, Function.iterate_add_apply]; exact hl.eq⟩
  · rintro ⟨k, l, hl0, hkl⟩
    refine ⟨k, Function.mk_mem_periodicPts hl0 ?_⟩
    change f^[l] (f^[k] x) = f^[k] x; rwa [← Function.iterate_add_apply, add_comm]

/-- A natural number `n` is a periodic point of `shiftedSumPrimeFactorsNat a`. -/
def IsPeriodicShifted (a n : ℕ) : Prop := n ∈ Function.periodicPts (shiftedSumPrimeFactorsNat a)

/-- Definitional unfolding of `IsPeriodicShifted`. -/
theorem isPeriodicShifted_def (a n : ℕ) :
    IsPeriodicShifted a n = (n ∈ Function.periodicPts (shiftedSumPrimeFactorsNat a)) := by rfl

@[simp] theorem isPeriodicShifted_iff (a n : ℕ) :
    IsPeriodicShifted a n ↔ ∃ l : ℕ, 0 < l ∧
      Function.IsPeriodicPt (shiftedSumPrimeFactorsNat a) l n := by
  rw [isPeriodicShifted_def]; exact Function.mem_periodicPts

/-- A natural number `n` is eventually periodic under `shiftedSumPrimeFactorsNat a`. -/
def IsEventuallyPeriodicShifted (a n : ℕ) : Prop :=
  IsEventuallyPeriodicPt (shiftedSumPrimeFactorsNat a) n

/-- Definitional unfolding of `IsEventuallyPeriodicShifted`. -/
theorem isEventuallyPeriodicShifted_def (a n : ℕ) :
    IsEventuallyPeriodicShifted a n = IsEventuallyPeriodicPt (shiftedSumPrimeFactorsNat a) n := by
  rfl

@[simp] theorem isEventuallyPeriodicShifted_iff (a n : ℕ) :
    IsEventuallyPeriodicShifted a n ↔ ∃ k : ℕ,
      (shiftedSumPrimeFactorsNat a)^[k] n ∈ Function.periodicPts (shiftedSumPrimeFactorsNat a) := by
  rw [isEventuallyPeriodicShifted_def, isEventuallyPeriodicPt_def]

/-- An integer `n` is a periodic point of `shiftedSumPrimeFactorsEndo a`. -/
def IsPeriodicShiftedInt (a n : ℤ) : Prop := n ∈ Function.periodicPts (shiftedSumPrimeFactorsEndo a)

/-- Definitional unfolding of `IsPeriodicShiftedInt`. -/
theorem isPeriodicShiftedInt_def (a n : ℤ) :
    IsPeriodicShiftedInt a n = (n ∈ Function.periodicPts (shiftedSumPrimeFactorsEndo a)) := by rfl

@[simp] theorem isPeriodicShiftedInt_iff (a n : ℤ) :
    IsPeriodicShiftedInt a n ↔ ∃ l : ℕ, 0 < l ∧
      Function.IsPeriodicPt (shiftedSumPrimeFactorsEndo a) l n := by
  rw [isPeriodicShiftedInt_def]; exact Function.mem_periodicPts

/-- An integer `n` is eventually periodic under `shiftedSumPrimeFactorsEndo a`. -/
def IsEventuallyPeriodicShiftedInt (a n : ℤ) : Prop :=
  IsEventuallyPeriodicPt (shiftedSumPrimeFactorsEndo a) n

/-- Definitional unfolding of `IsEventuallyPeriodicShiftedInt`. -/
theorem isEventuallyPeriodicShiftedInt_def (a n : ℤ) :
    IsEventuallyPeriodicShiftedInt a n =
      IsEventuallyPeriodicPt (shiftedSumPrimeFactorsEndo a) n := by rfl

@[simp] theorem isEventuallyPeriodicShiftedInt_iff (a n : ℤ) :
    IsEventuallyPeriodicShiftedInt a n ↔ ∃ k : ℕ,
      (shiftedSumPrimeFactorsEndo a)^[k] n ∈
        Function.periodicPts (shiftedSumPrimeFactorsEndo a) := by
  rw [isEventuallyPeriodicShiftedInt_def, isEventuallyPeriodicPt_def]

/-- A fixed point `B_a(n) = n` is a trivial cycle of `shiftedSumPrimeFactorsNat a`. -/
def IsTrivialShiftedCycle (a n : ℕ) : Prop := Function.IsFixedPt (shiftedSumPrimeFactorsNat a) n

/-- Definitional unfolding of `IsTrivialShiftedCycle`. -/
theorem isTrivialShiftedCycle_def (a n : ℕ) :
    IsTrivialShiftedCycle a n = Function.IsFixedPt (shiftedSumPrimeFactorsNat a) n := by rfl

@[simp] theorem isTrivialShiftedCycle_iff (a n : ℕ) :
    IsTrivialShiftedCycle a n ↔ shiftedSumPrimeFactorsNat a n = n := by
  rw [isTrivialShiftedCycle_def]; rfl

/-- A nonempty duplicate-free list `L` forms a cycle under `shiftedSumPrimeFactorsNat a`. -/
def IsShiftedCycle (a : ℕ) (L : List ℕ) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ ∀ i : Fin L.length,
    shiftedSumPrimeFactorsNat a L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))

/-- Definitional unfolding of `IsShiftedCycle`. -/
theorem isShiftedCycle_def (a : ℕ) (L : List ℕ) :
    IsShiftedCycle a L = (L ≠ [] ∧ L.Nodup ∧ ∀ i : Fin L.length,
      shiftedSumPrimeFactorsNat a L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  rfl

theorem IsShiftedCycle.nonempty {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L) : L ≠ [] := by
  rw [isShiftedCycle_def] at hL; exact hL.1

theorem IsShiftedCycle.nodup {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L) : L.Nodup := by
  rw [isShiftedCycle_def] at hL; exact hL.2.1

theorem IsShiftedCycle.step {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L) (i : Fin L.length) :
    shiftedSumPrimeFactorsNat a L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i)) := by
  rw [isShiftedCycle_def] at hL; exact hL.2.2 i

theorem IsShiftedCycle.iterate_getElem {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L)
    (i : Fin L.length) (k : ℕ) :
    (shiftedSumPrimeFactorsNat a)^[k] L[i] =
      L[(i.1 + k) % L.length]'(Nat.mod_lt _ (Fin.pos i)) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep := hL.step ⟨(i.1 + k) % L.length, Nat.mod_lt _ hlen⟩
    simp only [Fin.getElem_fin, Nat.mod_add_mod, add_assoc] at hstep ⊢; exact hstep

theorem IsShiftedCycle.isPeriodicPt_getElem {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L)
    (i : Fin L.length) : Function.IsPeriodicPt (shiftedSumPrimeFactorsNat a) L.length L[i] := by
  change (shiftedSumPrimeFactorsNat a)^[L.length] L[i] = L[i]
  rw [hL.iterate_getElem i L.length]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]

theorem IsShiftedCycle.minimalPeriod_getElem {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L)
    (i : Fin L.length) : Function.minimalPeriod (shiftedSumPrimeFactorsNat a) L[i] = L.length := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hper := hL.isPeriodicPt_getElem i
  refine le_antisymm (hper.minimalPeriod_le hlen) ?_
  by_contra! hlt
  set d := Function.minimalPeriod (shiftedSumPrimeFactorsNat a) L[i]
  have hd_pos : 0 < d := hper.minimalPeriod_pos hlen
  have hfix : (shiftedSumPrimeFactorsNat a)^[d] L[i] = L[i] := Function.iterate_minimalPeriod
  rw [hL.iterate_getElem i d] at hfix
  have hid := hL.nodup.getElem_inj_iff.mp hfix
  rcases lt_or_ge (i.1 + d) L.length with hsum | hsum
  · rw [Nat.mod_eq_of_lt hsum] at hid; omega
  · have hsub : i.1 + d - L.length < L.length := by omega
    have hmod_eq : (i.1 + d) % L.length = i.1 + d - L.length := by
      rw [← Nat.mod_eq_of_lt hsub, ← Nat.add_mod_right (i.1 + d - L.length) L.length]
      congr 1; omega
    rw [hmod_eq] at hid; omega

theorem IsShiftedCycle.mem_periodicPts {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L)
    {x : ℕ} (hx : x ∈ L) : x ∈ Function.periodicPts (shiftedSumPrimeFactorsNat a) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Function.mk_mem_periodicPts (List.length_pos_of_ne_nil hL.nonempty)
    (hL.isPeriodicPt_getElem ⟨i, hi⟩)

theorem IsShiftedCycle.eq_map_range_getElem_zero {a : ℕ} {L : List ℕ} (hL : IsShiftedCycle a L) :
    L = (List.range (Function.minimalPeriod (shiftedSumPrimeFactorsNat a)
      (L[0]'(List.length_pos_of_ne_nil hL.nonempty)))).map
        (fun k ↦ (shiftedSumPrimeFactorsNat a)^[k]
          (L[0]'(List.length_pos_of_ne_nil hL.nonempty))) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hm := hL.minimalPeriod_getElem ⟨0, hlen⟩
  simp only [Fin.getElem_fin] at hm; rw [hm]
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hit := hL.iterate_getElem ⟨0, hlen⟩ i
  simp only [Fin.getElem_fin, zero_add, Nat.mod_eq_of_lt hi1] at hit; exact hit.symm

/-- Stopping time `σ(n)` for `B_a`: least `k ≥ 1` with `B_a^[k](n) < n`, or `0` if none. -/
noncomputable def stoppingTime (a n : ℕ) : ℕ :=
  @dite _ (∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsNat a)^[k] n < n) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `stoppingTime`. -/
theorem stoppingTime_def (a n : ℕ) :
    stoppingTime a n =
      @dite _ (∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsNat a)^[k] n < n)
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rfl

theorem stoppingTime_eq_zero_of_not_exists {a n : ℕ}
    (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsNat a)^[k] n < n) :
    stoppingTime a n = 0 := by
  rw [stoppingTime_def]; exact dite_eq_right h

theorem stoppingTime_eq_iff {a n k : ℕ} (hk : 1 ≤ k) :
    stoppingTime a n = k ↔
      (shiftedSumPrimeFactorsNat a)^[k] n < n ∧
        ∀ j : ℕ, 1 ≤ j → j < k → n ≤ (shiftedSumPrimeFactorsNat a)^[j] n := by
  classical
  constructor
  · intro heq
    by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ (shiftedSumPrimeFactorsNat a)^[m] n < n
    · rw [stoppingTime_def, dite_eq_left hex] at heq
      have hspec := @Nat.find_spec _ (Classical.decPred _) hex; rw [heq] at hspec
      refine ⟨hspec.2, fun j hj1 hjk ↦ ?_⟩
      by_contra! hltj; have := @Nat.find_min' _ (Classical.decPred _) hex j ⟨hj1, hltj⟩; omega
    · rw [stoppingTime_eq_zero_of_not_exists hex] at heq; omega
  · rintro ⟨hlt, hmin⟩
    have hex : ∃ m : ℕ, 1 ≤ m ∧ (shiftedSumPrimeFactorsNat a)^[m] n < n := ⟨k, hk, hlt⟩
    rw [stoppingTime_def, dite_eq_left hex]
    refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex k ⟨hk, hlt⟩) ?_
    by_contra! hlt_find
    have hspec := @Nat.find_spec _ (Classical.decPred _) hex
    exact absurd hspec.2 (not_lt.mpr (hmin _ hspec.1 hlt_find))

/-- Total stopping time `σ_∞(n)` for `B_a`: least `k` such that `B_a^[k](n)` is periodic. -/
noncomputable def totalStoppingTime (a n : ℕ) : ℕ :=
  @dite _ (∃ k : ℕ,
      (shiftedSumPrimeFactorsNat a)^[k] n ∈ Function.periodicPts (shiftedSumPrimeFactorsNat a))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Definitional unfolding of `totalStoppingTime`. -/
theorem totalStoppingTime_def (a n : ℕ) :
    totalStoppingTime a n =
      @dite _ (∃ k : ℕ, (shiftedSumPrimeFactorsNat a)^[k] n ∈
          Function.periodicPts (shiftedSumPrimeFactorsNat a))
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0) := by
  rfl

theorem iterate_totalStoppingTime_mem_periodicPts {a n : ℕ}
    (h : IsEventuallyPeriodicShifted a n) :
    (shiftedSumPrimeFactorsNat a)^[totalStoppingTime a n] n ∈
      Function.periodicPts (shiftedSumPrimeFactorsNat a) := by
  have h' : ∃ k : ℕ, (shiftedSumPrimeFactorsNat a)^[k] n ∈
      Function.periodicPts (shiftedSumPrimeFactorsNat a) := h
  rw [totalStoppingTime_def, dite_eq_left h']; exact @Nat.find_spec _ (Classical.decPred _) h'

theorem totalStoppingTime_le {a n k : ℕ}
    (hk : (shiftedSumPrimeFactorsNat a)^[k] n ∈
      Function.periodicPts (shiftedSumPrimeFactorsNat a)) :
    totalStoppingTime a n ≤ k := by
  have h' : ∃ m : ℕ, (shiftedSumPrimeFactorsNat a)^[m] n ∈
      Function.periodicPts (shiftedSumPrimeFactorsNat a) := ⟨k, hk⟩
  rw [totalStoppingTime_def, dite_eq_left h']; exact @Nat.find_min' _ (Classical.decPred _) h' k hk

end DynamicsDefs

/-! ### Fixed Points: Lemma 3.1 -/

section FixedPoints

/-- Lemma 3.1 (`\label{cycles}`): for `a ≠ 0` and `1 ≤ n`, `B_a(n) = n ↔ n = 4`. -/
theorem shiftedSumPrimeFactors_eq_self_iff_of_ne_zero {a : ℤ} (ha : a ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : shiftedSumPrimeFactors a n = (n : ℤ) ↔ n = 4 := by
  by_cases hp : n.Prime
  · rw [shiftedSumPrimeFactors_apply_prime a hp]
    exact ⟨fun h ↦ by omega, fun h ↦ by subst h; exact absurd hp (by decide)⟩
  · rw [shiftedSumPrimeFactors_of_not_prime a hp, Int.natCast_inj, sumPrimeFactors_eq_self_iff hn]
    simp [hp]

/-- Natural-valued Lemma 3.1: for `a ≥ 1` and `n ≥ 1`, `B_a(n) = n ↔ n = 4`. -/
theorem shiftedSumPrimeFactorsNat_eq_self_iff_of_ne_zero {a : ℕ} (ha : 1 ≤ a)
    {n : ℕ} (hn : 1 ≤ n) : shiftedSumPrimeFactorsNat a n = n ↔ n = 4 := by
  have h := shiftedSumPrimeFactors_eq_self_iff_of_ne_zero (a := (a : ℤ)) (by omega) hn
  rwa [← coe_shiftedSumPrimeFactorsNat, Int.natCast_inj] at h

/-- Endomorphism fixed points for `a ≠ 0`: `shiftedSumPrimeFactorsEndo a n = n ↔ n = 0 ∨ n = 4`. -/
theorem shiftedSumPrimeFactorsEndo_eq_self_iff_of_ne_zero {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    shiftedSumPrimeFactorsEndo a n = n ↔ n = 0 ∨ n = 4 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [shiftedSumPrimeFactorsEndo_of_nonpos a hn.le]; omega
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn.le).symm⟩
    rw [shiftedSumPrimeFactorsEndo_natCast,
      shiftedSumPrimeFactors_eq_self_iff_of_ne_zero ha (by omega)]; omega

end FixedPoints

/-! ### The Case `a = 1`: Proposition 3.2 -/

section CaseOne

private lemma spf1_4 : shiftedSumPrimeFactorsNat 1 4 = 4 := by
  rw [shiftedSumPrimeFactorsNat_of_not_prime 1 (by decide)]
  simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two

private lemma spf1_5 : shiftedSumPrimeFactorsNat 1 5 = 6 :=
  shiftedSumPrimeFactorsNat_apply_prime 1 (by decide)

private lemma spf1_6 : shiftedSumPrimeFactorsNat 1 6 = 5 := by
  rw [shiftedSumPrimeFactorsNat_of_not_prime 1 (by decide),
    show (6 : ℕ) = 2 * 3 by rfl, sumPrimeFactors_mul (by decide) (by decide),
    sumPrimeFactors_apply_prime Nat.prime_two, sumPrimeFactors_apply_prime Nat.prime_three]

private lemma spf1_iter2_prime_lt {p : ℕ} (hp : p.Prime) (hp6 : 6 < p) :
    (shiftedSumPrimeFactorsNat 1)^[2] p < p ∧ 4 ≤ (shiftedSumPrimeFactorsNat 1)^[2] p := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m, hm⟩ : ∃ m, p + 1 = 2 * m := ⟨(p + 1) / 2, by omega⟩
  have hnp1 : ¬ (p + 1).Prime := by rw [hm]; exact Nat.not_prime_mul (by decide) (by omega)
  have hiter2 : (shiftedSumPrimeFactorsNat 1)^[2] p = 2 + sumPrimeFactors m := by
    rw [Function.iterate_succ_apply', Function.iterate_one,
      shiftedSumPrimeFactorsNat_apply_prime 1 hp,
      shiftedSumPrimeFactorsNat_of_not_prime 1 hnp1, hm,
      sumPrimeFactors_mul (by decide) (by omega), sumPrimeFactors_apply_prime Nat.prime_two]
  have := sumPrimeFactors_le_self m
  have := two_le_sumPrimeFactors_of_two_le (n := m) (by omega)
  rw [hiter2]; omega

/-- Proposition 3.2 (stopping time at primes `p > 6`): for `a = 1`, `σ(p) = 2`. -/
theorem stoppingTime_one_prime {p : ℕ} (hp : p.Prime) (hp6 : 6 < p) :
    stoppingTime 1 p = 2 := by
  rw [stoppingTime_eq_iff (by decide)]
  refine ⟨(spf1_iter2_prime_lt hp hp6).1, fun j hj1 hj2 ↦ ?_⟩
  have : j = 1 := by omega
  subst this; rw [Function.iterate_one, shiftedSumPrimeFactorsNat_apply_prime 1 hp]; omega

/-- Small primes `2, 3, 5` never drop below themselves under `B_1`, so `σ(p) = 0`. -/
theorem stoppingTime_one_small_primes :
    stoppingTime 1 2 = 0 ∧ stoppingTime 1 3 = 0 ∧ stoppingTime 1 5 = 0 := by
  have h4fix : ∀ t, (shiftedSumPrimeFactorsNat 1)^[t] 4 = 4 := Function.IsFixedPt.iterate spf1_4
  have h2 : ∀ k, 1 ≤ k → 2 ≤ (shiftedSumPrimeFactorsNat 1)^[k] 2 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases m with _ | m
    · rw [zero_add, Function.iterate_one,
        shiftedSumPrimeFactorsNat_apply_prime 1 (by decide)]
      omega
    · have h3 : (shiftedSumPrimeFactorsNat 1)^[2] 2 = 4 := by
        rw [Function.iterate_succ_apply', Function.iterate_one,
          shiftedSumPrimeFactorsNat_apply_prime 1 (by decide),
          shiftedSumPrimeFactorsNat_apply_prime 1 (by decide)]
      rw [show m + 1 + 1 = m + 2 by omega, Function.iterate_add_apply, h3, h4fix]; omega
  have h3 : ∀ k, 1 ≤ k → 3 ≤ (shiftedSumPrimeFactorsNat 1)^[k] 3 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_add_apply, Function.iterate_one,
      shiftedSumPrimeFactorsNat_apply_prime 1 (by decide), h4fix]; omega
  have h5 : ∀ k, 1 ≤ k → 5 ≤ (shiftedSumPrimeFactorsNat 1)^[k] 5 := fun k _ ↦ by
    have hper : ∀ t, (shiftedSumPrimeFactorsNat 1)^[t] 5 = 5 ∨
        (shiftedSumPrimeFactorsNat 1)^[t] 5 = 6 := fun t ↦ by
      induction t with
      | zero => left; rfl
      | succ t ih => rw [Function.iterate_succ_apply']; rcases ih with h | h <;> rw [h]
                     · exact Or.inr spf1_5
                     · exact Or.inl spf1_6
    rcases hper k with h | h <;> omega
  exact ⟨stoppingTime_eq_zero_of_not_exists fun ⟨k, hk, hlt⟩ ↦ absurd hlt (not_lt.mpr (h2 k hk)),
    stoppingTime_eq_zero_of_not_exists fun ⟨k, hk, hlt⟩ ↦ absurd hlt (not_lt.mpr (h3 k hk)),
    stoppingTime_eq_zero_of_not_exists fun ⟨k, hk, hlt⟩ ↦ absurd hlt (not_lt.mpr (h5 k hk))⟩

/-- Proposition 3.2 (stopping time at composites `n > 4`): for `a = 1`, `σ(n) = 1`. -/
theorem stoppingTime_one_composite {n : ℕ} (hn4 : 4 < n) (hnp : ¬ n.Prime) :
    stoppingTime 1 n = 1 := by
  rw [stoppingTime_eq_iff (by decide)]
  refine ⟨?_, fun j hj1 hj2 ↦ by omega⟩
  rw [Function.iterate_one, shiftedSumPrimeFactorsNat_of_not_prime 1 hnp]
  exact sumPrimeFactors_lt_self_of_composite hnp hn4

/-- At the fixed point `n = 4`, `B_1(4) = 4`, so `σ(4) = 0`. -/
theorem stoppingTime_one_four : stoppingTime 1 4 = 0 :=
  stoppingTime_eq_zero_of_not_exists fun ⟨k, _, hlt⟩ ↦ by
    have : (shiftedSumPrimeFactorsNat 1)^[k] 4 = 4 := Function.IsFixedPt.iterate spf1_4 k; omega

/-- Proposition 3.2: every `n ≥ 2` enters `{4}` or `{5, 6}` under `B_1` (note `B_1(1) = 0`). -/
theorem eventually_mem_four_or_five_six {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, (shiftedSumPrimeFactorsNat 1)^[k] n ∈ ({4, 5, 6} : Finset ℕ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases le_or_gt n 6 with hn6 | hn6
    · interval_cases n
      · exact ⟨2, by rw [Function.iterate_succ_apply', Function.iterate_one,
          shiftedSumPrimeFactorsNat_apply_prime 1 (by decide),
          shiftedSumPrimeFactorsNat_apply_prime 1 (by decide)]; decide⟩
      · exact ⟨1, by rw [Function.iterate_one,
          shiftedSumPrimeFactorsNat_apply_prime 1 (by decide)]; decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    · by_cases hp : n.Prime
      · obtain ⟨hlt, h4⟩ := spf1_iter2_prime_lt hp hn6
        obtain ⟨k, hk⟩ := ih ((shiftedSumPrimeFactorsNat 1)^[2] n) hlt (by omega)
        exact ⟨k + 2, by rwa [Function.iterate_add_apply]⟩
      · have hlt : shiftedSumPrimeFactorsNat 1 n < n := by
          rw [shiftedSumPrimeFactorsNat_of_not_prime 1 hp]
          exact sumPrimeFactors_lt_self_of_composite hp (by omega)
        have h4 : 4 ≤ shiftedSumPrimeFactorsNat 1 n := by
          rw [shiftedSumPrimeFactorsNat_of_not_prime 1 hp]
          exact four_le_sumPrimeFactors_of_composite (by omega) hp
        obtain ⟨k, hk⟩ := ih (shiftedSumPrimeFactorsNat 1 n) hlt (by omega)
        exact ⟨k + 1, by rwa [Function.iterate_add_apply, Function.iterate_one]⟩

/-- Every `n : ℕ` enters `{0, 4, 5, 6}` under `B_1` (`0` and `1` enter `{0}`). -/
theorem eventually_mem_zero_four_five_six (n : ℕ) :
    ∃ k : ℕ, (shiftedSumPrimeFactorsNat 1)^[k] n ∈ ({0, 4, 5, 6} : Finset ℕ) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n <;> [exact ⟨0, by decide⟩; exact ⟨1, by simp⟩]
  · obtain ⟨k, hk⟩ := eventually_mem_four_or_five_six hn2
    exact ⟨k, by simp at hk ⊢; tauto⟩

/-- `[4]` is a trivial cycle for `a = 1`. -/
theorem isShiftedCycle_one_four : IsShiftedCycle 1 [4] := by
  refine ⟨by simp, by decide, fun i ↦ ?_⟩; fin_cases i; exact spf1_4

/-- `[5, 6]` is a 2-cycle for `a = 1`. -/
theorem isShiftedCycle_one_five_six : IsShiftedCycle 1 [5, 6] := by
  refine ⟨by simp, by decide, fun i ↦ ?_⟩
  fin_cases i <;> first | exact spf1_5 | exact spf1_6

/-- Proposition 3.2: every `n : ℕ` is eventually periodic under `B_1`. -/
theorem eventually_periodic_shiftedSumPrimeFactorsNat_one (n : ℕ) :
    IsEventuallyPeriodicShifted 1 n := by
  obtain ⟨k, hk⟩ := eventually_mem_zero_four_five_six n
  refine ⟨k, ?_⟩; simp only [mem_insert, mem_singleton] at hk
  rcases hk with h0 | h4 | h5 | h6
  · rw [h0]; exact Function.mk_mem_periodicPts Nat.one_pos
      (by change shiftedSumPrimeFactorsNat 1 0 = 0; simp)
  · rw [h4]; exact Function.mk_mem_periodicPts Nat.one_pos spf1_4
  · rw [h5]; exact isShiftedCycle_one_five_six.mem_periodicPts (by simp)
  · rw [h6]; exact isShiftedCycle_one_five_six.mem_periodicPts (by simp)

/-- Periodic points of `B_1` on `ℕ` are exactly `{0, 4, 5, 6}`. -/
theorem periodicPts_shiftedSumPrimeFactorsNat_one :
    Function.periodicPts (shiftedSumPrimeFactorsNat 1) = {0, 4, 5, 6} := by
  ext n; constructor
  · intro hn
    obtain ⟨p, hp0, hp⟩ := Function.mem_periodicPts.mp hn
    obtain ⟨k, hk⟩ := eventually_mem_zero_four_five_six n
    have hclosed : ∀ x ∈ ({0, 4, 5, 6} : Finset ℕ),
        shiftedSumPrimeFactorsNat 1 x ∈ ({0, 4, 5, 6} : Finset ℕ) := fun x hx ↦ by
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · left; simp
      · right; left; exact spf1_4
      · right; right; right; exact spf1_5
      · right; right; left; exact spf1_6
    have hiter : ∀ m x, x ∈ ({0, 4, 5, 6} : Finset ℕ) →
        (shiftedSumPrimeFactorsNat 1)^[m] x ∈ ({0, 4, 5, 6} : Finset ℕ) := fun m x hx ↦ by
      induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
    have hmul := hiter (k * p - k) _ hk
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hp0),
      (hp.const_mul k).eq] at hmul; simpa using hmul
  · intro hn; rcases hn with rfl | rfl | rfl | rfl
    · exact Function.mk_mem_periodicPts Nat.one_pos
        (by change shiftedSumPrimeFactorsNat 1 0 = 0; simp)
    · exact Function.mk_mem_periodicPts Nat.one_pos spf1_4
    · exact isShiftedCycle_one_five_six.mem_periodicPts (by simp)
    · exact isShiftedCycle_one_five_six.mem_periodicPts (by simp)

/-- Positive periodic points of `B_1` are `{4, 5, 6}`. -/
theorem periodicPts_shiftedSumPrimeFactorsNat_one_pos :
    Function.periodicPts (shiftedSumPrimeFactorsNat 1) ∩ {n : ℕ | 1 ≤ n} = {4, 5, 6} := by
  rw [periodicPts_shiftedSumPrimeFactorsNat_one]
  ext n; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]; omega

/-- Proposition 3.2 (cycle classification): every cycle `L` of `B_1` on positive integers is
`[4]`, `[5, 6]`, or `[6, 5]`. -/
theorem eq_of_isShiftedCycle_one {L : List ℕ} (hL : IsShiftedCycle 1 L)
    (hpos : ∀ x ∈ L, 1 ≤ x) : L = [4] ∨ L = [5, 6] ∨ L = [6, 5] := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hmem : L[0] ∈ Function.periodicPts (shiftedSumPrimeFactorsNat 1) ∩ {n : ℕ | 1 ≤ n} :=
    ⟨hL.mem_periodicPts (List.getElem_mem hlen), hpos _ (List.getElem_mem hlen)⟩
  rw [periodicPts_shiftedSumPrimeFactorsNat_one_pos] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have h := hL.eq_map_range_getElem_zero
  rcases hmem with h4 | h5 | h6
  · have hfix : Function.IsPeriodicPt (shiftedSumPrimeFactorsNat 1) 1 L[0] := by
      change (shiftedSumPrimeFactorsNat 1)^[1] L[0] = L[0]
      rw [Function.iterate_one, h4]
      exact spf1_4
    have hper : Function.minimalPeriod (shiftedSumPrimeFactorsNat 1) L[0] = 1 :=
      le_antisymm (hfix.minimalPeriod_le Nat.one_pos) (hfix.minimalPeriod_pos Nat.one_pos)
    left
    rw [hper, h4] at h
    simpa using h
  · have hper2 : Function.IsPeriodicPt (shiftedSumPrimeFactorsNat 1) 2 L[0] := by
      change (shiftedSumPrimeFactorsNat 1)^[2] L[0] = L[0]
      rw [Function.iterate_succ_apply', Function.iterate_one, h5, spf1_5, spf1_6]
    have hne1 : Function.minimalPeriod (shiftedSumPrimeFactorsNat 1) L[0] ≠ 1 := by
      intro h1
      have hit := Function.iterate_minimalPeriod (f := shiftedSumPrimeFactorsNat 1) (x := L[0])
      rw [h1, Function.iterate_one, h5, spf1_5] at hit
      omega
    have hle2 := hper2.minimalPeriod_le (by decide)
    have hpos2 := hper2.minimalPeriod_pos (by decide)
    have hper : Function.minimalPeriod (shiftedSumPrimeFactorsNat 1) L[0] = 2 := by omega
    right; left
    rw [hper, h5] at h
    simpa [spf1_5] using h
  · have hper2 : Function.IsPeriodicPt (shiftedSumPrimeFactorsNat 1) 2 L[0] := by
      change (shiftedSumPrimeFactorsNat 1)^[2] L[0] = L[0]
      rw [Function.iterate_succ_apply', Function.iterate_one, h6, spf1_6, spf1_5]
    have hne1 : Function.minimalPeriod (shiftedSumPrimeFactorsNat 1) L[0] ≠ 1 := by
      intro h1
      have hit := Function.iterate_minimalPeriod (f := shiftedSumPrimeFactorsNat 1) (x := L[0])
      rw [h1, Function.iterate_one, h6, spf1_6] at hit
      omega
    have hle2 := hper2.minimalPeriod_le (by decide)
    have hpos2 := hper2.minimalPeriod_pos (by decide)
    have hper : Function.minimalPeriod (shiftedSumPrimeFactorsNat 1) L[0] = 2 := by omega
    right; right
    rw [hper, h6] at h
    simpa [spf1_6] using h

/-- Remark 3.3 witnesses explaining why the proof of Proposition 3.2 fails for `a > 1`. -/
theorem remark_250_witnesses :
    Nat.Prime 3 ∧ Nat.Prime (shiftedSumPrimeFactorsNat 2 3) ∧
      Nat.Prime 11 ∧ Nat.Prime (shiftedSumPrimeFactorsNat 2 11) ∧
      Nat.Prime 7 ∧ 7 < 2 + (7 + 11) / 2 ∧
      7 < (shiftedSumPrimeFactorsNat 11)^[2] 7 ∧ stoppingTime 11 7 = 3 := by
  have h2_3 : shiftedSumPrimeFactorsNat 2 3 = 5 :=
    shiftedSumPrimeFactorsNat_apply_prime 2 (by norm_num)
  have h2_11 : shiftedSumPrimeFactorsNat 2 11 = 13 :=
    shiftedSumPrimeFactorsNat_apply_prime 2 (by norm_num)
  have h11_7 : shiftedSumPrimeFactorsNat 11 7 = 18 :=
    shiftedSumPrimeFactorsNat_apply_prime 11 (by norm_num)
  have h11_18 : shiftedSumPrimeFactorsNat 11 18 = 8 := by
    rw [shiftedSumPrimeFactorsNat_of_not_prime 11 (by norm_num),
      show (18 : ℕ) = 2 * 3 ^ 2 by rfl, sumPrimeFactors_mul (by decide) (by decide),
      sumPrimeFactors_apply_prime Nat.prime_two, sumPrimeFactors_apply_prime_pow Nat.prime_three]
  have h11_8 : shiftedSumPrimeFactorsNat 11 8 = 6 := by
    rw [shiftedSumPrimeFactorsNat_of_not_prime 11 (by norm_num),
      show (8 : ℕ) = 2 ^ 3 by rfl, sumPrimeFactors_apply_prime_pow Nat.prime_two]
  have hiter2 : (shiftedSumPrimeFactorsNat 11)^[2] 7 = 8 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h11_7, h11_18]
  have hiter3 : (shiftedSumPrimeFactorsNat 11)^[3] 7 = 6 := by
    rw [Function.iterate_succ_apply', hiter2, h11_8]
  have hstop : stoppingTime 11 7 = 3 := by
    rw [stoppingTime_eq_iff (by decide)]
    refine ⟨by omega, fun j hj1 hj3 ↦ ?_⟩
    interval_cases j <;> [rw [Function.iterate_one, h11_7]; rw [hiter2]] <;> omega
  refine ⟨by norm_num, ?_, by norm_num, ?_, by norm_num, by omega, ?_, hstop⟩
  · rw [h2_3]; norm_num
  · rw [h2_11]; norm_num
  · omega

end CaseOne

/-! ### Amicable Pairs: Proposition 3.4 and Remark 3.5 Erratum -/

section AmicablePairs

private lemma exists_largest_prime_lt {p : ℕ} (hp3 : 3 < p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ ∀ r : ℕ, r.Prime → r < p → r ≤ q := by
  let S : Finset ℕ := (Finset.range p).filter Nat.Prime
  have h3 : 3 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp3, by decide⟩
  refine ⟨S.max' ⟨3, h3⟩, (Finset.mem_filter.mp (Finset.max'_mem S ⟨3, h3⟩)).2,
    Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem S ⟨3, h3⟩)).1,
    fun r hr hrl ↦ Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrl, hr⟩)⟩

/-- Every prime `p > 3` has at least one composite integer `n ≥ 2` with `B(n) = p`. -/
theorem exists_composite_sumPrimeFactors_eq_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧ sumPrimeFactors n = p := by
  obtain ⟨q, hq_prime, hqp, _⟩ := exists_largest_prime_lt hp3
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hpq2 : 2 ≤ p - q := by rcases hq_prime.eq_two_or_odd with rfl | _ <;> omega
  by_cases hpq_prime : (p - q).Prime
  · refine ⟨q * (p - q), by nlinarith [hq_prime.two_le],
      Nat.not_prime_mul hq_prime.ne_one hpq_prime.ne_one, ?_⟩
    rw [sumPrimeFactors_mul hq_prime.ne_zero (by omega), sumPrimeFactors_apply_prime hq_prime,
      sumPrimeFactors_apply_prime hpq_prime]; omega
  · set r := (p - q).minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    obtain ⟨b, hb⟩ := Nat.minFac_dvd (p - q)
    have hb2 : 2 ≤ b := by
      rcases le_or_gt b 1 with hb1 | hb2
      · interval_cases b
        · simp at hb; omega
        · rw [mul_one] at hb; exact absurd (hb ▸ hr_prime) hpq_prime
      · exact hb2
    have hrb_ge : 4 ≤ r ^ b := calc
      4 = 2 ^ 2 := by decide
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr_prime.two_le 2
      _ ≤ r ^ b := Nat.pow_le_pow_right hr_prime.pos hb2
    refine ⟨q * r ^ b, by nlinarith [hq_prime.two_le],
      Nat.not_prime_mul hq_prime.ne_one (by omega), ?_⟩
    rw [sumPrimeFactors_mul hq_prime.ne_zero (pow_ne_zero b hr_prime.ne_zero),
      sumPrimeFactors_apply_prime hq_prime, sumPrimeFactors_apply_prime_pow hr_prime,
      mul_comm b r, ← hb]; omega

/-- Proposition 3.4 (`\label{amicable}`): every prime `p > 3` occurs in a 2-cycle `(p, B_a(p))`
for some `a ≥ 1`. -/
theorem exists_shift_amicable_pair {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ a : ℕ, 1 ≤ a ∧ shiftedSumPrimeFactorsNat a p ≠ p ∧
      shiftedSumPrimeFactorsNat a (shiftedSumPrimeFactorsNat a p) = p := by
  obtain ⟨n, hn2, hnp, hBn⟩ := exists_composite_sumPrimeFactors_eq_prime hp hp3
  have hn4 : 4 < n := by
    by_contra hle
    rcases le_or_gt n 3 with hn3 | _
    · interval_cases n <;> simp_all [Nat.prime_two, Nat.prime_three]
    · have : n = 4 := by omega
      subst this
      have h4 : sumPrimeFactors 4 = 4 := by
        simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
      rw [h4] at hBn; exact absurd (hBn ▸ hp) (by norm_num)
  have hlt := sumPrimeFactors_lt_self_of_composite hnp hn4
  refine ⟨n - p, by omega, ?_, ?_⟩
  · rw [shiftedSumPrimeFactorsNat_apply_prime (n - p) hp]; omega
  · rw [shiftedSumPrimeFactorsNat_apply_prime (n - p) hp, show p + (n - p) = n by omega,
      shiftedSumPrimeFactorsNat_of_not_prime (n - p) hnp, hBn]

/-- Integer-shift version of Proposition 3.4 (`\label{amicable}`). -/
theorem exists_shift_amicable_pair_int {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∃ a : ℤ, a ≠ 0 ∧ shiftedSumPrimeFactors a p ≠ (p : ℤ) ∧
      shiftedSumPrimeFactorsEndo a (shiftedSumPrimeFactors a p) = (p : ℤ) := by
  obtain ⟨a, ha1, hne, hcyc⟩ := exists_shift_amicable_pair hp hp3
  refine ⟨(a : ℤ), by omega, ?_, ?_⟩
  · rw [← coe_shiftedSumPrimeFactorsNat]; exact_mod_cast hne
  · rw [← coe_shiftedSumPrimeFactorsNat, shiftedSumPrimeFactorsEndo_natCast,
      ← coe_shiftedSumPrimeFactorsNat, hcyc]

/-- Remark 3.5 counterexample at `p = 37`: `248 = 31 * 2^3` is the smallest composite solution to
`B(n) = 37`, strictly smaller than `279 = 31 * 3^2` from choosing the largest prime `3 | 6`. -/
theorem smallest_composite_sumPrimeFactors_eq_37 :
    ¬ Nat.Prime 248 ∧ sumPrimeFactors 248 = 37 ∧
      (∀ n : ℕ, ¬ n.Prime → sumPrimeFactors n = 37 → 248 ≤ n) ∧
      ¬ Nat.Prime 279 ∧ sumPrimeFactors 279 = 37 ∧ 248 < 279 := by
  have h248 : sumPrimeFactors 248 = 37 := by
    rw [show (248 : ℕ) = 31 * 2 ^ 3 by rfl, sumPrimeFactors_mul (by decide) (by decide),
      sumPrimeFactors_apply_prime (by norm_num), sumPrimeFactors_apply_prime_pow Nat.prime_two]
  have h279 : sumPrimeFactors 279 = 37 := by
    rw [show (279 : ℕ) = 31 * 3 ^ 2 by rfl, sumPrimeFactors_mul (by decide) (by decide),
      sumPrimeFactors_apply_prime (by norm_num), sumPrimeFactors_apply_prime_pow Nat.prime_three]
  refine ⟨by norm_num, h248, fun n hnp hBn ↦ ?_, by norm_num, h279, by decide⟩
  have hn2 : 2 ≤ n := by by_contra! hn2; interval_cases n <;> simp at hBn
  let p := n.maxPrimeFac
  have hp_prime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn2
  have hp_dvd : p ∣ n := Nat.maxPrimeFac_dvd
  obtain ⟨m, hm⟩ := hp_dvd
  have hm2 : 2 ≤ m := by
    rcases le_or_gt m 1 with hm1 | hm2
    · interval_cases m
      · simp at hm; omega
      · rw [mul_one] at hm; exact absurd (hm ▸ hp_prime) hnp
    · exact hm2
  have hadd : sumPrimeFactors n = p + sumPrimeFactors m := by
    rw [hm, sumPrimeFactors_mul hp_prime.ne_zero (by omega), sumPrimeFactors_apply_prime hp_prime]
  have hBm : sumPrimeFactors m = 37 - p := by omega
  have hp_lt37 : p < 37 := by have := two_le_sumPrimeFactors_of_two_le hm2; omega
  rcases le_or_gt p 3 with hp3 | hp5
  · have hle : 37 ≤ cardFactors n * p := by
      simpa [p, hBn] using sumPrimeFactors_le_cardFactors_mul_maxPrimeFac n
    have hpow : 2 ^ cardFactors n ≤ n := two_pow_cardFactors_le (by omega)
    have hΩ : 13 ≤ cardFactors n := by
      have : cardFactors n * p ≤ cardFactors n * 3 := Nat.mul_le_mul_left _ hp3; omega
    calc 248 ≤ 2 ^ 13 := by decide
      _ ≤ 2 ^ cardFactors n := Nat.pow_le_pow_right (by decide) hΩ
      _ ≤ n := hpow
  · have hp_ge5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h ↦ by rw [h] at hp_prime; norm_num at hp_prime
      omega
    rcases lt_trichotomy p 31 with hp31 | hp31_eq | hp31
    · have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
      have hsub_np : ¬ (37 - p).Prime := fun hpr ↦ by
        rcases hpr.eq_two_or_odd with h2 | hodd <;> omega
      have hm_np : ¬ m.Prime := fun hmp ↦ by
        rw [sumPrimeFactors_apply_prime hmp] at hBm; exact hsub_np (hBm ▸ hmp)
      have h2m := two_mul_sumPrimeFactors_le_add_four hm2 hm_np; rw [hBm] at h2m
      have h248_Z : (248 : ℤ) ≤ (p : ℤ) * (70 - 2 * (p : ℤ)) := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast hp_ge5
        have : (p : ℤ) ≤ 30 := by exact_mod_cast (by omega : p ≤ 30)
        nlinarith
      have hpm_Z : (p : ℤ) * (70 - 2 * (p : ℤ)) ≤ (p : ℤ) * (m : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hn_Z : (248 : ℤ) ≤ (n : ℤ) :=
        h248_Z.trans (hpm_Z.trans (by exact_mod_cast hm.symm.le))
      exact_mod_cast hn_Z
    · rw [hp31_eq] at hBm hm
      have hm8 : 8 ≤ m := by
        by_contra! hm8
        interval_cases m
        · rw [sumPrimeFactors_apply_prime Nat.prime_two] at hBm; omega
        · rw [sumPrimeFactors_apply_prime Nat.prime_three] at hBm; omega
        · have : sumPrimeFactors 4 = 4 := by
            simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
          omega
        · rw [sumPrimeFactors_apply_prime (by norm_num : Nat.Prime 5)] at hBm; omega
        · have : sumPrimeFactors 6 = 5 := by
            rw [show (6 : ℕ) = 2 * 3 by rfl, sumPrimeFactors_mul (by decide) (by decide),
              sumPrimeFactors_apply_prime Nat.prime_two,
              sumPrimeFactors_apply_prime Nat.prime_three]
          omega
        · rw [sumPrimeFactors_apply_prime (by norm_num : Nat.Prime 7)] at hBm; omega
      omega
    · have : p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 ∨ p = 36 := by omega
      rcases this with h | h | h | h | h <;> rw [h] at hp_prime <;> norm_num at hp_prime

/-- Remark 3.5 prime-selection verification at `p = 37`: `31` is the largest prime less than `37`,
and `3` is the largest prime dividing `37 - 31 = 6`. -/
theorem remark_3_5_largest_prime_lt_37 :
    Nat.Prime 31 ∧ (∀ r : ℕ, r.Prime → r < 37 → r ≤ 31) ∧
      Nat.Prime 3 ∧ 3 ∣ 37 - 31 ∧ (∀ q : ℕ, q.Prime → q ∣ 37 - 31 → q ≤ 3) := by
  refine ⟨by norm_num, fun r hr hrl ↦ ?_, Nat.prime_three, by decide, fun q hq hqd ↦ ?_⟩
  · by_contra! hgt
    have : r = 32 ∨ r = 33 ∨ r = 34 ∨ r = 35 ∨ r = 36 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num at hr
  · have hq6 : q ≤ 6 := Nat.le_of_dvd (by decide) hqd
    interval_cases q <;> first
      | decide
      | exact absurd hq (by decide)
      | exact absurd hqd (by decide)

end AmicablePairs

end Papers.arxiv_1710_10875
