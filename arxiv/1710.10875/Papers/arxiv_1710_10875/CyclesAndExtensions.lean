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

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1710_10875.Iterates

import PaperLib.Dynamics.NilfactorGowers.GreenTao
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Finite Cycles, Explicit Orbits, Ascending Chains, and Extensions of $B_a$ and $\beta_a$

This module formalizes Sections 3.1.3–3.2, Theorem 1.1, Theorem 3.6, Table 1, Corollary 3.7, and
Remark 3.8 of Shekatkar and Wong, *Shifts of the prime divisor function of Alladi and Erdős*
(`arXiv:1710.10875v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on the dynamical definitions, Lemma 3.1, Proposition 3.2, and Proposition 3.4 in
`Papers/arxiv_1710_10875/Iterates.lean`.

## Main declarations

* Theorem 3.6 / Theorem 1.1 (`\label{finite}`): `exists_pos_orbit_enters_Icc_of_pos`,
  `exists_orbit_enters_Icc_of_pos`, `finite_periodicPts_shiftedSumPrimeFactorsNat`,
  `finite_cycles_shiftedSumPrimeFactorsNat`, `eventually_periodic_shiftedSumPrimeFactorsNat`,
  `finite_periodicPts_shiftedSumPrimeFactors_of_ne_zero`,
  `eventually_periodic_shiftedSumPrimeFactors_of_ne_zero`,
  `infinite_fixedPoints_shiftedSumPrimeFactors_zero`,
  `infinite_periodicPts_shiftedSumPrimeFactorsEndo_zero`, `IsShiftedCycleInt`,
  `finite_cycles_shiftedSumPrimeFactorsInt_of_ne_zero`,
  `infinite_cycles_shiftedSumPrimeFactorsInt_zero`.
* Explicit cycles, Table 1, and sign patterns: `cycles_shifted_39`, `table1_cycles_1_to_10`,
  `table1_cycles_11_to_20`, `not_isShiftedCycle_table1_errata`, `cycleSignPattern`,
  `IsShiftedCycle.prime_zero_and_not_prime_last`, `IsShiftedCycle.cycleSignPattern_eq`,
  `sign_pattern_k3_examples`.
* Ascending chains & Corollary 3.7 (`\label{GT}`): `shiftedSumPrimeFactors_gt_self_iff`,
  `shiftedSumPrimeFactors_one_two_gt`, `exists_strictly_increasing_iterates`.
* Remark 3.8 extensions (`B_a` and `β_a`): `intExtSumPrimeFactorsEven`,
  `intExtSumPrimeFactorsOdd`, `ratExtSumPrimeFactorsSub`, `ratExtSumPrimeFactorsDiv`,
  `intExtSumDistinctPrimeFactorsEven`, `intExtSumDistinctPrimeFactorsOdd`,
  `ratExtSumDistinctPrimeFactorsSub`, `ratExtSumDistinctPrimeFactorsDiv`.

## Source correspondence and statement notes

* Section 3.1.3 & Theorem 3.6 / Theorem 1.1 (`AlladiErdos.tex`, lines 101–103 & 279–302),
  explicit cycles at `a = 39` (line 273) & Table 1 (305–325), sign patterns (330–334),
  ascending-step condition (346), Corollary 3.7 (97–99 & 348–354), Remark 3.8 (356–358).
* Theorem 3.6 erratum: `a = 0` fixes every prime
  (`infinite_fixedPoints_shiftedSumPrimeFactors_zero`,
  `infinite_periodicPts_shiftedSumPrimeFactorsEndo_zero`,
  `infinite_cycles_shiftedSumPrimeFactorsInt_zero`).
* Table 1 errata: `(5, 15, 9, 6)` at `a = 9`, `(5, 15, 8, 6)` at `a = 11`, and `(5, 16, 8, 6)` at
  `a = 13` fail (`not_isShiftedCycle_table1_errata`); true cycles are `[5, 14, 9, 6]`,
  `[5, 16, 8, 6]`, and `[5, 18, 8, 6]`.
* Section 3.2 ascending-step erratum (`AlladiErdos.tex:346`): the text states `B_a(n) > n` iff
  `n` is prime and `a > 1`, whereas for `n ≥ 1` and `a : ℤ`, `B_a(n) > n ↔ n.Prime ∧ 0 < a`
  (`shiftedSumPrimeFactors_gt_self_iff`), including `B_1(2) = 3 > 2`
  (`shiftedSumPrimeFactors_one_two_gt`).
-/

public section

namespace Papers.arxiv_1710_10875

open ArithmeticFunction Finset

/-! ### Finite Cycles and Bounded Orbits: Theorem 3.6 / Theorem 1.1 -/

section FiniteCycles

private lemma finite_periodicPts_of_eventually_mem {α : Type*} (f : α → α) (S : Set α)
    (hS : S.Finite) (h_enter : ∀ x ∈ Function.periodicPts f, ∃ k : ℕ, f^[k] x ∈ S) :
    (Function.periodicPts f).Finite := by
  have hsub : Function.periodicPts f ⊆
      ⋃ y ∈ S, (fun r : ℕ ↦ f^[r] y) '' Set.Iio (Function.minimalPeriod f y) := by
    intro x hx; obtain ⟨k, hk⟩ := h_enter x hx
    set y := f^[k] x; set p := Function.minimalPeriod f x
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hx
    have hpy : Function.minimalPeriod f y = p := Function.minimalPeriod_apply_iterate hx k
    have hx_per : f^[p] x = x := Function.iterate_minimalPeriod
    set m := k * p - k
    have hmk : m + k = k * p := Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hp_pos)
    have hmy : f^[m] y = x := by
      change f^[m] (f^[k] x) = x
      rw [← Function.iterate_add_apply, hmk, mul_comm, Function.iterate_mul,
        Function.IsFixedPt.iterate hx_per k]
    exact Set.mem_iUnion₂.mpr ⟨y, hk, m % Function.minimalPeriod f y,
      Nat.mod_lt m (by rw [hpy]; exact hp_pos),
      by dsimp only; rw [Function.iterate_mod_minimalPeriod_eq, hmy]⟩
  exact (hS.biUnion fun y _ ↦ (Set.finite_Iio (Function.minimalPeriod f y)).image _).subset hsub

private lemma eventuallyPeriodic_of_pos_orbit_enters {α : Type*} (f : α → α)
    (P : α → Prop) (S : Finset α) (hP_step : ∀ x, P x → P (f x))
    (h_enter : ∀ x, P x → ∃ k : ℕ, 1 ≤ k ∧ f^[k] x ∈ S)
    {x : α} (hx : P x) : IsEventuallyPeriodicPt f x := by
  classical
  have hP_iter : ∀ m y, P y → P (f^[m] y) := fun m y hy ↦ by
    induction m with
    | zero => exact hy
    | succ m ih => rw [Function.iterate_succ_apply']; exact hP_step _ ih
  let stepLen : α → ℕ := fun y ↦ if h : P y then Nat.find (h_enter y h) else 1
  let t : ℕ → ℕ := Nat.rec 0 fun _ ti ↦ ti + stepLen (f^[ti] x)
  have ht_P : ∀ i : ℕ, P (f^[t i] x) := fun i ↦ by
    induction i with | zero => exact hx | succ i _ => exact hP_iter _ x hx
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ by
    have h1 : 1 ≤ stepLen (f^[t i] x) := by
      dsimp only [stepLen]; rw [dite_eq_left (ht_P i)]
      exact (Nat.find_spec (h_enter _ (ht_P i))).1
    change t i < t i + stepLen (f^[t i] x); omega
  have ht_mem : ∀ i : ℕ, f^[t (i + 1)] x ∈ S := fun i ↦ by
    change f^[t i + stepLen (f^[t i] x)] x ∈ S
    rw [add_comm, Function.iterate_add_apply]
    dsimp only [stepLen]; rw [dite_eq_left (ht_P i)]
    exact (Nat.find_spec (h_enter _ (ht_P i))).2
  have hinj : ¬ Function.Injective (fun i : Fin (S.card + 1) ↦
      (⟨f^[t (i.1 + 1)] x, ht_mem i.1⟩ : S)) := fun h_inj ↦ by
    have := Fintype.card_le_of_injective _ h_inj; simp at this
  rw [Function.Injective] at hinj; push Not at hinj
  obtain ⟨i, j, hij_val, hij_ne⟩ := hinj
  have hval : f^[t (i.1 + 1)] x = f^[t (j.1 + 1)] x := Subtype.ext_iff.mp hij_val
  rcases lt_trichotomy i.1 j.1 with hij | hij | hji
  · have hk_lt : t (i.1 + 1) < t (j.1 + 1) := ht_strict (show i.1 + 1 < j.1 + 1 by omega)
    refine (isEventuallyPeriodicPt_iff_exists_add f x).mpr
      ⟨t (i.1 + 1), t (j.1 + 1) - t (i.1 + 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel' hk_lt.le, hval]
  · exact absurd (Fin.ext hij) hij_ne
  · have hk_lt : t (j.1 + 1) < t (i.1 + 1) := ht_strict (show j.1 + 1 < i.1 + 1 by omega)
    refine (isEventuallyPeriodicPt_iff_exists_add f x).mpr
      ⟨t (j.1 + 1), t (i.1 + 1) - t (j.1 + 1), by omega, ?_⟩
    rw [Nat.add_sub_cancel' hk_lt.le, hval.symm]

private lemma shiftedSumPrimeFactorsNat_ge_two {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ shiftedSumPrimeFactorsNat a n := by
  by_cases hp : n.Prime
  · rw [shiftedSumPrimeFactorsNat_apply_prime a hp]; omega
  · rw [shiftedSumPrimeFactorsNat_of_not_prime a hp]
    exact (four_le_sumPrimeFactors_of_composite hn hp).trans' (by decide)

private lemma exists_descent_of_gt {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 2 * a ^ 2 + 10 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsNat a)^[k] n < n ∧
      2 ≤ (shiftedSumPrimeFactorsNat a)^[k] n := by
  have hn2 : 2 ≤ n := by omega
  by_cases hp : n.Prime
  · obtain ⟨s, hs_prime, hsa, hs2a⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
    have hcop_sa : Nat.Coprime s a :=
      hs_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha hsa)
    have hex_k : ∃ k : ℕ, 1 ≤ k ∧ k ≤ s ∧ ¬ (n + k * a).Prime := by
      have hbez : (1 : ℤ) = (s : ℤ) * Int.gcdA s a + (a : ℤ) * Int.gcdB s a := by
        simpa [show Int.gcd s a = 1 from hcop_sa] using Int.gcd_eq_gcd_ab (s : ℤ) (a : ℤ)
      let z : ℤ := (-(n : ℤ) * Int.gcdB s a) % (s : ℤ)
      have hz_nn : 0 ≤ z := Int.emod_nonneg _ (by exact_mod_cast hs_prime.ne_zero)
      have hz_lt : z < s := Int.emod_lt_of_pos _ (by exact_mod_cast hs_prime.pos)
      let r : ℕ := z.toNat
      have hr_dvd : s ∣ n + r * a := by
        have hmod : ((n : ℤ) + z * (a : ℤ)) % (s : ℤ) = 0 := by
          rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
          have heq : (n : ℤ) + -(n : ℤ) * Int.gcdB s a * (a : ℤ) =
              (s : ℤ) * ((n : ℤ) * Int.gcdA s a) := by
            calc (n : ℤ) + -(n : ℤ) * Int.gcdB s a * (a : ℤ)
                = (n : ℤ) * 1 - (n : ℤ) * Int.gcdB s a * (a : ℤ) := by ring
              _ = (n : ℤ) * ((s : ℤ) * Int.gcdA s a + (a : ℤ) * Int.gcdB s a) -
                    (n : ℤ) * Int.gcdB s a * (a : ℤ) := by rw [← hbez]
              _ = (s : ℤ) * ((n : ℤ) * Int.gcdA s a) := by ring
          rw [heq, Int.mul_emod_right]
        refine Int.natCast_dvd_natCast.mp ?_
        have hr_eq : (r : ℤ) = z := Int.toNat_of_nonneg hz_nn
        push_cast; rw [hr_eq]; exact Int.dvd_of_emod_eq_zero hmod
      obtain ⟨k, hk1, hks, hkdvd⟩ : ∃ k : ℕ, 1 ≤ k ∧ k ≤ s ∧ s ∣ n + k * a := by
        rcases eq_or_ne r 0 with hr0 | hr0
        · exact ⟨s, hs_prime.pos, le_rfl,
            by rw [hr0, zero_mul, add_zero] at hr_dvd; exact dvd_add hr_dvd (dvd_mul_right s a)⟩
        · exact ⟨r, Nat.pos_of_ne_zero hr0, by omega, hr_dvd⟩
      have hs_lt : s < n + k * a := by
        have : 2 * a ≤ 2 * a ^ 2 + 10 := by nlinarith
        omega
      exact ⟨k, hk1, hks, fun hpr ↦ by
        rcases hpr.eq_one_or_self_of_dvd s hkdvd with h1 | _
        · exact hs_prime.ne_one h1
        · omega⟩
    classical
    let k0 := Nat.find hex_k; have hk0 := Nat.find_spec hex_k
    have h_iter : ∀ j ≤ k0, (shiftedSumPrimeFactorsNat a)^[j] n = n + j * a := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_prime : (n + j * a).Prime := by
          rcases eq_or_ne j 0 with rfl | hj0
          · simpa using hp
          · by_contra hj_np
            have := Nat.find_min' hex_k ⟨Nat.pos_of_ne_zero hj0, by omega, hj_np⟩; omega
        rw [Function.iterate_succ_apply', ih (by omega),
          shiftedSumPrimeFactorsNat_apply_prime a hj_prime]; ring
    have hlast : (shiftedSumPrimeFactorsNat a)^[k0 + 1] n = sumPrimeFactors (n + k0 * a) := by
      rw [Function.iterate_succ_apply', h_iter k0 le_rfl,
        shiftedSumPrimeFactorsNat_of_not_prime a hk0.2.2]
    have hB_ub := two_mul_sumPrimeFactors_le_add_four (n := n + k0 * a) (by omega) hk0.2.2
    have hB_lb := four_le_sumPrimeFactors_of_composite (n := n + k0 * a) (by omega) hk0.2.2
    have hk0a_le : k0 * a ≤ 2 * a ^ 2 := (Nat.mul_le_mul_right a hk0.2.1).trans (by nlinarith)
    refine ⟨k0 + 1, by omega, ?_, ?_⟩ <;> rw [hlast] <;> omega
  · refine ⟨1, le_rfl, ?_, ?_⟩ <;>
      rw [Function.iterate_one, shiftedSumPrimeFactorsNat_of_not_prime a hp]
    · exact sumPrimeFactors_lt_self_of_composite hp (by nlinarith)
    · exact (four_le_sumPrimeFactors_of_composite hn2 hp).trans' (by decide)

private lemma exists_orbit_enters_Icc_above {a : ℕ} (ha : 1 ≤ a) :
    ∀ u : ℕ, 2 * a ^ 2 + 10 < u →
      ∃ j : ℕ, 1 ≤ j ∧ (shiftedSumPrimeFactorsNat a)^[j] u ∈ Finset.Icc 2 (2 * a ^ 2 + 10) := by
  intro u hu
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    obtain ⟨j1, hj1, hlt, hge⟩ := exists_descent_of_gt ha hu
    rcases le_or_gt ((shiftedSumPrimeFactorsNat a)^[j1] u) (2 * a ^ 2 + 10) with hle | hgt
    · exact ⟨j1, hj1, Finset.mem_Icc.mpr ⟨hge, hle⟩⟩
    · obtain ⟨j2, hj2, hj2_mem⟩ := ih _ hlt hgt
      exact ⟨j2 + j1, by omega, by rwa [Function.iterate_add_apply]⟩

/-- Stronger form of Theorem 3.6 / Theorem 1.1: for `a ≥ 1` and `n ≥ 2`, the orbit of `n`
reaches `Finset.Icc 2 (2 * a ^ 2 + 10)` in at least `1` step. -/
theorem exists_pos_orbit_enters_Icc_of_pos {a : ℕ} (ha : 1 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsNat a)^[k] n ∈ Finset.Icc 2 (2 * a ^ 2 + 10) := by
  rcases le_or_gt n (2 * a ^ 2 + 10) with _ | hnC
  · set m := shiftedSumPrimeFactorsNat a n
    have hm2 : 2 ≤ m := shiftedSumPrimeFactorsNat_ge_two ha hn
    rcases le_or_gt m (2 * a ^ 2 + 10) with hmC | hmC
    · exact ⟨1, le_rfl, Finset.mem_Icc.mpr ⟨hm2, hmC⟩⟩
    · obtain ⟨j, hj, hj_mem⟩ := exists_orbit_enters_Icc_above ha m hmC
      exact ⟨j + 1, by omega, by rwa [Function.iterate_add_apply, Function.iterate_one]⟩
  · exact exists_orbit_enters_Icc_above ha n hnC

/-- Theorem 3.6 / Theorem 1.1 (`\label{finite}`, orbit entry): for `a ≥ 1` and `n ≥ 1`, the orbit
of `n` enters `Finset.Icc 1 (2 * a ^ 2 + 10)`. -/
theorem exists_orbit_enters_Icc_of_pos {a : ℕ} (ha : 1 ≤ a) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, (shiftedSumPrimeFactorsNat a)^[k] n ∈ Finset.Icc 1 (2 * a ^ 2 + 10) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨0, ?_⟩
    simp only [Function.iterate_zero_apply]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  · obtain ⟨k, _, hk⟩ := exists_pos_orbit_enters_Icc_of_pos ha hn2
    have h1 := (Finset.mem_Icc.mp hk).1
    exact ⟨k, Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hk).2⟩⟩

/-- Theorem 3.6 / Theorem 1.1 (`\label{finite}`): for every `a ≥ 1`, `B_a` has only finitely many
periodic points in `ℕ`. -/
theorem finite_periodicPts_shiftedSumPrimeFactorsNat {a : ℕ} (ha : 1 ≤ a) :
    (Function.periodicPts (shiftedSumPrimeFactorsNat a)).Finite := by
  refine finite_periodicPts_of_eventually_mem (shiftedSumPrimeFactorsNat a)
    (Finset.Icc 0 (2 * a ^ 2 + 10) : Set ℕ) (Finset.finite_toSet _) fun x _ ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := exists_orbit_enters_Icc_of_pos ha x (Nat.pos_of_ne_zero hx0)
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hk).2⟩)⟩

/-- Theorem 3.6 / Theorem 1.1 (`\label{finite}`): for every `a ≥ 1`, there are only finitely many
cycles under `shiftedSumPrimeFactorsNat a`. -/
theorem finite_cycles_shiftedSumPrimeFactorsNat {a : ℕ} (ha : 1 ≤ a) :
    {L : List ℕ | IsShiftedCycle a L}.Finite := by
  let φ : ℕ → List ℕ := fun x ↦
    (List.range (Function.minimalPeriod (shiftedSumPrimeFactorsNat a) x)).map
      (fun k ↦ (shiftedSumPrimeFactorsNat a)^[k] x)
  have hsub : {L : List ℕ | IsShiftedCycle a L} ⊆
      φ '' Function.periodicPts (shiftedSumPrimeFactorsNat a) := fun L hL ↦
    ⟨L[0]'(List.length_pos_of_ne_nil hL.nonempty), hL.mem_periodicPts (List.getElem_mem _),
      hL.eq_map_range_getElem_zero.symm⟩
  exact ((finite_periodicPts_shiftedSumPrimeFactorsNat ha).image φ).subset hsub

/-- Theorem 3.6 / Theorem 1.1 (`\label{finite}`): for every `a ≥ 1`, every `n : ℕ` is eventually
periodic under `B_a`. -/
theorem eventually_periodic_shiftedSumPrimeFactorsNat {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    IsEventuallyPeriodicShifted a n := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · rw [isEventuallyPeriodicShifted_iff]
    interval_cases n
    · exact ⟨0, Function.mk_mem_periodicPts Nat.one_pos
        (by change shiftedSumPrimeFactorsNat a 0 = 0; simp)⟩
    · refine ⟨1, Function.mk_mem_periodicPts Nat.one_pos ?_⟩
      change shiftedSumPrimeFactorsNat a ((shiftedSumPrimeFactorsNat a)^[1] 1) =
        (shiftedSumPrimeFactorsNat a)^[1] 1; simp
  · rw [isEventuallyPeriodicShifted_def]
    exact eventuallyPeriodic_of_pos_orbit_enters (shiftedSumPrimeFactorsNat a)
      (fun m ↦ 2 ≤ m) (Finset.Icc 2 (2 * a ^ 2 + 10))
      (fun _ hm ↦ shiftedSumPrimeFactorsNat_ge_two ha hm)
      (fun _ hm ↦ exists_pos_orbit_enters_Icc_of_pos ha hm) hn2

private lemma exists_orbit_enters_Icc_of_neg {a : ℤ} (ha : a < 0) (n : ℤ) :
    ∃ k : ℕ, 1 ≤ k ∧ (shiftedSumPrimeFactorsEndo a)^[k] n ∈ Finset.Icc (0 : ℤ) 4 := by
  rcases le_or_gt n 0 with hn0 | hn0
  · refine ⟨1, le_rfl, ?_⟩
    rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_of_nonpos a hn0]; decide
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn0.le).symm⟩
    have hm1 : 1 ≤ m := by omega
    clear hn0
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases le_or_gt m 4 with hm4 | hm4
      · interval_cases m
        · refine ⟨1, le_rfl, ?_⟩
          rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_natCast, shiftedSumPrimeFactors_one]
          decide
        · rcases le_or_gt ((2 : ℤ) + a) 0 with hle | hgt
          · refine ⟨2, by decide, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one,
              shiftedSumPrimeFactorsEndo_natCast,
              shiftedSumPrimeFactors_apply_prime a Nat.prime_two, Nat.cast_ofNat,
              shiftedSumPrimeFactorsEndo_of_nonpos a hle]; decide
          · refine ⟨1, le_rfl, ?_⟩
            rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_natCast,
              shiftedSumPrimeFactors_apply_prime a Nat.prime_two]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases le_or_gt ((3 : ℤ) + a) 0 with hle | hgt
          · refine ⟨2, by decide, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one,
              shiftedSumPrimeFactorsEndo_natCast,
              shiftedSumPrimeFactors_apply_prime a Nat.prime_three, Nat.cast_ofNat,
              shiftedSumPrimeFactorsEndo_of_nonpos a hle]; decide
          · refine ⟨1, le_rfl, ?_⟩
            rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_natCast,
              shiftedSumPrimeFactors_apply_prime a Nat.prime_three]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · refine ⟨1, le_rfl, ?_⟩
          rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_natCast,
            shiftedSumPrimeFactors_of_not_prime a (by decide)]
          have h4 : sumPrimeFactors 4 = 4 := by
            simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
          rw [h4]; decide
      · by_cases hp : m.Prime
        · rcases le_or_gt ((m : ℤ) + a) 0 with hle | hgt
          · refine ⟨2, by decide, ?_⟩
            rw [Function.iterate_succ_apply', Function.iterate_one,
              shiftedSumPrimeFactorsEndo_natCast, shiftedSumPrimeFactors_apply_prime a hp,
              shiftedSumPrimeFactorsEndo_of_nonpos a hle]; decide
          · obtain ⟨u, hu_eq⟩ : ∃ u : ℕ, (m : ℤ) + a = (u : ℤ) :=
              ⟨((m : ℤ) + a).toNat, (Int.toNat_of_nonneg hgt.le).symm⟩
            rcases eq_or_ne u 0 with rfl | hu0
            · refine ⟨1, le_rfl, ?_⟩
              rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_natCast,
                shiftedSumPrimeFactors_apply_prime a hp, hu_eq]; decide
            · obtain ⟨k, hk1, hk⟩ := ih u (by omega) (by omega)
              refine ⟨k + 1, by omega, ?_⟩
              rw [Function.iterate_add_apply, Function.iterate_one,
                shiftedSumPrimeFactorsEndo_natCast, shiftedSumPrimeFactors_apply_prime a hp, hu_eq]
              exact hk
        · have hlt := sumPrimeFactors_lt_self_of_composite hp hm4
          have h4 := four_le_sumPrimeFactors_of_composite (by omega : 2 ≤ m) hp
          obtain ⟨k, hk1, hk⟩ := ih (sumPrimeFactors m) hlt (by omega)
          refine ⟨k + 1, by omega, ?_⟩
          rw [Function.iterate_add_apply, Function.iterate_one,
            shiftedSumPrimeFactorsEndo_natCast, shiftedSumPrimeFactors_of_not_prime a hp]
          exact hk

/-- Integer-shift Theorem 3.6: for every `a ≠ 0`, `shiftedSumPrimeFactorsEndo a` has finitely
many periodic points in `ℤ`. -/
theorem finite_periodicPts_shiftedSumPrimeFactors_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    (Function.periodicPts (shiftedSumPrimeFactorsEndo a)).Finite := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · exact finite_periodicPts_of_eventually_mem (shiftedSumPrimeFactorsEndo a)
      (Finset.Icc (0 : ℤ) 4 : Set ℤ) (Finset.finite_toSet _) fun x _ ↦
      let ⟨k, _, hk⟩ := exists_orbit_enters_Icc_of_neg ha_neg x; ⟨k, hk⟩
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = (b : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha_pos.le).symm⟩
    have hsub : Function.periodicPts (shiftedSumPrimeFactorsEndo (b : ℤ)) ⊆
        ((↑) : ℕ → ℤ) '' Function.periodicPts (shiftedSumPrimeFactorsNat b) := by
      intro x hx; obtain ⟨y, hy⟩ := Function.periodicPts_subset_range hx
      have hx_nn : 0 ≤ x := by
        rw [← hy, shiftedSumPrimeFactorsEndo_def]; split_ifs
        · rw [← coe_shiftedSumPrimeFactorsNat]; exact Int.natCast_nonneg _
        · exact le_rfl
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = (m : ℤ) := ⟨x.toNat, (Int.toNat_of_nonneg hx_nn).symm⟩
      obtain ⟨p, hp0, hp⟩ := Function.mem_periodicPts.mp hx
      refine ⟨m, Function.mk_mem_periodicPts hp0 ?_, rfl⟩
      change (shiftedSumPrimeFactorsNat b)^[p] m = m
      have hp' : (shiftedSumPrimeFactorsEndo (b : ℤ))^[p] (m : ℤ) = (m : ℤ) := hp
      rw [iterate_shiftedSumPrimeFactorsEndo_natCast] at hp'; exact_mod_cast hp'
    exact ((finite_periodicPts_shiftedSumPrimeFactorsNat (by omega : 1 ≤ b)).image _).subset hsub

/-- Integer-shift Theorem 3.6: for every `a ≠ 0`, every `n : ℤ` is eventually periodic under
`shiftedSumPrimeFactorsEndo a`. -/
theorem eventually_periodic_shiftedSumPrimeFactors_of_ne_zero {a : ℤ} (ha : a ≠ 0) (n : ℤ) :
    IsEventuallyPeriodicShiftedInt a n := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [isEventuallyPeriodicShiftedInt_def]
    exact eventuallyPeriodic_of_pos_orbit_enters (shiftedSumPrimeFactorsEndo a)
      (fun _ ↦ True) (Finset.Icc (0 : ℤ) 4) (fun _ _ ↦ trivial)
      (fun m _ ↦ exists_orbit_enters_Icc_of_neg ha_neg m) trivial
  · obtain ⟨b, rfl⟩ : ∃ b : ℕ, a = (b : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha_pos.le).symm⟩
    rcases le_or_gt n 0 with hn0 | hn0
    · rw [isEventuallyPeriodicShiftedInt_iff]
      refine ⟨1, Function.mk_mem_periodicPts Nat.one_pos ?_⟩
      change (shiftedSumPrimeFactorsEndo (b : ℤ))^[1]
        ((shiftedSumPrimeFactorsEndo (b : ℤ))^[1] n) =
        (shiftedSumPrimeFactorsEndo (b : ℤ))^[1] n
      rw [Function.iterate_one, shiftedSumPrimeFactorsEndo_of_nonpos _ hn0,
        shiftedSumPrimeFactorsEndo_of_nonpos _ le_rfl]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn0.le).symm⟩
      have hm_per := eventually_periodic_shiftedSumPrimeFactorsNat (by omega : 1 ≤ b) m
      rw [isEventuallyPeriodicShifted_def] at hm_per
      obtain ⟨k, p, hp0, hkp⟩ := (isEventuallyPeriodicPt_iff_exists_add _ m).mp hm_per
      rw [isEventuallyPeriodicShiftedInt_def]
      refine (isEventuallyPeriodicPt_iff_exists_add _ (m : ℤ)).mpr ⟨k, p, hp0, ?_⟩
      rw [iterate_shiftedSumPrimeFactorsEndo_natCast, iterate_shiftedSumPrimeFactorsEndo_natCast,
        hkp]

/-- Theorem 3.6 (`a = 0` counterexample): `B_0 = B` fixes every prime, so `B_0` has infinitely
many fixed points. -/
theorem infinite_fixedPoints_shiftedSumPrimeFactors_zero :
    {n : ℕ | shiftedSumPrimeFactors 0 n = (n : ℤ)}.Infinite := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq, shiftedSumPrimeFactors_zero_left, sumPrimeFactors_apply_prime hp]

/-- The `ℤ`-endomorphism `shiftedSumPrimeFactorsEndo 0` also has infinitely many periodic points. -/
theorem infinite_periodicPts_shiftedSumPrimeFactorsEndo_zero :
    (Function.periodicPts (shiftedSumPrimeFactorsEndo 0)).Infinite := by
  have himg := infinite_fixedPoints_shiftedSumPrimeFactors_zero.image Int.ofNat_injective.injOn
  refine himg.mono ?_
  rintro _ ⟨n, hn, rfl⟩
  refine Function.mk_mem_periodicPts Nat.one_pos ?_
  change shiftedSumPrimeFactorsEndo 0 (n : ℤ) = (n : ℤ); rwa [shiftedSumPrimeFactorsEndo_natCast]

/-- A nonempty duplicate-free list `L` forms a cycle under `shiftedSumPrimeFactorsEndo a`. -/
def IsShiftedCycleInt (a : ℤ) (L : List ℤ) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ ∀ i : Fin L.length,
    shiftedSumPrimeFactorsEndo a L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))

/-- Definitional unfolding of `IsShiftedCycleInt`. -/
theorem isShiftedCycleInt_def (a : ℤ) (L : List ℤ) :
    IsShiftedCycleInt a L = (L ≠ [] ∧ L.Nodup ∧ ∀ i : Fin L.length,
      shiftedSumPrimeFactorsEndo a L[i] =
        L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i))) := by
  rfl

theorem IsShiftedCycleInt.nonempty {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L) : L ≠ [] := by
  rw [isShiftedCycleInt_def] at hL; exact hL.1

theorem IsShiftedCycleInt.nodup {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L) : L.Nodup := by
  rw [isShiftedCycleInt_def] at hL; exact hL.2.1

theorem IsShiftedCycleInt.step {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L)
    (i : Fin L.length) :
    shiftedSumPrimeFactorsEndo a L[i] = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Fin.pos i)) := by
  rw [isShiftedCycleInt_def] at hL; exact hL.2.2 i

theorem IsShiftedCycleInt.iterate_getElem {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L)
    (i : Fin L.length) (k : ℕ) :
    (shiftedSumPrimeFactorsEndo a)^[k] L[i] =
      L[(i.1 + k) % L.length]'(Nat.mod_lt _ (Fin.pos i)) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hstep := hL.step ⟨(i.1 + k) % L.length, Nat.mod_lt _ hlen⟩
    simp only [Fin.getElem_fin, Nat.mod_add_mod, add_assoc] at hstep ⊢; exact hstep

theorem IsShiftedCycleInt.isPeriodicPt_getElem {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L)
    (i : Fin L.length) : Function.IsPeriodicPt (shiftedSumPrimeFactorsEndo a) L.length L[i] := by
  change (shiftedSumPrimeFactorsEndo a)^[L.length] L[i] = L[i]
  rw [hL.iterate_getElem i L.length]; congr 1; simp [Nat.mod_eq_of_lt i.isLt]

theorem IsShiftedCycleInt.minimalPeriod_getElem {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L)
    (i : Fin L.length) :
    Function.minimalPeriod (shiftedSumPrimeFactorsEndo a) L[i] = L.length := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hper := hL.isPeriodicPt_getElem i
  refine le_antisymm (hper.minimalPeriod_le hlen) ?_
  by_contra! hlt
  set d := Function.minimalPeriod (shiftedSumPrimeFactorsEndo a) L[i]
  have hd_pos : 0 < d := hper.minimalPeriod_pos hlen
  have hfix : (shiftedSumPrimeFactorsEndo a)^[d] L[i] = L[i] := Function.iterate_minimalPeriod
  rw [hL.iterate_getElem i d] at hfix
  have hid := hL.nodup.getElem_inj_iff.mp hfix
  rcases lt_or_ge (i.1 + d) L.length with hsum | hsum
  · rw [Nat.mod_eq_of_lt hsum] at hid; omega
  · have hsub : i.1 + d - L.length < L.length := by omega
    have hmod_eq : (i.1 + d) % L.length = i.1 + d - L.length := by
      rw [← Nat.mod_eq_of_lt hsub, ← Nat.add_mod_right (i.1 + d - L.length) L.length]
      congr 1; omega
    rw [hmod_eq] at hid; omega

theorem IsShiftedCycleInt.mem_periodicPts {a : ℤ} {L : List ℤ} (hL : IsShiftedCycleInt a L)
    {x : ℤ} (hx : x ∈ L) : x ∈ Function.periodicPts (shiftedSumPrimeFactorsEndo a) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact Function.mk_mem_periodicPts (List.length_pos_of_ne_nil hL.nonempty)
    (hL.isPeriodicPt_getElem ⟨i, hi⟩)

theorem IsShiftedCycleInt.eq_map_range_getElem_zero {a : ℤ} {L : List ℤ}
    (hL : IsShiftedCycleInt a L) :
    L = (List.range (Function.minimalPeriod (shiftedSumPrimeFactorsEndo a)
      (L[0]'(List.length_pos_of_ne_nil hL.nonempty)))).map
        (fun k ↦ (shiftedSumPrimeFactorsEndo a)^[k]
          (L[0]'(List.length_pos_of_ne_nil hL.nonempty))) := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL.nonempty
  have hm := hL.minimalPeriod_getElem ⟨0, hlen⟩
  simp only [Fin.getElem_fin] at hm; rw [hm]
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  have hit := hL.iterate_getElem ⟨0, hlen⟩ i
  simp only [Fin.getElem_fin, zero_add, Nat.mod_eq_of_lt hi1] at hit; exact hit.symm

/-- Theorem 3.6 / Theorem 1.1 (`\label{finite}` over `ℤ`): for every `a ≠ 0`, there are only
finitely many cycles under `shiftedSumPrimeFactorsEndo a`. -/
theorem finite_cycles_shiftedSumPrimeFactorsInt_of_ne_zero {a : ℤ} (ha : a ≠ 0) :
    {L : List ℤ | IsShiftedCycleInt a L}.Finite := by
  let φ : ℤ → List ℤ := fun x ↦
    (List.range (Function.minimalPeriod (shiftedSumPrimeFactorsEndo a) x)).map
      (fun k ↦ (shiftedSumPrimeFactorsEndo a)^[k] x)
  have hsub : {L : List ℤ | IsShiftedCycleInt a L} ⊆
      φ '' Function.periodicPts (shiftedSumPrimeFactorsEndo a) := fun L hL ↦
    ⟨L[0]'(List.length_pos_of_ne_nil hL.nonempty), hL.mem_periodicPts (List.getElem_mem _),
      hL.eq_map_range_getElem_zero.symm⟩
  exact ((finite_periodicPts_shiftedSumPrimeFactors_of_ne_zero ha).image φ).subset hsub

/-- Theorem 3.6 (`a = 0` counterexample over `ℤ`): `shiftedSumPrimeFactorsEndo 0` has infinitely
many 1-cycles `[(p : ℤ)]` indexed by primes `p`. -/
theorem infinite_cycles_shiftedSumPrimeFactorsInt_zero :
    {L : List ℤ | IsShiftedCycleInt 0 L}.Infinite := by
  have himg := Nat.infinite_setOfPred_prime.image
    (f := fun p : ℕ ↦ [(p : ℤ)]) (fun p _ q _ h ↦ by simpa using h)
  refine himg.mono ?_
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨by simp, by simp, fun i ↦ ?_⟩
  fin_cases i
  simp [shiftedSumPrimeFactorsEndo_natCast, shiftedSumPrimeFactors_zero_left,
    sumPrimeFactors_apply_prime hp]

end FiniteCycles

/-! ### Explicit Cycles, Table 1, Errata, and Sign Patterns -/

section ExplicitCycles

private abbrev spf := sumPrimeFactors

private lemma spf_pp {p k : ℕ} (hp : p.Prime) : spf (p ^ k) = k * p :=
  sumPrimeFactors_apply_prime_pow hp

private lemma spf_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : spf (p * q) = p + q := by
  rw [spf, sumPrimeFactors_mul hp.ne_zero hq.ne_zero, sumPrimeFactors_apply_prime hp,
    sumPrimeFactors_apply_prime hq]

private lemma spf_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : spf (p ^ 2 * q) = 2 * p + q := by
  rw [spf, sumPrimeFactors_mul (pow_ne_zero 2 hp.ne_zero) hq.ne_zero,
    sumPrimeFactors_apply_prime_pow hp, sumPrimeFactors_apply_prime hq]

private lemma spf_p3q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : spf (p ^ 3 * q) = 3 * p + q := by
  rw [spf, sumPrimeFactors_mul (pow_ne_zero 3 hp.ne_zero) hq.ne_zero,
    sumPrimeFactors_apply_prime_pow hp, sumPrimeFactors_apply_prime hq]

private lemma spf_pq2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : spf (p * q ^ 2) = p + 2 * q := by
  rw [spf, sumPrimeFactors_mul hp.ne_zero (pow_ne_zero 2 hq.ne_zero),
    sumPrimeFactors_apply_prime hp, sumPrimeFactors_apply_prime_pow hq]

private lemma spf_6 : spf 6 = 5 := spf_pq Nat.prime_two Nat.prime_three
private lemma spf_8 : spf 8 = 6 := spf_pp (k := 3) Nat.prime_two
private lemma spf_9 : spf 9 = 6 := spf_pp (k := 2) Nat.prime_three
private lemma spf_10 : spf 10 = 7 := spf_pq Nat.prime_two (by decide : Nat.Prime 5)
private lemma spf_12 : spf 12 = 7 := spf_p2q Nat.prime_two Nat.prime_three
private lemma spf_14 : spf 14 = 9 := spf_pq Nat.prime_two (by decide : Nat.Prime 7)
private lemma spf_15 : spf 15 = 8 := spf_pq Nat.prime_three (by decide : Nat.Prime 5)
private lemma spf_16 : spf 16 = 8 := spf_pp (k := 4) Nat.prime_two
private lemma spf_18 : spf 18 = 8 := spf_pq2 Nat.prime_two Nat.prime_three
private lemma spf_20 : spf 20 = 9 := spf_p2q Nat.prime_two (by decide : Nat.Prime 5)
private lemma spf_21 : spf 21 = 10 := spf_pq Nat.prime_three (by decide : Nat.Prime 7)
private lemma spf_22 : spf 22 = 13 := spf_pq Nat.prime_two (by decide : Nat.Prime 11)
private lemma spf_24 : spf 24 = 9 := spf_p3q Nat.prime_two Nat.prime_three
private lemma spf_25 : spf 25 = 10 := spf_pp (k := 2) (by decide : Nat.Prime 5)
private lemma spf_27 : spf 27 = 9 := spf_pp (k := 3) Nat.prime_three
private lemma spf_28 : spf 28 = 11 := spf_p2q Nat.prime_two (by decide : Nat.Prime 7)
private lemma spf_30 : spf 30 = 10 := by
  rw [show (30 : ℕ) = 2 * 15 by rfl, spf, sumPrimeFactors_mul (by decide) (by decide),
    sumPrimeFactors_apply_prime Nat.prime_two, spf_15]
private lemma spf_33 : spf 33 = 14 := spf_pq Nat.prime_three (by decide : Nat.Prime 11)
private lemma spf_34 : spf 34 = 19 := spf_pq Nat.prime_two (by decide : Nat.Prime 17)
private lemma spf_39 : spf 39 = 16 := spf_pq Nat.prime_three (by decide : Nat.Prime 13)
private lemma spf_44 : spf 44 = 15 := spf_p2q Nat.prime_two (by decide : Nat.Prime 11)
private lemma spf_46 : spf 46 = 25 := spf_pq Nat.prime_two (by decide : Nat.Prime 23)
private lemma spf_52 : spf 52 = 17 := spf_p2q Nat.prime_two (by decide : Nat.Prime 13)
private lemma spf_56 : spf 56 = 13 := spf_p3q Nat.prime_two (by decide : Nat.Prime 7)
private lemma spf_65 : spf 65 = 18 := spf_pq (p := 5) (q := 13) (by decide) (by decide)
private lemma spf_77 : spf 77 = 18 := spf_pq (p := 7) (q := 11) (by decide) (by decide)
private lemma spf_82 : spf 82 = 43 := spf_pq Nat.prime_two (by decide : Nat.Prime 41)
private lemma spf_405 : spf 405 = 17 := by
  rw [show (405 : ℕ) = 5 * 3 ^ 4 by rfl, spf, sumPrimeFactors_mul (by decide) (by decide),
    sumPrimeFactors_apply_prime (by norm_num : Nat.Prime 5), spf_pp (k := 4) Nat.prime_three]

private lemma step_prime (a p : ℕ) (hp : p.Prime) : shiftedSumPrimeFactorsNat a p = p + a :=
  shiftedSumPrimeFactorsNat_apply_prime a hp

private lemma step_comp (a n : ℕ) (hnp : ¬ n.Prime) :
    shiftedSumPrimeFactorsNat a n = sumPrimeFactors n :=
  shiftedSumPrimeFactorsNat_of_not_prime a hnp

private def ChainStep (a head : ℕ) : List ℕ → Prop
  | [] => True
  | [x] => shiftedSumPrimeFactorsNat a x = head
  | x :: y :: rest => shiftedSumPrimeFactorsNat a x = y ∧ ChainStep a head (y :: rest)

private lemma chainStep_getElem {a head : ℕ} :
    ∀ (L : List ℕ), ChainStep a head L → ∀ (i : ℕ) (hi : i < L.length),
      shiftedSumPrimeFactorsNat a L[i] = if h : i + 1 < L.length then L[i + 1] else head
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | [x], hx, i, hi => by
    obtain rfl : i = 0 := by simp at hi; omega
    simpa [ChainStep] using hx
  | x :: y :: rest, hxy, i, hi => by
    rcases i with _ | j
    · simpa using hxy.1
    · have := chainStep_getElem (y :: rest) hxy.2 j (by simp at hi ⊢; omega)
      simpa using this

private lemma isShiftedCycle_of_chainStep {a head : ℕ} {xs : List ℕ}
    (hnodup : (head :: xs).Nodup) (hchain : ChainStep a head (head :: xs)) :
    IsShiftedCycle a (head :: xs) := by
  rw [isShiftedCycle_def]
  refine ⟨by simp, hnodup, fun i ↦ ?_⟩
  have h := chainStep_getElem (head :: xs) hchain i.1 i.isLt
  simp only [Fin.getElem_fin]
  split_ifs at h with hlt
  · exact h.trans (by congr 1; exact (Nat.mod_eq_of_lt hlt).symm)
  · have hmod : (i.1 + 1) % (head :: xs).length = 0 := by
      have : i.1 + 1 = (head :: xs).length := by have := i.isLt; omega
      rw [this, Nat.mod_self]
    have h0 : (head :: xs)[(i.1 + 1) % (head :: xs).length]'(Nat.mod_lt _ (Fin.pos i)) = head := by
      simp only [hmod, List.getElem_cons_zero]
    exact h.trans h0.symm

private lemma all_explicit_cycles :
    (IsShiftedCycle 39 [43, 82] ∧ IsShiftedCycle 39 [13, 52, 17, 56] ∧
      IsShiftedCycle 39 [7, 46, 25, 10] ∧ IsShiftedCycle 39 [5, 44, 15, 8, 6]) ∧
    (IsShiftedCycle 1 [5, 6] ∧ IsShiftedCycle 2 [5, 7, 9, 6] ∧
      IsShiftedCycle 3 [5, 8, 6] ∧ IsShiftedCycle 3 [7, 10] ∧
      IsShiftedCycle 4 [5, 9, 6] ∧ IsShiftedCycle 5 [7, 12] ∧
      IsShiftedCycle 6 [7, 13, 19, 25, 10] ∧ IsShiftedCycle 7 [5, 12, 7, 14, 9, 6] ∧
      IsShiftedCycle 8 [5, 13, 21, 10, 7, 15, 8, 6] ∧
      IsShiftedCycle 9 [5, 14, 9, 6] ∧ IsShiftedCycle 9 [13, 22] ∧
      IsShiftedCycle 10 [5, 15, 8, 6]) ∧
    (IsShiftedCycle 11 [5, 16, 8, 6] ∧
      IsShiftedCycle 12 [5, 17, 29, 41, 53, 65, 18, 8, 6] ∧
      IsShiftedCycle 13 [5, 18, 8, 6] ∧
      IsShiftedCycle 14 [5, 19, 33, 14, 9, 6] ∧ IsShiftedCycle 14 [7, 21, 10] ∧
      IsShiftedCycle 15 [5, 20, 9, 6] ∧ IsShiftedCycle 15 [19, 34] ∧
      IsShiftedCycle 16 [7, 23, 39, 16, 8, 6, 5, 21, 10] ∧
      IsShiftedCycle 17 [7, 24, 9, 6, 5, 22, 13, 30, 10] ∧ IsShiftedCycle 17 [11, 28] ∧
      IsShiftedCycle 18 [5, 23, 41, 59, 77, 18, 8, 6] ∧ IsShiftedCycle 18 [7, 25, 10] ∧
      IsShiftedCycle 19 [5, 24, 9, 6] ∧
      IsShiftedCycle 20 [5, 25, 10, 7, 27, 9, 6]) ∧
    (IsShiftedCycle 3 [5, 8, 6] ∧ IsShiftedCycle 194 [17, 211, 405] ∧
      IsShiftedCycle 2 [5, 7, 9, 6]) := by
  repeat' apply And.intro
  all_goals
    refine isShiftedCycle_of_chainStep (by decide) ?_
    dsimp only [ChainStep]
    repeat' apply And.intro
    all_goals first
      | exact (step_prime _ _ (by norm_num)).trans rfl
      | exact (step_comp _ _ (by norm_num)).trans (by
          first
          | exact spf_6 | exact spf_8 | exact spf_9 | exact spf_10 | exact spf_12
          | exact spf_14 | exact spf_15 | exact spf_16 | exact spf_18 | exact spf_20
          | exact spf_21 | exact spf_22 | exact spf_24 | exact spf_25 | exact spf_27
          | exact spf_28 | exact spf_30 | exact spf_33 | exact spf_34 | exact spf_39
          | exact spf_44 | exact spf_46 | exact spf_52 | exact spf_56 | exact spf_65
          | exact spf_77 | exact spf_82 | exact spf_405)

/-- Line 273 (`a = 39`): the four distinct nontrivial cycles `[43, 82]`, `[13, 52, 17, 56]`,
`[7, 46, 25, 10]`, and `[5, 44, 15, 8, 6]`. -/
theorem cycles_shifted_39 :
    IsShiftedCycle 39 [43, 82] ∧ IsShiftedCycle 39 [13, 52, 17, 56] ∧
      IsShiftedCycle 39 [7, 46, 25, 10] ∧ IsShiftedCycle 39 [5, 44, 15, 8, 6] :=
  all_explicit_cycles.1

/-- Table 1 (`a = 1..10`, lines 313–322), using the corrected cycle `[5, 14, 9, 6]` at `a = 9`. -/
theorem table1_cycles_1_to_10 :
    IsShiftedCycle 1 [5, 6] ∧ IsShiftedCycle 2 [5, 7, 9, 6] ∧
      IsShiftedCycle 3 [5, 8, 6] ∧ IsShiftedCycle 3 [7, 10] ∧
      IsShiftedCycle 4 [5, 9, 6] ∧ IsShiftedCycle 5 [7, 12] ∧
      IsShiftedCycle 6 [7, 13, 19, 25, 10] ∧ IsShiftedCycle 7 [5, 12, 7, 14, 9, 6] ∧
      IsShiftedCycle 8 [5, 13, 21, 10, 7, 15, 8, 6] ∧
      IsShiftedCycle 9 [5, 14, 9, 6] ∧ IsShiftedCycle 9 [13, 22] ∧
      IsShiftedCycle 10 [5, 15, 8, 6] :=
  all_explicit_cycles.2.1

/-- Table 1 (`a = 11..20`, lines 313–322), using the corrected cycles `[5, 16, 8, 6]` at `a = 11`
and `[5, 18, 8, 6]` at `a = 13`. -/
theorem table1_cycles_11_to_20 :
    IsShiftedCycle 11 [5, 16, 8, 6] ∧
      IsShiftedCycle 12 [5, 17, 29, 41, 53, 65, 18, 8, 6] ∧
      IsShiftedCycle 13 [5, 18, 8, 6] ∧
      IsShiftedCycle 14 [5, 19, 33, 14, 9, 6] ∧ IsShiftedCycle 14 [7, 21, 10] ∧
      IsShiftedCycle 15 [5, 20, 9, 6] ∧ IsShiftedCycle 15 [19, 34] ∧
      IsShiftedCycle 16 [7, 23, 39, 16, 8, 6, 5, 21, 10] ∧
      IsShiftedCycle 17 [7, 24, 9, 6, 5, 22, 13, 30, 10] ∧ IsShiftedCycle 17 [11, 28] ∧
      IsShiftedCycle 18 [5, 23, 41, 59, 77, 18, 8, 6] ∧ IsShiftedCycle 18 [7, 25, 10] ∧
      IsShiftedCycle 19 [5, 24, 9, 6] ∧
      IsShiftedCycle 20 [5, 25, 10, 7, 27, 9, 6] :=
  all_explicit_cycles.2.2.1

/-- Table 1 errata (`a = 9, 11, 13`): the printed lists `[5, 15, 9, 6]`, `[5, 15, 8, 6]`, and
`[5, 16, 8, 6]` fail at index `0` because `5 + a` equals `14, 16, 18` respectively. -/
theorem not_isShiftedCycle_table1_errata :
    ¬ IsShiftedCycle 9 [5, 15, 9, 6] ∧
      ¬ IsShiftedCycle 11 [5, 15, 8, 6] ∧
      ¬ IsShiftedCycle 13 [5, 16, 8, 6] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> (
    have := h.step ⟨0, by decide⟩; simp only [Fin.getElem_fin, List.getElem_cons_zero] at this
    rw [shiftedSumPrimeFactorsNat_apply_prime _ (by norm_num)] at this; simp at this)

/-- Sign pattern of a cycle list: `true` (`+`) at primes and `false` (`-`) at composites. -/
def cycleSignPattern (L : List ℕ) : List Bool := L.map (fun n ↦ decide n.Prime)

/-- Definitional unfolding of `cycleSignPattern`. -/
theorem cycleSignPattern_def (L : List ℕ) :
    cycleSignPattern L = L.map (fun n ↦ decide n.Prime) := by rfl

/-- Any nontrivial cycle `L` (`L.length ≥ 2`) rotated so `L[0]` is minimal starts with a prime
(`+`) and ends with a composite (`-`). -/
theorem IsShiftedCycle.prime_zero_and_not_prime_last {a : ℕ} (ha : 1 ≤ a) {L : List ℕ}
    (hL : IsShiftedCycle a L) (hlen2 : 2 ≤ L.length)
    (hmin : ∀ x ∈ L, L[0]'(by omega) ≤ x) :
    (L[0]'(by omega)).Prime ∧ ¬ (L[L.length - 1]'(by omega)).Prime ∧
      2 ≤ L[L.length - 1]'(by omega) := by
  have h01_ne : L[0]'(by omega) ≠ L[1]'(by omega) := fun heq ↦ by
    have := hL.nodup.getElem_inj_iff.mp heq; omega
  have hmin1 : L[0]'(by omega) ≤ L[1]'(by omega) :=
    hmin _ (List.getElem_mem (by omega : 1 < L.length))
  have hmin_last : L[0]'(by omega) ≤ L[L.length - 1]'(by omega) :=
    hmin _ (List.getElem_mem (by omega : L.length - 1 < L.length))
  have hL0_ge2 : 2 ≤ L[0]'(by omega) := by
    by_contra! hlt
    have hstep0 := hL.step ⟨0, by omega⟩
    simp only [Fin.getElem_fin, zero_add, Nat.mod_eq_of_lt (show 1 < L.length by omega)] at hstep0
    rcases (show L[0]'(by omega) = 0 ∨ L[0]'(by omega) = 1 by omega) with h0 | h1
    · rw [h0, shiftedSumPrimeFactorsNat_zero] at hstep0; exact h01_ne (h0.trans hstep0)
    · rw [h1, shiftedSumPrimeFactorsNat_one] at hstep0; omega
  have h0_prime : (L[0]'(by omega)).Prime := by
    by_contra hnp
    have hstep0 := hL.step ⟨0, by omega⟩
    simp only [Fin.getElem_fin, zero_add, Nat.mod_eq_of_lt (show 1 < L.length by omega)] at hstep0
    rw [shiftedSumPrimeFactorsNat_of_not_prime a hnp] at hstep0
    rcases lt_trichotomy (L[0]'(by omega)) 4 with _ | heq4 | hgt4
    · rcases (show L[0]'(by omega) = 2 ∨ L[0]'(by omega) = 3 by omega) with h2 | h3
      · exact absurd (h2 ▸ Nat.prime_two) hnp
      · exact absurd (h3 ▸ Nat.prime_three) hnp
    · have hB4 : sumPrimeFactors 4 = 4 := by
        simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
      rw [heq4, hB4] at hstep0; exact h01_ne (heq4.trans hstep0)
    · have := sumPrimeFactors_lt_self_of_composite hnp hgt4; omega
  have hlast_np : ¬ (L[L.length - 1]'(by omega)).Prime := by
    intro hpr
    have hstep_last := hL.step ⟨L.length - 1, by omega⟩
    have hmod_last : (L.length - 1 + 1) % L.length = 0 := by
      rw [show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    simp only [Fin.getElem_fin, hmod_last] at hstep_last
    rw [shiftedSumPrimeFactorsNat_apply_prime a hpr] at hstep_last; omega
  exact ⟨h0_prime, hlast_np, hL0_ge2.trans hmin_last⟩

/-- Any nontrivial cycle `L` (`L.length ≥ 2`) rotated so `L[0]` is minimal has sign pattern
`true :: mid ++ [false]`, i.e., `(+, ..., -)` (lines 331–333). -/
theorem IsShiftedCycle.cycleSignPattern_eq {a : ℕ} (ha : 1 ≤ a) {L : List ℕ}
    (hL : IsShiftedCycle a L) (hlen2 : 2 ≤ L.length)
    (hmin : ∀ x ∈ L, L[0]'(by omega) ≤ x) :
    ∃ mid : List Bool, cycleSignPattern L = true :: mid ++ [false] := by
  obtain ⟨h0_prime, hlast_np, _⟩ := hL.prime_zero_and_not_prime_last ha hlen2 hmin
  rcases L with _ | ⟨x0, xs⟩
  · simp at hlen2
  · rcases List.eq_nil_or_concat xs with rfl | ⟨midN, xlast, hxs⟩
    · simp at hlen2
    · rw [List.concat_eq_append] at hxs
      subst hxs
      have hx0 : x0.Prime := by simpa using h0_prime
      have hxlast : ¬ xlast.Prime := by
        have hlen_eq : (x0 :: (midN ++ [xlast])).length - 1 = midN.length + 1 := by simp
        simpa [hlen_eq] using hlast_np
      refine ⟨midN.map (fun n ↦ decide n.Prime), ?_⟩
      simp [cycleSignPattern_def, decide_eq_true hx0, decide_eq_false hxlast]

/-- Sign pattern witnesses (lines 331–334): both `k = 3` patterns `(+, -, -)` and `(+, +, -)`
occur (at `a = 3` and `a = 194`), as well as `(+, +, -, -)` for `[5, 7, 9, 6]` at `a = 2`. -/
theorem sign_pattern_k3_examples :
    (IsShiftedCycle 3 [5, 8, 6] ∧ cycleSignPattern [5, 8, 6] = [true, false, false]) ∧
      (IsShiftedCycle 194 [17, 211, 405] ∧
        cycleSignPattern [17, 211, 405] = [true, true, false]) ∧
      (IsShiftedCycle 2 [5, 7, 9, 6] ∧
        cycleSignPattern [5, 7, 9, 6] = [true, true, false, false]) := by
  refine ⟨⟨all_explicit_cycles.2.2.2.1, ?_⟩, ⟨all_explicit_cycles.2.2.2.2.1, ?_⟩,
    ⟨all_explicit_cycles.2.2.2.2.2, ?_⟩⟩ <;> (
    simp only [cycleSignPattern_def, List.map_cons, List.map_nil, List.cons.injEq, and_true,
      decide_eq_true_eq, decide_eq_false_iff_not]
    norm_num)

end ExplicitCycles

/-! ### Ascending Chains: Corollary 3.7 (`\label{GT}`) -/

section AscendingChains

/-- Section 3.2 (`AlladiErdos.tex:346`): for `n ≥ 1` and `a : ℤ`, `B_a(n) > n` if and only if
`n` is prime and `a ≥ 1` (`0 < a`). -/
theorem shiftedSumPrimeFactors_gt_self_iff {a : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) < shiftedSumPrimeFactors a n ↔ n.Prime ∧ 0 < a := by
  rcases eq_or_lt_of_le hn with rfl | _
  · simp [Nat.not_prime_one]
  · by_cases hp : n.Prime
    · rw [shiftedSumPrimeFactors_apply_prime a hp]; simp [hp]
    · rw [shiftedSumPrimeFactors_of_not_prime a hp]
      have hle : sumPrimeFactors n ≤ n := sumPrimeFactors_le_self n
      simp only [hp, false_and, iff_false, not_lt]; exact_mod_cast hle

/-- Counterexample to the `a > 1` claim in Section 3.2 (`AlladiErdos.tex:346`): at `a = 1`
and `n = 2`, `B_1(2) = 3 > 2`. -/
theorem shiftedSumPrimeFactors_one_two_gt : (2 : ℤ) < shiftedSumPrimeFactors 1 2 := by
  rw [shiftedSumPrimeFactors_apply_prime 1 Nat.prime_two]; decide

/-- Corollary 3.7 (`\label{GT}`): for every `k : ℕ`, there exist `n ≥ 1` and `a ≥ 1` such that
both `B_a` and `β_a` strictly increase for `k` iterates starting at `n`. -/
theorem exists_strictly_increasing_iterates (k : ℕ) :
    ∃ n a : ℕ, 1 ≤ n ∧ 1 ≤ a ∧
      (∀ i < k, (shiftedSumPrimeFactorsNat a)^[i] n <
        (shiftedSumPrimeFactorsNat a)^[i + 1] n) ∧
      (∀ i < k, (shiftedSumDistinctPrimeFactorsNat a)^[i] n <
        (shiftedSumDistinctPrimeFactorsNat a)^[i + 1] n) := by
  obtain ⟨n, a, ha0, hap⟩ := Nat.green_tao_theorem (k + 1)
  have hn_prime : n.Prime := by simpa using hap 0 (Nat.zero_lt_succ k)
  have hB : ∀ i ≤ k, (shiftedSumPrimeFactorsNat a)^[i] n = n + i * a := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        shiftedSumPrimeFactorsNat_apply_prime a (hap i (by omega))]; ring
  have hβ : ∀ i ≤ k, (shiftedSumDistinctPrimeFactorsNat a)^[i] n = n + i * a := fun i hi ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        shiftedSumDistinctPrimeFactorsNat_apply_prime a (hap i (by omega))]; ring
  refine ⟨n, a, hn_prime.one_le, ha0, fun i hik ↦ ?_, fun i hik ↦ ?_⟩
  · rw [hB i (by omega), hB (i + 1) (by omega)]; nlinarith
  · rw [hβ i (by omega), hβ (i + 1) (by omega)]; nlinarith

end AscendingChains

/-! ### Extensions to `ℤ` and `ℚ`: Remark 3.8 -/

section Extensions

/-- Even extension of `B_a` to `ℤ` per Remark 3.8 (`B(0) = 0`, `B(±1) = 1`, `B_a(-n) = B_a(n)`). -/
def intExtSumPrimeFactorsEven (a n : ℤ) : ℤ :=
  if n.natAbs = 1 then 1 else shiftedSumPrimeFactors a n.natAbs

/-- Definitional unfolding of `intExtSumPrimeFactorsEven`. -/
theorem intExtSumPrimeFactorsEven_def (a n : ℤ) :
    intExtSumPrimeFactorsEven a n =
      if n.natAbs = 1 then 1 else shiftedSumPrimeFactors a n.natAbs := by rfl

@[simp, grind =] theorem intExtSumPrimeFactorsEven_zero (a : ℤ) :
    intExtSumPrimeFactorsEven a 0 = 0 := by simp [intExtSumPrimeFactorsEven_def]

@[simp, grind =] theorem intExtSumPrimeFactorsEven_one (a : ℤ) :
    intExtSumPrimeFactorsEven a 1 = 1 := by simp [intExtSumPrimeFactorsEven_def]

@[simp, grind =] theorem intExtSumPrimeFactorsEven_neg (a n : ℤ) :
    intExtSumPrimeFactorsEven a (-n) = intExtSumPrimeFactorsEven a n := by
  simp [intExtSumPrimeFactorsEven_def]

theorem intExtSumPrimeFactorsEven_nonneg_of_nonneg {a : ℤ} (ha : 0 ≤ a) (n : ℤ) :
    0 ≤ intExtSumPrimeFactorsEven a n := by
  rw [intExtSumPrimeFactorsEven_def]; split_ifs
  · decide
  · rw [shiftedSumPrimeFactors_def]; split_ifs <;> omega

/-- Odd extension of `B_a` to `ℤ` per Remark 3.8 (`B(0) = 0`, `B(1) = 1`, `B_a(-n) = -B_a(n)`). -/
def intExtSumPrimeFactorsOdd (a n : ℤ) : ℤ :=
  Int.sign n * intExtSumPrimeFactorsEven a n

/-- Definitional unfolding of `intExtSumPrimeFactorsOdd`. -/
theorem intExtSumPrimeFactorsOdd_def (a n : ℤ) :
    intExtSumPrimeFactorsOdd a n = Int.sign n * intExtSumPrimeFactorsEven a n := by rfl

@[simp, grind =] theorem intExtSumPrimeFactorsOdd_zero (a : ℤ) :
    intExtSumPrimeFactorsOdd a 0 = 0 := by simp [intExtSumPrimeFactorsOdd_def]

@[simp, grind =] theorem intExtSumPrimeFactorsOdd_one (a : ℤ) :
    intExtSumPrimeFactorsOdd a 1 = 1 := by simp [intExtSumPrimeFactorsOdd_def]

@[simp, grind =] theorem intExtSumPrimeFactorsOdd_neg (a n : ℤ) :
    intExtSumPrimeFactorsOdd a (-n) = -intExtSumPrimeFactorsOdd a n := by
  rw [intExtSumPrimeFactorsOdd_def, intExtSumPrimeFactorsOdd_def, Int.sign_neg,
    intExtSumPrimeFactorsEven_neg]; ring

theorem intExtSumPrimeFactorsOdd_pos_of_pos {a : ℤ} (ha : 0 ≤ a) {n : ℤ} (hn : 0 < n) :
    0 < intExtSumPrimeFactorsOdd a n := by
  rw [intExtSumPrimeFactorsOdd_def, Int.sign_eq_one_of_pos hn, one_mul,
    intExtSumPrimeFactorsEven_def]
  split_ifs
  · decide
  · have hn2 : 2 ≤ n.natAbs := by omega
    rw [shiftedSumPrimeFactors_def]; split_ifs
    · omega
    · have := two_le_sumPrimeFactors_of_two_le hn2; omega

theorem intExtSumPrimeFactorsOdd_ne_zero_of_ne_zero {a : ℤ} (ha : 0 ≤ a) {n : ℤ} (hn : n ≠ 0) :
    intExtSumPrimeFactorsOdd a n ≠ 0 := by
  rcases lt_or_gt_of_ne hn with hn_neg | hn_pos
  · have := intExtSumPrimeFactorsOdd_pos_of_pos ha (neg_pos.mpr hn_neg)
    rw [intExtSumPrimeFactorsOdd_neg] at this; omega
  · exact (intExtSumPrimeFactorsOdd_pos_of_pos ha hn_pos).ne'

/-- Subtraction extension of `B_a` to `ℚ` per Remark 3.8 (`B_sub(x / y) = B_a(|x|) - B_a(y)`
for reduced fractions `x / y`, using `B_a(1) = 0`), mapping `ℚ` into `ℤ` and `ℚ^[2]` into
nonnegative integers. -/
def ratExtSumPrimeFactorsSub (a : ℤ) (q : ℚ) : ℚ :=
  ((shiftedSumPrimeFactors a q.num.natAbs - shiftedSumPrimeFactors a q.den : ℤ) : ℚ)

/-- Definitional unfolding of `ratExtSumPrimeFactorsSub`. -/
theorem ratExtSumPrimeFactorsSub_def (a : ℤ) (q : ℚ) :
    ratExtSumPrimeFactorsSub a q =
      ((shiftedSumPrimeFactors a q.num.natAbs - shiftedSumPrimeFactors a q.den : ℤ) : ℚ) := by rfl

theorem ratExtSumPrimeFactorsSub_mem_int (a : ℤ) (q : ℚ) :
    ∃ z : ℤ, ratExtSumPrimeFactorsSub a q = (z : ℚ) :=
  ⟨shiftedSumPrimeFactors a q.num.natAbs - shiftedSumPrimeFactors a q.den,
    ratExtSumPrimeFactorsSub_def a q⟩

theorem ratExtSumPrimeFactorsSub_intCast (a n : ℤ) :
    ratExtSumPrimeFactorsSub a (n : ℚ) = (shiftedSumPrimeFactors a n.natAbs : ℚ) := by
  rw [ratExtSumPrimeFactorsSub_def, Rat.num_intCast, Rat.den_intCast,
    shiftedSumPrimeFactors_one, sub_zero]

theorem ratExtSumPrimeFactorsSub_div_of_coprime (a x : ℤ) {y : ℕ} (hy : 0 < y)
    (hxy : x.natAbs.Coprime y) :
    ratExtSumPrimeFactorsSub a ((x : ℚ) / (y : ℚ)) =
      ((shiftedSumPrimeFactors a x.natAbs - shiftedSumPrimeFactors a y : ℤ) : ℚ) := by
  have hyZ : (0 : ℤ) < (y : ℤ) := Int.natCast_pos.mpr hy
  have hcop : Nat.Coprime x.natAbs (y : ℤ).natAbs := by simpa using hxy
  have hnum : ((x : ℚ) / ((y : ℤ) : ℚ)).num = x := Rat.num_div_eq_of_coprime hyZ hcop
  have hden : ((x : ℚ) / ((y : ℤ) : ℚ)).den = y :=
    by exact_mod_cast Rat.den_div_eq_of_coprime hyZ hcop
  rw [ratExtSumPrimeFactorsSub_def, show (y : ℚ) = ((y : ℤ) : ℚ) by simp, hnum, hden]

theorem ratExtSumPrimeFactorsSub_iterate_two_nonneg {a : ℤ} (ha : 0 ≤ a) (q : ℚ) :
    0 ≤ (ratExtSumPrimeFactorsSub a)^[2] q := by
  obtain ⟨z, hz⟩ := ratExtSumPrimeFactorsSub_mem_int a q
  rw [Function.iterate_succ_apply', Function.iterate_one, hz, ratExtSumPrimeFactorsSub_intCast]
  exact Int.cast_nonneg (by rw [shiftedSumPrimeFactors_def]; split_ifs <;> omega)

/-- Quotient extension of `B_a` to `ℚ` per Remark 3.8 (`B_div(x / y) = B_odd(x) / B_odd(y)`
for reduced fractions `x / y`, using `B(1) = 1`, so integers satisfy `B_div(n) = B_odd(n)`). -/
def ratExtSumPrimeFactorsDiv (a : ℤ) (q : ℚ) : ℚ :=
  (intExtSumPrimeFactorsOdd a q.num : ℚ) / (intExtSumPrimeFactorsOdd a q.den : ℚ)

/-- Definitional unfolding of `ratExtSumPrimeFactorsDiv`. -/
theorem ratExtSumPrimeFactorsDiv_def (a : ℤ) (q : ℚ) :
    ratExtSumPrimeFactorsDiv a q =
      (intExtSumPrimeFactorsOdd a q.num : ℚ) / (intExtSumPrimeFactorsOdd a q.den : ℚ) := by rfl

@[simp] theorem ratExtSumPrimeFactorsDiv_neg (a : ℤ) (q : ℚ) :
    ratExtSumPrimeFactorsDiv a (-q) = -ratExtSumPrimeFactorsDiv a q := by
  rw [ratExtSumPrimeFactorsDiv_def, ratExtSumPrimeFactorsDiv_def,
    Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, intExtSumPrimeFactorsOdd_neg,
    Int.cast_neg, neg_div]

@[simp] theorem ratExtSumPrimeFactorsDiv_intCast (a n : ℤ) :
    ratExtSumPrimeFactorsDiv a (n : ℚ) = (intExtSumPrimeFactorsOdd a n : ℚ) := by
  rw [ratExtSumPrimeFactorsDiv_def, Rat.num_intCast, Rat.den_intCast, Nat.cast_one,
    intExtSumPrimeFactorsOdd_one, Int.cast_one, div_one]

theorem ratExtSumPrimeFactorsDiv_div_of_coprime (a x : ℤ) {y : ℕ} (hy : 0 < y)
    (hxy : x.natAbs.Coprime y) :
    ratExtSumPrimeFactorsDiv a ((x : ℚ) / (y : ℚ)) =
      (intExtSumPrimeFactorsOdd a x : ℚ) / (intExtSumPrimeFactorsOdd a y : ℚ) := by
  have hyZ : (0 : ℤ) < (y : ℤ) := Int.natCast_pos.mpr hy
  have hcop : Nat.Coprime x.natAbs (y : ℤ).natAbs := by simpa using hxy
  have hnum : ((x : ℚ) / ((y : ℤ) : ℚ)).num = x := Rat.num_div_eq_of_coprime hyZ hcop
  have hden : ((x : ℚ) / ((y : ℤ) : ℚ)).den = y :=
    by exact_mod_cast Rat.den_div_eq_of_coprime hyZ hcop
  rw [ratExtSumPrimeFactorsDiv_def, show (y : ℚ) = ((y : ℤ) : ℚ) by simp, hnum, hden]

private lemma ratExtSumPrimeFactorsDiv_inv_of_pos (a : ℤ) {q : ℚ} (hq : 0 < q) :
    ratExtSumPrimeFactorsDiv a q⁻¹ = (ratExtSumPrimeFactorsDiv a q)⁻¹ := by
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hnum_cast : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hq_num_pos.le
  have hinv_eq : q⁻¹ = ((q.den : ℤ) : ℚ) / ((q.num.natAbs : ℕ) : ℚ) := by
    have hqnum : (q.num : ℚ) = ((q.num.natAbs : ℕ) : ℚ) := by rw [← Int.cast_natCast, hnum_cast]
    conv_lhs => rw [← Rat.num_div_den q, inv_div, hqnum]
    rw [Int.cast_natCast]
  rw [hinv_eq, ratExtSumPrimeFactorsDiv_div_of_coprime a (q.den : ℤ)
    (Int.natAbs_pos.mpr hq_num_pos.ne') (by simpa using q.reduced.symm),
    ratExtSumPrimeFactorsDiv_def, inv_div, hnum_cast]

@[simp] theorem ratExtSumPrimeFactorsDiv_inv (a : ℤ) (q : ℚ) :
    ratExtSumPrimeFactorsDiv a q⁻¹ = (ratExtSumPrimeFactorsDiv a q)⁻¹ := by
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have hpos : 0 < -q := neg_pos.mpr hq_neg
    have h1 := ratExtSumPrimeFactorsDiv_inv_of_pos a hpos
    rw [Rat.inv_neg, ratExtSumPrimeFactorsDiv_neg, ratExtSumPrimeFactorsDiv_neg, inv_neg] at h1
    exact neg_inj.mp h1
  · simp [ratExtSumPrimeFactorsDiv_def]
  · exact ratExtSumPrimeFactorsDiv_inv_of_pos a hq_pos

/-- Even extension of `β_a` to `ℤ` per Remark 3.8 (`β(0) = 0`, `β(±1) = 1`, `β_a(-n) = β_a(n)`). -/
def intExtSumDistinctPrimeFactorsEven (a n : ℤ) : ℤ :=
  if n.natAbs = 1 then 1 else shiftedSumDistinctPrimeFactors a n.natAbs

/-- Definitional unfolding of `intExtSumDistinctPrimeFactorsEven`. -/
theorem intExtSumDistinctPrimeFactorsEven_def (a n : ℤ) :
    intExtSumDistinctPrimeFactorsEven a n =
      if n.natAbs = 1 then 1 else shiftedSumDistinctPrimeFactors a n.natAbs := by rfl

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsEven_zero (a : ℤ) :
    intExtSumDistinctPrimeFactorsEven a 0 = 0 := by simp [intExtSumDistinctPrimeFactorsEven_def]

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsEven_one (a : ℤ) :
    intExtSumDistinctPrimeFactorsEven a 1 = 1 := by simp [intExtSumDistinctPrimeFactorsEven_def]

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsEven_neg (a n : ℤ) :
    intExtSumDistinctPrimeFactorsEven a (-n) = intExtSumDistinctPrimeFactorsEven a n := by
  simp [intExtSumDistinctPrimeFactorsEven_def]

/-- Odd extension of `β_a` to `ℤ` per Remark 3.8 (`β(0) = 0`, `β(1) = 1`, `β_a(-n) = -β_a(n)`). -/
def intExtSumDistinctPrimeFactorsOdd (a n : ℤ) : ℤ :=
  Int.sign n * intExtSumDistinctPrimeFactorsEven a n

/-- Definitional unfolding of `intExtSumDistinctPrimeFactorsOdd`. -/
theorem intExtSumDistinctPrimeFactorsOdd_def (a n : ℤ) :
    intExtSumDistinctPrimeFactorsOdd a n =
      Int.sign n * intExtSumDistinctPrimeFactorsEven a n := by rfl

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsOdd_zero (a : ℤ) :
    intExtSumDistinctPrimeFactorsOdd a 0 = 0 := by simp [intExtSumDistinctPrimeFactorsOdd_def]

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsOdd_one (a : ℤ) :
    intExtSumDistinctPrimeFactorsOdd a 1 = 1 := by simp [intExtSumDistinctPrimeFactorsOdd_def]

@[simp, grind =] theorem intExtSumDistinctPrimeFactorsOdd_neg (a n : ℤ) :
    intExtSumDistinctPrimeFactorsOdd a (-n) = -intExtSumDistinctPrimeFactorsOdd a n := by
  rw [intExtSumDistinctPrimeFactorsOdd_def, intExtSumDistinctPrimeFactorsOdd_def, Int.sign_neg,
    intExtSumDistinctPrimeFactorsEven_neg]; ring

theorem intExtSumDistinctPrimeFactorsOdd_pos_of_pos {a : ℤ} (ha : 0 ≤ a) {n : ℤ} (hn : 0 < n) :
    0 < intExtSumDistinctPrimeFactorsOdd a n := by
  rw [intExtSumDistinctPrimeFactorsOdd_def, Int.sign_eq_one_of_pos hn, one_mul,
    intExtSumDistinctPrimeFactorsEven_def]
  split_ifs
  · decide
  · have hn2 : 2 ≤ n.natAbs := by omega
    rw [shiftedSumDistinctPrimeFactors_def]; split_ifs
    · omega
    · have := two_le_sumDistinctPrimeFactors_of_two_le hn2; omega

/-- Subtraction extension of `β_a` to `ℚ` per Remark 3.8 (`β_sub(x / y) = β_a(|x|) - β_a(y)`
for reduced fractions `x / y`, using `β_a(1) = 0`), mapping `ℚ` into `ℤ`. -/
def ratExtSumDistinctPrimeFactorsSub (a : ℤ) (q : ℚ) : ℚ :=
  ((shiftedSumDistinctPrimeFactors a q.num.natAbs -
    shiftedSumDistinctPrimeFactors a q.den : ℤ) : ℚ)

/-- Definitional unfolding of `ratExtSumDistinctPrimeFactorsSub`. -/
theorem ratExtSumDistinctPrimeFactorsSub_def (a : ℤ) (q : ℚ) :
    ratExtSumDistinctPrimeFactorsSub a q =
      ((shiftedSumDistinctPrimeFactors a q.num.natAbs -
        shiftedSumDistinctPrimeFactors a q.den : ℤ) : ℚ) := by rfl

theorem ratExtSumDistinctPrimeFactorsSub_mem_int (a : ℤ) (q : ℚ) :
    ∃ z : ℤ, ratExtSumDistinctPrimeFactorsSub a q = (z : ℚ) :=
  ⟨shiftedSumDistinctPrimeFactors a q.num.natAbs - shiftedSumDistinctPrimeFactors a q.den,
    ratExtSumDistinctPrimeFactorsSub_def a q⟩

/-- Quotient extension of `β_a` to `ℚ` per Remark 3.8 (`β_div(x / y) = β_odd(x) / β_odd(y)`
for reduced fractions `x / y`, using `β(1) = 1`). -/
def ratExtSumDistinctPrimeFactorsDiv (a : ℤ) (q : ℚ) : ℚ :=
  (intExtSumDistinctPrimeFactorsOdd a q.num : ℚ) /
    (intExtSumDistinctPrimeFactorsOdd a q.den : ℚ)

/-- Definitional unfolding of `ratExtSumDistinctPrimeFactorsDiv`. -/
theorem ratExtSumDistinctPrimeFactorsDiv_def (a : ℤ) (q : ℚ) :
    ratExtSumDistinctPrimeFactorsDiv a q =
      (intExtSumDistinctPrimeFactorsOdd a q.num : ℚ) /
        (intExtSumDistinctPrimeFactorsOdd a q.den : ℚ) := by rfl

@[simp] theorem ratExtSumDistinctPrimeFactorsDiv_neg (a : ℤ) (q : ℚ) :
    ratExtSumDistinctPrimeFactorsDiv a (-q) = -ratExtSumDistinctPrimeFactorsDiv a q := by
  rw [ratExtSumDistinctPrimeFactorsDiv_def, ratExtSumDistinctPrimeFactorsDiv_def,
    Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, intExtSumDistinctPrimeFactorsOdd_neg,
    Int.cast_neg, neg_div]

@[simp] theorem ratExtSumDistinctPrimeFactorsDiv_intCast (a n : ℤ) :
    ratExtSumDistinctPrimeFactorsDiv a (n : ℚ) =
      (intExtSumDistinctPrimeFactorsOdd a n : ℚ) := by
  rw [ratExtSumDistinctPrimeFactorsDiv_def, Rat.num_intCast, Rat.den_intCast, Nat.cast_one,
    intExtSumDistinctPrimeFactorsOdd_one, Int.cast_one, div_one]

end Extensions

end Papers.arxiv_1710_10875
