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
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Papers.arxiv_1710_10875.DistinctPrimeOrder
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Average Order of Shifted Prime Divisor Functions

This module formalizes Proposition 2.1(a)–(c) (average orders and errata counterexamples) from
Section 2 (`\label{order}`) of Shekatkar and Wong, *Shifts of the prime divisor function of Alladi
and Erdős* (`arXiv:1710.10875v1`), under standard Lean axioms. Corollary 2.2 and the repaired
density statement of Proposition 2.1(c) live in `Papers/arxiv_1710_10875/LocalDensity.lean`.

## Source correspondence

* Section 2, Proposition 2.1(a) (`AlladiErdos.tex`, lines 129–132, 144–149):
  `sum_shiftedSumPrimeFactors_eq`, `sum_shiftedSumDistinctPrimeFactors_eq`,
  `tendsto_sum_shiftedSumPrimeFactors_div`, `isEquivalent_sum_shiftedSumPrimeFactors`,
  `isEquivalent_sum_shiftedSumDistinctPrimeFactors`.
* Section 2, Proposition 2.1(b) (`AlladiErdos.tex`, lines 133–136, 148):
  `sum_shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors_isBigO`.
* Section 2, Proposition 2.1(c) counterexamples (`AlladiErdos.tex`, lines 137–140):
  `shiftedSumPrimeFactors_sub_eq_empty_of_lt_zero_or_eq_one`,
  `hasAsymptoticDensity_shiftedSumPrimeFactors_sub_zero_of_lt_zero_or_eq_one`,
  `not_tendsto_self_div_shiftedSumPrimeFactors_sub`.
-/

public section

open ArithmeticFunction Finset Filter
open scoped ArithmeticFunction Asymptotics BigOperators Topology

namespace Papers.arxiv_1710_10875

/-! ### Elementary Counting and Telescoping Helpers -/

private lemma floor_div_natCast {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine le_antisymm ((Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_floor ?_))
    (Nat.le_floor ((le_div_iff₀ hd0).mpr ?_))
  · have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hx hd0.le)) hd0.le
    rw [div_mul_cancel₀ _ hd0.ne'] at h1; exact_mod_cast h1
  · have h1 : ((⌊x⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d
    push_cast at h1; exact h1.trans (Nat.floor_le hx)

private lemma card_filter_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card = N / d := by
  rw [show N / d = (Finset.Icc 1 (N / d)).card by simp]
  symm
  refine Finset.card_bij (fun q _ ↦ d * q) (fun q hq ↦ ?_) (fun _ _ _ _ h ↦ ?_) (fun n hn ↦ ?_)
  · rw [mem_Icc] at hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hq.1,
      (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d q⟩
  · exact Nat.mul_left_cancel (by omega : 0 < d) h
  · rw [mem_filter, mem_Icc] at hn
    obtain ⟨q, rfl⟩ := hn.2
    refine ⟨q, mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr
      (by simpa [mul_comm] using hn.1.2)⟩, rfl⟩
    by_contra hq0; have hq : q = 0 := by omega
    subst hq; simp at hn

private lemma sum_Icc_telescoping (f : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B + 1) :
    ∑ m ∈ Finset.Icc A B, (f (m - 1) - f m) = f (A - 1) - f B := by
  obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le' hAB
  induction d generalizing B with
  | zero =>
    have hB : B = A - 1 := by omega
    subst hB; rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty, sub_self]
  | succ d ih =>
    rcases eq_or_lt_of_le hAB with hB | hlt
    · have hB' : B = A - 1 := by omega
      subst hB'; rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty, sub_self]
    · obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
      have hins : Finset.Icc A (k + 1) = insert (k + 1) (Finset.Icc A k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]; ring

private lemma sum_Icc_inv_mul_pred_le (A B : ℕ) (hA : 2 ≤ A) :
    ∑ m ∈ Finset.Icc A B, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / ((A - 1 : ℕ) : ℝ) := by
  by_cases hAB : A ≤ B + 1
  · have heq : ∑ m ∈ Finset.Icc A B, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
        ∑ m ∈ Finset.Icc A B, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
      sum_congr rfl fun m hm ↦ by
        have hm2 : 2 ≤ m := hA.trans (mem_Icc.mp hm).1
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm1 : (m : ℝ) - 1 ≠ 0 := by
          have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
          linarith
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; field_simp [hm0, hm1]; ring
    rw [heq, sum_Icc_telescoping (fun k : ℕ ↦ 1 / (k : ℝ)) (by omega) hAB]
    have hB0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty_of_lt (by omega), sum_empty]; positivity

/-! ### Proposition 2.1(b): Average Order of `B_a(n) - β_a(n)` -/

private lemma sum_Icc_sumPrimeFactors_sub_sumDistinctPrimeFactors (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ)) =
      ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 2 N, (p : ℝ) * ((N / p ^ k : ℕ) : ℝ) := by
  have hnat : ∑ n ∈ Finset.Icc 1 N, (sumPrimeFactors n - sumDistinctPrimeFactors n) =
      ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 2 N, p * (N / p ^ k) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N, sumPrimeFactors n - sumDistinctPrimeFactors n =
        ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 2 N, if p ^ k ∣ n then p else 0 := fun n hn ↦ by
      have hn1 := (mem_Icc.mp hn).1; have hnN := (mem_Icc.mp hn).2
      rw [sumPrimeFactors_sub_sumDistinctPrimeFactors]
      have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp ↦ by
        rw [Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc]
        exact ⟨⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
          (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnN⟩,
          Nat.prime_of_mem_primeFactors hp⟩
      rw [Finset.sum_subset hsub (fun p _ hp ↦ by
        simp [Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)])]
      refine sum_congr rfl fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      have hleN : n.factorization p ≤ N := by
        have h2 := Nat.lt_two_pow_self (n := n.factorization p)
        have h3 : 2 ^ n.factorization p ≤ n :=
          (Nat.pow_le_pow_left hpr.two_le _).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p))
        omega
      have hflt : (Finset.Icc 2 N).filter (fun k ↦ p ^ k ∣ n) =
          Finset.Icc 2 (n.factorization p) := by
        ext k; simp only [mem_filter, mem_Icc]
        rw [hpr.pow_dvd_iff_le_factorization (by omega)]
        exact ⟨fun ⟨⟨hk2, _⟩, h⟩ ↦ ⟨hk2, h⟩, fun ⟨hk2, h⟩ ↦ ⟨⟨hk2, h.trans hleN⟩, h⟩⟩
      have hcard := congrArg Finset.card hflt; rw [Nat.card_Icc] at hcard
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hcard]
      congr 1
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Nat.prime_of_mem_primesLE hp).pos
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_filter_Icc_dvd N (p ^ k) hp1, mul_comm]
  exact_mod_cast hnat

private lemma sum_primesLE_sq_div_sub_mertens_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) -
        x * EulerProduct.mertensSecondSum (Real.sqrt x)| ≤ x := by
  set N := ⌊x⌋₊; have hx0 : 0 ≤ x := by linarith
  have hMleN : ⌊Real.sqrt x⌋₊ ≤ N := Nat.floor_mono (Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩)
  have hsub : Nat.primesLE ⌊Real.sqrt x⌋₊ ⊆ Nat.primesLE N := fun p hp ↦ by
    rw [Nat.primesLE_eq_filter_Icc_one, mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hMleN⟩, hp.2⟩
  have htrunc : ∑ p ∈ Nat.primesLE N, (p : ℝ) * ((N / p ^ 2 : ℕ) : ℝ) =
      ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, (p : ℝ) * ((N / p ^ 2 : ℕ) : ℝ) := by
    symm; refine Finset.sum_subset hsub fun p hp hpM ↦ ?_
    have hpr := Nat.prime_of_mem_primesLE hp
    have hlt : Real.sqrt x < (p : ℝ) := by
      by_contra! hle; exact hpM (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hpr⟩)
    have hsq : x < (p : ℝ) ^ 2 := by
      simpa [Real.mul_self_sqrt hx0, sq] using mul_self_lt_mul_self (Real.sqrt_nonneg x) hlt
    have hNlt : N < p ^ 2 := by
      by_contra! hge; have : (p ^ 2 : ℝ) ≤ N := by exact_mod_cast hge
      linarith [Nat.floor_le hx0]
    simp [Nat.div_eq_of_lt hNlt]
  rw [htrunc, EulerProduct.mertensSecondSum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hpt : ∀ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊,
      |(p : ℝ) * ((N / p ^ 2 : ℕ) : ℝ) - x * (1 / (p : ℝ))| ≤ (p : ℝ) := fun p hp ↦ by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hfl : (⌊x / ((p ^ 2 : ℕ) : ℝ)⌋₊ : ℝ) = ((N / p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast floor_div_natCast hx0 (Nat.one_le_pow 2 p hpr.pos)
    have hlo : x / (p : ℝ) ^ 2 - 1 < ((N / p ^ 2 : ℕ) : ℝ) := by
      rw [← hfl]; exact_mod_cast Nat.sub_one_lt_floor (x / ((p ^ 2 : ℕ) : ℝ))
    have hhi : ((N / p ^ 2 : ℕ) : ℝ) ≤ x / (p : ℝ) ^ 2 := by
      rw [← hfl]; exact_mod_cast Nat.floor_le (div_nonneg hx0 (sq_pos_of_pos hp0).le)
    rw [show x * (1 / (p : ℝ)) = (p : ℝ) * (x / (p : ℝ) ^ 2) by field_simp [hp0.ne'],
      ← mul_sub, abs_mul, abs_of_pos hp0]
    have hab : |((N / p ^ 2 : ℕ) : ℝ) - x / (p : ℝ) ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    nlinarith
  have hsum_p : ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, (p : ℝ) ≤ x := by
    have hle : ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, (p : ℝ) ≤
        ((Nat.primesLE ⌊Real.sqrt x⌋₊).card : ℝ) * (⌊Real.sqrt x⌋₊ : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact sum_le_sum fun p hp ↦ by exact_mod_cast (Nat.mem_primesLE.mp hp).1
    have hsub' : Nat.primesLE ⌊Real.sqrt x⌋₊ ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := fun p hp ↦ by
      rw [Nat.primesLE_eq_filter_Icc_one] at hp; exact (mem_filter.mp hp).1
    have hcard : (Nat.primesLE ⌊Real.sqrt x⌋₊).card ≤ ⌊Real.sqrt x⌋₊ :=
      (card_le_card hsub').trans (by simp)
    have hM_le : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    calc ∑ p ∈ Nat.primesLE ⌊Real.sqrt x⌋₊, (p : ℝ)
        ≤ ((Nat.primesLE ⌊Real.sqrt x⌋₊).card : ℝ) * (⌊Real.sqrt x⌋₊ : ℝ) := hle
      _ ≤ (⌊Real.sqrt x⌋₊ : ℝ) * (⌊Real.sqrt x⌋₊ : ℝ) := by gcongr
      _ ≤ Real.sqrt x * Real.sqrt x := by gcongr
      _ = x := Real.mul_self_sqrt hx0
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans hsum_p)

private lemma sum_primesLE_high_powers_le (x : ℝ) (hx : 4 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
        (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ) ≤ x := by
  set N := ⌊x⌋₊; have hx0 : 0 ≤ x := by linarith
  have hterm : ∀ p ∈ Nat.primesLE N,
      ∑ k ∈ Finset.Icc 3 N, (p : ℝ) * ((N / p ^ k : ℕ) : ℝ) ≤
        x * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := fun p hp ↦ by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hle1 : ∑ k ∈ Finset.Icc 3 N, (p : ℝ) * ((N / p ^ k : ℕ) : ℝ) ≤
        x * ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1) := by
      rw [Finset.mul_sum]; refine sum_le_sum fun k hk ↦ ?_
      have hdiv : ((N / p ^ k : ℕ) : ℝ) ≤ x / (p : ℝ) ^ k := by
        rw [le_div_iff₀ (pow_pos hp0 k)]
        have h1 : ((N / p ^ k : ℕ) : ℝ) * (p : ℝ) ^ k ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N (p ^ k)
        exact h1.trans (Nat.floor_le hx0)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hk).1
      have heq : (p : ℝ) * (x / (p : ℝ) ^ (m + 3)) = x * ((1 : ℝ) / (p : ℝ) ^ (m + 3 - 1)) := by
        rw [show m + 3 - 1 = m + 2 from by omega, show m + 3 = (m + 2) + 1 from rfl, pow_succ]
        field_simp [hp0.ne']
      exact (mul_le_mul_of_nonneg_left hdiv hp0.le).trans heq.le
    have hgeom : ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1) ≤
        1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      by_cases hN3 : 3 ≤ N
      · have hmul : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1) =
            ∑ k ∈ Finset.Icc 3 N,
              ((1 : ℝ) / (p : ℝ) ^ (k - 1 - 1) - (1 : ℝ) / (p : ℝ) ^ (k - 1)) := by
          rw [Finset.mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.mp hk).1
          rw [show m + 3 - 1 = m + 2 from by omega, show m + 2 - 1 = m + 1 from by omega,
            show m + 2 = (m + 1) + 1 from rfl, pow_succ]
          have hpow : (p : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ hp0.ne'
          field_simp [hp0.ne', hpow]
        have htel := sum_Icc_telescoping (fun j : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (j - 1))
          (by decide) (by omega : 3 ≤ N + 1)
        have hpos_last : 0 ≤ (1 : ℝ) / (p : ℝ) ^ (N - 1) := by positivity
        have hle_p : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1) ≤
            1 / (p : ℝ) := by
          rw [hmul, htel, show (3 - 1 - 1 : ℕ) = 1 from rfl, pow_one]; linarith
        rw [le_div_iff₀ (mul_pos hp0 hp1)]
        calc (∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1)) * ((p : ℝ) * ((p : ℝ) - 1))
            = (p : ℝ) * (((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 3 N, (1 : ℝ) / (p : ℝ) ^ (k - 1)) := by
              ring
          _ ≤ (p : ℝ) * (1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hle_p hp0.le
          _ = 1 := mul_one_div_cancel hp0.ne'
      · rw [Finset.Icc_eq_empty_of_lt (by omega : N < 3), sum_empty]; positivity
    exact hle1.trans (mul_le_mul_of_nonneg_left hgeom hx0)
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp ↦ by
    rw [Nat.primesLE_eq_filter_Icc_two] at hp; exact (mem_filter.mp hp).1
  calc ∑ p ∈ Nat.primesLE N, ∑ k ∈ Finset.Icc 3 N, (p : ℝ) * ((N / p ^ k : ℕ) : ℝ)
      ≤ x * ∑ p ∈ Nat.primesLE N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [Finset.mul_sum]; exact sum_le_sum hterm
    _ ≤ x * ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) hx0
        intro m hm _
        have hm1 : (1 : ℝ) < (m : ℝ) := by
          exact_mod_cast (by have := (mem_Icc.mp hm).1; omega : 1 < m)
        have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
        positivity
    _ ≤ x * (1 / ((2 - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_mul_pred_le 2 N (by decide)) hx0
    _ = x := by norm_num

/-- **Proposition 2.1(b)** (`AlladiErdos.tex:133-136, 148`): for every integer shift `a`,
`∑_{n ≤ x} (B_a(n) - β_a(n)) = x * log (log x) + O(x)` as `x → ∞`. -/
theorem sum_shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors_isBigO (a : ℤ) :
    (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n : ℤ) : ℝ)) -
        x * Real.log (Real.log x)) =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  set C : ℝ := 2 + |EulerProduct.meisselMertensConstant| + Real.log 2 + 15 / Real.log 2
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h2N : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hsq2 : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n : ℤ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors]
    exact_mod_cast (Int.ofNat_sub (sumDistinctPrimeFactors_le_sumPrimeFactors n)).symm
  rw [hcast, sum_Icc_sumPrimeFactors_sub_sumDistinctPrimeFactors]
  have hsplit : Finset.Icc 2 ⌊x⌋₊ = insert 2 (Finset.Icc 3 ⌊x⌋₊) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hsum_split : ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 2 ⌊x⌋₊,
        (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ)) +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
          (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [hsplit, sum_insert (by simp)]
  have hmertens := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hsq2
  have hlogsq : Real.log (Real.log (Real.sqrt x)) = Real.log (Real.log x) - Real.log 2 := by
    rw [Real.log_sqrt hx0, div_eq_mul_inv, Real.log_mul hlogx_pos.ne' (by norm_num), Real.log_inv]
    ring
  rw [hlogsq] at hmertens
  have hmert_bound : |EulerProduct.mertensSecondSum (Real.sqrt x) - Real.log (Real.log x)| ≤
      |EulerProduct.meisselMertensConstant| + Real.log 2 + 15 / Real.log 2 := by
    have h15 : 15 / Real.log (Real.sqrt x) ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hlog2_pos (Real.log_le_log (by norm_num) hsq2)
    have hid : EulerProduct.mertensSecondSum (Real.sqrt x) - Real.log (Real.log x) =
        (EulerProduct.mertensSecondSum (Real.sqrt x) - (Real.log (Real.log x) - Real.log 2) -
          EulerProduct.meisselMertensConstant) + EulerProduct.meisselMertensConstant -
          Real.log 2 := by ring
    rw [hid]
    calc |(EulerProduct.mertensSecondSum (Real.sqrt x) - (Real.log (Real.log x) - Real.log 2) -
            EulerProduct.meisselMertensConstant) + EulerProduct.meisselMertensConstant -
            Real.log 2|
        ≤ |EulerProduct.mertensSecondSum (Real.sqrt x) - (Real.log (Real.log x) - Real.log 2) -
            EulerProduct.meisselMertensConstant| + |EulerProduct.meisselMertensConstant| +
            |Real.log 2| := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 15 / Real.log (Real.sqrt x) + |EulerProduct.meisselMertensConstant| + Real.log 2 := by
          rw [abs_of_pos hlog2_pos]; gcongr
      _ ≤ |EulerProduct.meisselMertensConstant| + Real.log 2 + 15 / Real.log 2 := by linarith
  have hk2 := sum_primesLE_sq_div_sub_mertens_le x (by linarith)
  have hk3 := sum_primesLE_high_powers_le x hx
  have hk3_nn : 0 ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
      (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hsum_split, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0]
  have hid2 : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ)) +
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
          (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ)) - x * Real.log (Real.log x) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) -
        x * EulerProduct.mertensSecondSum (Real.sqrt x)) +
      x * (EulerProduct.mertensSecondSum (Real.sqrt x) - Real.log (Real.log x)) +
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
        (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ) := by ring
  rw [hid2]
  calc |(_ + _) + _| ≤ |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) * ((⌊x⌋₊ / p ^ 2 : ℕ) : ℝ) -
            x * EulerProduct.mertensSecondSum (Real.sqrt x)| +
          |x * (EulerProduct.mertensSecondSum (Real.sqrt x) - Real.log (Real.log x))| +
          |∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.Icc 3 ⌊x⌋₊,
            (p : ℝ) * ((⌊x⌋₊ / p ^ k : ℕ) : ℝ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ x + x * (|EulerProduct.meisselMertensConstant| + Real.log 2 + 15 / Real.log 2) + x := by
        rw [abs_mul, abs_of_nonneg hx0, abs_of_nonneg hk3_nn]; gcongr
    _ = C * x := by dsimp only [C]; ring

/-! ### Proposition 2.1(a): Average Order of `B_a(n)` and `β_a(n)` -/

/-- Prime-counting shift identity for partial sums of `B_a`:
`∑_{1 ≤ n ≤ x} B_a(n) = ∑_{1 ≤ n ≤ x} B(n) + a * π(⌊x⌋₊)`. -/
theorem sum_shiftedSumPrimeFactors_eq (a : ℤ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumPrimeFactors a n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumPrimeFactors n : ℝ) +
        (a : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h : ∀ n : ℕ, (shiftedSumPrimeFactors a n : ℝ) =
      (sumPrimeFactors n : ℝ) + if n.Prime then (a : ℝ) else 0 := fun n ↦ by
    rw [shiftedSumPrimeFactors_eq_add_ite]; split_ifs <;> push_cast <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- Prime-counting shift identity for partial sums of `β_a`:
`∑_{1 ≤ n ≤ x} β_a(n) = ∑_{1 ≤ n ≤ x} β(n) + a * π(⌊x⌋₊)`. -/
theorem sum_shiftedSumDistinctPrimeFactors_eq (a : ℤ) (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumDistinctPrimeFactors a n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumDistinctPrimeFactors n : ℝ) +
        (a : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have h : ∀ n : ℕ, (shiftedSumDistinctPrimeFactors a n : ℝ) =
      (sumDistinctPrimeFactors n : ℝ) + if n.Prime then (a : ℝ) else 0 := fun n ↦ by
    rw [shiftedSumDistinctPrimeFactors_eq_add_ite]; split_ifs <;> push_cast <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

private lemma tendsto_primeCounting_div_sq_div_log :
    Filter.Tendsto
      (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)))
      Filter.atTop (nhds 0) := by
  have hzero : Filter.Tendsto (fun x : ℝ ↦
        (12 / Real.pi ^ 2) *
          (Real.log x * (Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) / x ^ 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (2 * Real.log 4) * (1 / x)) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul
        (2 * Real.log 4)
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (3 / 2 : ℝ)) Filter.atTop (nhds 0) := by
      refine (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (by norm_num : (0 : ℝ) < 3 / 2)).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
      rw [Real.rpow_one]
    have hsum := (h1.add h2).const_mul (12 / Real.pi ^ 2)
    rw [add_zero, mul_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hsqrt_eq : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
    rw [Real.log_sqrt hx0.le, hsqrt_eq]
    have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    field_simp [hx0.ne', hlogx, hsq0]
    ring_nf; rw [Real.sq_sqrt hx0.le]
  refine squeeze_zero' ?_ ?_ hzero
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith); have hx0 : 0 < x := by linarith
    positivity
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith); have hx0 : 0 < x := by linarith
    have hden_pos : 0 < Real.pi ^ 2 * x ^ 2 / (12 * Real.log x) := by positivity
    rw [div_le_iff₀ hden_pos]
    set A : ℝ := Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x
    calc (Nat.primeCounting ⌊x⌋₊ : ℝ)
        ≤ A := Chebyshev.pi_le_log4_mul_div (by linarith)
      _ = ((12 / Real.pi ^ 2) * (Real.log x * A / x ^ 2)) *
            (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) := by
          field_simp [hx0.ne', hlogx.ne', Real.pi_ne_zero]

private lemma tendsto_sum_sub_div_sq_div_log :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ)) /
        (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (sum_shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors_isBigO 0)
  have hlog2 : Filter.Tendsto (fun x : ℝ ↦ (12 / Real.pi ^ 2) * (Real.log x ^ 2 / x))
      Filter.atTop (nhds 0) := by
    have h0 := ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).const_mul (12 / Real.pi ^ 2)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    rw [Real.rpow_two, Real.rpow_one]
  have hlog1 : Filter.Tendsto (fun x : ℝ ↦ (12 * C / Real.pi ^ 2) * (Real.log x / x))
      Filter.atTop (nhds 0) := by
    have h0 := ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
      (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).const_mul (12 * C / Real.pi ^ 2)
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    rw [Real.rpow_one, Real.rpow_one]
  refine squeeze_zero' ?_ ?_ (by simpa using hlog2.add hlog1)
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
  · filter_upwards [hC, eventually_ge_atTop (4 : ℝ)] with x hxC hx4
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hcast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((shiftedSumPrimeFactors 0 n - shiftedSumDistinctPrimeFactors 0 n : ℤ) : ℝ) := by
      refine sum_congr rfl fun n _ ↦ ?_
      rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors]
      exact_mod_cast Int.ofNat_sub (sumDistinctPrimeFactors_le_sumPrimeFactors n)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx0] at hxC
    have hle : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) ≤ x * Real.log x + C * x := by
      rw [hcast]
      have h1 : x * Real.log (Real.log x) ≤ x * Real.log x :=
        mul_le_mul_of_nonneg_left (Real.log_le_self hlogx.le) hx0.le
      linarith [(abs_le.mp hxC).2]
    have hden_pos : 0 < Real.pi ^ 2 * x ^ 2 / (12 * Real.log x) := by positivity
    rw [div_le_iff₀ hden_pos]
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ)
        ≤ x * Real.log x + C * x := hle
      _ = ((12 / Real.pi ^ 2) * (Real.log x ^ 2 / x) +
            (12 * C / Real.pi ^ 2) * (Real.log x / x)) *
            (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) := by
          field_simp [hx0.ne', hlogx.ne', Real.pi_ne_zero]

/-- **Proposition 2.1(a)** (`AlladiErdos.tex:129-132, 144-149`): the partial sums of `B_a(n)`
divided by `π^2 x^2 / (12 log x)` converge to `1` as `x → ∞`. -/
theorem tendsto_sum_shiftedSumPrimeFactors_div (a : ℤ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumPrimeFactors a n : ℝ)) /
        (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)))
      Filter.atTop (nhds 1) := by
  have hsum : Filter.Tendsto (fun x : ℝ ↦
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumDistinctPrimeFactors n : ℝ)) /
          (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) +
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ)) /
          (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) +
        (a : ℝ) * ((Nat.primeCounting ⌊x⌋₊ : ℝ) / (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x))))
      Filter.atTop (nhds 1) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_sum_sumDistinctPrimeFactors_div.add tendsto_sum_sub_div_sq_div_log).add
        (tendsto_primeCounting_div_sq_div_log.const_mul (a : ℝ))
  refine hsum.congr fun x ↦ ?_
  rw [sum_shiftedSumPrimeFactors_eq]
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumPrimeFactors n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumDistinctPrimeFactors n : ℝ) +
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact sum_congr rfl fun n _ ↦ by
      exact_mod_cast (Nat.add_sub_of_le (sumDistinctPrimeFactors_le_sumPrimeFactors n)).symm
  rw [hsplit]; ring

/-- **Proposition 2.1(a)** (`AlladiErdos.tex:129-132, 144-149`):
`∑_{n ≤ x} B_a(n) ~ π^2 x^2 / (12 log x)` as `x → ∞`. -/
theorem isEquivalent_sum_shiftedSumPrimeFactors (a : ℤ) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumPrimeFactors a n : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_sum_shiftedSumPrimeFactors_div a)

/-- **Proposition 2.1(a)** (`AlladiErdos.tex:148`, `"and similarly for β_a(n)"`):
`∑_{n ≤ x} β_a(n) ~ π^2 x^2 / (12 log x)` as `x → ∞`, deduced from part (a) and part (b). -/
theorem isEquivalent_sum_shiftedSumDistinctPrimeFactors (a : ℤ) :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumDistinctPrimeFactors a n : ℝ))
      ~[Filter.atTop] (fun x : ℝ ↦ Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have h := (tendsto_sum_shiftedSumPrimeFactors_div a).sub tendsto_sum_sub_div_sq_div_log
  rw [sub_zero] at h
  refine h.congr fun x ↦ ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumDistinctPrimeFactors a n : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (shiftedSumPrimeFactors a n : ℝ) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    have hle := sumDistinctPrimeFactors_le_sumPrimeFactors n
    have hsub := shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors a n
    have hcast : ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℝ) =
        (shiftedSumPrimeFactors a n : ℝ) - (shiftedSumDistinctPrimeFactors a n : ℝ) := by
      exact_mod_cast (by rw [hsub, Int.ofNat_sub hle] :
        ((sumPrimeFactors n - sumDistinctPrimeFactors n : ℕ) : ℤ) =
          shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n)
    linarith
  simp only [Pi.div_apply]
  rw [hsplit]
  ring

/-! ### Proposition 2.1(c): Errata Counterexamples -/

/-- Counterexample 1 to Proposition 2.1(c) (`AlladiErdos.tex:137`): for any `N < 0` or `N = 1`,
the positive-integer fibre `{n ≥ 1 | B_a(n) - β_a(n) = N}` is empty. -/
theorem shiftedSumPrimeFactors_sub_eq_empty_of_lt_zero_or_eq_one (a : ℤ) {N : ℤ}
    (hN : N < 0 ∨ N = 1) :
    {n : ℕ | 1 ≤ n ∧ shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = N} =
      ∅ := by
  ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ heq; rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors] at heq
  have hle := sumDistinctPrimeFactors_le_sumPrimeFactors n
  have hne1 := sumPrimeFactors_sub_sumDistinctPrimeFactors_ne_one n; omega

/-- Counterexample 1 density consequence: for `N < 0` or `N = 1`, the fibre
`{n : ℕ | B_a(n) - β_a(n) = N}` has asymptotic natural density `0` (refuting positive density for
every fixed integer `N`). -/
theorem hasAsymptoticDensity_shiftedSumPrimeFactors_sub_zero_of_lt_zero_or_eq_one
    (a : ℤ) {N : ℤ} (hN : N < 0 ∨ N = 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = N} 0 := by
  have hempty :
      {n : ℕ | shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n = N} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro heq; rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors] at heq
    have hle := sumDistinctPrimeFactors_le_sumPrimeFactors n
    have hne1 := sumPrimeFactors_sub_sumDistinctPrimeFactors_ne_one n; omega
  rw [hempty]; exact ProbabilityTheory.hasAsymptoticDensity_empty

private lemma sq_le_two_pow_of_four_le : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := sq_le_two_pow_of_four_le (m + 4) (by omega)
    calc (m + 5) ^ 2 ≤ 2 * (m + 4) ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ (m + 4) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 5) := by ring

/-- Counterexample 2 to Proposition 2.1(c) (`AlladiErdos.tex:138-140`): for every `a : ℤ` and
`L : ℝ`, the sequence `n / (B_a(n) - β_a(n))` does not converge to `L` (along `n = 2 ^ (k + 1)`
the ratio grows like `2 ^ k / k → ∞`, while at primes the denominator vanishes). -/
theorem not_tendsto_self_div_shiftedSumPrimeFactors_sub (a : ℤ) (L : ℝ) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        (n : ℝ) / ((shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n : ℤ) : ℝ))
      Filter.atTop (nhds L) := by
  intro hlim
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Metric.ball_mem_nhds L zero_lt_one))
  set k : ℕ := max 4 (max N₀ ⌈|L| + 2⌉₊)
  set n : ℕ := 2 ^ (k + 1)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hnN₀ : N₀ ≤ n := by
    have h1 : N₀ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    omega
  have hkL : |L| + 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _))
  have hdiff : ((shiftedSumPrimeFactors a n - shiftedSumDistinctPrimeFactors a n : ℤ) : ℝ) =
      2 * (k : ℝ) := by
    rw [shiftedSumPrimeFactors_sub_shiftedSumDistinctPrimeFactors,
      show n = 2 ^ (k + 1) from rfl, sumPrimeFactors_apply_prime_pow Nat.prime_two,
      sumDistinctPrimeFactors_apply_prime_pow Nat.prime_two (by omega)]
    push_cast; ring
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow_of_four_le k hk4
  have hratio : (k : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hn_eq : (n : ℝ) = 2 * (2 : ℝ) ^ k := by dsimp only [n]; push_cast [pow_succ]; ring
    linarith
  have hdist := hN₀ n hnN₀; rw [Real.dist_eq, hdiff, abs_lt] at hdist
  have hupper : (n : ℝ) / (2 * (k : ℝ)) < L + 1 := by linarith
  linarith [le_abs_self L]

end Papers.arxiv_1710_10875
