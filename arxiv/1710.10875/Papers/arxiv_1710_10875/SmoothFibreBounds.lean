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

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.SmoothNumbers
public import Papers.arxiv_1710_10875.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Elementary Smooth-Number, Mertens, and Prime-Counting Fibre Bounds

This module collects the elementary smooth-number, Mertens-sum, prime-counting, and shift-bridge
bounds used in the refutation and sharp repairs of the prime-divisor-sum fibre theorem for
Shekatkar and Wong, *Shifts of the prime divisor function of Alladi and Erdős*
(`arXiv:1710.10875v1`), proved entirely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1710_10875.card_filter_exists_prime_dvd_le`,
  `Papers.arxiv_1710_10875.card_roughNumbersUpTo_le_mertens`: Mertens upper bounds on integers
  with a prime factor in a prescribed interval.
* `Papers.arxiv_1710_10875.card_smooth_filter_lt_sumPrimeFactors_le`: Markov upper bound on
  $y$-smooth integers with $B(n) > \lfloor y \rfloor$.
* `Papers.arxiv_1710_10875.tendsto_primeCounting_div_self_zero`,
  `Papers.arxiv_1710_10875.tendsto_primeCounting_div_floor_zero`: Chebyshev decay
  $\pi(t)/t \to 0$.
* `Papers.arxiv_1710_10875.smoothNumbersUpTo_card_le_div_log`: elementary Halberstam–Hildebrand
  upper bound on smooth numbers up to $x$.
* `Papers.arxiv_1710_10875.mem_smoothNumbersUpTo_iff_maxPrimeFac_le`,
  `Papers.arxiv_1710_10875.card_filter_maxPrimeFac_gt_and_sumPrimeFactors_mem_le`: largest
  prime factor characterization and injective fibre-counting bound.
* `Papers.arxiv_1710_10875.card_filter_shifted_le_add_primeCounting`,
  `Papers.arxiv_1710_10875.card_filter_unshifted_le_shifted_add_primeCounting`: comparison
  bounds between $B_a$ and $B$ up to $\pi(N)$.
-/

public section

open ArithmeticFunction Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_1710_10875

private lemma card_filter_dvd_Icc_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card ≤ N / d := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ d ∣ n) ⊆
      (Finset.Icc 1 (N / d)).image (fun k ↦ d * k) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_image] at hn ⊢
    rcases hn.2 with ⟨k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    · exact Nat.le_div_iff_mul_le hd |>.mpr (by simpa [mul_comm] using hn.1.2)
  calc
    ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n)).card
      ≤ ((Finset.Icc 1 (N / d)).image (fun k ↦ d * k)).card := card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / d)).card := card_image_le
    _ = N / d := by simp

/-- Upper bound on the number of integers in $[1, x]$ divisible by some prime in
$(\lfloor y_1 \rfloor, \lfloor y_2 \rfloor]$ via Mertens' second sum. -/
lemma card_filter_exists_prime_dvd_le (x y₁ y₂ : ℝ) (hx : 0 ≤ x) (hy₁₂ : y₁ ≤ y₂) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ ∃ p ∈ Nat.primesLE ⌊y₂⌋₊, ⌊y₁⌋₊ < p ∧ p ∣ n)).card : ℝ) ≤
      x * (EulerProduct.mertensSecondSum y₂ - EulerProduct.mertensSecondSum y₁) := by
  set N := ⌊x⌋₊
  set Y₁ := ⌊y₁⌋₊
  set Y₂ := ⌊y₂⌋₊
  have hY : Y₁ ≤ Y₂ := Nat.floor_mono hy₁₂
  have hsub_primes : Nat.primesLE Y₁ ⊆ Nat.primesLE Y₂ := Nat.primesLE_mono hY
  have hsub : (Finset.Icc 1 N).filter
      (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₁ < p ∧ p ∣ n) ⊆
      (Nat.primesLE Y₂ \ Nat.primesLE Y₁).biUnion
        (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n)) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_biUnion, Finset.mem_sdiff, Nat.mem_primesLE] at hn ⊢
    rcases hn.2 with ⟨p, ⟨hle, hp⟩, hlt, hdvd⟩
    exact ⟨p, ⟨⟨hle, hp⟩, fun h ↦ by omega⟩, hn.1, hdvd⟩
  have hcard : (((Finset.Icc 1 N).filter
      (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₁ < p ∧ p ∣ n)).card : ℝ) ≤
      ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, ((N / p : ℕ) : ℝ) := by
    have h1 : ((Finset.Icc 1 N).filter
        (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₁ < p ∧ p ∣ n)).card ≤
        ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, (N / p) := by
      calc
        ((Finset.Icc 1 N).filter
            (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₁ < p ∧ p ∣ n)).card
          ≤ ((Nat.primesLE Y₂ \ Nat.primesLE Y₁).biUnion
              (fun p ↦ (Finset.Icc 1 N).filter (fun n ↦ p ∣ n))).card := card_le_card hsub
        _ ≤ ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁,
              ((Finset.Icc 1 N).filter (fun n ↦ p ∣ n)).card := card_biUnion_le
        _ ≤ ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, (N / p) := by
            refine sum_le_sum fun p hp ↦ ?_
            have hpp : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
            exact card_filter_dvd_Icc_le N p hpp.pos
    exact_mod_cast h1
  have hterm : ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, ((N / p : ℕ) : ℝ) ≤
      ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, x * (1 / (p : ℝ)) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hpp : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hdiv : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
    have hN : (N : ℝ) ≤ x := Nat.floor_le hx
    calc
      ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := hdiv
      _ ≤ x / (p : ℝ) := div_le_div_of_nonneg_right hN hp_pos.le
      _ = x * (1 / (p : ℝ)) := by ring
  calc
    (((Finset.Icc 1 N).filter
        (fun n ↦ ∃ p ∈ Nat.primesLE Y₂, Y₁ < p ∧ p ∣ n)).card : ℝ)
      ≤ ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, x * (1 / (p : ℝ)) := hcard.trans hterm
    _ = x * ∑ p ∈ Nat.primesLE Y₂ \ Nat.primesLE Y₁, (1 / (p : ℝ)) := by rw [← mul_sum]
    _ = x * (EulerProduct.mertensSecondSum y₂ - EulerProduct.mertensSecondSum y₁) := by
        rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq,
          sum_sdiff_eq_sub hsub_primes]

/-- Upper bound on the number of $(\lfloor y \rfloor + 1)$-rough integers up to $\lfloor x \rfloor$
via Mertens' second sum. -/
lemma card_roughNumbersUpTo_le_mertens (x y : ℝ) (hx : 0 ≤ x) (hyx : y ≤ x) :
    ((Nat.roughNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).card : ℝ) ≤
      x * (EulerProduct.mertensSecondSum x - EulerProduct.mertensSecondSum y) := by
  have hsub : Nat.roughNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ∃ p ∈ Nat.primesLE ⌊x⌋₊, ⌊y⌋₊ < p ∧ p ∣ n) := by
    intro n hn
    rw [Nat.roughNumbersUpTo_eq_biUnion] at hn
    simp only [mem_biUnion, Finset.mem_sdiff, Nat.mem_primesBelow, mem_filter, mem_range,
      mem_Icc, Nat.mem_primesLE] at hn ⊢
    rcases hn with ⟨p, ⟨⟨hp_lt, hp⟩, hp_not⟩, ⟨hn_lt, hn0, hdvd⟩⟩
    refine ⟨⟨by omega, by omega⟩, p, ⟨by omega, hp⟩, ?_, hdvd⟩
    by_contra hle
    exact hp_not ⟨by omega, hp⟩
  have hcard : ((Nat.roughNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).card : ℝ) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n ↦ ∃ p ∈ Nat.primesLE ⌊x⌋₊, ⌊y⌋₊ < p ∧ p ∣ n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  exact hcard.trans (card_filter_exists_prime_dvd_le x y x hx hyx)

private lemma sum_one_div_pow_Icc_le (p N : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) - 1) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1mp : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_real
    linarith
  have hsum : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ k =
      ((1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range N, ((1 : ℝ) / (p : ℝ)) ^ j := by
    rw [mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Icc, mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [mem_range] at hj
      exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [mem_Icc] at hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
      rw [one_div_pow, Nat.add_sub_cancel, pow_succ', one_div_mul_one_div]
  rw [hsum, geom_sum_eq (ne_of_lt (by
    have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hp_real
    linarith))]
  have hpow_nonneg : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ N := by positivity
  have hnum : 1 - ((1 : ℝ) / (p : ℝ)) ^ N ≤ 1 := by linarith
  have hEq : ((1 : ℝ) / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) = 1 / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', (show (p : ℝ) - 1 ≠ 0 by linarith)]
  calc
    ((1 : ℝ) / (p : ℝ)) * ((((1 : ℝ) / (p : ℝ)) ^ N - 1) / ((1 : ℝ) / (p : ℝ) - 1))
      = ((1 : ℝ) / (p : ℝ)) * ((1 - ((1 : ℝ) / (p : ℝ)) ^ N) / (1 - (1 : ℝ) / (p : ℝ))) := by
        congr 1; rw [← neg_div_neg_eq]; ring_nf
    _ ≤ ((1 : ℝ) / (p : ℝ)) * (1 / (1 - (1 : ℝ) / (p : ℝ))) := by
        gcongr
    _ = 1 / ((p : ℝ) - 1) := hEq

private lemma factorization_le_self (n p : ℕ) : n.factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hp : p.Prime
  · have hdvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    have hle : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    exact (Nat.lt_pow_self hp.one_lt).le.trans hle
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le n

private lemma sum_smoothNumbersUpTo_factorization_mul_le (x : ℝ) (Y : ℕ) (hx : 0 ≤ x)
    (w : ℕ → ℝ) (hw : ∀ p ∈ Nat.primesLE Y, 0 ≤ w p) :
    ∑ n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ (Y + 1),
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * w p ≤
      x * ∑ p ∈ Nat.primesLE Y, w p / ((p : ℝ) - 1) := by
  set N := ⌊x⌋₊
  set S := Nat.smoothNumbersUpTo N (Y + 1)
  have hS_sub : S ⊆ Finset.Icc 1 N := by
    intro n hn
    rw [Nat.mem_smoothNumbersUpTo] at hn
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hn.2
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hn.1⟩
  have hrewrite : ∑ n ∈ S, ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * w p =
      ∑ p ∈ Nat.primesLE Y, w p * ∑ n ∈ S, (n.factorization p : ℝ) := by
    have hinner : ∀ n ∈ S,
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * w p =
        ∑ p ∈ Nat.primesLE Y, (n.factorization p : ℝ) * w p := by
      intro n hn
      have hpf : n.primeFactors ⊆ Nat.primesLE Y := by
        intro p hp
        rw [Nat.mem_smoothNumbersUpTo] at hn
        have hsub := Nat.primeFactors_subset_of_mem_smoothNumbers hn.2 hp
        rw [Nat.mem_primesBelow] at hsub
        exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp hsub.1, hsub.2⟩
      refine sum_subset hpf fun p _ hpn ↦ ?_
      have h0 : n.factorization p = 0 := by
        by_contra hne
        exact hpn (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h ↦ by
            simpa [Nat.support_factorization] using h),
           Nat.dvd_of_factorization_pos hne,
           Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn).2⟩)
      simp [h0]
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hrewrite, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hwp : 0 ≤ w p := hw p hp
  have hfac_sum : ∑ n ∈ S, (n.factorization p : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (((S.filter (fun n ↦ p ^ k ∣ n)).card : ℕ) : ℝ) := by
    have hfac_eq : ∀ n ∈ S, (n.factorization p : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, if p ^ k ∣ n then (1 : ℝ) else 0 := by
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn).2
      have hnle : n ≤ N := (Nat.mem_smoothNumbersUpTo.mp hn).1
      have hfle : n.factorization p ≤ N := (factorization_le_self n p).trans hnle
      rw [sum_boole]
      have hfilt : (Finset.Icc 1 N).filter (fun k ↦ p ^ k ∣ n) =
          Finset.Icc 1 (n.factorization p) := by
        ext k
        simp only [mem_filter, mem_Icc, hpp.pow_dvd_iff_le_factorization hn0]
        omega
      rw [hfilt, Nat.card_Icc]
      simp
    rw [sum_congr rfl hfac_eq, sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_boole]
  have hinner_le : ∑ n ∈ S, (n.factorization p : ℝ) ≤ x * (1 / ((p : ℝ) - 1)) := by
    rw [hfac_sum]
    calc
      ∑ k ∈ Finset.Icc 1 N, (((S.filter (fun n ↦ p ^ k ∣ n)).card : ℕ) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 N, x * ((1 : ℝ) / (p : ℝ) ^ k) := by
          refine sum_le_sum fun k _ ↦ ?_
          have hcard1 : (S.filter (fun n ↦ p ^ k ∣ n)).card ≤
              ((Finset.Icc 1 N).filter (fun n ↦ p ^ k ∣ n)).card :=
            card_le_card (filter_subset_filter _ hS_sub)
          have hcard2 : ((Finset.Icc 1 N).filter (fun n ↦ p ^ k ∣ n)).card ≤ N / p ^ k :=
            card_filter_dvd_Icc_le N (p ^ k) (pow_pos hpp.pos k)
          have hcast : (((S.filter (fun n ↦ p ^ k ∣ n)).card : ℕ) : ℝ) ≤
              ((N / p ^ k : ℕ) : ℝ) := by exact_mod_cast hcard1.trans hcard2
          have hdiv : ((N / p ^ k : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
          have hN : (N : ℝ) ≤ x := Nat.floor_le hx
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
          have hpow_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
          calc
            (((S.filter (fun n ↦ p ^ k ∣ n)).card : ℕ) : ℝ)
              ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := hcast.trans hdiv
            _ = (N : ℝ) / (p : ℝ) ^ k := by push_cast; rfl
            _ ≤ x / (p : ℝ) ^ k := div_le_div_of_nonneg_right hN hpow_pos.le
            _ = x * ((1 : ℝ) / (p : ℝ) ^ k) := by ring
      _ = x * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (p : ℝ) ^ k := by rw [← mul_sum]
      _ ≤ x * (1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_one_div_pow_Icc_le p N hpp.two_le) hx
  calc
    w p * ∑ n ∈ S, (n.factorization p : ℝ)
      ≤ w p * (x * (1 / ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hinner_le hwp
    _ = x * (w p / ((p : ℝ) - 1)) := by ring

private lemma sum_smoothNumbersUpTo_sumPrimeFactors_le (x : ℝ) (Y : ℕ) (hx : 0 ≤ x) :
    ∑ n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ (Y + 1), (sumPrimeFactors n : ℝ) ≤
      2 * x * (Nat.primeCounting Y : ℝ) := by
  have heq : ∀ n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ (Y + 1),
      (sumPrimeFactors n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (p : ℝ) := by
    intro n _
    rw [ArithmeticFunction.sumPrimeFactors_apply]
    push_cast
    rfl
  rw [sum_congr rfl heq]
  have h1 := sum_smoothNumbersUpTo_factorization_mul_le x Y hx (fun p ↦ (p : ℝ))
    (fun p _ ↦ Nat.cast_nonneg p)
  have h2 : ∑ p ∈ Nat.primesLE Y, (p : ℝ) / ((p : ℝ) - 1) ≤
      ∑ _p ∈ Nat.primesLE Y, (2 : ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hcard_primes : (Nat.primesLE Y).card = Nat.primeCounting Y := by
    rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  calc
    ∑ n ∈ Nat.smoothNumbersUpTo ⌊x⌋₊ (Y + 1),
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (p : ℝ)
      ≤ x * ∑ p ∈ Nat.primesLE Y, (p : ℝ) / ((p : ℝ) - 1) := h1
    _ ≤ x * ∑ _p ∈ Nat.primesLE Y, (2 : ℝ) := mul_le_mul_of_nonneg_left h2 hx
    _ = 2 * x * (Nat.primeCounting Y : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hcard_primes]; ring

/-- Markov upper bound on the number of $(\lfloor y \rfloor + 1)$-smooth integers up to
$\lfloor x \rfloor$ whose prime-divisor sum $B(n)$ exceeds $\lfloor y \rfloor$. -/
lemma card_smooth_filter_lt_sumPrimeFactors_le (x y : ℝ) (hx : 0 ≤ x) (hy : 2 ≤ y) :
    (((Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).filter
      (fun n ↦ ⌊y⌋₊ < sumPrimeFactors n)).card : ℝ) ≤
      2 * x * (Nat.primeCounting ⌊y⌋₊ : ℝ) / (⌊y⌋₊ : ℝ) := by
  set S := Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)
  set F := S.filter (fun n ↦ ⌊y⌋₊ < sumPrimeFactors n)
  have hY_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by
    have : 2 ≤ ⌊y⌋₊ := Nat.le_floor hy
    exact_mod_cast (by omega : 0 < ⌊y⌋₊)
  have hmarkov : (F.card : ℝ) * (⌊y⌋₊ : ℝ) ≤ ∑ n ∈ S, (sumPrimeFactors n : ℝ) := by
    calc
      (F.card : ℝ) * (⌊y⌋₊ : ℝ)
        = ∑ _n ∈ F, (⌊y⌋₊ : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, (sumPrimeFactors n : ℝ) := by
          refine sum_le_sum fun n hn ↦ ?_
          exact_mod_cast (mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ S, (sumPrimeFactors n : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ S) (fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [le_div_iff₀ hY_pos]
  exact hmarkov.trans (sum_smoothNumbersUpTo_sumPrimeFactors_le x ⌊y⌋₊ hx)

/-- Chebyshev upper bound implies $\pi(\lfloor t \rfloor) / t \to 0$ as $t \to \infty$. -/
lemma tendsto_primeCounting_div_self_zero :
    Tendsto (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) atTop (𝓝 0) := by
  have hbound : ∀ᶠ t : ℝ in atTop,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
        2 * Real.log 4 / Real.log t + 1 / Real.sqrt t := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht
    have hpi := Chebyshev.pi_le_log4_mul_div ht
    have hsqrt_eq : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht_pos.le
    have hdiv : (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ≤
        (Real.log 4 * t / Real.log (Real.sqrt t) + Real.sqrt t) / t :=
      div_le_div_of_nonneg_right hpi ht_pos.le
    have hsimp : (Real.log 4 * t / Real.log (Real.sqrt t) + Real.sqrt t) / t =
        2 * Real.log 4 / Real.log t + 1 / Real.sqrt t := by
      rw [hsqrt_eq, add_div]
      have h1 : Real.log 4 * t / (Real.log t / 2) / t = 2 * Real.log 4 / Real.log t := by
        field_simp [ht_pos.ne', hlog_pos.ne']
      have h2 : Real.sqrt t / t = 1 / Real.sqrt t := by
        have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        rw [div_eq_div_iff ht_pos.ne' hs, one_mul, Real.mul_self_sqrt ht_pos.le]
      rw [h1, h2]
    linarith
  have hnonneg : ∀ᶠ t : ℝ in atTop, 0 ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    positivity
  have hlim1 : Tendsto (fun t : ℝ ↦ 2 * Real.log 4 / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlim2 : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr
      fun t ↦ by rw [← Real.sqrt_eq_rpow])
  have hlim : Tendsto (fun t : ℝ ↦ 2 * Real.log 4 / Real.log t + 1 / Real.sqrt t) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hbound

/-- Decay of the prime-counting density $\pi(\lfloor t \rfloor) / \lfloor t \rfloor \to 0$ as
$t \to \infty$. -/
lemma tendsto_primeCounting_div_floor_zero :
    Tendsto (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ t : ℝ in atTop,
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ) ≤
        2 * ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hfl : t / 2 ≤ (⌊t⌋₊ : ℝ) := by
      have : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
      linarith
    have hfl_pos : 0 < (⌊t⌋₊ : ℝ) := by linarith
    calc
      (Nat.primeCounting ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ)
        ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hfl
      _ = 2 * ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t) := by ring
  have hnonneg : ∀ᶠ t : ℝ in atTop, 0 ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) / (⌊t⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    positivity
  have hlim : Tendsto (fun t : ℝ ↦ 2 * ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t)) atTop (𝓝 0) := by
    simpa using tendsto_primeCounting_div_self_zero.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg hbound

private lemma log_div_mul_sub_one_le_telescope (m : ℕ) (hm : 2 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsub_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hsub_eq]
  set a := Real.sqrt ((m : ℝ) - 1)
  set b := Real.sqrt (m : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hm_pos
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hlog : Real.log (m : ℝ) ≤ 2 * b := by
    have h1 : Real.log b ≤ b - 1 := Real.log_le_sub_one_of_pos hb_pos
    have h2 : Real.log b = Real.log (m : ℝ) / 2 := Real.log_sqrt hm_pos.le
    linarith
  have hden1 : (m : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    nlinarith
  have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 / ((m : ℝ) * b) := by
    have hmb : (m : ℝ) * ((m : ℝ) / 2) = ((m : ℝ) * b) * (b / 2) := by
      have : b * b = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    calc
      Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ (2 * b) / ((m : ℝ) * ((m : ℝ) - 1)) :=
          div_le_div_of_nonneg_right hlog (by nlinarith)
      _ ≤ (2 * b) / ((m : ℝ) * ((m : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden1
      _ = 4 / ((m : ℝ) * b) := by
          rw [hmb]
          field_simp [hm_pos.ne', hb_pos.ne']
          norm_num
  have hstep2 : 4 / ((m : ℝ) * b) ≤ 8 * (1 / a - 1 / b) := by
    have hdiff_mul : (b - a) * (b + a) = 1 := by
      have ha2 : a * a = (m : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
      have hb2 : b * b = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    have hprod : a * b * (b + a) ≤ 2 * ((m : ℝ) * b) := by
      have hb2 : b * b = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      nlinarith
    have hfrac : 1 / a - 1 / b = 1 / (a * b * (b + a)) := by
      have hba : b + a ≠ 0 := by positivity
      field_simp [ha_pos.ne', hb_pos.ne', hba]
      linarith [hdiff_mul]
    rw [hfrac]
    have hinv : 1 / (2 * ((m : ℝ) * b)) ≤ 1 / (a * b * (b + a)) :=
      one_div_le_one_div_of_le (by positivity) hprod
    have h4 : 4 / ((m : ℝ) * b) = 8 * (1 / (2 * ((m : ℝ) * b))) := by ring
    linarith
  exact hstep1.trans hstep2

private lemma sum_primesLE_log_div_mul_sub_one_le (Y : ℕ) :
    ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE Y ⊆ Finset.Icc 2 Y := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩
  have h1 : ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 Y, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    exact div_nonneg hlog (by nlinarith)
  have h2 : ∑ m ∈ Finset.Icc 2 Y, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 Y,
        8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
    sum_le_sum fun m hm ↦ log_div_mul_sub_one_le_telescope m (mem_Icc.mp hm).1
  have htele : ∑ m ∈ Finset.Icc 2 Y,
      (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
    cases lt_or_ge Y 2 with
    | inl hlt =>
      have : Finset.Icc 2 Y = ∅ := by
        ext m; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]
      norm_num
    | inr hge =>
      set f : ℕ → ℝ := fun k ↦ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)
      have hbij : ∑ m ∈ Finset.Icc 2 Y,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
          ∑ k ∈ Finset.range (Y - 1), (f k - f (k + 1)) := by
        refine Finset.sum_bij (fun m _ ↦ m - 2) ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_Icc, mem_range] at hm ⊢; omega
        · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_Icc] at hm₁ hm₂; omega
        · intro k hk; simp only [mem_range] at hk
          exact ⟨k + 2, by simp only [mem_Icc]; omega, by omega⟩
        · intro m hm
          simp only [mem_Icc] at hm
          simp only [f]
          have h1 : m - 2 + 1 = m - 1 := by omega
          have h2 : m - 2 + 1 + 1 = m := by omega
          rw [h2, h1]
      rw [hbij, Finset.sum_range_sub' f (Y - 1)]
      have hf0 : f 0 = 1 := by simp [f]
      have hf_nonneg : 0 ≤ f (Y - 1) := by simp only [f]; positivity
      linarith
  calc
    ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 Y,
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := h1.trans h2
    _ = 8 * ∑ m ∈ Finset.Icc 2 Y,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by rw [← mul_sum]
    _ ≤ 8 * 1 := by linarith
    _ = 8 := mul_one 8

private lemma real_log_nat_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have hnat := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hnat
    conv_lhs => rw [← hnat]
    push_cast
    rfl
  rw [hprod, Real.log_prod]
  · refine sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpp.ne_zero)

/-- Elementary Halberstam–Hildebrand upper bound on smooth numbers up to $x$:
for $x \ge 4$ and $y \ge 2$, the number of $y$-smooth integers in $[1, x]$ is at most
$\sqrt{x} + 2 x (\log y + 15) / \log x$. -/
theorem smoothNumbersUpTo_card_le_div_log {x y : ℝ} (hx : 4 ≤ x) (hy : 2 ≤ y) :
    ((Nat.smoothNumbersUpTo ⌊x⌋₊ (⌊y⌋₊ + 1)).card : ℝ) ≤
      Real.sqrt x + 2 * x * (Real.log y + 15) / Real.log x := by
  set N := ⌊x⌋₊
  set Y := ⌊y⌋₊
  set S := Nat.smoothNumbersUpTo N (Y + 1)
  set S₁ := S.filter (fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt x)
  set S₂ := S.filter (fun n : ℕ ↦ Real.sqrt x < (n : ℝ))
  have hx_nonneg : 0 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpart : S.card = S₁.card + S₂.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun n : ℕ ↦ (n : ℝ) ≤ Real.sqrt x)
    have hS₂ : S.filter (fun n : ℕ ↦ ¬ (n : ℝ) ≤ Real.sqrt x) = S₂ := by
      ext n; simp [S₂, not_le]
    rw [← hS₂]
    exact h.symm
  have hS₁ : (S₁.card : ℝ) ≤ Real.sqrt x := by
    have hsub : S₁ ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
      intro n hn
      simp only [S₁, mem_filter] at hn
      have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn.1).2
      exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.le_floor hn.2⟩
    have h1 : S₁.card ≤ ⌊Real.sqrt x⌋₊ := by
      calc S₁.card ≤ (Finset.Icc 1 ⌊Real.sqrt x⌋₊).card := card_le_card hsub
        _ = ⌊Real.sqrt x⌋₊ := by simp
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hsum_log : ∑ n ∈ S, Real.log (n : ℝ) ≤ x * (Real.log y + 15) := by
    have heq : ∑ n ∈ S, Real.log (n : ℝ) =
        ∑ n ∈ S, ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      refine sum_congr rfl fun n hn ↦ ?_
      exact real_log_nat_eq_sum_factorization
        (Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn).2)
    rw [heq]
    have hstep := sum_smoothNumbersUpTo_factorization_mul_le x Y hx_nonneg
      (fun p ↦ Real.log (p : ℝ)) (fun p hp ↦ by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
        exact Real.log_nonneg hp1)
    have hsplit : ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) +
          ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
      ring
    have hmert1 : ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log y + 7 := by
      have h := EulerProduct.abs_sum_primesLE_log_div_sub_log_le hy
      linarith [(abs_le.mp h).2]
    have htail : ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 :=
      sum_primesLE_log_div_mul_sub_one_le Y
    calc
      ∑ n ∈ S, ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ x * ∑ p ∈ Nat.primesLE Y, Real.log (p : ℝ) / ((p : ℝ) - 1) := hstep
      _ ≤ x * (Real.log y + 15) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (by linarith) hx_nonneg
  have hS₂ : (S₂.card : ℝ) ≤ 2 * x * (Real.log y + 15) / Real.log x := by
    have hmarkov : (S₂.card : ℝ) * (Real.log x / 2) ≤ ∑ n ∈ S, Real.log (n : ℝ) := by
      calc
        (S₂.card : ℝ) * (Real.log x / 2)
          = ∑ _n ∈ S₂, (Real.log x / 2) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S₂, Real.log (n : ℝ) := by
            refine sum_le_sum fun n hn ↦ ?_
            have hlt : Real.sqrt x < (n : ℝ) := (mem_filter.mp hn).2
            rw [← Real.log_sqrt hx_nonneg]
            exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hlt.le
        _ ≤ ∑ n ∈ S, Real.log (n : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg
              (filter_subset (fun n : ℕ ↦ Real.sqrt x < (n : ℝ)) S) fun n hn _ ↦ ?_
            have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers (Nat.mem_smoothNumbersUpTo.mp hn).2
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            exact Real.log_nonneg hn1
    have hhalf : (S₂.card : ℝ) * (Real.log x / 2) ≤ x * (Real.log y + 15) :=
      hmarkov.trans hsum_log
    rw [le_div_iff₀ hlogx_pos]
    linarith
  have hcast : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hpart
  linarith

/-- Characterization of $(Y + 1)$-smooth integers in $[1, N]$ via `Nat.maxPrimeFac`. -/
lemma mem_smoothNumbersUpTo_iff_maxPrimeFac_le {N Y n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hY : 1 ≤ Y) :
    n ∈ Nat.smoothNumbersUpTo N (Y + 1) ↔ n.maxPrimeFac ≤ Y := by
  rw [Nat.mem_smoothNumbersUpTo]
  refine ⟨fun ⟨_, hsm⟩ ↦ ?_, fun hle ↦ ⟨hnN, ?_⟩⟩
  · rcases eq_or_lt_of_le hn1 with rfl | h1
    · simpa [Nat.maxPrimeFac_one] using hY
    · rw [Nat.maxPrimeFac_le_iff h1]
      intro p hp hdvd
      exact Nat.lt_succ_iff.mp ((Nat.mem_smoothNumbers'.mp hsm) p hp hdvd)
  · rw [Nat.mem_smoothNumbers']
    intro p hp hdvd
    have hp_le : p ≤ n.maxPrimeFac := Nat.le_maxPrimeFac (by omega) hp hdvd
    omega

/-- Injective fibre-counting bound: the number of integers $n \in [1, x]$ with largest prime factor
exceeding $\lfloor y \rfloor$ and $B(n) \in \mathscr{A}$ is at most $|\mathscr{A}| \cdot (x / y)$.
-/
lemma card_filter_maxPrimeFac_gt_and_sumPrimeFactors_mem_le
    (x y : ℝ) (hx : 0 ≤ x) (hy : 1 ≤ y) (𝒜 : Finset ℕ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n ↦ ⌊y⌋₊ < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)).card : ℝ) ≤
      (𝒜.card : ℝ) * (x / y) := by
  set N := ⌊x⌋₊
  set Y := ⌊y⌋₊
  set T := (Finset.Icc 1 N).filter (fun n ↦ Y < n.maxPrimeFac ∧ sumPrimeFactors n ∈ 𝒜)
  set f : ℕ → ℕ × ℕ := fun n ↦ (sumPrimeFactors n, n / n.maxPrimeFac)
  have hY1 : 1 ≤ Y := Nat.succ_le_of_lt (Nat.floor_pos.mpr hy)
  have hy_pos : 0 < y := by linarith
  have hmaps : Set.MapsTo f (T : Set ℕ)
      ((𝒜 ×ˢ Finset.Icc 1 ⌊x / y⌋₊ : Finset (ℕ × ℕ)) : Set _) := by
    intro n hn
    simp only [T, mem_coe, mem_filter, mem_Icc, mem_product] at hn ⊢
    rcases hn with ⟨⟨hn1, hnN⟩, hYlt, hmem⟩
    refine ⟨hmem, ?_, ?_⟩
    · have hp_dvd : n.maxPrimeFac ∣ n := Nat.maxPrimeFac_dvd
      have hmul : n.maxPrimeFac * (n / n.maxPrimeFac) = n := Nat.mul_div_cancel' hp_dvd
      rcases Nat.eq_zero_or_pos (n / n.maxPrimeFac) with h0 | hpos
      · rw [h0, mul_zero] at hmul; omega
      · exact hpos
    · refine Nat.le_floor ?_
      have hp_gt : y < (n.maxPrimeFac : ℝ) := Nat.lt_of_floor_lt hYlt
      have hmul : (n.maxPrimeFac : ℝ) * ((n / n.maxPrimeFac : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.maxPrimeFac_dvd (n := n))
      have hn_le : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans (Nat.floor_le hx)
      rw [le_div_iff₀ hy_pos]
      have hm_nonneg : (0 : ℝ) ≤ ((n / n.maxPrimeFac : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hfeq
    simp only [T, mem_coe, mem_filter, mem_Icc] at hn₁ hn₂
    have hB : sumPrimeFactors n₁ = sumPrimeFactors n₂ := congrArg Prod.fst hfeq
    have hq : n₁ / n₁.maxPrimeFac = n₂ / n₂.maxPrimeFac := congrArg Prod.snd hfeq
    have h1_lt₁ : 1 < n₁ := Nat.one_lt_maxPrimeFac_iff.mp (by omega)
    have h1_lt₂ : 1 < n₂ := Nat.one_lt_maxPrimeFac_iff.mp (by omega)
    have hp₁ : n₁.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt h1_lt₁
    have hp₂ : n₂.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt h1_lt₂
    have hmul₁ : n₁.maxPrimeFac * (n₁ / n₁.maxPrimeFac) = n₁ :=
      Nat.mul_div_cancel' Nat.maxPrimeFac_dvd
    have hmul₂ : n₂.maxPrimeFac * (n₂ / n₂.maxPrimeFac) = n₂ :=
      Nat.mul_div_cancel' Nat.maxPrimeFac_dvd
    have hm_ne : n₁ / n₁.maxPrimeFac ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul₁; omega
    have hB₁ : sumPrimeFactors n₁ = n₁.maxPrimeFac + sumPrimeFactors (n₁ / n₁.maxPrimeFac) := by
      conv_lhs => rw [← hmul₁]
      rw [ArithmeticFunction.sumPrimeFactors_mul hp₁.ne_zero hm_ne,
        ArithmeticFunction.sumPrimeFactors_apply_prime hp₁]
    have hB₂ : sumPrimeFactors n₂ = n₂.maxPrimeFac + sumPrimeFactors (n₂ / n₂.maxPrimeFac) := by
      conv_lhs => rw [← hmul₂]
      rw [ArithmeticFunction.sumPrimeFactors_mul hp₂.ne_zero (hq ▸ hm_ne),
        ArithmeticFunction.sumPrimeFactors_apply_prime hp₂]
    have hBq : sumPrimeFactors (n₁ / n₁.maxPrimeFac) =
        sumPrimeFactors (n₂ / n₂.maxPrimeFac) := congrArg sumPrimeFactors hq
    have hp_eq : n₁.maxPrimeFac = n₂.maxPrimeFac := by omega
    calc
      n₁ = n₁.maxPrimeFac * (n₁ / n₁.maxPrimeFac) := hmul₁.symm
      _ = n₂.maxPrimeFac * (n₂ / n₂.maxPrimeFac) := by rw [hq, hp_eq]
      _ = n₂ := hmul₂
  have hcard : T.card ≤ 𝒜.card * ⌊x / y⌋₊ := by
    calc
      T.card ≤ (𝒜 ×ˢ Finset.Icc 1 ⌊x / y⌋₊).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
      _ = 𝒜.card * ⌊x / y⌋₊ := by simp [card_product]
  calc
    (T.card : ℝ) ≤ (𝒜.card : ℝ) * (⌊x / y⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ (𝒜.card : ℝ) * (x / y) := by
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hx hy_pos.le)) (Nat.cast_nonneg _)

/-- Comparison bound: since $B_a(n) = B(n)$ for composite $n$, filtering $[1, N]$ by a predicate on
$B_a(n)$ exceeds the unshifted count by at most $\pi(N)$. -/
lemma card_filter_shifted_le_add_primeCounting (a : ℤ) (N : ℕ) (P : ℤ → Prop)
    [DecidablePred P] :
    ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n))).card ≤
      ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ))).card +
        Nat.primeCounting N := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n)) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ)) ∪ Nat.primesLE N := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union, Nat.mem_primesLE] at hn ⊢
    rcases hn with ⟨hn_mem, hP⟩
    by_cases hp : n.Prime
    · exact Or.inr ⟨hn_mem.2, hp⟩
    · refine Or.inl ⟨hn_mem, ?_⟩
      rwa [shiftedSumPrimeFactors_of_not_prime a hp] at hP
  have hprimes : (Nat.primesLE N).card = Nat.primeCounting N := by
    rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  calc
    ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n))).card
      ≤ ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ)) ∪ Nat.primesLE N).card :=
        card_le_card hsub
    _ ≤ ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ))).card +
          (Nat.primesLE N).card := card_union_le _ _
    _ = ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ))).card +
          Nat.primeCounting N := by rw [hprimes]

/-- Reverse comparison bound: filtering $[1, N]$ by a predicate on $B(n)$ exceeds the shifted
count for $B_a(n)$ by at most $\pi(N)$. -/
lemma card_filter_unshifted_le_shifted_add_primeCounting (a : ℤ) (N : ℕ) (P : ℤ → Prop)
    [DecidablePred P] :
    ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ))).card ≤
      ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n))).card +
        Nat.primeCounting N := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ)) ⊆
      (Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n)) ∪ Nat.primesLE N := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_union, Nat.mem_primesLE] at hn ⊢
    rcases hn with ⟨hn_mem, hP⟩
    by_cases hp : n.Prime
    · exact Or.inr ⟨hn_mem.2, hp⟩
    · refine Or.inl ⟨hn_mem, ?_⟩
      rwa [shiftedSumPrimeFactors_of_not_prime a hp]
  have hprimes : (Nat.primesLE N).card = Nat.primeCounting N := by
    rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  calc
    ((Finset.Icc 1 N).filter (fun n ↦ P (sumPrimeFactors n : ℤ))).card
      ≤ ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n)) ∪ Nat.primesLE N).card :=
        card_le_card hsub
    _ ≤ ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n))).card +
          (Nat.primesLE N).card := card_union_le _ _
    _ = ((Finset.Icc 1 N).filter (fun n ↦ P (shiftedSumPrimeFactors a n))).card +
          Nat.primeCounting N := by rw [hprimes]

end Papers.arxiv_1710_10875
