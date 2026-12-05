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

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ZetaValues

/-!
# Average Order of the Distinct Prime Divisor Sum

This module establishes the classical Alladi–Erdős asymptotic
`∑_{1 ≤ n ≤ x} β(n) / (π^2 x^2 / (12 log x)) → 1` as `x → ∞`, deduced via Abel summation from the
Prime Number Theorem and the Euler zeta value `∑_{m ≥ 1} 1 / m^2 = π^2 / 6`, under standard Lean
axioms. It supports Proposition 2.1(a) of Shekatkar and Wong, *Shifts of the prime divisor function
of Alladi and Erdős* (`arXiv:1710.10875v1`).

## Main declarations

* `Papers.arxiv_1710_10875.tendsto_sum_sumDistinctPrimeFactors_div`:
  `(∑_{1 ≤ n ≤ ⌊x⌋₊} β(n)) / (π^2 x^2 / (12 log x)) → 1` as `x → ∞`.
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

private lemma sum_Icc_inv_sq_le_of_two_le {m M : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc m M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((m - 1 : ℕ) : ℝ) := by
  refine (sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_inv_mul_pred_le m M hm)
  have hk2 : 2 ≤ k := hm.trans (mem_Icc.mp hk).1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hkpos hkm1) (by nlinarith)

/-! ### Prime Sums via Abel Summation and PNT -/

private noncomputable def primeSum (x : ℝ) : ℝ := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)

private lemma primeSum_le_sq {x : ℝ} (hx : 0 ≤ x) : primeSum x ≤ x ^ 2 := by
  have h1 : primeSum x ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) * (⌊x⌋₊ : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp ↦ by exact_mod_cast (Nat.mem_primesLE.mp hp).1
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x⌋₊ := fun p hp ↦ by
    rw [Nat.primesLE_eq_filter_Icc_one] at hp; exact (mem_filter.mp hp).1
  have hcard : (Nat.primesLE ⌊x⌋₊).card ≤ ⌊x⌋₊ :=
    (Finset.card_le_card hsub).trans (by simp)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  calc primeSum x ≤ ((Nat.primesLE ⌊x⌋₊).card : ℝ) * (⌊x⌋₊ : ℝ) := h1
    _ ≤ (⌊x⌋₊ : ℝ) * (⌊x⌋₊ : ℝ) := by gcongr
    _ ≤ x * x := by gcongr
    _ = x ^ 2 := (sq x).symm

private lemma sum_Icc_sumDistinctPrimeFactors_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (sumDistinctPrimeFactors n : ℝ) =
      ∑ m ∈ Finset.Icc 1 N, primeSum ((N : ℝ) / (m : ℝ)) := by
  have hnat : ∑ n ∈ Finset.Icc 1 N, sumDistinctPrimeFactors n =
      ∑ m ∈ Finset.Icc 1 N, ∑ p ∈ Nat.primesLE (N / m), p := by
    have h1 : ∀ n ∈ Finset.Icc 1 N, sumDistinctPrimeFactors n =
        ∑ p ∈ Nat.primesLE N, if p ∣ n then p else 0 := fun n hn ↦ by
      have hn1 := (mem_Icc.mp hn).1; have hnN := (mem_Icc.mp hn).2
      rw [sumDistinctPrimeFactors_apply, ← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext p; simp only [Nat.mem_primeFactors, Nat.mem_primesLE, mem_filter, ne_eq]
        exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd (by omega) hd).trans hnN, hp⟩, hd⟩,
          fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd, by omega⟩⟩) (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∑ p ∈ Nat.primesLE N, ∑ n ∈ Finset.Icc 1 N, (if p ∣ n then p else 0) =
        ∑ p ∈ Nat.primesLE N, ∑ m ∈ Finset.Icc 1 N, (if p ≤ N / m then p else 0) := by
      refine sum_congr rfl fun p hp ↦ ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_filter_Icc_dvd N p hpr.pos, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, smul_eq_mul]
      have hflt : (Finset.Icc 1 N).filter (fun m ↦ p ≤ N / m) = Finset.Icc 1 (N / p) := by
        ext m; simp only [mem_filter, mem_Icc]
        exact ⟨fun ⟨⟨hm1, _⟩, hpm⟩ ↦ ⟨hm1, (Nat.le_div_iff_mul_le hpr.pos).mpr
          (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hpm)⟩,
          fun ⟨hm1, hmN⟩ ↦ ⟨⟨hm1, hmN.trans (Nat.div_le_self N p)⟩, (Nat.le_div_iff_mul_le hm1).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpr.pos).mp hmN)⟩⟩
      rw [hflt, Nat.card_Icc]; simp only [Nat.add_sub_cancel]
    rw [h2, Finset.sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext p; simp only [mem_filter, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hp⟩, hpm⟩ ↦ ⟨hpm, hp⟩,
        fun ⟨hpm, hp⟩ ↦ ⟨⟨hpm.trans (Nat.div_le_self N m), hp⟩, hpm⟩⟩) (fun _ _ ↦ rfl)
  have hcast : (∑ n ∈ Finset.Icc 1 N, (sumDistinctPrimeFactors n : ℝ)) =
      ∑ m ∈ Finset.Icc 1 N, (∑ p ∈ Nat.primesLE (N / m), (p : ℝ)) := by
    simpa only [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hnat
  rw [hcast]
  refine sum_congr rfl fun m hm ↦ ?_
  dsimp only [primeSum]
  rw [floor_div_natCast (Nat.cast_nonneg N) (mem_Icc.mp hm).1, Nat.floor_natCast]

private lemma primeSum_eq_abel {x : ℝ} (hx : 2 ≤ x) :
    primeSum x = (x / Real.log x) * Chebyshev.theta x -
      ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * Chebyshev.theta t := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ t / Real.log t
  have hsum_lhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = primeSum x := by
    have h0 : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k =
        ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, if k.Prime then (k : ℝ) else 0 := sum_congr rfl fun k _ ↦ by
      dsimp only [f, c]; split_ifs with hk
      · have hlk := Real.log_ne_zero_of_pos_of_ne_one
          (Nat.cast_pos.mpr hk.pos) (Nat.cast_ne_one.mpr hk.ne_one)
        field_simp [hlk]
      · simp
    rw [h0, ← Finset.sum_filter, ← Nat.primesLE_eq_filter_Icc_zero]; rfl
  have hf_hasDeriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt f ((Real.log t - 1) / Real.log t ^ 2) t :=
    fun t ht ↦ by
      have ht0 : t ≠ 0 := by linarith
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      convert (hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlt0 using 1
      field_simp [ht0, hlt0]
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log t - 1) / Real.log t ^ 2) (Set.Icc 2 x) := by
      intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    exact hcont.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hf_hasDeriv t ht.1).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) x
    (fun t ht ↦ (hf_hasDeriv t ht.1).differentiableAt) hf_int
  have hth : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k = Chebyshev.theta x := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rw [hsum_lhs, hth, ← intervalIntegral.integral_of_le hx] at habel
  rw [habel]; congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hx] at ht
  rw [(hf_hasDeriv t ht.1).deriv, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

private lemma primeSum_sub_main_eq {x : ℝ} (hx : 2 ≤ x) :
    primeSum x - x ^ 2 / (2 * Real.log x) =
      (x / Real.log x) * (Chebyshev.theta x - x) + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x,
          (t / (2 * Real.log t ^ 2) -
            ((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t)) := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 * Real.log u))
        (t / Real.log t - t / (2 * Real.log t ^ 2)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    convert (hasDerivAt_pow 2 t).div ((Real.hasDerivAt_log ht0).const_mul 2)
      (mul_ne_zero two_ne_zero hlt0) using 1
    field_simp [ht0, hlt0]; ring
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ t / Real.log t - t / (2 * Real.log t ^ 2))
      MeasureTheory.volume 2 x := ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have h2lt0 : 2 * Real.log t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hlt0)
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t / (2 * Real.log t ^ 2))
      MeasureTheory.volume 2 x := ContinuousOn.intervalIntegrable fun t ht ↦ by
    rw [Set.uIcc_of_le hx] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have h2lt0 : 2 * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_err : IntervalIntegrable
      (fun t : ℝ ↦ ((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t))
      MeasureTheory.volume 2 x := by
    have h1 := (Chebyshev.theta_mono.intervalIntegrable (a := 2) (b := x)
      (μ := MeasureTheory.volume)).sub (continuous_id.intervalIntegrable 2 x)
    refine h1.continuousOn_mul fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hint_id : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t - 1) / Real.log t ^ 2) * t)
      MeasureTheory.volume 2 x :=
    (continuous_id.intervalIntegrable 2 x).continuousOn_mul fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hcongr1 : ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * t =
      ∫ t in (2 : ℝ)..x,
        ((t / Real.log t - t / (2 * Real.log t ^ 2)) - t / (2 * Real.log t ^ 2)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [hlt0]; ring
  have hid_eval : (x / Real.log x) * x -
        ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * t =
      x ^ 2 / (2 * Real.log x) + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, t / (2 * Real.log t ^ 2) := by
    rw [hcongr1, intervalIntegral.integral_sub hint_g hint2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hlog2, hlogx]; ring
  have hsum_th : ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * Chebyshev.theta t =
      (∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t)) +
        ∫ t in (2 : ℝ)..x, ((Real.log t - 1) / Real.log t ^ 2) * t := by
    rw [← intervalIntegral.integral_add hint_err hint_id]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [primeSum_eq_abel hx, hsum_th, intervalIntegral.integral_sub hint2 hint_err]
  linarith

private lemma abs_integral_le_mul_of_le {f : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hM : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    |∫ t in a..b, f t| ≤ (b - a) * M := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  simpa using intervalIntegral.integral_mono_on hab hf.abs intervalIntegrable_const hM

private lemma tendsto_theta_div_self :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
  obtain ⟨c, C, hc, _, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have hsqrt : Filter.Tendsto (fun x : ℝ ↦ c * Real.sqrt (Real.log x)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  have hexp : Filter.Tendsto (fun x : ℝ ↦ C * Real.exp (-c * Real.sqrt (Real.log x)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply, neg_mul] using
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsqrt)).const_mul C
  have hsub : Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x - 1) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    rw [Real.norm_eq_abs, show Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x by
      field_simp [hx_pos.ne'], abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
    linarith [htheta x hx]
  simpa only [zero_add, sub_add_cancel] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma tendsto_primeSum_div :
    Filter.Tendsto (fun x : ℝ ↦ primeSum x / (x ^ 2 / (2 * Real.log x)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min 1 (ε / 14)
  have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
  have hth : ∀ᶠ t in Filter.atTop, |Chebyshev.theta t - t| ≤ δ * t := by
    filter_upwards [tendsto_theta_div_self.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ),
      eventually_ge_atTop (1 : ℝ)] with t ht _
    rw [Real.dist_eq] at ht; have ht0 : 0 < t := by linarith
    rw [show Chebyshev.theta t - t = (Chebyshev.theta t / t - 1) * t by field_simp [ht0.ne'],
      abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_right ht.le ht0.le
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hth
  set T : ℝ := max 4 (max T₀ (Real.exp (2 / δ)))
  have hT4 : 4 ≤ T := le_max_left _ _
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hTexp : Real.exp (2 / δ) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set g : ℝ → ℝ := fun t ↦
    t / (2 * Real.log t ^ 2) - ((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t)
  set K₀ : ℝ := (T - 2) * (T / (2 * Real.log 2 ^ 2) +
    (Real.log T + 1) / Real.log 2 ^ 2 * (Chebyshev.theta T + T)) + 2 / Real.log 2
  have hlog_x : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; simp)
  have hlog_sq : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; simp)
  have hsmall : ∀ᶠ x in Filter.atTop,
      2 * |K₀| * (Real.log x / x ^ 2) + (4 * δ / Real.log 2) * (Real.log x / x) < ε / 7 := by
    have hlim := (hlog_sq.const_mul (2 * |K₀|)).add (hlog_x.const_mul (4 * δ / Real.log 2))
    rw [mul_zero, mul_zero, add_zero] at hlim
    exact (hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 7))).mono
      fun x hx ↦ by rw [Real.dist_eq, sub_zero] at hx; exact (le_abs_self _).trans_lt hx
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨max (T ^ 2) X₁, fun x hx ↦ ?_⟩
  have hxT2 : T ^ 2 ≤ x := (le_max_left _ _).trans hx
  have hxX₁ : X₁ ≤ x := (le_max_right _ _).trans hx
  have hx16 : 16 ≤ x := by nlinarith
  have hx_pos : 0 < x := by linarith
  have hT_sq : T ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxT2
  have hsq_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx_pos.le, by nlinarith⟩
  have hx2 : 2 ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hdenom_pos : 0 < x ^ 2 / (2 * Real.log x) := by positivity
  have hint_g : ∀ a b : ℝ, 2 ≤ a → a ≤ b → IntervalIntegrable g MeasureTheory.volume a b :=
    fun a b ha hab ↦ by
      have h2a : ContinuousOn (fun t : ℝ ↦ t / (2 * Real.log t ^ 2)) (Set.uIcc a b) :=
        fun t ht ↦ by
          rw [Set.uIcc_of_le hab] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
          have hlt0 : 2 * Real.log t ^ 2 ≠ 0 :=
            mul_ne_zero two_ne_zero (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
          exact ContinuousAt.continuousWithinAt (by fun_prop)
      have hth_i := (Chebyshev.theta_mono.intervalIntegrable (a := a) (b := b)
        (μ := MeasureTheory.volume)).sub (continuous_id.intervalIntegrable a b)
      refine h2a.intervalIntegrable.sub (hth_i.continuousOn_mul fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hab] at ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt0 : Real.log t ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hg_tail : ∀ t : ℝ, T ≤ t → |g t| ≤ 2 * δ * (t / Real.log t) := fun t ht ↦ by
    have ht4 : 4 ≤ t := hT4.trans ht
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hlog1 : 1 ≤ Real.log t := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
    have hlogδ : 2 / δ ≤ Real.log t := by
      rw [← Real.log_exp (2 / δ)]
      exact Real.log_le_log (Real.exp_pos _) (hTexp.trans ht)
    have hpart1 : t / (2 * Real.log t ^ 2) ≤ (δ / 4) * (t / Real.log t) := by
      have h2δ : 2 ≤ Real.log t * δ := (div_le_iff₀ hδ).mp hlogδ
      have h1 : 1 / (2 * Real.log t) ≤ δ / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc t / (2 * Real.log t ^ 2) = (1 / (2 * Real.log t)) * (t / Real.log t) := by
            field_simp [hlogt_pos.ne']
        _ ≤ (δ / 4) * (t / Real.log t) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg (by linarith) hlogt_pos.le)
    have hpart2 : |((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t)| ≤
        δ * (t / Real.log t) := by
      rw [abs_mul]
      have hf : |(Real.log t - 1) / Real.log t ^ 2| ≤ 1 / Real.log t := by
        rw [abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _)),
          div_le_div_iff₀ (sq_pos_of_pos hlogt_pos) hlogt_pos]
        nlinarith
      have hth_t := hT₀ t (hT0.trans ht)
      calc |(Real.log t - 1) / Real.log t ^ 2| * |Chebyshev.theta t - t|
          ≤ (1 / Real.log t) * (δ * t) := mul_le_mul hf hth_t (abs_nonneg _) (by positivity)
        _ = δ * (t / Real.log t) := by ring
    dsimp only [g]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    have hdt_nn : 0 ≤ δ * (t / Real.log t) := by positivity
    linarith
  have hI2T : |∫ t in (2 : ℝ)..T, g t| ≤ K₀ - 2 / Real.log 2 := by
    have hle := abs_integral_le_mul_of_le
      (M := T / (2 * Real.log 2 ^ 2) +
        (Real.log T + 1) / Real.log 2 ^ 2 * (Chebyshev.theta T + T))
      (by linarith) (hint_g 2 T le_rfl (by linarith)) fun t ht ↦ ?_
    · exact hle.trans (by dsimp only [K₀]; linarith)
    · have ht0 : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
      have hlogtT : Real.log t ≤ Real.log T := Real.log_le_log ht0 ht.2
      have h1 : |t / (2 * Real.log t ^ 2)| ≤ T / (2 * Real.log 2 ^ 2) := by
        rw [abs_of_nonneg (div_nonneg ht0.le (by positivity))]
        exact div_le_div₀ (by linarith) ht.2 (by positivity : (0 : ℝ) < 2 * Real.log 2 ^ 2)
          (by gcongr)
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith [ht.1, ht.2])
      have h2 : |((Real.log t - 1) / Real.log t ^ 2) * (Chebyshev.theta t - t)| ≤
          (Real.log T + 1) / Real.log 2 ^ 2 * (Chebyshev.theta T + T) := by
        rw [abs_mul]
        have hf : |(Real.log t - 1) / Real.log t ^ 2| ≤ (Real.log T + 1) / Real.log 2 ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hlt_pos)]
          exact div_le_div₀ (by positivity) ((abs_sub _ _).trans (by
            rw [abs_of_pos hlt_pos, abs_one]; linarith)) (sq_pos_of_pos hlog2_pos)
            (pow_le_pow_left₀ hlog2_pos.le hlogt 2)
        have hth_t : |Chebyshev.theta t - t| ≤ Chebyshev.theta T + T :=
          (abs_sub _ _).trans (by
            rw [abs_of_nonneg (Chebyshev.theta_nonneg t), abs_of_pos ht0]
            exact add_le_add (Chebyshev.theta_mono ht.2) ht.2)
        exact mul_le_mul hf hth_t (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hITsq : |∫ t in T..Real.sqrt x, g t| ≤ 2 * δ / Real.log 2 * x := by
    have hle := abs_integral_le_mul_of_le (M := 2 * δ * (Real.sqrt x / Real.log 2))
      hT_sq (hint_g T (Real.sqrt x) (by linarith) hT_sq)
      fun t ht ↦ (hg_tail t ht.1).trans ?_
    · calc |∫ t in T..Real.sqrt x, g t|
          ≤ (Real.sqrt x - T) * (2 * δ * (Real.sqrt x / Real.log 2)) := hle
        _ ≤ Real.sqrt x * (2 * δ * (Real.sqrt x / Real.log 2)) := by gcongr; linarith
        _ = 2 * δ / Real.log 2 * x := by
            rw [show Real.sqrt x * (2 * δ * (Real.sqrt x / Real.log 2)) =
              2 * δ / Real.log 2 * (Real.sqrt x * Real.sqrt x) by ring,
              Real.mul_self_sqrt hx_pos.le]
    · have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) (by linarith [ht.1])
      gcongr; exact ht.2
  have hIsqx : |∫ t in Real.sqrt x..x, g t| ≤ 4 * δ * x ^ 2 / Real.log x := by
    have hle := abs_integral_le_mul_of_le (M := 2 * δ * (2 * x / Real.log x))
      hsq_x (hint_g (Real.sqrt x) x (by linarith) hsq_x)
      fun t ht ↦ (hg_tail t (hT_sq.trans ht.1)).trans ?_
    · calc |∫ t in Real.sqrt x..x, g t|
          ≤ (x - Real.sqrt x) * (2 * δ * (2 * x / Real.log x)) := hle
        _ ≤ x * (2 * δ * (2 * x / Real.log x)) := by gcongr; linarith [Real.sqrt_nonneg x]
        _ = 4 * δ * x ^ 2 / Real.log x := by ring
    · have hlog_half : Real.log x / 2 ≤ Real.log t := by
        rw [← Real.log_sqrt hx_pos.le]; exact Real.log_le_log (by positivity) ht.1
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have : t / Real.log t ≤ 2 * x / Real.log x := by
        rw [div_le_div_iff₀ hlogt_pos hlogx]
        calc t * Real.log x = t * (2 * (Real.log x / 2)) := by ring
          _ ≤ t * (2 * Real.log t) := by gcongr; linarith [ht.1]
          _ = 2 * t * Real.log t := by ring
          _ ≤ 2 * x * Real.log t := by gcongr; exact ht.2
      gcongr
  have h1 : |(x / Real.log x) * (Chebyshev.theta x - x)| ≤ δ * x ^ 2 / Real.log x := by
    rw [abs_mul, abs_of_pos (div_pos hx_pos hlogx)]
    calc (x / Real.log x) * |Chebyshev.theta x - x|
        ≤ (x / Real.log x) * (δ * x) :=
          mul_le_mul_of_nonneg_left (hT₀ x (hT0.trans (hT_sq.trans hsq_x))) (by positivity)
      _ = δ * x ^ 2 / Real.log x := by ring
  have hadj : ∫ t in (2 : ℝ)..x, g t =
      (∫ t in (2 : ℝ)..T, g t) + (∫ t in T..Real.sqrt x, g t) + ∫ t in Real.sqrt x..x, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_g 2 (Real.sqrt x) le_rfl (by linarith)) (hint_g (Real.sqrt x) x (by linarith) hsq_x),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_g 2 T le_rfl (by linarith)) (hint_g T (Real.sqrt x) (by linarith) hT_sq)]
  have hnum : |primeSum x - x ^ 2 / (2 * Real.log x)| ≤
      |K₀| + (2 * δ / Real.log 2) * x + 5 * δ * x ^ 2 / Real.log x := by
    rw [primeSum_sub_main_eq hx2, show ∫ t in (2 : ℝ)..x, _ = ∫ t in (2 : ℝ)..x, g t from rfl, hadj]
    have htri :
        |(x / Real.log x) * (Chebyshev.theta x - x) + 2 / Real.log 2 +
            ((∫ t in (2 : ℝ)..T, g t) + (∫ t in T..Real.sqrt x, g t) +
              ∫ t in Real.sqrt x..x, g t)| ≤
          |(x / Real.log x) * (Chebyshev.theta x - x)| + |2 / Real.log 2| +
            (|∫ t in (2 : ℝ)..T, g t| + |∫ t in T..Real.sqrt x, g t| +
              |∫ t in Real.sqrt x..x, g t|) :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)))
    rw [abs_of_pos (div_pos two_pos hlog2_pos)] at htri
    have hK : K₀ ≤ |K₀| := le_abs_self K₀
    have h5 : δ * x ^ 2 / Real.log x + 4 * δ * x ^ 2 / Real.log x =
        5 * δ * x ^ 2 / Real.log x := by ring
    calc |x / Real.log x * (Chebyshev.theta x - x) + 2 / Real.log 2 +
            ((∫ t in (2 : ℝ)..T, g t) + (∫ t in T..Real.sqrt x, g t) +
              ∫ t in Real.sqrt x..x, g t)|
        ≤ |x / Real.log x * (Chebyshev.theta x - x)| + 2 / Real.log 2 +
            (|∫ t in (2 : ℝ)..T, g t| + |∫ t in T..Real.sqrt x, g t| +
              |∫ t in Real.sqrt x..x, g t|) := htri
      _ ≤ δ * x ^ 2 / Real.log x + 2 / Real.log 2 +
            ((K₀ - 2 / Real.log 2) + 2 * δ / Real.log 2 * x + 4 * δ * x ^ 2 / Real.log x) := by
          gcongr
      _ ≤ |K₀| + (2 * δ / Real.log 2) * x + 5 * δ * x ^ 2 / Real.log x := by linarith
  rw [Real.dist_eq, show primeSum x / (x ^ 2 / (2 * Real.log x)) - 1 =
      (primeSum x - x ^ 2 / (2 * Real.log x)) / (x ^ 2 / (2 * Real.log x)) by
    field_simp [hdenom_pos.ne'], abs_div, abs_of_pos hdenom_pos, div_lt_iff₀ hdenom_pos]
  have hx1_small := hX₁ x hxX₁
  have hmul : (|K₀| + (2 * δ / Real.log 2) * x + 5 * δ * x ^ 2 / Real.log x) /
        (x ^ 2 / (2 * Real.log x)) =
      2 * |K₀| * (Real.log x / x ^ 2) + (4 * δ / Real.log 2) * (Real.log x / x) + 10 * δ := by
    field_simp [hx_pos.ne', hlogx.ne', hlog2_pos.ne']; ring
  have h10δ : 10 * δ ≤ 10 * (ε / 14) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  exact hnum.trans_lt ((div_lt_iff₀ hdenom_pos).mp (by rw [hmul]; linarith))

private lemma tendsto_primeSum_div_const_div {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun x : ℝ ↦ primeSum (x / (m : ℝ)) / (x ^ 2 / (2 * Real.log x)))
      Filter.atTop (nhds (1 / (m : ℝ) ^ 2)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcomp : Filter.Tendsto (fun x : ℝ ↦ primeSum (x / (m : ℝ)) /
        ((x / (m : ℝ)) ^ 2 / (2 * Real.log (x / (m : ℝ))))) Filter.atTop (nhds 1) :=
    tendsto_primeSum_div.comp (Filter.Tendsto.atTop_div_const (by positivity) tendsto_id)
  have hlog_ratio : Filter.Tendsto (fun x : ℝ ↦
        ((x / (m : ℝ)) ^ 2 / (2 * Real.log (x / (m : ℝ)))) / (x ^ 2 / (2 * Real.log x)))
      Filter.atTop (nhds (1 / (m : ℝ) ^ 2)) := by
    have hsub : Filter.Tendsto (fun x : ℝ ↦ Real.log (m : ℝ) / Real.log x)
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1sub : Filter.Tendsto (fun x : ℝ ↦ (1 - Real.log (m : ℝ) / Real.log x)⁻¹ *
          (1 / (m : ℝ) ^ 2)) Filter.atTop (nhds (1 / (m : ℝ) ^ 2)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hsub).inv₀ (by norm_num)).mul_const _
    refine h1sub.congr' ?_
    filter_upwards [eventually_gt_atTop ((m : ℝ) + 1)] with x hx
    have hx0 : 0 < x := by linarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
    have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hdiff : Real.log x - Real.log (m : ℝ) ≠ 0 := by
      have := Real.log_lt_log (by positivity) (by linarith : (m : ℝ) < x); linarith
    rw [Real.log_div hx0.ne' hm0]; field_simp [hx0.ne', hm0, hlogx, hdiff]
  have hprod := hcomp.mul hlog_ratio; rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop ((m : ℝ) + 1)] with x hx
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have hlog_xm : Real.log (x / (m : ℝ)) ≠ 0 :=
    (Real.log_pos (by rw [one_lt_div (by positivity)]; linarith)).ne'
  have hdiv_pos : (x / (m : ℝ)) ^ 2 / (2 * Real.log (x / (m : ℝ))) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 (div_ne_zero hx0.ne' hm0)) (mul_ne_zero two_ne_zero hlog_xm)
  field_simp [hdiv_pos]

/-! ### Average Order of `β(n)` -/

/-- The classical Alladi–Erdős average order for the sum of distinct prime factors:
`(∑_{1 ≤ n ≤ x} β(n)) / (π^2 x^2 / (12 log x)) → 1` as `x → ∞`. -/
theorem tendsto_sum_sumDistinctPrimeFactors_div :
    Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumDistinctPrimeFactors n : ℝ)) /
        (Real.pi ^ 2 * x ^ 2 / (12 * Real.log x)))
      Filter.atTop (nhds 1) := by
  have h_sum_lim : Filter.Tendsto
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sumDistinctPrimeFactors n : ℝ)) /
        (x ^ 2 / (2 * Real.log x)))
      Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
    have hzeta : Filter.Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2)
        Filter.atTop (nhds (Real.pi ^ 2 / 6)) := by
      refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M ↦ ?_
      have hrng : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [Function.comp_apply, hrng, Finset.sum_insert (by simp)]; simp
    have hbound : ∃ Z₀ : ℝ, 4 ≤ Z₀ ∧ ∀ z : ℝ, Z₀ ≤ z → primeSum z ≤ z ^ 2 / Real.log z := by
      obtain ⟨Z₁, hZ₁⟩ := Filter.eventually_atTop.mp
        (tendsto_primeSum_div.eventually (Metric.ball_mem_nhds (1 : ℝ) zero_lt_one))
      refine ⟨max 4 Z₁, le_max_left _ _, fun z hz ↦ ?_⟩
      have hz4 : 4 ≤ z := (le_max_left _ _).trans hz
      have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
      have hden : 0 < z ^ 2 / (2 * Real.log z) := by positivity
      have hdist := hZ₁ z ((le_max_right _ _).trans hz); rw [Real.dist_eq, abs_lt] at hdist
      calc primeSum z ≤ 2 * (z ^ 2 / (2 * Real.log z)) := by rw [← div_le_iff₀ hden]; linarith
        _ = z ^ 2 / Real.log z := by ring
    obtain ⟨Z₀, hZ₀4, hZ₀⟩ := hbound
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (hzeta.eventually (Metric.ball_mem_nhds (Real.pi ^ 2 / 6) (by linarith : 0 < ε / 4)))
    obtain ⟨M₂, hM₂⟩ := exists_nat_ge (16 / ε)
    set M : ℕ := max 2 (max M₁ M₂)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_zeta : |∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 - Real.pi ^ 2 / 6| < ε / 4 := by
      simpa only [Real.dist_eq] using hM₁ M ((le_max_left _ _).trans (le_max_right _ _))
    have hM_inv : 4 / (M : ℝ) ≤ ε / 4 := by
      have hM_ge : (16 / ε : ℝ) ≤ (M : ℝ) := hM₂.trans (by exact_mod_cast
        ((le_max_right M₁ M₂).trans (le_max_right 2 _)))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have h16 := (div_le_iff₀ hε).mp hM_ge
      rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
    have hhead : Filter.Tendsto (fun x : ℝ ↦ (∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) /
          (x ^ 2 / (2 * Real.log x)))
        Filter.atTop (nhds (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2)) := by
      simp_rw [Finset.sum_div]
      exact tendsto_finsetSum _ fun m hm ↦ tendsto_primeSum_div_const_div (mem_Icc.mp hm).1
    have htail_lim : Filter.Tendsto (fun x : ℝ ↦ 4 * Real.log x / Real.sqrt x)
        Filter.atTop (nhds 0) := by
      have h0 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.const_mul 4
      rw [mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.sqrt_eq_rpow]; simp [mul_div_assoc]
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
      (hhead.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4)))
    obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
      (htail_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ε / 4)))
    refine ⟨max (max (Z₀ ^ 2) ((M : ℝ) ^ 2)) (max X₁ X₂), fun x hx ↦ ?_⟩
    have hxZ : Z₀ ^ 2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hxM : (M : ℝ) ^ 2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hxX₁ : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hxX₂ : X₂ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx16 : 16 ≤ x := by nlinarith
    have hx0 : 0 < x := by linarith
    have hsqZ : Z₀ ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxZ
    have hsqM : (M : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le hxM
    have hsq_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith⟩
    set K := ⌊Real.sqrt x⌋₊; set N := ⌊x⌋₊
    have hMK : M ≤ K := Nat.le_floor hsqM
    have hKN : K ≤ N := Nat.floor_mono hsq_x
    have hK2 : 2 ≤ K := hM2.trans hMK
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hdenom_pos : 0 < x ^ 2 / (2 * Real.log x) := by positivity
    have hsum_fl : ∑ n ∈ Finset.Icc 1 N, (sumDistinctPrimeFactors n : ℝ) =
        ∑ m ∈ Finset.Icc 1 N, primeSum (x / (m : ℝ)) := by
      rw [sum_Icc_sumDistinctPrimeFactors_eq N]; refine sum_congr rfl fun m hm ↦ ?_
      dsimp only [primeSum]
      rw [floor_div_natCast (Nat.cast_nonneg N) (mem_Icc.mp hm).1, Nat.floor_natCast,
        floor_div_natCast hx0.le (mem_Icc.mp hm).1]
    have hsplit_sum : ∑ m ∈ Finset.Icc 1 N, primeSum (x / (m : ℝ)) =
        (∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) +
        (∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ))) +
        (∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ))) := by
      have h1 : Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Ioc K N := by
        ext m; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      have h2 : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Ioc M K := by
        ext m; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      have hd1 : Disjoint (Finset.Icc 1 K) (Finset.Ioc K N) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_Icc, mem_Ioc] at hm1 hm2; omega
      have hd2 : Disjoint (Finset.Icc 1 M) (Finset.Ioc M K) := by
        rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [mem_Icc, mem_Ioc] at hm1 hm2; omega
      rw [h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
    have hmid_le : ∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ)) ≤
        (ε / 4) * (x ^ 2 / (2 * Real.log x)) := by
      have hpt : ∀ m ∈ Finset.Ioc M K,
          primeSum (x / (m : ℝ)) ≤ (4 / (m : ℝ) ^ 2) * (x ^ 2 / (2 * Real.log x)) := fun m hm ↦ by
        have hm0 : (0 : ℝ) < (m : ℝ) := by
          exact_mod_cast (by have := (mem_Ioc.mp hm).1; omega : 1 ≤ m)
        have hmK : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast (mem_Ioc.mp hm).2
        have hm_sq : (m : ℝ) ≤ Real.sqrt x := hmK.trans (Nat.floor_le (Real.sqrt_nonneg x))
        have hxm_ge : Real.sqrt x ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hm0]
          exact (mul_le_mul_of_nonneg_left hm_sq (Real.sqrt_nonneg x)).trans_eq
            (Real.mul_self_sqrt hx0.le)
        have hlog_xm : Real.log x / 2 ≤ Real.log (x / (m : ℝ)) := by
          rw [← Real.log_sqrt hx0.le]; exact Real.log_le_log (Real.sqrt_pos.mpr hx0) hxm_ge
        calc primeSum (x / (m : ℝ)) ≤ (x / (m : ℝ)) ^ 2 / Real.log (x / (m : ℝ)) :=
              hZ₀ _ (hsqZ.trans hxm_ge)
          _ ≤ (x / (m : ℝ)) ^ 2 / (Real.log x / 2) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (half_pos hlogx) hlog_xm
          _ = (4 / (m : ℝ) ^ 2) * (x ^ 2 / (2 * Real.log x)) := by ring
      have hsub_MK : Finset.Ioc M K ⊆ Finset.Icc (M + 1) K := fun m hm ↦ by
        simp only [mem_Ioc, mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2⟩
      have hsub_sum : ∑ m ∈ Finset.Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_MK fun _ _ _ ↦ by positivity
      calc ∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ))
          ≤ ∑ m ∈ Finset.Ioc M K, (4 / (m : ℝ) ^ 2) * (x ^ 2 / (2 * Real.log x)) := sum_le_sum hpt
        _ = 4 * (∑ m ∈ Finset.Ioc M K, (1 : ℝ) / (m : ℝ) ^ 2) * (x ^ 2 / (2 * Real.log x)) := by
            rw [← Finset.sum_mul, Finset.mul_sum]; congr 1
            exact sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 4 * (∑ m ∈ Finset.Icc (M + 1) K, (1 : ℝ) / (m : ℝ) ^ 2) *
              (x ^ 2 / (2 * Real.log x)) := by
            gcongr
        _ ≤ 4 * (1 / ((M + 1 - 1 : ℕ) : ℝ)) * (x ^ 2 / (2 * Real.log x)) := by
            gcongr; exact sum_Icc_inv_sq_le_of_two_le (by omega)
        _ = (4 / (M : ℝ)) * (x ^ 2 / (2 * Real.log x)) := by simp only [Nat.add_sub_cancel]; ring
        _ ≤ (ε / 4) * (x ^ 2 / (2 * Real.log x)) := by gcongr
    have htail_le : ∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ)) ≤
        (ε / 4) * (x ^ 2 / (2 * Real.log x)) := by
      have hsub_KN : Finset.Ioc K N ⊆ Finset.Icc (K + 1) N := fun m hm ↦ by
        simp only [mem_Ioc, mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2⟩
      have hK_half : Real.sqrt x / 2 ≤ (K : ℝ) := by
        have h1 : Real.sqrt x - 1 < (K : ℝ) := Nat.sub_one_lt_floor (Real.sqrt x)
        have h2 : 2 ≤ Real.sqrt x :=
          (by exact_mod_cast hK2 : (2 : ℝ) ≤ K).trans (Nat.floor_le (Real.sqrt_nonneg x))
        linarith
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have htail_eval : 4 * Real.log x / Real.sqrt x < ε / 4 := by
        have hd := hX₂ x hxX₂; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
      have hsub_sum : ∑ m ∈ Finset.Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2 ≤
          ∑ m ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_KN fun _ _ _ ↦ by positivity
      have hinv_K : 1 / (K : ℝ) ≤ 2 / Real.sqrt x := by
        rw [div_le_div_iff₀ hK_pos (Real.sqrt_pos.mpr hx0)]; linarith
      calc ∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ))
          ≤ x ^ 2 * ∑ m ∈ Finset.Ioc K N, (1 : ℝ) / (m : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; exact sum_le_sum fun m _ ↦
              (primeSum_le_sq (div_nonneg hx0.le (Nat.cast_nonneg m))).trans_eq (by ring)
        _ ≤ x ^ 2 * ∑ m ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (m : ℝ) ^ 2 := by
            gcongr
        _ ≤ x ^ 2 * (1 / (K : ℝ)) := by
            have hinv := sum_Icc_inv_sq_le_of_two_le (m := K + 1) (M := N) (by omega)
            simp only [Nat.add_sub_cancel] at hinv; gcongr
        _ ≤ x ^ 2 * (2 / Real.sqrt x) := by
            gcongr
        _ = (4 * Real.log x / Real.sqrt x) * (x ^ 2 / (2 * Real.log x)) := by
            field_simp [hlogx.ne', (Real.sqrt_pos.mpr hx0).ne']; ring
        _ ≤ (ε / 4) * (x ^ 2 / (2 * Real.log x)) := by gcongr
    have hmid_nn : 0 ≤ ∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have htail_nn : 0 ≤ ∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ)) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hhead_dist : |(∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) /
          (x ^ 2 / (2 * Real.log x)) - ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2| < ε / 4 := by
      simpa only [Real.dist_eq] using hX₁ x hxX₁
    rw [Real.dist_eq, hsum_fl, hsplit_sum, add_div, add_div]
    have hmid_div := (div_le_iff₀ hdenom_pos).mpr hmid_le
    have htail_div := (div_le_iff₀ hdenom_pos).mpr htail_le
    have h12 := abs_sub_le ((∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) /
        (x ^ 2 / (2 * Real.log x))) (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2) (Real.pi ^ 2 / 6)
    have hfull := (abs_add_le ((∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) /
        (x ^ 2 / (2 * Real.log x)) - Real.pi ^ 2 / 6)
      ((∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) +
        (∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)))).trans
      (add_le_add h12 (abs_of_nonneg (add_nonneg (div_nonneg hmid_nn hdenom_pos.le)
        (div_nonneg htail_nn hdenom_pos.le))).le)
    have hrew : (∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) +
          (∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) +
          (∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) -
          Real.pi ^ 2 / 6 =
        ((∑ m ∈ Finset.Icc 1 M, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) -
            Real.pi ^ 2 / 6) +
          ((∑ m ∈ Finset.Ioc M K, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x)) +
            (∑ m ∈ Finset.Ioc K N, primeSum (x / (m : ℝ))) / (x ^ 2 / (2 * Real.log x))) := by
      ring
    rw [hrew]; linarith
  have hconv := h_sum_lim.div_const (Real.pi ^ 2 / 6)
  rw [div_self (by positivity : Real.pi ^ 2 / 6 ≠ 0)] at hconv
  refine hconv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'; have hx0 : x ≠ 0 := by linarith
  field_simp [hlogx, hx0, Real.pi_ne_zero]; ring

end Papers.arxiv_1710_10875
