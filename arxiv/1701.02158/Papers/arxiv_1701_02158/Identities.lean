module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_1701_02158.FunctionalEquations

import Mathlib.Tactic

/-!
# Binomial, Factorial, and Euler-Number Identities for Theorems 1–4 (Section 2)

This module formalizes the number and polynomial identities for Theorems 1–4 from Section 2 of
Yilmaz Simsek, *"Combinatorial applications of the special numbers and polynomials"*
(`arXiv:1701.02158v1`), including valid companion identities for Theorem 3 and explicit
counterexamples refuting the misprinted literal statements of Theorems 2–4.

## Main declarations

- **Theorem 1**: `y1Num_neg_sq`.
- **Theorem 2**: `lambdaArrayPoly_two_mul_neg_self`, `lambdaArrayPoly_two_mul_add_one_neg_self`,
  `not_theorem2_literal`.
- **Theorem 3 (companions and disproofs)**: `centralFactorialT_eq_lambdaArrayPoly`,
  `lambdaArrayPoly_two_mul_add_one_eq_zero`, `centralFactorialT_eq_sum_y1_lambdaArray`,
  `centralFactorialT_eq_sum_centralFactorialT`, `not_theorem3_even_literal`,
  `not_theorem3_odd_literal`.
- **Theorem 4**: `centralFactorialT_eq_sum_secondEulerNegNum`, `not_theorem4_literal`.

## Source correspondence

- `arXiv:1701.02158v1`, Theorem 1 (lines 298–307): `y1Num_neg_sq`.
- `arXiv:1701.02158v1`, Theorem 2 (lines 332–341): `lambdaArrayPoly_two_mul_neg_self`,
  `lambdaArrayPoly_two_mul_add_one_neg_self`, `not_theorem2_literal`.
- `arXiv:1701.02158v1`, Theorem 3 (lines 376–398): `centralFactorialT_eq_lambdaArrayPoly`,
  `lambdaArrayPoly_two_mul_add_one_eq_zero`, `centralFactorialT_eq_sum_y1_lambdaArray`,
  `centralFactorialT_eq_sum_centralFactorialT`, `not_theorem3_even_literal`,
  `not_theorem3_odd_literal`.
- `arXiv:1701.02158v1`, Theorem 4 (lines 422–431): `centralFactorialT_eq_sum_secondEulerNegNum`,
  `not_theorem4_literal`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset
open scoped PowerSeries

private lemma inv_factorial_mul_factorial_eq_one_id {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma inv_two_pow_mul_two_pow {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n = 1 := by
  have h2 : ((2 : R) ^ n) = algebraMap ℚ R ((2 : ℚ) ^ n) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, map_pow]
  rw [h2, ← map_mul, one_div_mul_cancel (pow_ne_zero n (by norm_num : (2 : ℚ) ≠ 0)), map_one]

private lemma algebraMap_div_eq_mul_one_div {R : Type*} [CommRing R] [Algebra ℚ R] (a b : ℚ) :
    algebraMap ℚ R (a / b) = algebraMap ℚ R a * algebraMap ℚ R (1 / b) := by
  rw [div_eq_mul_inv, ← one_div, map_mul]

private lemma factorial_div_factorial_mul_factorial_eq_choose {R : Type*} [CommRing R] [Algebra ℚ R]
    {n l : ℕ} (hl : l ≤ n) :
    (n.factorial : R) *
        (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          algebraMap ℚ R (1 / ((n - l).factorial : ℚ))) =
      (n.choose l : R) := by
  have hq : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrat : (n.factorial : ℚ) * ((1 / (l.factorial : ℚ)) * (1 / ((n - l).factorial : ℚ))) =
      (n.choose l : ℚ) := by
    field_simp [hl0, hnl0, hn0]
    linarith
  have hmap := congrArg (algebraMap ℚ R) hrat
  simpa only [map_mul, map_natCast] using hmap

section Identities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Binomial identity relating $y_1(n, k; -\lambda^2)$ to $\lambda$-Stirling numbers and $y_1$:
$y_1(n, k; -\lambda^2) = (-1)^k k!\, 2^{-n} \sum_{l=0}^{n} \binom{n}{l}
S_2(l, k; \lambda)\, y_1(n - l, k; \lambda)$. -/
theorem y1Num_neg_sq (n k : ℕ) (lam : R) :
    y1Num n k (-lam ^ 2) =
      (-1 : R) ^ k * (k.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
        ∑ l ∈ range (n + 1),
          (n.choose l : R) * lambdaStirlingSecond l k lam * y1Num (n - l) k lam := by
  have hser := congrArg (PowerSeries.coeff n) (y1Series_neg_sq (R := R) k lam)
  rw [PowerSeries.coeff_rescale, coeff_y1Series, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  have hswap :
      ∑ l ∈ range (n + 1),
          PowerSeries.coeff l (y1Series k lam) *
            PowerSeries.coeff (n - l) (lambdaStirlingSecondSeries k lam) =
        ∑ l ∈ range (n + 1),
          PowerSeries.coeff l (lambdaStirlingSecondSeries k lam) *
            PowerSeries.coeff (n - l) (y1Series k lam) := by
    rw [← Finset.sum_range_reflect (fun l ↦
      PowerSeries.coeff l (y1Series k lam) *
        PowerSeries.coeff (n - l) (lambdaStirlingSecondSeries k lam)) (n + 1)]
    refine sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [show n + 1 - 1 - l = n - l by omega, Nat.sub_sub_self hln, mul_comm]
  rw [hswap] at hser
  have hmul := congrArg ((n.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) * ·) hser
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n = 1 := inv_two_pow_mul_two_pow n
  have hlhs :
      (n.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          ((2 : R) ^ n * (algebraMap ℚ R (1 / (n.factorial : ℚ)) * y1Num n k (-lam ^ 2))) =
        y1Num n k (-lam ^ 2) := by
    calc
      (n.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          ((2 : R) ^ n * (algebraMap ℚ R (1 / (n.factorial : ℚ)) * y1Num n k (-lam ^ 2)))
          = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
              (algebraMap ℚ R (1 / (2 : ℚ) ^ n) * (2 : R) ^ n) * y1Num n k (-lam ^ 2) := by ring
      _ = y1Num n k (-lam ^ 2) := by
            rw [inv_factorial_mul_factorial_eq_one_id, h2pow, one_mul, one_mul]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  rw [coeff_lambdaStirlingSecondSeries, coeff_y1Series]
  have hch := factorial_div_factorial_mul_factorial_eq_choose (R := R) hln
  calc
    (n.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
        ((-1 : R) ^ k * (k.factorial : R) *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) * lambdaStirlingSecond l k lam *
            (algebraMap ℚ R (1 / ((n - l).factorial : ℚ)) * y1Num (n - l) k lam)))
        = (-1 : R) ^ k * (k.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
            (((n.factorial : R) *
                (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
                  algebraMap ℚ R (1 / ((n - l).factorial : ℚ)))) *
              lambdaStirlingSecond l k lam * y1Num (n - l) k lam) := by ring
    _ = (-1 : R) ^ k * (k.factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ n) *
          ((n.choose l : R) * lambdaStirlingSecond l k lam * y1Num (n - l) k lam) := by rw [hch]

/-- Binomial identity relating $S_{2k}^{2n}(-k; 1)$ to central factorial numbers and $y_2$:
$S_{2k}^{2n}(-k; 1) = (2k)!\, 2^{-2n} \sum_{l=0}^{n} \binom{2n}{2l}\, T(l, k)\,
y_2(2(n - l), k; 1)$. -/
theorem lambdaArrayPoly_two_mul_neg_self (n k : ℕ) :
    lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) =
      ((2 * k).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
        ∑ l ∈ range (n + 1),
          ((2 * n).choose (2 * l) : R) * algebraMap ℚ R (centralFactorialT l k) *
            y2Num (2 * (n - l)) k (1 : Rˣ) := by
  have hser := congrArg (PowerSeries.coeff (2 * n))
    (lambdaArraySeries_two_mul_neg_self (R := R) k)
  rw [PowerSeries.coeff_rescale, coeff_lambdaArraySeries, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_even_mul_of_odd_eq_zero (coeff_centralFactorialTSeries_two_mul_add_one k)] at hser
  have hmul := congrArg (((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * ·)
    hser
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (2 : R) ^ (2 * n) = 1 :=
    inv_two_pow_mul_two_pow (2 * n)
  have hlhs :
      ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          ((2 : R) ^ (2 * n) *
            (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) *
              lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R))) =
        lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) := by
    calc
      ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          ((2 : R) ^ (2 * n) *
            (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) *
              lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R)))
          = (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) * ((2 * n).factorial : R)) *
              (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (2 : R) ^ (2 * n)) *
              lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) := by ring
      _ = lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) := by
            rw [inv_factorial_mul_factorial_eq_one_id, h2pow, one_mul, one_mul]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have h2l : 2 * l ≤ 2 * n := by omega
  have hsub : 2 * n - 2 * l = 2 * (n - l) := by omega
  rw [hsub, coeff_centralFactorialTSeries_two_mul, coeff_y2Series,
    algebraMap_div_eq_mul_one_div (centralFactorialT l k)]
  have hch := factorial_div_factorial_mul_factorial_eq_choose (R := R) h2l
  rw [hsub] at hch
  calc
    ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
        (((2 * k).factorial : R) *
          ((algebraMap ℚ R (centralFactorialT l k) *
              algebraMap ℚ R (1 / ((2 * l).factorial : ℚ))) *
            (algebraMap ℚ R (1 / ((2 * (n - l)).factorial : ℚ)) *
              y2Num (2 * (n - l)) k (1 : Rˣ))))
        = ((2 * k).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
            ((((2 * n).factorial : R) *
                (algebraMap ℚ R (1 / ((2 * l).factorial : ℚ)) *
                  algebraMap ℚ R (1 / ((2 * (n - l)).factorial : ℚ)))) *
              algebraMap ℚ R (centralFactorialT l k) * y2Num (2 * (n - l)) k (1 : Rˣ)) := by ring
    _ = ((2 * k).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          (((2 * n).choose (2 * l) : R) * algebraMap ℚ R (centralFactorialT l k) *
            y2Num (2 * (n - l)) k (1 : Rˣ)) := by rw [hch]

/-- Odd-index vanishing identity for $S_{2k}^{2n+1}(-k; 1)$: $S_{2k}^{2n + 1}(-k; 1) = 0$. -/
theorem lambdaArrayPoly_two_mul_add_one_neg_self (n k : ℕ) :
    lambdaArrayPoly (2 * n + 1) (-(k : R)) (2 * k) (1 : R) = 0 := by
  have hser := congrArg (PowerSeries.coeff (2 * n + 1))
    (lambdaArraySeries_two_mul_neg_self (R := R) k)
  rw [PowerSeries.coeff_rescale, coeff_lambdaArraySeries, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_odd_mul_of_both_odd_eq_zero
      (coeff_centralFactorialTSeries_two_mul_add_one k)
      (coeff_y2Series_two_mul_add_one_one k), mul_zero] at hser
  have hmul := congrArg (((2 * n + 1).factorial : R) *
    algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n + 1)) * ·) hser
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n + 1)) * (2 : R) ^ (2 * n + 1) = 1 :=
    inv_two_pow_mul_two_pow (2 * n + 1)
  calc
    lambdaArrayPoly (2 * n + 1) (-(k : R)) (2 * k) (1 : R)
        = (algebraMap ℚ R (1 / ((2 * n + 1).factorial : ℚ)) *
              ((2 * n + 1).factorial : R)) *
            (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n + 1)) * (2 : R) ^ (2 * n + 1)) *
            lambdaArrayPoly (2 * n + 1) (-(k : R)) (2 * k) (1 : R) := by
          rw [inv_factorial_mul_factorial_eq_one_id, h2pow, one_mul, one_mul]
    _ = ((2 * n + 1).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n + 1)) *
          ((2 : R) ^ (2 * n + 1) *
            (algebraMap ℚ R (1 / ((2 * n + 1).factorial : ℚ)) *
              lambdaArrayPoly (2 * n + 1) (-(k : R)) (2 * k) (1 : R))) := by ring
    _ = ((2 * n + 1).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n + 1)) * 0 := hmul
    _ = 0 := mul_zero _

/-- Counterexample refuting the literal $\binom{n}{l} y_2(n - l, k; 1)$ formula for $S_{2k}^{2n}$:
at $n = 2, k = 1$, $S_2^4(-1; 1) = 1$, whereas $2!\, 2^{-4} \sum_{l=0}^2 \binom{2}{l} T(l, 1)\,
y_2(2 - l, 1; 1) = 1 / 4$. -/
theorem not_theorem2_literal :
    lambdaArrayPoly (2 * 2) (-1 : ℚ) (2 * 1) (1 : ℚ) ≠
      ((2 * 1).factorial : ℚ) * (1 / (2 : ℚ) ^ (2 * 2)) *
        ∑ l ∈ range (2 + 1),
          ((2 : ℕ).choose l : ℚ) * centralFactorialT l 1 * y2Num (2 - l) 1 (1 : ℚˣ) := by
  have hlhs : lambdaArrayPoly (2 * 2) (-1 : ℚ) (2 * 1) (1 : ℚ) = 1 := by
    rw [lambdaArrayPoly_eq_alternating_sum]
    norm_num [Finset.sum_range_succ]
  have hT0 : centralFactorialT 0 1 = 0 := centralFactorialT_eq_zero_of_lt (by norm_num)
  have hT1 : centralFactorialT 1 1 = 1 := centralFactorialT_self 1
  have hT2 : centralFactorialT 2 1 = 1 := by
    have hta := congrArg (PowerSeries.coeff 4)
      (centralFactorialTSeries_eq_lambdaArraySeries (R := ℚ) 1)
    have hc4 := coeff_centralFactorialTSeries_two_mul (R := ℚ) 1 2
    rw [show 2 * 2 = 4 by norm_num] at hc4
    rw [hc4, coeff_lambdaArraySeries] at hta
    have ha : lambdaArrayPoly 4 (-1 : ℚ) 2 (1 : ℚ) = 1 := by
      rw [lambdaArrayPoly_eq_alternating_sum]
      norm_num [Finset.sum_range_succ]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_one] at hta
    rw [show (2 * 1 : ℕ) = 2 by norm_num, ha, mul_one] at hta
    have hf4 : ((4 : ℕ).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 4)
    field_simp [hf4] at hta
    exact hta
  have hy2_0 : y2Num 0 1 (1 : ℚˣ) = 2 := by
    rw [y2Num_def, y2Series_def, PowerSeries.smul_eq_C_mul]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, Algebra.algebraMap_self,
      RingHom.id_apply, Units.val_one, inv_one, map_one, pow_one, PowerSeries.coeff_C_mul,
      map_add, map_ofNat, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp,
      PowerSeries.evalNegHom, PowerSeries.coeff_rescale, pow_zero]
    norm_num
  have hy2_1 : y2Num 1 1 (1 : ℚˣ) = 0 := by simpa using y2Num_two_mul_add_one_one (R := ℚ) 0 1
  have hy2_2 : y2Num 2 1 (1 : ℚˣ) = 1 := by
    rw [y2Num_def, y2Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul]
    simp only [Nat.factorial_two, Nat.cast_ofNat, Algebra.algebraMap_self, RingHom.id_apply,
      Units.val_one, inv_one, map_one, one_mul, pow_one, map_add, PowerSeries.coeff_exp,
      PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
    have hc2 : PowerSeries.coeff 2 (2 : ℚ⟦X⟧) = 0 := by
      rw [show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from rfl, PowerSeries.coeff_C]
      norm_num
    rw [hc2]
    norm_num
  rw [hlhs, sum_range_succ, sum_range_succ, sum_range_one, hT0, hT1, hT2, hy2_0, hy2_1, hy2_2]
  norm_num

/-- Direct array-polynomial bridge for central factorial numbers:
$T(n, k) = S_{2k}^{2n}(-k; 1)$ for all $n, k \in \mathbb{N}$. -/
theorem centralFactorialT_eq_lambdaArrayPoly (n k : ℕ) :
    algebraMap ℚ R (centralFactorialT n k) =
      lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) := by
  have h := congrArg (PowerSeries.coeff (2 * n))
    (centralFactorialTSeries_eq_lambdaArraySeries (R := R) k)
  rw [coeff_centralFactorialTSeries_two_mul, coeff_lambdaArraySeries] at h
  have hfac := inv_factorial_mul_factorial_eq_one_id (R := R) (2 * n)
  have hc : ((2 * n).factorial : R) *
      algebraMap ℚ R (centralFactorialT n k / ((2 * n).factorial : ℚ)) =
      algebraMap ℚ R (centralFactorialT n k) := by
    rw [div_eq_mul_inv, ← one_div, mul_comm (centralFactorialT n k), map_mul, ← mul_assoc,
      mul_comm ((2 * n).factorial : R), hfac, one_mul]
  have hd : ((2 * n).factorial : R) *
      (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) *
        lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R)) =
      lambdaArrayPoly (2 * n) (-(k : R)) (2 * k) (1 : R) := by
    rw [← mul_assoc, mul_comm ((2 * n).factorial : R), hfac, one_mul]
  rw [← hc, ← hd]
  exact congrArg (((2 * n).factorial : R) * ·) h

/-- Odd-index vanishing identity for $S_{2k}^{2n+1}(-k; 1)$: $S_{2k}^{2n + 1}(-k; 1) = 0$. -/
theorem lambdaArrayPoly_two_mul_add_one_eq_zero (n k : ℕ) :
    lambdaArrayPoly (2 * n + 1) (-(k : R)) (2 * k) (1 : R) = 0 :=
  lambdaArrayPoly_two_mul_add_one_neg_self n k

/-- Cauchy-product identity relating $T(n, k)$ to $y_1$ and $\lambda$-array polynomials:
$T(n, k) = (2k)!\, 2^{-2n} \sum_{l=0}^{2n} \binom{2n}{l} (-1)^l
y_1(2n - l, 2k; 1)\, S_{2k}^l(0; 1)$. -/
theorem centralFactorialT_eq_sum_y1_lambdaArray (n k : ℕ) :
    algebraMap ℚ R (centralFactorialT n k) =
      ((2 * k).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
        ∑ l ∈ range (2 * n + 1),
          ((2 * n).choose l : R) * (-1 : R) ^ l *
            y1Num (2 * n - l) (2 * k) (1 : R) * lambdaArrayPoly l (0 : R) (2 * k) (1 : R) := by
  have hser := congrArg (PowerSeries.coeff (2 * n))
    (centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries (R := R) k)
  rw [coeff_centralFactorialTSeries_two_mul, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hser
  have hmul := congrArg (((2 * n).factorial : R) * ·) hser
  have hfac := inv_factorial_mul_factorial_eq_one_id (R := R) (2 * n)
  have hlhs : ((2 * n).factorial : R) *
      algebraMap ℚ R (centralFactorialT n k / ((2 * n).factorial : ℚ)) =
      algebraMap ℚ R (centralFactorialT n k) := by
    rw [div_eq_mul_inv, ← one_div, mul_comm (centralFactorialT n k), map_mul, ← mul_assoc,
      mul_comm ((2 * n).factorial : R), hfac, one_mul]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul, ← Finset.sum_range_reflect (fun l ↦
    ((2 * n).factorial : R) *
      (((2 * k).factorial : R) *
        (PowerSeries.coeff l (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ))
            (y1Series (2 * k) (1 : R))) *
          PowerSeries.coeff (2 * n - l)
            (PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ))
              (lambdaArraySeries (0 : R) (2 * k) (1 : R)))))) (2 * n + 1),
    Finset.mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ 2 * n := Nat.lt_succ_iff.mp (mem_range.mp hl)
  have hsub : 2 * n - (2 * n - l) = l := Nat.sub_sub_self hln
  rw [show 2 * n + 1 - 1 - l = 2 * n - l by omega, hsub, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, coeff_y1Series, coeff_lambdaArraySeries]
  have hch := factorial_div_factorial_mul_factorial_eq_choose (R := R) hln
  have hpow_half : algebraMap ℚ R (1 / 2 : ℚ) ^ (2 * n - l) *
      algebraMap ℚ R (-1 / 2 : ℚ) ^ l =
      algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (-1 : R) ^ l := by
    have hq : (1 / 2 : ℚ) ^ (2 * n - l) * (-1 / 2 : ℚ) ^ l =
        (1 / (2 : ℚ) ^ (2 * n)) * (-1 : ℚ) ^ l := by
      rw [show (-1 / 2 : ℚ) = (-1 : ℚ) * (1 / 2 : ℚ) by ring, mul_pow, ← mul_assoc,
        mul_right_comm ((1 / 2 : ℚ) ^ (2 * n - l)), ← pow_add, Nat.sub_add_cancel hln,
        one_div, inv_pow, mul_comm]
      ring
    have hm := congrArg (algebraMap ℚ R) hq
    simpa only [map_mul, map_pow, map_neg, map_one] using hm
  calc
    ((2 * n).factorial : R) *
        (((2 * k).factorial : R) *
          ((algebraMap ℚ R (1 / 2 : ℚ) ^ (2 * n - l) *
              (algebraMap ℚ R (1 / ((2 * n - l).factorial : ℚ)) *
                y1Num (2 * n - l) (2 * k) (1 : R))) *
            (algebraMap ℚ R (-1 / 2 : ℚ) ^ l *
              (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
                lambdaArrayPoly l (0 : R) (2 * k) (1 : R)))))
        = ((2 * k).factorial : R) *
            (algebraMap ℚ R (1 / 2 : ℚ) ^ (2 * n - l) * algebraMap ℚ R (-1 / 2 : ℚ) ^ l) *
            (((2 * n).factorial : R) *
              (algebraMap ℚ R (1 / (l.factorial : ℚ)) *
                algebraMap ℚ R (1 / ((2 * n - l).factorial : ℚ)))) *
            y1Num (2 * n - l) (2 * k) (1 : R) * lambdaArrayPoly l (0 : R) (2 * k) (1 : R) := by
          ring
    _ = ((2 * k).factorial : R) *
          (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (-1 : R) ^ l) *
          (2 * n).choose l * y1Num (2 * n - l) (2 * k) (1 : R) *
          lambdaArrayPoly l (0 : R) (2 * k) (1 : R) := by
        rw [hpow_half, hch]
    _ = ((2 * k).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          (((2 * n).choose l : R) * (-1 : R) ^ l *
            y1Num (2 * n - l) (2 * k) (1 : R) * lambdaArrayPoly l (0 : R) (2 * k) (1 : R)) := by
        ring

/-- Central-factorial duplication identity:
$T(n, k) = \frac{2^{-2n}}{(2k)!} \sum_{l=0}^{k} \binom{k}{l} 4^{k - l} (2k + 2l)!\, T(n, k + l)$. -/
theorem centralFactorialT_eq_sum_centralFactorialT (n k : ℕ) :
    algebraMap ℚ R (centralFactorialT n k) =
      algebraMap ℚ R (1 / ((2 : ℚ) ^ (2 * n) * ((2 * k).factorial : ℚ))) *
        ∑ l ∈ range (k + 1),
          (k.choose l : R) * (4 : R) ^ (k - l) * ((2 * k + 2 * l).factorial : R) *
            algebraMap ℚ R (centralFactorialT n (k + l)) := by
  have hser := congrArg (PowerSeries.coeff (2 * n))
    (centralFactorialTSeries_rescale_two (R := R) k)
  rw [PowerSeries.coeff_rescale, coeff_centralFactorialTSeries_two_mul, map_sum] at hser
  have hmul := congrArg (((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * ·)
    hser
  have hfac := inv_factorial_mul_factorial_eq_one_id (R := R) (2 * n)
  have h2pow : algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (2 : R) ^ (2 * n) = 1 :=
    inv_two_pow_mul_two_pow (2 * n)
  have hlhs :
      ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          ((2 : R) ^ (2 * n) *
            algebraMap ℚ R (centralFactorialT n k / ((2 * n).factorial : ℚ))) =
        algebraMap ℚ R (centralFactorialT n k) := by
    rw [algebraMap_div_eq_mul_one_div (centralFactorialT n k)]
    calc
      ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
          ((2 : R) ^ (2 * n) * (algebraMap ℚ R (centralFactorialT n k) *
            algebraMap ℚ R (1 / ((2 * n).factorial : ℚ))))
          = (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) * ((2 * n).factorial : R)) *
              (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * (2 : R) ^ (2 * n)) *
              algebraMap ℚ R (centralFactorialT n k) := by ring
      _ = algebraMap ℚ R (centralFactorialT n k) := by rw [hfac, h2pow, one_mul, one_mul]
  rw [hlhs, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_centralFactorialTSeries_two_mul,
    algebraMap_div_eq_mul_one_div (centralFactorialT n (k + l))]
  have h1 : (1 / ((2 : ℚ) ^ (2 * n) * ((2 * k).factorial : ℚ))) =
      (1 / (2 : ℚ) ^ (2 * n)) * (1 / ((2 * k).factorial : ℚ)) := by ring
  rw [h1, map_mul]
  calc
    ((2 * n).factorial : R) * algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) *
        ((k.choose l : R) * (4 : R) ^ (k - l) *
          (((2 * k + 2 * l).factorial : R) * algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
          (algebraMap ℚ R (centralFactorialT n (k + l)) *
            algebraMap ℚ R (1 / ((2 * n).factorial : ℚ))))
        = (algebraMap ℚ R (1 / ((2 * n).factorial : ℚ)) * ((2 * n).factorial : R)) *
            (algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)) *
              ((k.choose l : R) * (4 : R) ^ (k - l) * ((2 * k + 2 * l).factorial : R) *
                algebraMap ℚ R (centralFactorialT n (k + l)))) := by ring
    _ = algebraMap ℚ R (1 / (2 : ℚ) ^ (2 * n)) * algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)) *
          ((k.choose l : R) * (4 : R) ^ (k - l) * ((2 * k + 2 * l).factorial : R) *
            algebraMap ℚ R (centralFactorialT n (k + l))) := by rw [hfac, one_mul]

/-- Counterexample refuting the literal even-index formula for $T(n, k)$ via
$T(j, l)\, S_{k-l}^{n-2j}(l/2; 1)$: at $n = 2, k = 1$, $T(2, 1) = 1$, whereas the printed
even-index sum evaluates to $9$. -/
theorem not_theorem3_even_literal :
    centralFactorialT 2 1 ≠
      (((2 * 2).factorial * (1 : ℕ).factorial : ℚ) /
          ((2 * 1).factorial * (2 : ℕ).factorial : ℚ)) *
        ∑ l ∈ range (1 + 1),
          ∑ j ∈ range (2 / 2 + 1),
            ((2 : ℕ).choose (2 * j) : ℚ) *
              (((2 * l).factorial : ℚ) / ((2 : ℚ) ^ (2 * j) * (l.factorial : ℚ))) *
              centralFactorialT j l *
              lambdaArrayPoly (2 - 2 * j) ((l : ℚ) / 2) (1 - l) (1 : ℚ) := by
  have hT00 : centralFactorialT 0 0 = 1 := centralFactorialT_zero_zero
  have hT01 : centralFactorialT 0 1 = 0 := centralFactorialT_eq_zero_of_lt (by norm_num)
  have hT10 : centralFactorialT 1 0 = 0 := by simp [centralFactorialT_zero_right]
  have hT11 : centralFactorialT 1 1 = 1 := centralFactorialT_self 1
  have hT21 : centralFactorialT 2 1 = 1 := by
    have h := centralFactorialT_eq_lambdaArrayPoly (R := ℚ) 2 1
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_one] at h
    rw [h, lambdaArrayPoly_eq_alternating_sum]
    norm_num [Finset.sum_range_succ]
  have hA00 : lambdaArrayPoly 0 (1 / 2 : ℚ) 0 (1 : ℚ) = 1 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  have hA20 : lambdaArrayPoly 2 (1 / 2 : ℚ) 0 (1 : ℚ) = 1 / 4 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  have hA21 : lambdaArrayPoly 2 (0 : ℚ) 1 (1 : ℚ) = 1 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  have hA01 : lambdaArrayPoly 0 (0 : ℚ) 1 (1 : ℚ) = 0 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  rw [hT21, sum_range_succ, sum_range_one]
  simp only [Nat.div_self (by norm_num : 0 < 2), sum_range_succ, mul_zero,
    Nat.sub_zero, Nat.cast_zero, zero_div, Nat.sub_self, mul_one, Nat.cast_one, pow_zero,
    Nat.factorial_zero, Nat.factorial_two, Nat.factorial_one, hT00, hT01, hT10, hT11, hA00, hA20,
    hA21, hA01]
  norm_num

/-- Counterexample refuting the literal odd-index vanishing claim for sums of
$T(j, l)\, S_{k-l}^{n-2j}(l/2; 1)$: at $n = 1, k = 1$, the printed sum equals $1 \ne 0$. -/
theorem not_theorem3_odd_literal :
    ∑ l ∈ range (1 + 1),
      ∑ j ∈ range (1 / 2 + 1),
        ((1 : ℕ).choose (2 * j) : ℚ) *
          (((2 * l).factorial : ℚ) / ((2 : ℚ) ^ (2 * j) * (l.factorial : ℚ))) *
          centralFactorialT j l *
          lambdaArrayPoly (1 - 2 * j) ((l : ℚ) / 2) (1 - l) (1 : ℚ) ≠ 0 := by
  have hA11 : lambdaArrayPoly 1 (0 : ℚ) 1 (1 : ℚ) = 1 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  have hA10 : lambdaArrayPoly 1 (1 / 2 : ℚ) 0 (1 : ℚ) = 1 / 2 := by
    rw [lambdaArrayPoly_eq_alternating_sum]; norm_num [Finset.sum_range_succ]
  simp only [show 1 / 2 = 0 by norm_num, sum_range_succ, mul_zero, Nat.sub_zero,
    Nat.cast_zero, zero_div, Nat.sub_self, mul_one, Nat.cast_one, pow_zero, Nat.factorial_zero,
    centralFactorialT_zero_zero, centralFactorialT_eq_zero_of_lt (by norm_num : 0 < 1), hA11, hA10]
  norm_num

/-- Computation formula expressing central factorial numbers $T(n, k)$ via negative-order
second-kind Euler numbers:
$T(n, k) = \frac{2^{2k - 2n}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} E_{2n}^{*(-2j)}$. -/
theorem centralFactorialT_eq_sum_secondEulerNegNum (n k : ℕ) :
    centralFactorialT n k =
      ((2 : ℚ) ^ ((2 * k : ℤ) - (2 * n : ℤ)) / ((2 * k).factorial : ℚ)) *
        ∑ j ∈ range (k + 1),
          (k.choose j : ℚ) * (-1 : ℚ) ^ (k - j) * secondEulerNegNum (2 * n) (2 * j) := by
  have hser := congrArg (PowerSeries.coeff (2 * n))
    (centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries (R := ℚ) k)
  rw [PowerSeries.coeff_rescale, coeff_centralFactorialTSeries_two_mul, PowerSeries.coeff_smul,
    smul_eq_mul, map_sum] at hser
  simp_rw [PowerSeries.coeff_smul, smul_eq_mul, coeff_secondEulerNegSeries,
    Algebra.algebraMap_self, RingHom.id_apply] at hser
  have hn0 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hk0 : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have h2n0 : ((2 : ℚ) ^ (2 * n)) ≠ 0 := pow_ne_zero (2 * n) (by norm_num)
  have hzpow : (2 : ℚ) ^ ((2 * k : ℤ) - (2 * n : ℤ)) = (2 : ℚ) ^ (2 * k) / (2 : ℚ) ^ (2 * n) := by
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_cast
  simp_rw [← mul_div_assoc] at hser
  rw [← Finset.sum_div] at hser
  rw [hzpow]
  field_simp [hn0, hk0, h2n0] at hser ⊢
  linarith

/-- Counterexample refuting the literal $2^{2k - n} E_n^{*(-2j)}$ formula for $T(n, k)$:
at $n = 1, k = 1$, $T(1, 1) = 1$, whereas
$\frac{2^{2(1) - 1}}{2!} \sum_{j=0}^1 \binom{1}{j} (-1)^{1 - j} E_1^{*(-2j)} = 0$. -/
theorem not_theorem4_literal :
    centralFactorialT 1 1 ≠
      ((2 : ℚ) ^ (2 * 1 - 1) / ((2 * 1).factorial : ℚ)) *
        ∑ j ∈ range (1 + 1),
          ((1 : ℕ).choose j : ℚ) * (-1 : ℚ) ^ (1 - j) * secondEulerNegNum 1 (2 * j) := by
  have hlhs : centralFactorialT 1 1 = 1 := centralFactorialT_self 1
  have hrhs0 : secondEulerNegNum 1 0 = 0 := secondEulerNegNum_two_mul_add_one 0 0
  have hrhs2 : secondEulerNegNum 1 2 = 0 := secondEulerNegNum_two_mul_add_one 0 2
  rw [hlhs, sum_range_succ, sum_range_one]
  simp [hrhs0, hrhs2]

end Identities

end Papers.arxiv_1701_02158
