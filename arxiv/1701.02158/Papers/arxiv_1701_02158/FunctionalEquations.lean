module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yilmaz Simsek, "Combinatorial applications of the special numbers and polynomials",
arXiv:1701.02158v1 (2017-01-09; published in Filomat 32 (2018), no. 20, 6869–6877,
DOI: 10.2298/FIL1820869S), https://arxiv.org/abs/1701.02158. Original paper copyright (c) 2017
Yilmaz Simsek, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_1701_02158.SpecialNumbers

import Mathlib.Tactic

/-!
# Generating-Function Functional Equations for Theorems 1–4 (Section 2)

This module formalizes the formal power series functional equations for Theorems 1–4 from Section 2
of Yilmaz Simsek, *"Combinatorial applications of the special numbers and polynomials"*
(`arXiv:1701.02158v1`), together with explicit disproofs of the misprinted literal functional
equations preceding Theorems 3 and 4 and valid companion functional equations for Theorem 3.

## Main declarations

- `y1Series_neg_sq`: functional equation for Theorem 1.
- `lambdaArraySeries_two_mul_neg_self`: functional equation for Theorem 2.
- `not_theorem3_fe_literal`: counterexample to the literal functional equation before Theorem 3.
- `centralFactorialTSeries_eq_lambdaArraySeries`,
  `centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries`,
  `centralFactorialTSeries_rescale_two`: valid companion functional equations for Theorem 3.
- `centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries`, `not_theorem4_fe_literal`:
  repaired functional equation for Theorem 4 and refutation of the literal `-2j` sign version.

## Source correspondence

- `arXiv:1701.02158v1`, Section 2 (lines 275–278): `y1Series_neg_sq`.
- `arXiv:1701.02158v1`, Section 2 (lines 311–313): `lambdaArraySeries_two_mul_neg_self`.
- `arXiv:1701.02158v1`, Section 2 (lines 355–356): `not_theorem3_fe_literal`,
  `centralFactorialTSeries_eq_lambdaArraySeries`,
  `centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries`,
  `centralFactorialTSeries_rescale_two`.
- `arXiv:1701.02158v1`, Section 2 (lines 402–408):
  `centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries`, `not_theorem4_fe_literal`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset
open scoped PowerSeries

private lemma inv_factorial_mul_factorial_eq_one_fe {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma C_inv_factorial_mul_C_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    PowerSeries.C (algebraMap ℚ R (1 / (n.factorial : ℚ))) *
        PowerSeries.C (n.factorial : R) = 1 := by
  rw [← map_mul, inv_factorial_mul_factorial_eq_one_fe, map_one]

private lemma rescale_comp_apply {R : Type*} [CommRing R] (a b : R) (f : R⟦X⟧) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (a * b) f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_pow]
  ring

private lemma rescale_C_apply {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

private lemma exp_mul_evalNegExp_eq_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 := by
  have h := PowerSeries.exp_mul_exp_eq_exp_add (1 : R) (-1 : R)
  rw [add_neg_cancel, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp,
    PowerSeries.rescale_one, RingHom.id_apply] at h
  exact h

private lemma rescale_two_exp {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (2 : R) (PowerSeries.exp R) = PowerSeries.exp R * PowerSeries.exp R := by
  rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, ← PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.rescale_one, RingHom.id_apply]

private lemma rescale_neg_nat_exp {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.rescale (-(k : R)) (PowerSeries.exp R) =
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ k := by
  rw [show -(k : R) = (k : R) * (-1 : R) by ring]
  induction k with
  | zero => ext m; cases m <;> simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← PowerSeries.exp_mul_exp_eq_exp_add, ih, pow_succ]
    rfl

private lemma map_smul_powerSeries {R : Type*} [CommRing R] (φ : R⟦X⟧ →+* R⟦X⟧)
    (hφ : ∀ c : R, φ (PowerSeries.C c) = PowerSeries.C c) (c : R) (f : R⟦X⟧) :
    φ (c • f) = c • φ f := by
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, hφ]

section FunctionalEquations

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Generating-function functional equation for $y_1$ and $\lambda$-Stirling series:
$F_{y_1}(2 X, k; -\lambda^2) = (-1)^k k!\, F_{y_1}(X, k; \lambda)\, F_S(X, k; \lambda)$. -/
theorem y1Series_neg_sq (k : ℕ) (lam : R) :
    PowerSeries.rescale (2 : R) (y1Series k (-lam ^ 2)) =
      ((-1 : R) ^ k * (k.factorial : R)) • (y1Series k lam * lambdaStirlingSecondSeries k lam) := by
  have hexp2 : PowerSeries.rescale (2 : R) (PowerSeries.exp R) =
      PowerSeries.exp R * PowerSeries.exp R := rescale_two_exp
  have hfac : PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
      PowerSeries.C (k.factorial : R) = 1 :=
    C_inv_factorial_mul_C_factorial k
  rw [y1Series_def, y1Series_def, lambdaStirlingSecondSeries_def,
    map_smul_powerSeries _ (rescale_C_apply 2), map_pow, map_add, map_mul, rescale_C_apply,
    hexp2, map_one, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  have hprod : PowerSeries.C (-lam ^ 2) * (PowerSeries.exp R * PowerSeries.exp R) + 1 =
      -(PowerSeries.C lam * PowerSeries.exp R + 1) *
        (PowerSeries.C lam * PowerSeries.exp R - 1) := by
    rw [map_neg, map_pow]
    ring
  rw [hprod, show -(PowerSeries.C lam * PowerSeries.exp R + 1) *
        (PowerSeries.C lam * PowerSeries.exp R - 1) =
      (-1 : R⟦X⟧) * ((PowerSeries.C lam * PowerSeries.exp R + 1) *
        (PowerSeries.C lam * PowerSeries.exp R - 1)) by ring, mul_pow, mul_pow]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        ((-1 : R⟦X⟧) ^ k * ((PowerSeries.C lam * PowerSeries.exp R + 1) ^ k *
          (PowerSeries.C lam * PowerSeries.exp R - 1) ^ k))
        = PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
            (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              PowerSeries.C (k.factorial : R)) *
            ((-1 : R⟦X⟧) ^ k * ((PowerSeries.C lam * PowerSeries.exp R + 1) ^ k *
              (PowerSeries.C lam * PowerSeries.exp R - 1) ^ k)) := by
          rw [hfac, mul_one]
    _ = PowerSeries.C ((-1 : R) ^ k * (k.factorial : R)) *
          (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              (PowerSeries.C lam * PowerSeries.exp R + 1) ^ k *
            (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
              (PowerSeries.C lam * PowerSeries.exp R - 1) ^ k)) := by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]
          ring

/-- Generating-function functional equation relating $\lambda$-array series to central factorial
and $y_2$ series: $F_A(2 X, -k, 2k; 1) = (2k)!\, F_T(X, k)\, F_{y_2}(X, k; 1)$. -/
theorem lambdaArraySeries_two_mul_neg_self (k : ℕ) :
    PowerSeries.rescale (2 : R) (lambdaArraySeries (-(k : R)) (2 * k) (1 : R)) =
      ((2 * k).factorial : R) • (centralFactorialTSeries R k * y2Series k (1 : Rˣ)) := by
  have hexp2 : PowerSeries.rescale (2 : R) (PowerSeries.exp R) =
      PowerSeries.exp R * PowerSeries.exp R := rescale_two_exp
  have hres_neg : PowerSeries.rescale (2 : R)
      (PowerSeries.rescale (-(k : R)) (PowerSeries.exp R)) =
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ (2 * k) := by
    rw [rescale_comp_apply, show (2 : R) * -(k : R) = -((2 * k : ℕ) : R) by push_cast; ring]
    exact rescale_neg_nat_exp (2 * k)
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one R
  have hcore : (PowerSeries.exp R * PowerSeries.exp R - 1) *
      PowerSeries.evalNegHom (PowerSeries.exp R) =
      PowerSeries.exp R - PowerSeries.evalNegHom (PowerSeries.exp R) := by
    calc
      (PowerSeries.exp R * PowerSeries.exp R - 1) * PowerSeries.evalNegHom (PowerSeries.exp R)
          = PowerSeries.exp R * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) -
              PowerSeries.evalNegHom (PowerSeries.exp R) := by ring
      _ = PowerSeries.exp R * 1 - PowerSeries.evalNegHom (PowerSeries.exp R) := by rw [hmul]
      _ = PowerSeries.exp R - PowerSeries.evalNegHom (PowerSeries.exp R) := by rw [mul_one]
  have hsq : (PowerSeries.exp R - PowerSeries.evalNegHom (PowerSeries.exp R)) ^ 2 =
      (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) *
        (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) + 2) := by
    linear_combination -4 * hmul
  have hfac : PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
      PowerSeries.C ((2 * k).factorial : R) = 1 :=
    C_inv_factorial_mul_C_factorial (2 * k)
  rw [lambdaArraySeries_def, lambdaStirlingSecondSeries_def, map_mul,
    map_smul_powerSeries _ (rescale_C_apply 2), map_pow, map_sub, map_mul, rescale_C_apply,
    map_one, one_mul, hexp2, map_one, hres_neg, centralFactorialTSeries_eq_pow, y2Series_def,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul]
  have hC1 : PowerSeries.C ((1 : Rˣ) : R) = 1 := map_one _
  have hC1inv : PowerSeries.C (((1 : Rˣ)⁻¹ : Rˣ) : R) = 1 := by simp
  rw [hC1, hC1inv, one_mul, one_mul]
  have hprod_k : (PowerSeries.exp R * PowerSeries.exp R - 1) ^ (2 * k) *
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ (2 * k) =
      (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k *
        (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k := by
    rw [← mul_pow, hcore, pow_mul, hsq, mul_pow]
  rw [mul_assoc, hprod_k]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k *
          (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k)
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
            (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              PowerSeries.C ((2 * k).factorial : R)) *
            ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k *
              (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k) := by
          rw [hfac, mul_one]
    _ = PowerSeries.C ((2 * k).factorial : R) *
          (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k *
            (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k)) := by
          rw [map_natCast]
          ring

/-- Counterexample refuting the literal functional equation relating `F_T(X, k)` to
`F_T(X/2, l) * F_A(-X/2, l/2, k - l; 1)`: at $k = 1$, the left-hand side `F_T(X, 1)` has zero
linear term (`coeff 1 = 0`), whereas the printed right-hand side has `coeff 1 = -1 / 4`. -/
theorem not_theorem3_fe_literal :
    centralFactorialTSeries ℚ 1 ≠
      (((1 : ℕ).factorial : ℚ) / ((2 * 1).factorial : ℚ)) •
        ∑ l ∈ range (1 + 1), (((2 * l).factorial : ℚ) / (l.factorial : ℚ)) •
          (PowerSeries.rescale (1 / 2 : ℚ) (centralFactorialTSeries ℚ l) *
            PowerSeries.rescale (-1 / 2 : ℚ)
              (lambdaArraySeries ((l : ℚ) / 2) (1 - l) (1 : ℚ))) := by
  intro heq
  have hc := congrArg (PowerSeries.coeff 1) heq
  have hlhs : PowerSeries.coeff 1 (centralFactorialTSeries ℚ 1) = 0 :=
    coeff_centralFactorialTSeries_two_mul_add_one 1 0
  have hT1_0 : PowerSeries.coeff 0 (centralFactorialTSeries ℚ 1) = 0 := by
    have h := coeff_centralFactorialTSeries_two_mul (R := ℚ) 1 0
    rw [mul_zero, centralFactorialT_eq_zero_of_lt (by norm_num : 0 < 1), zero_div, map_zero] at h
    exact h
  have hT1_1 : PowerSeries.coeff 1 (centralFactorialTSeries ℚ 1) = 0 :=
    coeff_centralFactorialTSeries_two_mul_add_one 1 0
  have hA1 : PowerSeries.coeff 1 (lambdaArraySeries (0 : ℚ) 1 (1 : ℚ)) = 1 := by
    rw [coeff_lambdaArraySeries, lambdaArrayPoly_zero, lambdaStirlingSecond_one]
    norm_num [Nat.stirlingSecond]
  have hrhs :
      PowerSeries.coeff 1 ((((1 : ℕ).factorial : ℚ) / ((2 * 1).factorial : ℚ)) •
        ∑ l ∈ range (1 + 1), (((2 * l).factorial : ℚ) / (l.factorial : ℚ)) •
          (PowerSeries.rescale (1 / 2 : ℚ) (centralFactorialTSeries ℚ l) *
            PowerSeries.rescale (-1 / 2 : ℚ)
              (lambdaArraySeries ((l : ℚ) / 2) (1 - l) (1 : ℚ)))) =
        (-1 / 4 : ℚ) := by
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.factorial_zero, Nat.mul_zero, Nat.cast_one, div_one, one_smul, Nat.sub_zero,
      Nat.cast_zero, zero_div, centralFactorialTSeries_zero, map_one, one_mul, Nat.mul_one,
      Nat.factorial_two, Nat.factorial_one, Nat.sub_self, map_add, PowerSeries.coeff_smul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
      sum_singleton, smul_eq_mul, PowerSeries.coeff_rescale, hT1_0, hT1_1, hA1]
    norm_num
  rw [hlhs, hrhs] at hc
  norm_num at hc

/-- Generating-series equality $F_T(X, k) = F_A(X, -k, 2k; 1)$. -/
theorem centralFactorialTSeries_eq_lambdaArraySeries (k : ℕ) :
    centralFactorialTSeries R k = lambdaArraySeries (-(k : R)) (2 * k) (1 : R) := by
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one R
  have hbase : (PowerSeries.exp R - 1) ^ 2 * PowerSeries.evalNegHom (PowerSeries.exp R) =
      PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2 := by
    calc
      (PowerSeries.exp R - 1) ^ 2 * PowerSeries.evalNegHom (PowerSeries.exp R)
          = PowerSeries.exp R * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) -
              2 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) +
              PowerSeries.evalNegHom (PowerSeries.exp R) := by ring
      _ = PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2 := by
          rw [hmul]; ring
  rw [centralFactorialTSeries_eq_pow, lambdaArraySeries_def, lambdaStirlingSecondSeries_def,
    PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_one, one_mul, mul_assoc,
    rescale_neg_nat_exp,
    show (PowerSeries.exp R - 1) ^ (2 * k) * PowerSeries.evalNegHom (PowerSeries.exp R) ^ k =
        ((PowerSeries.exp R - 1) ^ 2 * PowerSeries.evalNegHom (PowerSeries.exp R)) ^ k by
      rw [pow_mul, ← mul_pow],
    hbase]

/-- Generating-series factorization relating $F_T(X, k)$ to $F_{y_1}$ and $F_A$:
$F_T(X, k) = (2k)!\, F_{y_1}(X/2, 2k; 1)\, F_A(-X/2, 0, 2k; 1)$. -/
theorem centralFactorialTSeries_eq_y1Series_mul_lambdaArraySeries (k : ℕ) :
    centralFactorialTSeries R k =
      ((2 * k).factorial : R) •
        (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (y1Series (2 * k) (1 : R)) *
          PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ))
            (lambdaArraySeries (0 : R) (2 * k) (1 : R))) := by
  have h2_1 : PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) *
      PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← map_add]
    norm_num
  have h2_p : PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) ^ 2 =
      PowerSeries.exp R := by
    rw [sq, PowerSeries.exp_mul_exp_eq_exp_add, ← map_add]
    norm_num [PowerSeries.rescale_one]
  have h2_m : PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) ^ 2 =
      PowerSeries.evalNegHom (PowerSeries.exp R) := by
    rw [sq, PowerSeries.exp_mul_exp_eq_exp_add, ← map_add]
    norm_num
    rfl
  have hbase : (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) + 1) *
      (PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) - 1) =
      -(PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) -
        PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R)) := by
    linear_combination h2_1
  have hsq : (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) -
      PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R)) ^ 2 =
      PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2 := by
    linear_combination h2_p + h2_m - 2 * h2_1
  have hfac : PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
      PowerSeries.C ((2 * k).factorial : R) = 1 :=
    C_inv_factorial_mul_C_factorial (2 * k)
  rw [y1Series_def, lambdaArraySeries_zero, lambdaStirlingSecondSeries_def,
    map_smul_powerSeries _ (rescale_C_apply _), map_smul_powerSeries _ (rescale_C_apply _)]
  simp only [map_pow, map_add, map_sub, map_one, one_mul, PowerSeries.smul_eq_C_mul]
  rw [centralFactorialTSeries_eq_pow, PowerSeries.smul_eq_C_mul]
  have hpow : (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) + 1) ^
        (2 * k) *
      (PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) - 1) ^ (2 * k) =
      (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k := by
    rw [← mul_pow, hbase, pow_mul, neg_sq, hsq]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
            (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              PowerSeries.C ((2 * k).factorial : R)) *
            ((PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) + 1) ^
                (2 * k) *
              (PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) - 1) ^
                (2 * k)) := by
          rw [hfac, hpow, mul_one]
    _ = PowerSeries.C ((2 * k).factorial : R) *
          (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              (PowerSeries.rescale (algebraMap ℚ R (1 / 2 : ℚ)) (PowerSeries.exp R) + 1) ^
                (2 * k) *
            (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              (PowerSeries.rescale (algebraMap ℚ R (-1 / 2 : ℚ)) (PowerSeries.exp R) - 1) ^
                (2 * k))) := by
          rw [map_natCast]
          ring

/-- Central-factorial duplication functional equation:
$F_T(2 X, k) = \sum_{l=0}^k \binom{k}{l} 4^{k-l} \frac{(2k + 2l)!}{(2k)!} F_T(X, k + l)$. -/
theorem centralFactorialTSeries_rescale_two (k : ℕ) :
    PowerSeries.rescale (2 : R) (centralFactorialTSeries R k) =
      ∑ l ∈ range (k + 1),
        ((k.choose l : R) * (4 : R) ^ (k - l) * (((2 * k + 2 * l).factorial : R) *
          algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)))) •
          centralFactorialTSeries R (k + l) := by
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one R
  have hexp2 : PowerSeries.rescale (2 : R) (PowerSeries.exp R) =
      PowerSeries.exp R * PowerSeries.exp R := rescale_two_exp
  have hres_neg2 : PowerSeries.rescale (2 : R) (PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) := by
    have hev : PowerSeries.evalNegHom (PowerSeries.exp R) =
        PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := rfl
    rw [hev, rescale_comp_apply, show (2 : R) * (-1 : R) = (-1 : R) + (-1 : R) by ring,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
  have hdouble : PowerSeries.exp R * PowerSeries.exp R +
      PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) - 2 =
      (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) *
        ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) + 4) := by
    calc
      PowerSeries.exp R * PowerSeries.exp R +
          PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) -
          2
          = PowerSeries.exp R * PowerSeries.exp R +
              PowerSeries.evalNegHom (PowerSeries.exp R) *
                PowerSeries.evalNegHom (PowerSeries.exp R) +
              4 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) -
              6 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) := by
            rw [hmul]; ring
      _ = (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R)) ^ 2 -
            4 * (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) := by ring
      _ = (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) *
            ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) + 4) := by
            rw [hmul]; ring
  rw [centralFactorialTSeries_eq_pow, map_smul_powerSeries _ (rescale_C_apply 2), map_pow,
    map_sub, map_add, hexp2, hres_neg2, map_ofNat, hdouble, mul_pow, add_pow,
    PowerSeries.smul_eq_C_mul, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [centralFactorialTSeries_eq_pow, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
  have hfac_l : PowerSeries.C (algebraMap ℚ R (1 / ((2 * k + 2 * l).factorial : ℚ))) *
      PowerSeries.C ((2 * k + 2 * l).factorial : R) = 1 :=
    C_inv_factorial_mul_C_factorial (2 * k + 2 * l)
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ k *
          ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ l *
            (4 : R⟦X⟧) ^ (k - l) * (k.choose l : R⟦X⟧)))
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
            (PowerSeries.C (algebraMap ℚ R (1 / ((2 * (k + l)).factorial : ℚ))) *
              PowerSeries.C ((2 * (k + l)).factorial : R)) *
            ((PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ (k + l) *
              (PowerSeries.C (k.choose l : R) * PowerSeries.C ((4 : R) ^ (k - l)))) := by
          rw [show 2 * (k + l) = 2 * k + 2 * l by omega, hfac_l, mul_one, pow_add,
            map_natCast, map_pow, map_ofNat]
          ring
    _ = PowerSeries.C ((k.choose l : R) * (4 : R) ^ (k - l) * (((2 * k + 2 * l).factorial : R) *
            algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)))) *
          (PowerSeries.C (algebraMap ℚ R (1 / ((2 * (k + l)).factorial : ℚ))) *
            (PowerSeries.exp R + PowerSeries.evalNegHom (PowerSeries.exp R) - 2) ^ (k + l)) := by
          rw [show 2 * (k + l) = 2 * k + 2 * l by omega]
          simp only [map_mul]
          ring

/-- Generating-function identity relating $F_T(2X, k)$ to positive-order second-kind Euler
series $F_{E2}(X, 2j)$:
$F_T(2 X, k) = \frac{2^{2k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k-j} F_{E2}(X, 2j)$. -/
theorem centralFactorialTSeries_rescale_two_eq_sum_secondEulerNegSeries (k : ℕ) :
    PowerSeries.rescale (2 : R) (centralFactorialTSeries R k) =
      algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) •
        ∑ j ∈ range (k + 1),
          ((k.choose j : R) * (-1 : R) ^ (k - j)) • secondEulerNegSeries R (2 * j) := by
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one R
  have hexp2 : PowerSeries.rescale (2 : R) (PowerSeries.exp R) =
      PowerSeries.exp R * PowerSeries.exp R := rescale_two_exp
  have hres_neg2 : PowerSeries.rescale (2 : R) (PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) := by
    have hev : PowerSeries.evalNegHom (PowerSeries.exp R) =
        PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := rfl
    rw [hev, rescale_comp_apply, show (2 : R) * (-1 : R) = (-1 : R) + (-1 : R) by ring,
      ← PowerSeries.exp_mul_exp_eq_exp_add]
  have hcosh_sq : (2 : R⟦X⟧) ^ 2 * (PowerSeries.cosh R) ^ 2 =
      PowerSeries.exp R * PowerSeries.exp R +
        PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) +
        2 := by
    rw [PowerSeries.cosh_def, ← mul_pow]
    have h2 : (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
      rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul,
        ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    rw [← mul_assoc, h2, one_mul, add_sq, mul_assoc 2 (PowerSeries.exp R), hmul, mul_one]
    ring
  have h4cosh : PowerSeries.exp R * PowerSeries.exp R +
      PowerSeries.evalNegHom (PowerSeries.exp R) * PowerSeries.evalNegHom (PowerSeries.exp R) - 2 =
      4 * (PowerSeries.cosh R ^ 2 - 1) := by
    linear_combination -hcosh_sq
  rw [centralFactorialTSeries_eq_pow, map_smul_powerSeries _ (rescale_C_apply 2), map_pow,
    map_sub, map_add, hexp2, hres_neg2, map_ofNat, h4cosh, mul_pow,
    show (4 : R⟦X⟧) = (2 : R⟦X⟧) ^ 2 by ring, ← pow_mul, sub_eq_add_neg, add_pow,
    PowerSeries.smul_eq_C_mul, Finset.mul_sum, smul_sum, Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [secondEulerNegSeries_def, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, pow_mul]
  have h2k : PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ))) =
      PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (2 : R⟦X⟧) ^ (2 * k) := by
    rw [div_eq_mul_inv, mul_comm, map_mul, ← one_div, map_mul]
    simp only [map_pow, map_ofNat]
  rw [h2k]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        (((2 : R⟦X⟧) ^ 2) ^ k *
          ((PowerSeries.cosh R ^ 2) ^ j * (-1) ^ (k - j) * ↑(k.choose j)))
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (2 : R⟦X⟧) ^ (2 * k) *
            ((↑(k.choose j) * (-1) ^ (k - j)) * PowerSeries.cosh R ^ (2 * j)) := by
          rw [← pow_mul, ← pow_mul]; ring
    _ = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (2 : R⟦X⟧) ^ (2 * k) *
          (PowerSeries.C (k.choose j : R) * (-1) ^ (k - j) * PowerSeries.cosh R ^ (2 * j)) := by
          rw [map_natCast]

/-- Counterexample refuting the literal functional equation using negative-order
$F_{E2}(X, -2j)$: at $k = 1$, `[X^2]` of $F_T(2 X, 1)$ is $2$, whereas the printed RHS
using $F_{E2}(X, -2j)$ has `[X^2]` equal to $-2$. -/
theorem not_theorem4_fe_literal :
    PowerSeries.rescale (2 : ℚ) (centralFactorialTSeries ℚ 1) ≠
      ((2 : ℚ) ^ (2 * 1) / ((2 * 1).factorial : ℚ)) •
        ∑ j ∈ range (1 + 1),
          (((1 : ℕ).choose j : ℚ) * (-1 : ℚ) ^ (1 - j)) •
            secondEulerSeries ℚ (-(2 * (j : ℤ))) := by
  intro heq
  have hc := congrArg (PowerSeries.coeff 2) heq
  have hlhs : PowerSeries.coeff 2 (PowerSeries.rescale (2 : ℚ) (centralFactorialTSeries ℚ 1)) =
      (2 : ℚ) := by
    rw [PowerSeries.coeff_rescale]
    have hT := coeff_centralFactorialTSeries_two_mul (R := ℚ) 1 1
    rw [mul_one, centralFactorialT_self] at hT
    rw [hT]
    norm_num
  have hc0 : PowerSeries.coeff 0 (PowerSeries.euler ℚ) = 1 := by simp
  have hc1 : PowerSeries.coeff 1 (PowerSeries.euler ℚ) = 0 :=
    PowerSeries.coeff_euler_two_mul_add_one ℚ 0
  have hc2 : PowerSeries.coeff 2 (PowerSeries.euler ℚ) = (-1 / 2 : ℚ) := by
    have h2 := congrArg (PowerSeries.coeff 2) (PowerSeries.cosh_mul_euler ℚ)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_one, sum_range_succ, sum_range_succ, sum_range_one] at h2
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, PowerSeries.coeff_cosh,
      even_two, Even.zero, Nat.not_even_one, ↓reduceIte, Nat.factorial_zero, Nat.factorial_two,
      Nat.cast_one, Nat.cast_ofNat, div_one, hc0, hc1, Algebra.algebraMap_self, RingHom.id_apply,
      mul_zero, add_zero, one_mul, mul_one] at h2
    rw [ite_eq_right (by decide)] at h2
    linarith
  have he2 : PowerSeries.coeff 2 ((PowerSeries.euler ℚ) ^ 2) = (-1 : ℚ) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ, sum_range_succ, sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, hc0, hc1, hc2]
    norm_num
  have hrhs :
      PowerSeries.coeff 2 (((2 : ℚ) ^ (2 * 1) / ((2 * 1).factorial : ℚ)) •
        ∑ j ∈ range (1 + 1),
          (((1 : ℕ).choose j : ℚ) * (-1 : ℚ) ^ (1 - j)) •
            secondEulerSeries ℚ (-(2 * (j : ℤ)))) = (-2 : ℚ) := by
    rw [sum_range_succ, sum_range_one]
    have h0 : secondEulerSeries ℚ (-(2 * ((0 : ℕ) : ℤ))) = 1 := by
      rw [Nat.cast_zero, mul_zero, neg_zero, ← Nat.cast_zero (R := ℤ),
        secondEulerSeries_natCast, secondEulerNegSeries_zero]
    have h1 : secondEulerSeries ℚ (-(2 * ((1 : ℕ) : ℤ))) = (PowerSeries.euler ℚ) ^ 2 := by
      rw [Nat.cast_one, mul_one, show (-2 : ℤ) = -((1 + 1 : ℕ) : ℤ) from rfl,
        secondEulerSeries_neg_succ]
    rw [h0, h1]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_one, he2]
    norm_num
  rw [hlhs, hrhs] at hc
  norm_num at hc

end FunctionalEquations

end Papers.arxiv_1701_02158
