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
# Functional Equations and Identities for $y_2(n, k; \lambda)$ (Section 2, Theorems 5–6)

This module formalizes the generating-function functional equations, repaired binomial/Euler
identities, and literal counterexamples for Theorems 5 and 6 from Section 2 of Yilmaz Simsek,
*"Combinatorial applications of the special numbers and polynomials"* (`arXiv:1701.02158v1`).

## Main declarations

- **Theorem 5**: `y2Series_neg_eq_sum_lambdaStirlingSecondSeries`,
  `y2Num_neg_eq_sum_lambdaStirlingSecond`, `not_theorem5_literal`.
- **Theorem 6**: `y2Series_eq_apostolEulerNegGenSeries`, `y2Num_eq_apostolEulerNegPoly`,
  `y2Series_eq_sum_apostolEulerNegGenSeries_sq`, `y2Num_eq_sum_apostolEulerNegPoly_sq`,
  `not_theorem6_fe_literal`, `not_theorem6_literal`.

## Source correspondence

- `arXiv:1701.02158v1`, Theorem 5 (lines 433–471):
  `y2Series_neg_eq_sum_lambdaStirlingSecondSeries`, `y2Num_neg_eq_sum_lambdaStirlingSecond`,
  `not_theorem5_literal`.
- `arXiv:1701.02158v1`, Theorem 6 (lines 473–510):
  `y2Series_eq_apostolEulerNegGenSeries`, `y2Num_eq_apostolEulerNegPoly`,
  `y2Series_eq_sum_apostolEulerNegGenSeries_sq`, `y2Num_eq_sum_apostolEulerNegPoly_sq`,
  `not_theorem6_fe_literal`, `not_theorem6_literal`.
-/

public section

namespace Papers.arxiv_1701_02158

open Finset
open scoped PowerSeries

private lemma inv_factorial_mul_factorial_eq_one_y2 {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

private lemma factorial_div_factorial_mul_factorial_eq_choose_y2 {R : Type*} [CommRing R]
    [Algebra ℚ R] {n l : ℕ} (hl : l ≤ n) :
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

private lemma rescale_comp_apply_y2 {R : Type*} [CommRing R] (a b : R) (f : R⟦X⟧) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (a * b) f := by
  ext n
  simp [PowerSeries.coeff_rescale, mul_pow]
  ring

private lemma rescale_C_apply_y2 {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [PowerSeries.coeff_rescale]

private lemma exp_mul_evalNegExp_eq_one_y2 (R : Type*) [CommRing R] [Algebra ℚ R] :
    PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 := by
  have h := PowerSeries.exp_mul_exp_eq_exp_add (1 : R) (-1 : R)
  rw [add_neg_cancel, PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp,
    PowerSeries.rescale_one, RingHom.id_apply] at h
  exact h

private lemma rescale_two_exp_y2 {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.rescale (2 : R) (PowerSeries.exp R) = PowerSeries.exp R * PowerSeries.exp R := by
  rw [show (2 : R) = 1 + 1 from one_add_one_eq_two.symm, ← PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.rescale_one, RingHom.id_apply]

private lemma rescale_neg_nat_exp_y2 {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    PowerSeries.rescale (-(k : R)) (PowerSeries.exp R) =
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ k := by
  rw [show -(k : R) = (k : R) * (-1 : R) by ring]
  induction k with
  | zero => ext m; cases m <;> simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← PowerSeries.exp_mul_exp_eq_exp_add, ih, pow_succ]
    rfl

private lemma map_smul_powerSeries_y2 {R : Type*} [CommRing R] (φ : R⟦X⟧ →+* R⟦X⟧)
    (hφ : ∀ c : R, φ (PowerSeries.C c) = PowerSeries.C c) (c : R) (f : R⟦X⟧) :
    φ (c • f) = c • φ f := by
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, map_mul, hφ]

section Y2Identities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Generating-function identity for $y_2$ at $-\lambda$ in terms of $\lambda$-Stirling series:
$F_{y_2}(X, k; -\lambda) =
\frac{k!}{(2k)!} (-1)^k \sum_{j=0}^{k} F_S(X, j; \lambda)\, F_S(-X, k - j; \lambda^{-1})$. -/
theorem y2Series_neg_eq_sum_lambdaStirlingSecondSeries (k : ℕ) (lam : Rˣ) :
    y2Series k (-lam) =
      (algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) * (-1 : R) ^ k) •
        ∑ j ∈ range (k + 1),
          lambdaStirlingSecondSeries j (lam : R) *
            PowerSeries.evalNegHom (lambdaStirlingSecondSeries (k - j) ((lam⁻¹ : Rˣ) : R)) := by
  have hev_C : ∀ a : R, PowerSeries.evalNegHom (PowerSeries.C a) = PowerSeries.C a := fun a ↦ by
    ext m; cases m <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  have hsum_bin :
      ∑ j ∈ range (k + 1),
          lambdaStirlingSecondSeries j (lam : R) *
            PowerSeries.evalNegHom (lambdaStirlingSecondSeries (k - j) ((lam⁻¹ : Rˣ) : R)) =
        algebraMap ℚ R (1 / (k.factorial : ℚ)) •
          ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) +
            (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) -
              1)) ^ k := by
    rw [add_pow, PowerSeries.smul_eq_C_mul, Finset.mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [lambdaStirlingSecondSeries_def, lambdaStirlingSecondSeries_def,
      map_smul_powerSeries_y2 _ hev_C, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
      map_pow, map_sub, map_mul, hev_C, map_one]
    have hch : (k.choose j : R⟦X⟧) *
        PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) =
        PowerSeries.C (algebraMap ℚ R (1 / (j.factorial : ℚ))) *
          PowerSeries.C (algebraMap ℚ R (1 / ((k - j).factorial : ℚ))) := by
      have hq : (k.choose j : ℚ) * (1 / (k.factorial : ℚ)) =
          (1 / (j.factorial : ℚ)) * (1 / ((k - j).factorial : ℚ)) := by
        have hchq : (k.choose j : ℚ) * (j.factorial : ℚ) * ((k - j).factorial : ℚ) =
            (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
        have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hkj0 : ((k - j).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j))
        have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hj0, hkj0, hk0]
        linarith
      have hm := congrArg (fun q : ℚ ↦ PowerSeries.C (algebraMap ℚ R q)) hq
      simpa only [map_mul, map_natCast] using hm
    calc
      PowerSeries.C (algebraMap ℚ R (1 / (j.factorial : ℚ))) *
          (PowerSeries.C (lam : R) * PowerSeries.exp R - 1) ^ j *
          (PowerSeries.C (algebraMap ℚ R (1 / ((k - j).factorial : ℚ))) *
            (PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
              PowerSeries.evalNegHom (PowerSeries.exp R) - 1) ^ (k - j))
          = (PowerSeries.C (algebraMap ℚ R (1 / (j.factorial : ℚ))) *
              PowerSeries.C (algebraMap ℚ R (1 / ((k - j).factorial : ℚ)))) *
              ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) ^ j *
                (PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
                  PowerSeries.evalNegHom (PowerSeries.exp R) - 1) ^ (k - j)) := by ring
      _ = PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
            ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) ^ j *
              (PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
                PowerSeries.evalNegHom (PowerSeries.exp R) - 1) ^ (k - j) *
              (k.choose j : R⟦X⟧)) := by
          rw [← hch]; ring
  rw [hsum_bin, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, y2Series_def,
    PowerSeries.smul_eq_C_mul]
  have hinner : (-1 : R⟦X⟧) * ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) +
      (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) - 1)) =
      PowerSeries.C ((-lam : Rˣ) : R) * PowerSeries.exp R +
        PowerSeries.C (((-lam)⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2 := by
    simp only [Units.val_neg, inv_neg, map_neg]
    ring
  have hfac_out :
      PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) *
          (-1 : R) ^ k) *
          PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) =
        PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (-1 : R⟦X⟧) ^ k := by
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hq : ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) * (1 / (k.factorial : ℚ)) =
        1 / ((2 * k).factorial : ℚ) := by
      field_simp [hk0]
    rw [map_mul, map_pow, map_neg, map_one, mul_right_comm, ← map_mul PowerSeries.C,
      ← map_mul (algebraMap ℚ R), hq]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        (PowerSeries.C ((-lam : Rˣ) : R) * PowerSeries.exp R +
          PowerSeries.C (((-lam)⁻¹ : Rˣ) : R) *
            PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (-1 : R⟦X⟧) ^ k *
            ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) +
              (PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
                PowerSeries.evalNegHom (PowerSeries.exp R) - 1)) ^ k := by
          rw [← hinner, mul_pow]
          ring
    _ = PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) *
            (-1 : R) ^ k) *
          (PowerSeries.C (algebraMap ℚ R (1 / (k.factorial : ℚ))) *
            ((PowerSeries.C (lam : R) * PowerSeries.exp R - 1) +
              (PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
                PowerSeries.evalNegHom (PowerSeries.exp R) - 1)) ^ k) := by
          rw [← hfac_out]; ring

/-- Binomial and $\lambda$-Stirling expansion for $y_2(n, k; -\lambda)$:
$y_2(n, k; -\lambda) = \frac{k!}{(2k)!} \sum_{j=0}^{k} \sum_{d=0}^{n} (-1)^{k + n - d}
\binom{n}{d}\, S_2(d, j; \lambda)\, S_2(n - d, k - j; \lambda^{-1})$. -/
theorem y2Num_neg_eq_sum_lambdaStirlingSecond (n k : ℕ) (lam : Rˣ) :
    y2Num n k (-lam) =
      algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) *
        ∑ j ∈ range (k + 1), ∑ d ∈ range (n + 1),
          (-1 : R) ^ (k + n - d) * (n.choose d : R) *
            lambdaStirlingSecond d j (lam : R) *
            lambdaStirlingSecond (n - d) (k - j) ((lam⁻¹ : Rˣ) : R) := by
  have hser := congrArg (PowerSeries.coeff n)
    (y2Series_neg_eq_sum_lambdaStirlingSecondSeries k lam)
  rw [coeff_y2Series, PowerSeries.coeff_smul, smul_eq_mul, map_sum] at hser
  have hmul := congrArg ((n.factorial : R) * ·) hser
  have hnfac := inv_factorial_mul_factorial_eq_one_y2 (R := R) n
  have hlhs : (n.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) * y2Num n k (-lam)) =
      y2Num n k (-lam) := by
    rw [← mul_assoc, mul_comm (n.factorial : R), hnfac, one_mul]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hinner :
      (n.factorial : R) *
          ((algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) * (-1 : R) ^ k) *
            ∑ d ∈ range (n + 1),
              PowerSeries.coeff d (lambdaStirlingSecondSeries j (lam : R)) *
                PowerSeries.coeff (n - d)
                  (PowerSeries.evalNegHom
                    (lambdaStirlingSecondSeries (k - j) ((lam⁻¹ : Rˣ) : R)))) =
        ∑ d ∈ range (n + 1),
          (n.factorial : R) *
            ((algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) * (-1 : R) ^ k) *
              (PowerSeries.coeff d (lambdaStirlingSecondSeries j (lam : R)) *
                PowerSeries.coeff (n - d)
                  (PowerSeries.evalNegHom
                    (lambdaStirlingSecondSeries (k - j) ((lam⁻¹ : Rˣ) : R))))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hd)
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, coeff_lambdaStirlingSecondSeries,
    coeff_lambdaStirlingSecondSeries]
  have hch := factorial_div_factorial_mul_factorial_eq_choose_y2 (R := R) hdn
  have hpow : (-1 : R) ^ k * (-1 : R) ^ (n - d) = (-1 : R) ^ (k + n - d) := by
    rw [← pow_add, show k + (n - d) = k + n - d by omega]
  calc
    (n.factorial : R) *
        (algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) * (-1 : R) ^ k *
          (algebraMap ℚ R (1 / (d.factorial : ℚ)) * lambdaStirlingSecond d j (lam : R) *
            ((-1 : R) ^ (n - d) *
              (algebraMap ℚ R (1 / ((n - d).factorial : ℚ)) *
                lambdaStirlingSecond (n - d) (k - j) ((lam⁻¹ : Rˣ) : R)))))
        = algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) *
            (((-1 : R) ^ k * (-1 : R) ^ (n - d)) *
              ((n.factorial : R) *
                (algebraMap ℚ R (1 / (d.factorial : ℚ)) *
                  algebraMap ℚ R (1 / ((n - d).factorial : ℚ)))) *
              lambdaStirlingSecond d j (lam : R) *
              lambdaStirlingSecond (n - d) (k - j) ((lam⁻¹ : Rˣ) : R)) := by ring
    _ = algebraMap ℚ R ((k.factorial : ℚ) / ((2 * k).factorial : ℚ)) *
          ((-1 : R) ^ (k + n - d) * (n.choose d : R) *
            lambdaStirlingSecond d j (lam : R) *
            lambdaStirlingSecond (n - d) (k - j) ((lam⁻¹ : Rˣ) : R)) := by
          rw [hpow, hch]

/-- Counterexample refuting the literal sign in the $y_2$-Stirling identity when $+\lambda$
replaces $-\lambda$: at $n = 1, k = 1, \lambda = 2$, $y_2(1, 1; 2) = 3 / 4$, whereas the printed
right-hand side evaluates to $-3 / 4$. -/
theorem not_theorem5_literal :
    let lam : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    y2Num 1 1 lam ≠
      ((1 : ℕ).factorial : ℚ) / ((2 * 1).factorial : ℚ) *
        ∑ j ∈ range (1 + 1), ∑ d ∈ range (1 + 1),
          (-1 : ℚ) ^ (1 + 1 - d) * ((1 : ℕ).choose d : ℚ) *
            lambdaStirlingSecond d j (lam : ℚ) *
            lambdaStirlingSecond (1 - d) (1 - j) ((lam⁻¹ : ℚˣ) : ℚ) := by
  intro lam
  have hlhs : y2Num 1 1 lam = 3 / 4 := by
    have h1 := y2Num_neg_eq_sum_lambdaStirlingSecond (R := ℚ) 1 1 (-lam)
    rw [neg_neg] at h1
    rw [h1]
    simp only [lam, sum_range_succ, lambdaStirlingSecond_def]
    norm_num [Finset.sum_range_succ]
  rw [hlhs]
  simp only [lam, sum_range_succ, lambdaStirlingSecond_def]
  norm_num [Finset.sum_range_succ]

/-- Direct negative-order Apostol--Euler generating-series identity for $y_2$:
$F_{y_2}(X, k; \lambda) = \frac{2^{2k} \lambda^{-k}}{(2k)!} F_{P1}(X, -k; -2k, \lambda)$. -/
theorem y2Series_eq_apostolEulerNegGenSeries (k : ℕ) (lam : Rˣ) :
    y2Series k lam =
      (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) *
          ((lam⁻¹ : Rˣ) : R) ^ k) •
        apostolEulerNegGenSeries (-(k : R)) (2 * k) (lam : R) := by
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one_y2 R
  have hres : PowerSeries.rescale (-(k : R)) (PowerSeries.exp R) =
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ k :=
    rescale_neg_nat_exp_y2 k
  have h2 : (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hlam : PowerSeries.C (lam : R) * PowerSeries.C ((lam⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hcore : (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ 2 *
      (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) =
      PowerSeries.C (lam : R) * PowerSeries.exp R +
        PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2 := by
    calc
      (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ 2 *
          (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R))
          = PowerSeries.C (lam : R) *
              (PowerSeries.C (lam : R) * PowerSeries.C ((lam⁻¹ : Rˣ) : R)) *
              (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) *
              PowerSeries.exp R +
            2 * (PowerSeries.C (lam : R) * PowerSeries.C ((lam⁻¹ : Rˣ) : R)) *
              (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) := by
          ring
      _ = PowerSeries.C (lam : R) * PowerSeries.exp R +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2 := by
          rw [hlam, hmul]; ring
  rw [y2Series_def, apostolEulerNegGenSeries_def, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul, hres]
  have hpre : PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) *
        ((lam⁻¹ : Rˣ) : R) ^ k) *
      (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
        (PowerSeries.C (lam : R) * PowerSeries.exp R + 1)) ^ (2 * k) =
      PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        (PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k *
          (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ (2 * k)) := by
    rw [mul_pow, div_eq_mul_inv, mul_comm ((2 : ℚ) ^ (2 * k)), map_mul, map_mul, ← one_div,
      map_pow (algebraMap ℚ R), map_mul, map_pow, map_pow, map_ofNat]
    have h2pow : (2 : R⟦X⟧) ^ (2 * k) *
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ (2 * k) = 1 := by
      rw [← mul_pow, h2, one_pow]
    calc
      PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (2 : R⟦X⟧) ^ (2 * k) *
          PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k *
          (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ (2 * k) *
            (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ (2 * k))
          = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
              ((2 : R⟦X⟧) ^ (2 * k) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ (2 * k)) *
              (PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k *
                (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ (2 * k)) := by ring
      _ = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
            (PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k *
              (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ (2 * k)) := by
          rw [h2pow, mul_one]
  rw [← mul_assoc, hpre]
  have hpow : PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k *
      (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ (2 * k) *
      PowerSeries.evalNegHom (PowerSeries.exp R) ^ k =
      (PowerSeries.C (lam : R) * PowerSeries.exp R +
        PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k := by
    rw [pow_mul, mul_assoc (PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ k),
      mul_comm (((PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ 2) ^ k), ← mul_assoc,
      ← mul_pow, ← mul_pow]
    congr 1
    calc
      (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) *
          (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ 2
          = (PowerSeries.C (lam : R) * PowerSeries.exp R + 1) ^ 2 *
              (PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) := by
          ring
      _ = PowerSeries.C (lam : R) * PowerSeries.exp R +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2 :=
          hcore
  rw [mul_assoc (PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ)))), hpow]

/-- Direct negative-order Apostol--Euler polynomial formula for $y_2(n, k; \lambda)$:
$y_2(n, k; \lambda) = \frac{2^{2k} \lambda^{-k}}{(2k)!} E_n^{(-2k)}(-k; \lambda)$. -/
theorem y2Num_eq_apostolEulerNegPoly (n k : ℕ) (lam : Rˣ) :
    y2Num n k lam =
      algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * ((lam⁻¹ : Rˣ) : R) ^ k *
        apostolEulerNegPoly n (-(k : R)) (2 * k) (lam : R) := by
  have hser := congrArg (PowerSeries.coeff n)
    (y2Series_eq_apostolEulerNegGenSeries k lam)
  rw [coeff_y2Series, PowerSeries.coeff_smul, smul_eq_mul, coeff_apostolEulerNegGenSeries] at hser
  have hmul := congrArg ((n.factorial : R) * ·) hser
  have hnfac := inv_factorial_mul_factorial_eq_one_y2 (R := R) n
  calc
    y2Num n k lam = (n.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * y2Num n k lam) := by
          rw [← mul_assoc, mul_comm (n.factorial : R), hnfac, one_mul]
    _ = (n.factorial : R) *
          (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * ((lam⁻¹ : Rˣ) : R) ^ k *
            (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              apostolEulerNegPoly n (-(k : R)) (2 * k) (lam : R))) := hmul
    _ = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
          (algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * ((lam⁻¹ : Rˣ) : R) ^ k *
            apostolEulerNegPoly n (-(k : R)) (2 * k) (lam : R)) := by ring
    _ = algebraMap ℚ R ((2 : ℚ) ^ (2 * k) / ((2 * k).factorial : ℚ)) * ((lam⁻¹ : Rˣ) : R) ^ k *
          apostolEulerNegPoly n (-(k : R)) (2 * k) (lam : R) := by rw [hnfac, one_mul]

/-- Binomial $\lambda^2$-expansion functional equation for $F_{y_2}(X, k; \lambda)$:
$F_{y_2}(X, k; \lambda) = \frac{2^k}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} \lambda^{-j}
F_{P1}(2X, -j/2; -j, \lambda^2)$. -/
theorem y2Series_eq_sum_apostolEulerNegGenSeries_sq (k : ℕ) (lam : Rˣ) :
    y2Series k lam =
      algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ)) •
        ∑ j ∈ range (k + 1),
          ((k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j) •
            PowerSeries.rescale (2 : R) (apostolEulerNegGenSeries
              (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j ((lam : R) ^ 2)) := by
  have hexp2 : PowerSeries.rescale (2 : R) (PowerSeries.exp R) =
      PowerSeries.exp R * PowerSeries.exp R := rescale_two_exp_y2
  have hmul : PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R) = 1 :=
    exp_mul_evalNegExp_eq_one_y2 R
  have h2_inv : (2 : R) * algebraMap ℚ R (-1 / 2 : ℚ) = -1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hres_j : ∀ j : ℕ,
      PowerSeries.rescale (2 : R) (PowerSeries.rescale
          (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) (PowerSeries.exp R)) =
        PowerSeries.evalNegHom (PowerSeries.exp R) ^ j := fun j ↦ by
    rw [rescale_comp_apply_y2, ← mul_assoc, h2_inv, neg_one_mul]
    exact rescale_neg_nat_exp_y2 j
  have hlam : PowerSeries.C (lam : R) * PowerSeries.C ((lam⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hterm_eq : ∀ j : ℕ,
      PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ j *
          ((PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
              (PowerSeries.C ((lam : R) ^ 2) * (PowerSeries.exp R * PowerSeries.exp R) + 1)) ^ j *
            PowerSeries.evalNegHom (PowerSeries.exp R) ^ j) =
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ j *
          (PowerSeries.C (lam : R) * PowerSeries.exp R +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) ^
            j := fun j ↦ by
    rw [mul_pow]
    have hreord : PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ j *
        (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ j *
            (PowerSeries.C ((lam : R) ^ 2) * (PowerSeries.exp R * PowerSeries.exp R) + 1) ^ j *
          PowerSeries.evalNegHom (PowerSeries.exp R) ^ j) =
        PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) ^ j *
          ((PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
            ((PowerSeries.C ((lam : R) ^ 2) * (PowerSeries.exp R * PowerSeries.exp R) + 1) *
              PowerSeries.evalNegHom (PowerSeries.exp R))) ^ j) := by
      rw [mul_pow, mul_pow]
      ring
    rw [hreord]
    congr 2
    calc
      PowerSeries.C ((lam⁻¹ : Rˣ) : R) *
          ((PowerSeries.C ((lam : R) ^ 2) * (PowerSeries.exp R * PowerSeries.exp R) + 1) *
            PowerSeries.evalNegHom (PowerSeries.exp R))
          = PowerSeries.C (lam : R) *
              (PowerSeries.C (lam : R) * PowerSeries.C ((lam⁻¹ : Rˣ) : R)) *
              (PowerSeries.exp R * PowerSeries.evalNegHom (PowerSeries.exp R)) *
              PowerSeries.exp R +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) := by
          rw [map_pow]; ring
      _ = PowerSeries.C (lam : R) * PowerSeries.exp R +
            PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) := by
          rw [hlam, hmul]; ring
  have h2c : (2 : R⟦X⟧) * PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    rw [← map_ofNat (PowerSeries.C (R := R)) 2, ← map_mul,
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  have hadd :
      (2 : R⟦X⟧) ^ k *
          (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
              (PowerSeries.C (lam : R) * PowerSeries.exp R +
                PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) +
              1) ^ k =
        (PowerSeries.C (lam : R) * PowerSeries.exp R +
          PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^
          k := by
    rw [← mul_pow, mul_add, ← mul_assoc, h2c, one_mul, mul_one]
  rw [y2Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul, Finset.mul_sum]
  calc
    PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
        (PowerSeries.C (lam : R) * PowerSeries.exp R +
          PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R) + 2) ^ k
        = PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) * (2 : R⟦X⟧) ^ k *
            (PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
              (PowerSeries.C (lam : R) * PowerSeries.exp R +
                PowerSeries.C ((lam⁻¹ : Rˣ) : R) * PowerSeries.evalNegHom (PowerSeries.exp R)) +
              1) ^ k := by
          rw [mul_assoc, hadd]
    _ = ∑ j ∈ range (k + 1),
          PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
            ((k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j) •
              PowerSeries.rescale (2 : R) (apostolEulerNegGenSeries
                (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j ((lam : R) ^ 2)) := by
          rw [add_pow, Finset.mul_sum]
          refine sum_congr rfl fun j _ ↦ ?_
          simp only [PowerSeries.smul_eq_C_mul, apostolEulerNegGenSeries_def, map_mul, map_pow,
            map_add, rescale_C_apply_y2, hexp2, map_one, hres_j j, one_pow, mul_one, map_natCast]
          have hstep :
              PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
                  ((k.choose j : R⟦X⟧) * PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ j *
                    ((PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
                        (PowerSeries.C (lam : R) ^ 2 *
                          (PowerSeries.exp R * PowerSeries.exp R) + 1)) ^ j *
                      PowerSeries.evalNegHom (PowerSeries.exp R) ^ j)) =
                PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ))) *
                  (k.choose j : R⟦X⟧) *
                  (PowerSeries.C ((lam⁻¹ : Rˣ) : R) ^ j *
                    ((PowerSeries.C (algebraMap ℚ R (1 / 2 : ℚ)) *
                        (PowerSeries.C ((lam : R) ^ 2) *
                          (PowerSeries.exp R * PowerSeries.exp R) + 1)) ^ j *
                      PowerSeries.evalNegHom (PowerSeries.exp R) ^ j)) := by
            rw [map_pow]; ring
          have hpre :
              PowerSeries.C (algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ))) =
                PowerSeries.C (algebraMap ℚ R (1 / ((2 * k).factorial : ℚ))) *
                  (2 : R⟦X⟧) ^ k := by
            rw [div_eq_mul_inv, mul_comm ((2 : ℚ) ^ k), map_mul, ← one_div,
              map_pow (algebraMap ℚ R), map_mul, map_pow, map_ofNat, map_ofNat]
          rw [hstep, hterm_eq j, hpre, mul_pow]
          ring

/-- Binomial $\lambda^2$-expansion for $y_2(n, k; \lambda)$ in terms of negative-order
Apostol--Euler polynomials:
$y_2(n, k; \lambda) = \frac{2^{n + k}}{(2k)!} \sum_{j=0}^{k} \binom{k}{j} \lambda^{-j}
E_n^{(-j)}(-j/2; \lambda^2)$. -/
theorem y2Num_eq_sum_apostolEulerNegPoly_sq (n k : ℕ) (lam : Rˣ) :
    y2Num n k lam =
      algebraMap ℚ R ((2 : ℚ) ^ (n + k) / ((2 * k).factorial : ℚ)) *
        ∑ j ∈ range (k + 1),
          (k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j *
            apostolEulerNegPoly n (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j ((lam : R) ^ 2) := by
  have hser := congrArg (PowerSeries.coeff n)
    (y2Series_eq_sum_apostolEulerNegGenSeries_sq k lam)
  rw [coeff_y2Series, PowerSeries.coeff_smul, smul_eq_mul, map_sum] at hser
  have hmul := congrArg ((n.factorial : R) * ·) hser
  have hnfac := inv_factorial_mul_factorial_eq_one_y2 (R := R) n
  have hlhs : (n.factorial : R) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) * y2Num n k lam) =
      y2Num n k lam := by
    rw [← mul_assoc, mul_comm (n.factorial : R), hnfac, one_mul]
  rw [hlhs, Finset.mul_sum, Finset.mul_sum] at hmul
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_rescale,
    coeff_apostolEulerNegGenSeries]
  have hpow : algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ)) * (2 : R) ^ n =
      algebraMap ℚ R ((2 : ℚ) ^ (n + k) / ((2 * k).factorial : ℚ)) := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_pow, ← map_mul]
    congr 1
    rw [pow_add]
    ring
  calc
    (n.factorial : R) *
        (algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ)) *
          ((k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j *
            ((2 : R) ^ n * (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              apostolEulerNegPoly n (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j
                ((lam : R) ^ 2)))))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R)) *
            ((algebraMap ℚ R ((2 : ℚ) ^ k / ((2 * k).factorial : ℚ)) * (2 : R) ^ n) *
              ((k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j *
                apostolEulerNegPoly n (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j
                  ((lam : R) ^ 2))) := by ring
    _ = algebraMap ℚ R ((2 : ℚ) ^ (n + k) / ((2 * k).factorial : ℚ)) *
          ((k.choose j : R) * ((lam⁻¹ : Rˣ) : R) ^ j *
            apostolEulerNegPoly n (algebraMap ℚ R (-1 / 2 : ℚ) * (j : R)) j
              ((lam : R) ^ 2)) := by
          rw [hnfac, one_mul, hpow]

/-- Counterexample refuting the literal functional equation expressing $F_{y_2}(X, k; \lambda)$
via positive-order $F_{P1}(2X, k/2; j, \lambda^2)$: at $k = 1, \lambda = 2$, the constant term
of $F_{y_2}(X, 1; 2)$ is $9 / 4$, whereas the printed RHS evaluates to $7 / 20$. -/
theorem not_theorem6_fe_literal :
    let lam : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    y2Series 1 lam ≠
      ((((lam⁻¹ : ℚˣ) : ℚ) ^ 1) / ((2 * 1).factorial : ℚ)) •
        ∑ j ∈ range (1 + 1),
          ((1 : ℕ).choose j : ℚ) •
            PowerSeries.rescale (2 : ℚ)
              (apostolEulerGenSeries (1 / 2 : ℚ) j ((lam : ℚ) ^ 2) (by
                have hlam : (lam : ℚ) = 2 := rfl
                rw [hlam]
                norm_num)) := by
  intro lam heq
  have hunit : IsUnit ((lam : ℚ) ^ 2 + 1) := by
    have hlam : (lam : ℚ) = 2 := rfl
    rw [hlam]
    norm_num
  have h0 := congrArg (PowerSeries.coeff 0) heq
  have hlhs : PowerSeries.coeff 0 (y2Series 1 lam) = (9 / 4 : ℚ) := by
    rw [y2Series_def, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, pow_one,
      PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_add, map_mul, map_mul,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.evalNegHom,
      PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_exp, show (2 : ℚ⟦X⟧) = PowerSeries.C (2 : ℚ) from rfl,
      PowerSeries.constantCoeff_C]
    simp only [lam, Nat.mul_one, Nat.factorial_two, Nat.cast_ofNat, Algebra.algebraMap_self,
      RingHom.id_apply, Units.val_mk0]
    norm_num
  have hc0 : ∀ j : ℕ,
      PowerSeries.coeff 0 (apostolEulerGenSeries (1 / 2 : ℚ) j ((lam : ℚ) ^ 2) hunit) =
        ((2 : ℚ) / 5) ^ j := by
    intro j
    have hmul := congrArg PowerSeries.constantCoeff
      (exp_mul_add_one_pow_mul_apostolEulerGenSeries (1 / 2 : ℚ) j ((lam : ℚ) ^ 2) hunit)
    rw [map_mul, map_pow, map_add, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_exp, map_one, mul_one, map_mul, map_pow, map_ofNat] at hmul
    nth_rw 2 [← PowerSeries.coeff_zero_eq_constantCoeff] at hmul
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_exp, mul_one] at hmul
    have hlam5 : ((lam : ℚ) ^ 2 + 1 : ℚ) = 5 := by
      have hlam : (lam : ℚ) = 2 := rfl
      rw [hlam]
      norm_num
    rw [hlam5] at hmul
    have hne : ((5 : ℚ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    rw [PowerSeries.coeff_zero_eq_constantCoeff, div_pow]
    exact eq_div_of_mul_eq hne (by rw [mul_comm, hmul])
  have hrhs :
      PowerSeries.coeff 0 (((((lam⁻¹ : ℚˣ) : ℚ) ^ 1) / ((2 * 1).factorial : ℚ)) •
        ∑ j ∈ range (1 + 1),
          ((1 : ℕ).choose j : ℚ) •
            PowerSeries.rescale (2 : ℚ)
              (apostolEulerGenSeries (1 / 2 : ℚ) j ((lam : ℚ) ^ 2) hunit)) = (7 / 20 : ℚ) := by
    rw [sum_range_succ, sum_range_one]
    simp only [PowerSeries.coeff_smul, smul_eq_mul, map_add, PowerSeries.coeff_rescale, pow_zero,
      one_mul, hc0]
    simp only [lam, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  rw [hlhs, hrhs] at h0
  norm_num at h0

/-- Counterexample refuting the literal $E_n^{(-k)}(k/2; \lambda^2)$ formula for
$y_2(n, k; \lambda)$: at $n = 0, k = 1, \lambda = 2$, $y_2(0, 1; 2) = 9 / 4$, whereas
$\frac{2^0 \cdot 2^{-1}}{2!} \sum_{j=0}^1 \binom{1}{j} E_0^{(-1)}(1/2; 4) = 5 / 4$. -/
theorem not_theorem6_literal :
    let lam : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    y2Num 0 1 lam ≠
      ((2 : ℚ) ^ 0 * ((lam⁻¹ : ℚˣ) : ℚ) ^ 1 / ((2 * 1).factorial : ℚ)) *
        ∑ j ∈ range (1 + 1),
          ((1 : ℕ).choose j : ℚ) * apostolEulerNegPoly 0 (1 / 2 : ℚ) 1 ((lam : ℚ) ^ 2) := by
  intro lam
  rw [y2Num_eq_apostolEulerNegPoly, apostolEulerNegPoly_eq_sum, apostolEulerNegPoly_eq_sum]
  simp only [lam]
  norm_num [Finset.sum_range_succ]

end Y2Identities

end Papers.arxiv_1701_02158
