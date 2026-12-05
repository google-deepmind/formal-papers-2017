/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Kowalenko, "Generalized Cosecant
   Numbers and the Hurwitz Zeta Function", arXiv:1702.04090 (submitted 2017-02-14, updated
   2018-08-09), https://arxiv.org/abs/1702.04090. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_1702_04090.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Polynomial Coefficients, Stirling Formulas, and Asymptotics for Generalized Cosecant Numbers

This module formalizes the first part of Section 3 ("Coefficients of the Generalized Cosecant
Numbers") of Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta Function*
(`arXiv:1702.04090`, submitted 2017-02-14, updated 2018-08-09), under standard Lean axioms.

## Main declarations

- `cosecantPolyCoeff`, `cosecantPolyCoeff_def`, `cosecantPolyCoeff_eq_exp_coeff`,
  `genCosecant_eq_sum_Icc`, `natDegree_genCosecantPoly`, `cosecantPolyCoeff_pos`: polynomial
  coefficients $C_{k, i}$ of $c_{\rho, k} = \sum_{i=1}^k C_{k, i} \rho^i$, exact degree $k$,
  and strict positivity $0 < C_{k, i}$ for $1 \le i \le k$, proved via Euler's zeta formula for
  $[X^m]\bigl(-\log \mathrm{sinc}(\sqrt{X})\bigr) =
  \frac{(-1)^{m-1} 2^{2m-1} B_{2m}}{m (2m)!} > 0$.
- `ascPochhammer_eval_eq_sum_signedStirlingFirst`,
  `complex_gamma_div_gamma_eq_sum_signedStirlingFirst`, `signedStirlingFirst_left_pos_zero`,
  `signedStirlingFirst_zero_right_pos`, `signedStirlingFirst_succ_left_sub`,
  `stirlingNestedSum`, `signedStirlingFirst_sub_eq_nestedSum`,
  `signedStirlingFirst_sub_eq_sum_strictMono`: rising Pochhammer / Gamma ratio expansion in
  signed Stirling numbers of the first kind (Eq. (14)), triangular recurrence (Eq. (15)), and
  nested-sum / strict-monotone tuple formulas (Eq. (16)).
- `stirlingAuxPoly`, `stirlingAuxPoly_def`, `stirlingRatioPoly`, `stirlingRatioPoly_def`,
  `signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly`, `natDegree_stirlingRatioPoly`,
  `X_mul_X_sub_one_dvd_stirlingRatioPoly_of_odd`, `stirlingRatioPoly_one`,
  `stirlingRatioPoly_succ_eq_of_rec`: Table 3 ratio polynomials $r_{\ell}(k)$, degree $\ell - 1$,
  odd-$\ell$ divisibility by $k(k - 1)$ for $\ell \ge 3$, and the unique polynomial
  shift-difference characterization determining $r_{\ell + 1}$ from $r_{\ell}$.

## Source correspondence

- Compiled manuscript `main.tex`, Section 3 (Eqs. (14)–(16), Table 3 polynomial framework).

## Formalization notes

- In Eq. (16) (lines 386–389 of `main.tex`), the inner factor $i_{j - 1}$ is omitted in the printed
  nested sum; `stirlingNestedSum` and `signedStirlingFirst_sub_eq_sum_strictMono` include all index
  factors $i_j i_{j - 1} \cdots i_1$.
- On lines 404–405 of `main.tex`, divisibility of $r_\ell(k)$ by $k(k - 1)$ holds for odd
  $\ell \ge 3$ (not $\ell = 1$, where $r_1(k) = 1$); `X_mul_X_sub_one_dvd_stirlingRatioPoly_of_odd`
  assumes `3 ≤ ℓ`.
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

open scoped Nat PowerSeries

/-! ### 1. Polynomial Coefficients $C_{k, i}$, Degree $k$, and Strict Positivity -/

/-- Coefficient $C_{k, i} \in \mathbb{Q}$ of $\rho^i$ in the generalized cosecant polynomial
`genCosecantPoly k`. -/
noncomputable def cosecantPolyCoeff (k i : ℕ) : ℚ := (genCosecantPoly k).coeff i

/-- Definitional unfolding of `cosecantPolyCoeff`. -/
theorem cosecantPolyCoeff_def (k i : ℕ) :
    cosecantPolyCoeff k i = (genCosecantPoly k).coeff i := rfl

private lemma genCosecantPoly_eq_sum_exp (k : ℕ) :
    genCosecantPoly k =
      ∑ i ∈ Finset.range (k + 1),
        Polynomial.C
            ((1 / (i.factorial : ℚ)) *
              PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ i)) *
          Polynomial.X ^ i := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have heq : ∀ q : ℚ,
      (genCosecantPoly k).eval q =
        (∑ i ∈ Finset.range (k + 1),
          Polynomial.C
              ((1 / (i.factorial : ℚ)) *
                PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ i)) *
            Polynomial.X ^ i).eval q := fun q ↦ by
    have h1 := congrArg (PowerSeries.coeff (R := ℚ) k) (genCosecantSeries_eq_subst_exp q)
    rw [coeff_genCosecantSeries, genCosecant_def, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id] at h1
    rw [h1]
    have hc0 : PowerSeries.constantCoeff (PowerSeries.C q * negLogSincEvenSeries ℚ) = 0 := by
      simp
    have hsub : PowerSeries.HasSubst (PowerSeries.C q * negLogSincEvenSeries ℚ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' hc0
    rw [PowerSeries.coeff_subst' hsub,
      finsum_eq_sum_of_support_subset _ (s := Finset.range (k + 1))]
    · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, PowerSeries.coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply, smul_eq_mul, mul_pow, ← map_pow PowerSeries.C, PowerSeries.coeff_C_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · intro i hi
      rw [Function.mem_support, smul_eq_mul] at hi
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hik
      have hklt : (k : ℕ∞) < PowerSeries.order ((PowerSeries.C q * negLogSincEvenSeries ℚ) ^ i) :=
        (Nat.cast_lt.mpr (by omega : k < i)).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i hc0)
      rw [PowerSeries.coeff_of_lt_order _ hklt, mul_zero] at hi
      exact hi rfl
  simpa [heq] using Set.infinite_univ

/-- Exponential-series formula for $C_{k, i}$:
$C_{k, i} = \frac{1}{i!}\, [X^k] \bigl(-\log \mathrm{sinc}(\sqrt{X})\bigr)^i$. -/
theorem cosecantPolyCoeff_eq_exp_coeff (k i : ℕ) :
    cosecantPolyCoeff k i =
      (1 / (i.factorial : ℚ)) * PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ i) := by
  rw [cosecantPolyCoeff_def, genCosecantPoly_eq_sum_exp, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hik : i ≤ k
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact (hi (Finset.mem_range_succ_iff.mpr hik)).elim
  · have hzero : PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ i) = 0 := by
      refine PowerSeries.coeff_of_lt_order _ ?_
      exact (Nat.cast_lt.mpr (by omega : k < i)).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i (constantCoeff_negLogSincEvenSeries ℚ))
    rw [hzero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    rw [ite_eq_right (by omega : i ≠ j), mul_zero]

/-- For every $k \ge 1$, the constant term $C_{k, 0}$ vanishes. -/
@[simp]
theorem cosecantPolyCoeff_zero_right_succ (k : ℕ) : cosecantPolyCoeff (k + 1) 0 = 0 := by
  rw [cosecantPolyCoeff_eq_exp_coeff, pow_zero, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero k), mul_zero]

/-- Constant term $C_{0, 0} = 1$. -/
@[simp]
theorem cosecantPolyCoeff_zero_zero : cosecantPolyCoeff 0 0 = 1 := by
  simp [cosecantPolyCoeff_eq_exp_coeff]

/-- Coefficients $C_{k, i}$ vanish for $i > k$. -/
theorem cosecantPolyCoeff_eq_zero_of_lt {k i : ℕ} (h : k < i) : cosecantPolyCoeff k i = 0 := by
  rw [cosecantPolyCoeff_eq_exp_coeff]
  have hklt : (k : ℕ∞) < PowerSeries.order (negLogSincEvenSeries ℚ ^ i) :=
    (Nat.cast_lt.mpr h).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i (constantCoeff_negLogSincEvenSeries ℚ))
  rw [PowerSeries.coeff_of_lt_order _ hklt, mul_zero]

/-- Polynomial expansion $c_{\rho, k} = \sum_{i=1}^k C_{k, i} \rho^i$ for $k \ge 1$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem genCosecant_eq_sum_Icc {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) {k : ℕ}
    (hk : 1 ≤ k) :
    genCosecant ρ k = ∑ i ∈ Finset.Icc 1 k, algebraMap ℚ R (cosecantPolyCoeff k i) * ρ ^ i := by
  rw [genCosecant_def, genCosecantPoly_eq_sum_exp, map_sum,
    Finset.sum_range_eq_add_Ico _ (by omega : 0 < k + 1), ← Finset.Ico_add_one_right_eq_Icc]
  have h0 : Polynomial.aeval ρ (Polynomial.C ((1 / ((0 : ℕ).factorial : ℚ)) *
      PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ 0)) * Polynomial.X ^ 0) = 0 := by
    rw [pow_zero, PowerSeries.coeff_one, ite_eq_right (by omega : k ≠ 0), mul_zero,
      Polynomial.C_0, zero_mul, map_zero]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cosecantPolyCoeff_eq_exp_coeff, Polynomial.aeval_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow]

private lemma coeff_one_negLogSincEvenSeries :
    PowerSeries.coeff 1 (negLogSincEvenSeries ℚ) = 1 / 6 := by
  have hc0 : PowerSeries.constantCoeff (sincEvenSeries ℚ - 1) = 0 := by simp
  have hsub : PowerSeries.HasSubst (sincEvenSeries ℚ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hc0
  rw [negLogSincEvenSeries_def, map_neg, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hc1 : PowerSeries.coeff 1 (sincEvenSeries ℚ - 1) = -1 / 6 := by
      simp [Nat.factorial]
    simp only [PowerSeries.coeff_log, Algebra.algebraMap_self, RingHom.id_apply, zero_add,
      ite_eq_right one_ne_zero, Nat.cast_one, pow_zero, div_one, pow_one, smul_eq_mul, hc1]
    norm_num
  · intro n hn
    rw [Function.mem_support, smul_eq_mul] at hn
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hn2
    have hord : (1 : ℕ∞) < PowerSeries.order ((sincEvenSeries ℚ - 1) ^ n) :=
      (Nat.cast_lt.mpr (by omega : 1 < n)).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero n hc0)
    rw [PowerSeries.coeff_of_lt_order _ hord, mul_zero] at hn
    exact hn rfl

private lemma coeff_k_negLogSincEvenSeries_pow_k (k : ℕ) :
    PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ k) = (1 / 6 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single k]
    · dsimp only
      rw [Nat.add_sub_cancel_left, ih, coeff_one_negLogSincEvenSeries, pow_succ]
    · intro i hi hne
      have hik : i < k + 1 + 1 := Finset.mem_range.mp hi
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hord : (i : ℕ∞) < PowerSeries.order (negLogSincEvenSeries ℚ ^ k) :=
          (Nat.cast_lt.mpr hlt).trans_le
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k
              (constantCoeff_negLogSincEvenSeries ℚ))
        dsimp only
        rw [PowerSeries.coeff_of_lt_order _ hord, zero_mul]
      · have hk1 : i = k + 1 := by omega
        dsimp only
        rw [hk1, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
          constantCoeff_negLogSincEvenSeries, mul_zero]
    · intro hkmem
      exact (hkmem (Finset.mem_range.mpr (by omega))).elim

/-- Degree theorem for generalized cosecant polynomials: `(genCosecantPoly k).natDegree = k`. -/
@[simp]
theorem natDegree_genCosecantPoly (k : ℕ) : (genCosecantPoly k).natDegree = k := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    exact cosecantPolyCoeff_eq_zero_of_lt hi
  · change cosecantPolyCoeff k k ≠ 0
    rw [cosecantPolyCoeff_eq_exp_coeff, coeff_k_negLogSincEvenSeries_pow_k]
    positivity

private lemma two_mul_X_mul_derivative_sincEvenSeries_add :
    2 * PowerSeries.X * PowerSeries.derivative (sincEvenSeries ℚ) + sincEvenSeries ℚ =
      cosEvenSeries ℚ := by
  ext n
  cases n with
  | zero =>
    rw [map_add, mul_assoc, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.X * _), map_mul,
      PowerSeries.constantCoeff_X, zero_mul, mul_zero, zero_add, coeff_sincEvenSeries,
      coeff_cosEvenSeries]
    simp
  | succ n =>
    rw [map_add, mul_assoc, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_sincEvenSeries,
      coeff_cosEvenSeries]
    have hfac : ((2 * (n + 1) + 1).factorial : ℚ) =
        ((2 * (n + 1) + 1 : ℕ) : ℚ) * ((2 * (n + 1)).factorial : ℚ) :=
      mod_cast Nat.factorial_succ (2 * (n + 1))
    have hne : ((2 * (n + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : ((2 * (n + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [hfac]
    push_cast
    field_simp [hne, hne2]

private lemma sincEvenSeries_mul_derivative_negLogSincEvenSeries :
    sincEvenSeries ℚ * PowerSeries.derivative (negLogSincEvenSeries ℚ) =
      -PowerSeries.derivative (sincEvenSeries ℚ) := by
  have hsub : PowerSeries.HasSubst (sincEvenSeries ℚ - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hlog_inv : ((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1)) *
      sincEvenSeries ℚ = 1 := by
    have h1 : sincEvenSeries ℚ =
        (PowerSeries.C (1 : ℚ) + PowerSeries.X).subst (sincEvenSeries ℚ - 1) := by
      rw [PowerSeries.subst_add hsub, PowerSeries.subst_C, PowerSeries.subst_X hsub]
      change sincEvenSeries ℚ = 1 + (sincEvenSeries ℚ - 1)
      ring
    calc
      ((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1)) *
          sincEvenSeries ℚ
          = ((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1)) *
              ((PowerSeries.C (1 : ℚ) + PowerSeries.X).subst (sincEvenSeries ℚ - 1)) := by
            rw [← h1]
      _ = (PowerSeries.derivative (PowerSeries.log ℚ) * (1 + PowerSeries.X)).subst
            (sincEvenSeries ℚ - 1) := by
            rw [PowerSeries.subst_mul hsub]; rfl
      _ = 1 := by
            rw [PowerSeries.derivative_log_mul_one_add_X,
              show (1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) from rfl, PowerSeries.subst_C]
            rfl
  have hneg : negLogSincEvenSeries ℚ = -(PowerSeries.log ℚ).subst (sincEvenSeries ℚ - 1) :=
    negLogSincEvenSeries_def ℚ
  have hderiv : PowerSeries.derivative (negLogSincEvenSeries ℚ) =
      -((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1) *
        PowerSeries.derivative (sincEvenSeries ℚ)) := by
    rw [hneg, map_neg, PowerSeries.derivative_subst hsub, map_sub, PowerSeries.derivative_one,
      sub_zero]
  rw [hderiv]
  calc
    sincEvenSeries ℚ *
        -((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1) *
          PowerSeries.derivative (sincEvenSeries ℚ))
        = -(((PowerSeries.derivative (PowerSeries.log ℚ)).subst (sincEvenSeries ℚ - 1) *
            sincEvenSeries ℚ) * PowerSeries.derivative (sincEvenSeries ℚ)) := by ring
    _ = -PowerSeries.derivative (sincEvenSeries ℚ) := by rw [hlog_inv, one_mul]

private lemma cosEvenSeries_eq_bernoulli_mul_sincEvenSeries :
    let G : PowerSeries ℚ := PowerSeries.mk fun j ↦
      (-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * j) * bernoulli (2 * j) / ((2 * j).factorial : ℚ)
    G * sincEvenSeries ℚ = cosEvenSeries ℚ := by
  intro G
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  let Em : PowerSeries ℚ := PowerSeries.evalNegHom E
  let B2 : PowerSeries ℚ := PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)
  have hunit : E * Em = 1 := PowerSeries.exp_mul_exp_neg_eq_one
  have hE2 : PowerSeries.rescale (2 : ℚ) E = E ^ 2 := (PowerSeries.exp_pow_eq_rescale_exp 2).symm
  have hb2 : B2 * (E ^ 2 - 1) = 2 * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_ofNat] at h
    exact (congrArg (fun S ↦ B2 * (S - 1)) hE2).symm.trans h
  have hid : (B2 + PowerSeries.X) * (E - Em) = PowerSeries.X * (E + Em) := by
    have h2 : (B2 + PowerSeries.X) * (E ^ 2 - 1) = PowerSeries.X * (E ^ 2 + 1) := by
      linear_combination hb2
    have hmul := congrArg (· * Em) h2
    have he1 : (E ^ 2 - 1) * Em = E - Em := by
      linear_combination E * hunit
    have he2 : (E ^ 2 + 1) * Em = E + Em := by
      linear_combination E * hunit
    linear_combination hmul - (B2 + PowerSeries.X) * he1 + PowerSeries.X * he2
  have hB2_even : ∀ n : ℕ, PowerSeries.coeff (2 * n) (B2 + PowerSeries.X) =
      (2 : ℚ) ^ (2 * n) * bernoulli (2 * n) / ((2 * n).factorial : ℚ) := fun n ↦ by
    rw [map_add, PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_X, ite_eq_right (by omega),
      add_zero]
    ring
  have hB2_odd : ∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (B2 + PowerSeries.X) = 0 := fun n ↦ by
    rw [map_add, PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_X]
    cases n with
    | zero => norm_num [bernoulli_one]
    | succ n =>
      rw [ite_eq_right (by omega : 2 * (n + 1) + 1 ≠ 1), add_zero,
        bernoulli_eq_zero_of_odd (odd_two_mul_add_one (n + 1)) (by omega)]
      simp
  have hEm_even : ∀ k : ℕ, PowerSeries.coeff (2 * k) (E - Em) = 0 := fun k ↦ by
    change PowerSeries.coeff (2 * k) (E - PowerSeries.rescale (-1 : ℚ) E) = 0
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [even_two_mul k]
  have hEm_odd : ∀ k : ℕ, PowerSeries.coeff (2 * k + 1) (E - Em) =
      2 / ((2 * k + 1).factorial : ℚ) := fun k ↦ by
    change PowerSeries.coeff (2 * k + 1) (E - PowerSeries.rescale (-1 : ℚ) E) = _
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, (odd_two_mul_add_one k).neg_one_pow]
    ring
  have hEp_even : ∀ k : ℕ, PowerSeries.coeff (2 * k) (E + Em) =
      2 / ((2 * k).factorial : ℚ) := fun k ↦ by
    change PowerSeries.coeff (2 * k) (E + PowerSeries.rescale (-1 : ℚ) E) = _
    rw [map_add, PowerSeries.coeff_exp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, (even_two_mul k).neg_one_pow]
    ring
  ext m
  have hc := congrArg (PowerSeries.coeff (2 * m + 1)) hid
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_succ_X_mul, hEp_even m] at hc
  have hsum : ∑ i ∈ Finset.range (2 * m + 2),
      PowerSeries.coeff (i, 2 * m + 1 - i).1 (B2 + PowerSeries.X) *
        PowerSeries.coeff (i, 2 * m + 1 - i).2 (E - Em) =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (2 * j) (B2 + PowerSeries.X) *
          PowerSeries.coeff (2 * (m - j) + 1) (E - Em) := by
    dsimp only
    have himg : ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (2 * j) (B2 + PowerSeries.X) *
          PowerSeries.coeff (2 * (m - j) + 1) (E - Em) =
        ∑ i ∈ (Finset.range (m + 1)).image (fun j ↦ 2 * j),
          PowerSeries.coeff i (B2 + PowerSeries.X) *
            PowerSeries.coeff (2 * m + 1 - i) (E - Em) := by
      rw [Finset.sum_image (fun a _ b _ (h : 2 * a = 2 * b) ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Finset.mem_range_succ_iff.mp hj
      rw [show 2 * m + 1 - 2 * j = 2 * (m - j) + 1 by omega]
    rw [himg]
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
    · rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · have hilt : i < 2 * m + 2 := Finset.mem_range.mp hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (hnot (Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (by omega), two_mul j⟩)).elim
      · rw [hB2_odd j, zero_mul]
  rw [hsum] at hc
  have hLHS : PowerSeries.coeff m (G * sincEvenSeries ℚ) =
      ((-1 : ℚ) ^ m / 2) * ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff (2 * j) (B2 + PowerSeries.X) *
          PowerSeries.coeff (2 * (m - j) + 1) (E - Em) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Finset.mem_range_succ_iff.mp hj
    dsimp only
    rw [PowerSeries.coeff_mk, coeff_sincEvenSeries, hB2_even j, hEm_odd (m - j)]
    have hpow : (-1 : ℚ) ^ m = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [hpow]; ring
  rw [hLHS, hc, coeff_cosEvenSeries]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- Closed-form Bernoulli representation of $[X^m]\bigl(-\log \mathrm{sinc}(\sqrt{X})\bigr)$ for
$m \ge 1$:
$[X^m]\bigl(-\log \mathrm{sinc}(\sqrt{X})\bigr) =
\frac{(-1)^{m - 1} 2^{2m - 1} B_{2m}}{m\, (2m)!}$. -/
theorem coeff_negLogSincEvenSeries_eq_bernoulli {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff m (negLogSincEvenSeries ℚ) =
      (-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) /
        ((m : ℚ) * ((2 * m).factorial : ℚ)) := by
  let G : PowerSeries ℚ := PowerSeries.mk fun j ↦
    (-1 : ℚ) ^ j * (2 : ℚ) ^ (2 * j) * bernoulli (2 * j) / ((2 * j).factorial : ℚ)
  have hGS : G * sincEvenSeries ℚ = cosEvenSeries ℚ := cosEvenSeries_eq_bernoulli_mul_sincEvenSeries
  have hode : sincEvenSeries ℚ * (2 * PowerSeries.X *
      PowerSeries.derivative (negLogSincEvenSeries ℚ)) = sincEvenSeries ℚ * (1 - G) := by
    calc
      sincEvenSeries ℚ * (2 * PowerSeries.X * PowerSeries.derivative (negLogSincEvenSeries ℚ))
          = 2 * PowerSeries.X *
              (sincEvenSeries ℚ * PowerSeries.derivative (negLogSincEvenSeries ℚ)) := by ring
      _ = -(2 * PowerSeries.X * PowerSeries.derivative (sincEvenSeries ℚ)) := by
            rw [sincEvenSeries_mul_derivative_negLogSincEvenSeries]; ring
      _ = sincEvenSeries ℚ - cosEvenSeries ℚ := by
            linear_combination -two_mul_X_mul_derivative_sincEvenSeries_add
      _ = sincEvenSeries ℚ * (1 - G) := by rw [← hGS]; ring
  have hunit : IsUnit (sincEvenSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_sincEvenSeries]
    exact isUnit_one
  have hdiff : 2 * PowerSeries.X * PowerSeries.derivative (negLogSincEvenSeries ℚ) = 1 - G :=
    hunit.mul_left_cancel hode
  have hc := congrArg (PowerSeries.coeff m) hdiff
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [mul_assoc, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero r), zero_sub, PowerSeries.coeff_mk] at hc
  have hm0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  have hpow1 : (-1 : ℚ) ^ (r + 1) = -((-1 : ℚ) ^ r) := by rw [pow_succ]; ring
  have hpow2 : (2 : ℚ) ^ (2 * (r + 1)) = 2 * (2 : ℚ) ^ (2 * (r + 1) - 1) := by
    conv_lhs => rw [show 2 * (r + 1) = (2 * (r + 1) - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow1, hpow2] at hc
  push_cast at hc ⊢
  field_simp [hm0] at hc ⊢
  linear_combination hc

/-- Strict positivity of every positive-degree coefficient of `negLogSincEvenSeries ℚ`:
$0 < [X^m]\bigl(-\log \mathrm{sinc}(\sqrt{X})\bigr)$ for all $m \ge 1$. -/
theorem coeff_negLogSincEvenSeries_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < PowerSeries.coeff m (negLogSincEvenSeries ℚ) := by
  rw [coeff_negLogSincEvenSeries_eq_bernoulli hm]
  have hzeta := (hasSum_zeta_nat (by omega : m ≠ 0)).tsum_eq
  have hsum : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * m)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h1 : (1 : ℝ) ≤ ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * m) := by
    simpa using hsum.le_tsum 1 fun k _ ↦ by positivity
  have hzeta_pos : 0 < ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * m) := lt_of_lt_of_le zero_lt_one h1
  have hposR : 0 < (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) := by
    have hmul : 0 < ((2 * m)! : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * m)) /
        ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)) := by positivity
    have heq : (-1 : ℝ) ^ (m - 1) * (bernoulli (2 * m) : ℝ) =
        ((2 * m)! : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * m)) /
          ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)) := by
      have hdiv : ((2 * m)! : ℝ) * (∑' k : ℕ, 1 / (k : ℝ) ^ (2 * m)) /
          ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)) =
          (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) := by
        rw [hzeta]
        field_simp [pow_ne_zero (2 * m - 1) (two_ne_zero' ℝ),
          pow_ne_zero (2 * m) Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))]
      have hm1 : (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m - 1) := by
        calc
          (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ ((m - 1) + 2) := by congr 1; omega
          _ = (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ 2 := pow_add _ _ _
          _ = (-1 : ℝ) ^ (m - 1) := by norm_num
      rw [hdiv, hm1]
    linarith
  have hposQ : 0 < (-1 : ℚ) ^ (m - 1) * bernoulli (2 * m) := by exact_mod_cast hposR
  have hrw : (-1 : ℚ) ^ (m - 1) * (2 : ℚ) ^ (2 * m - 1) * bernoulli (2 * m) /
      ((m : ℚ) * ((2 * m).factorial : ℚ)) =
      ((2 : ℚ) ^ (2 * m - 1) / ((m : ℚ) * ((2 * m).factorial : ℚ))) *
        ((-1 : ℚ) ^ (m - 1) * bernoulli (2 * m)) := by ring
  rw [hrw]
  positivity

private lemma coeff_negLogSincEvenSeries_nonneg (m : ℕ) :
    0 ≤ PowerSeries.coeff m (negLogSincEvenSeries ℚ) := by
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m => exact (coeff_negLogSincEvenSeries_pos (Nat.succ_le_succ (Nat.zero_le m))).le

private lemma coeff_pow_negLogSincEvenSeries_pos :
    ∀ (i : ℕ), 1 ≤ i → ∀ (k : ℕ), i ≤ k →
      0 < PowerSeries.coeff k (negLogSincEvenSeries ℚ ^ i) := by
  intro i hi
  induction i with
  | zero => omega
  | succ i ih =>
    intro k hik
    rcases eq_or_ne i 0 with rfl | hi0
    · simpa using coeff_negLogSincEvenSeries_pos hik
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hnn : ∀ p : ℕ × ℕ,
          0 ≤ PowerSeries.coeff p.1 (negLogSincEvenSeries ℚ ^ i) *
            PowerSeries.coeff p.2 (negLogSincEvenSeries ℚ) := by
        intro p
        have h1 : 0 ≤ PowerSeries.coeff p.1 (negLogSincEvenSeries ℚ ^ i) := by
          rcases lt_or_ge p.1 i with hlt | hge
          · have hord : (p.1 : ℕ∞) < PowerSeries.order (negLogSincEvenSeries ℚ ^ i) :=
              (Nat.cast_lt.mpr hlt).trans_le
                (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i
                  (constantCoeff_negLogSincEvenSeries ℚ))
            rw [PowerSeries.coeff_of_lt_order _ hord]
          · exact (ih hi1 p.1 hge).le
        exact mul_nonneg h1 (coeff_negLogSincEvenSeries_nonneg p.2)
      rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_pos' (fun p _ ↦ hnn p) ?_
      refine ⟨(k - 1, 1), Finset.mem_antidiagonal.mpr (by omega), ?_⟩
      exact mul_pos (ih hi1 (k - 1) (by omega)) (coeff_negLogSincEvenSeries_pos le_rfl)

/-- Strict positivity of the polynomial coefficients $C_{k, i}$ for all $1 \le i \le k$. -/
theorem cosecantPolyCoeff_pos {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    0 < cosecantPolyCoeff k i := by
  rw [cosecantPolyCoeff_eq_exp_coeff]
  exact mul_pos (by positivity) (coeff_pow_negLogSincEvenSeries_pos i hi1 k hik)

/-! ### 2. Signed Stirling Numbers of the First Kind, Nested Sums, and Table 3 -/

/-- Expansion of the rising Pochhammer polynomial $(y)_k$ in signed Stirling numbers of the first
kind (Eq. (14)):
$(y)_k = (-1)^k \sum_{j=0}^{k} (-1)^j s(k, j)\, y^j$. -/
theorem ascPochhammer_eval_eq_sum_signedStirlingFirst {R : Type*} [Ring R] (y : R) (k : ℕ) :
    (ascPochhammer R k).eval y =
      (-1 : R) ^ k * ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * (Nat.signedStirlingFirst k j : R) * y ^ j := by
  have h1 : (ascPochhammer R k).eval y = (-1 : R) ^ k * (descPochhammer R k).eval (-y) := by
    have h := ascPochhammer_eval_neg_eq_descPochhammer (R := R) (-y) k
    rw [neg_neg] at h
    exact h
  rw [h1, descPochhammer_eq_sum_C_signedStirlingFirst, Polynomial.eval_finsetSum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow, neg_pow,
    ← mul_assoc, (Commute.neg_one_left (Nat.signedStirlingFirst k j : R)).pow_left j |>.eq]

/-- Complex Gamma ratio expansion (Eq. (14)): away from the poles $-m$ ($m \in \mathbb{N}$),
$\frac{\Gamma(y + k)}{\Gamma(y)} = (-1)^k \sum_{j=0}^{k} (-1)^j s(k, j)\, y^j$. -/
theorem complex_gamma_div_gamma_eq_sum_signedStirlingFirst {y : ℂ} (hy : ∀ m : ℕ, y ≠ -(m : ℂ))
    (k : ℕ) :
    Complex.Gamma (y + k) / Complex.Gamma y =
      (-1 : ℂ) ^ k * ∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * (Nat.signedStirlingFirst k j : ℂ) * y ^ j := by
  have hy0 : Complex.Gamma y ≠ 0 := Complex.Gamma_ne_zero hy
  have hgamma : Complex.Gamma (y + k) = (ascPochhammer ℂ k).eval y * Complex.Gamma y := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hyk : y + (k : ℂ) ≠ 0 := fun h ↦ by
        have := eq_neg_of_add_eq_zero_left h
        exact hy k this
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hyk, ih,
        ascPochhammer_succ_eval]
      ring
  rw [hgamma, mul_div_cancel_right₀ _ hy0, ascPochhammer_eval_eq_sum_signedStirlingFirst]

/-- Boundary vanishing $s(k, 0) = 0$ for $k \ge 1$. -/
theorem signedStirlingFirst_left_pos_zero {k : ℕ} (hk : 1 ≤ k) :
    Nat.signedStirlingFirst k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Nat.signedStirlingFirst_succ_zero m

/-- Boundary vanishing $s(0, k) = 0$ for $k \ge 1$. -/
theorem signedStirlingFirst_zero_right_pos {k : ℕ} (hk : 1 ≤ k) :
    Nat.signedStirlingFirst 0 k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact Nat.signedStirlingFirst_zero_succ m

/-- Triangular recurrence Eq. (15) for signed Stirling numbers of the first kind:
$s(k + 1, j) = s(k, j - 1) - k\, s(k, j)$ for $j \ge 1$. -/
theorem signedStirlingFirst_succ_left_sub (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    Nat.signedStirlingFirst (k + 1) j =
      Nat.signedStirlingFirst k (j - 1) - (k : ℤ) * Nat.signedStirlingFirst k j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa using Nat.signedStirlingFirst_succ_succ k m

/-- Nested-sum function implementing the positive sum in Eq. (16):
$N(0, k) = 1$, and $N(j + 1, k) = \sum_{m = j + 1}^{k - 1} m\, N(j, m)$. -/
def stirlingNestedSum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, k => ∑ m ∈ Finset.Ico (j + 1) k, m * stirlingNestedSum j m

/-- Definitional step identity for `stirlingNestedSum`. -/
theorem stirlingNestedSum_def (j k : ℕ) :
    stirlingNestedSum (j + 1) k = ∑ m ∈ Finset.Ico (j + 1) k, m * stirlingNestedSum j m := rfl

@[simp]
theorem stirlingNestedSum_zero (k : ℕ) : stirlingNestedSum 0 k = 1 := rfl

private lemma stirlingNestedSum_eq_zero_of_le {j k : ℕ} (hj : 1 ≤ j) (hk : k ≤ j) :
    stirlingNestedSum j k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [stirlingNestedSum_def, Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]

private lemma stirlingNestedSum_succ (j k : ℕ) (hjk : j + 1 ≤ k) :
    stirlingNestedSum (j + 1) (k + 1) =
      stirlingNestedSum (j + 1) k + k * stirlingNestedSum j k := by
  rw [stirlingNestedSum_def, stirlingNestedSum_def, Finset.sum_Ico_succ_top hjk]

/-- Nested-sum representation (Eq. (16)) of signed Stirling numbers of the first kind:
for all $j < k$, $s(k, k - j) = (-1)^j\, N(j, k)$. -/
theorem signedStirlingFirst_sub_eq_nestedSum {k j : ℕ} (hj : j < k) :
    Nat.signedStirlingFirst k (k - j) = (-1 : ℤ) ^ j * (stirlingNestedSum j k : ℤ) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hle : j + 1 ≤ k := Nat.lt_succ_iff.mp hj
      rw [show k + 1 - (j + 1) = k - j by omega,
        signedStirlingFirst_succ_left_sub k (by omega : 1 ≤ k - j),
        show k - j - 1 = k - (j + 1) by omega]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [Nat.sub_self, Nat.signedStirlingFirst_succ_zero j,
          stirlingNestedSum_succ j (j + 1) le_rfl,
          stirlingNestedSum_eq_zero_of_le (Nat.succ_pos j) le_rfl, zero_add]
        have h1 : Nat.signedStirlingFirst (j + 1) 1 =
            (-1 : ℤ) ^ j * (stirlingNestedSum j (j + 1) : ℤ) := by
          have h0 := ih (Nat.lt_succ_self j)
          rwa [show j + 1 - j = 1 by omega] at h0
        rw [show j + 1 - j = 1 by omega, h1, pow_succ]; push_cast; ring
      · rw [ih hlt, ih (Nat.lt_trans (Nat.lt_succ_self j) hlt),
          stirlingNestedSum_succ j k hle, pow_succ]
        push_cast; ring

/-- Strict-monotone tuple formulation of Eq. (16): for $j < k$,
$s(k, k - j) = (-1)^j \sum_{1 \le i_1 < \dots < i_j < k} i_1 \cdots i_j$. -/
theorem signedStirlingFirst_sub_eq_sum_strictMono {k j : ℕ} (hj : j < k) :
    Nat.signedStirlingFirst k (k - j) =
      (-1 : ℤ) ^ j *
        ∑ f ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Ico 1 k).filter StrictMono,
          ∏ r : Fin j, (f r : ℤ) := by
  rw [signedStirlingFirst_sub_eq_nestedSum hj]
  congr 1
  suffices h : ∀ j k : ℕ, stirlingNestedSum j k =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Ico 1 k).filter StrictMono,
        ∏ r : Fin j, f r by
    simpa [Nat.cast_sum, Nat.cast_prod] using congrArg (Nat.cast (R := ℤ)) (h j k)
  clear hj k j
  intro j
  induction j with
  | zero =>
    intro k
    have hset : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.Ico 1 k).filter StrictMono =
        {Fin.elim0} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _,
        fun h ↦ ⟨fun r ↦ Fin.elim0 r, h ▸ fun a _ h ↦ absurd h (Fin.elim0 a)⟩⟩
    rw [stirlingNestedSum_zero, hset, Finset.sum_singleton, Fin.prod_univ_zero]
  | succ j ih =>
    intro k
    rw [stirlingNestedSum_def]
    simp_rw [ih]
    have hstrict_lb : ∀ (f : Fin (j + 1) → ℕ),
        StrictMono f → (∀ r, f r ∈ Finset.Ico 1 k) →
          j + 1 ≤ f (Fin.last j) ∧ f (Fin.last j) < k := fun f hf hmem ↦ by
      have hge : ∀ n (hn : n < j + 1), n + 1 ≤ f ⟨n, hn⟩ := fun n ↦ by
        induction n with
        | zero => intro hn; exact (Finset.mem_Ico.mp (hmem ⟨0, hn⟩)).1
        | succ n ih_n =>
          intro hn
          have hlt := hf (show (⟨n, by omega⟩ : Fin (j + 1)) < ⟨n + 1, hn⟩ from Nat.lt_succ_self n)
          have hprev := ih_n (by omega)
          omega
      exact ⟨by simpa [Fin.last] using hge j (Nat.lt_succ_self j),
        (Finset.mem_Ico.mp (hmem (Fin.last j))).2⟩
    have hsigma :
        ∑ m ∈ Finset.Ico (j + 1) k,
            m * ∑ g ∈ (Fintype.piFinset fun _ : Fin j ↦ Finset.Ico 1 m).filter StrictMono,
              ∏ r : Fin j, g r =
          ∑ p ∈ (Finset.Ico (j + 1) k).sigma
              (fun m ↦ (Fintype.piFinset fun _ : Fin j ↦ Finset.Ico 1 m).filter StrictMono),
            p.1 * ∏ r : Fin j, p.2 r := by
      simp_rw [Finset.mul_sum, Finset.sum_sigma']
    rw [hsigma]
    symm
    refine Finset.sum_nbij' (fun f ↦ ⟨f (Fin.last j), f ∘ Fin.castSucc⟩)
      (fun p ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hmem, hst⟩
      rw [Fintype.mem_piFinset] at hmem
      have hlast := hstrict_lb f hst hmem
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨hlast, ⟨fun r ↦ Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp (hmem r.castSucc)).1, hst (Fin.castSucc_lt_last r)⟩,
        fun a b hab ↦ hst (Fin.castSucc_lt_castSucc_iff.mpr hab)⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rcases hp with ⟨⟨hm1, hmk⟩, ⟨hgmem, hgst⟩⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · intro r
        refine Fin.lastCases ?_ ?_ r
        · simpa only [Fin.snoc_last] using Finset.mem_Ico.mpr ⟨by omega, hmk⟩
        · intro i
          simpa only [Fin.snoc_castSucc] using Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp (hgmem i)).1, (Finset.mem_Ico.mp (hgmem i)).2.trans hmk⟩
      · intro a b hab
        refine Fin.lastCases (fun b hab' ↦ absurd hab' (not_lt_of_ge (Fin.le_last b))) ?_ a b hab
        intro i b hab'
        refine Fin.lastCases ?_ ?_ b hab'
        · intro _; simpa [Fin.snoc_castSucc, Fin.snoc_last] using (Finset.mem_Ico.mp (hgmem i)).2
        · intro i' hi'; simpa using hgst (Fin.castSucc_lt_castSucc_iff.mp hi')
    · intro f _
      ext r
      refine Fin.lastCases (by simp) (fun i ↦ by simp) r
    · intro p _
      ext
      · simp
      · simp [Function.comp_def]
    · intro f _
      rw [Fin.prod_univ_castSucc, mul_comm]; rfl

/-! ### 3. Polynomial Structure of $s(k, k - \ell)$ and Table 3 Ratio Polynomials -/

private lemma bernoulliPowerSeries_sub_one_constantCoeff :
    PowerSeries.constantCoeff (bernoulliPowerSeries ℚ - 1) = 0 := by
  rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries,
    PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_zero,
    Nat.cast_one, bernoulli_zero, div_one, map_one, sub_self]

private lemma coeff_one_bernoulliPowerSeries_sub_one :
    PowerSeries.coeff 1 (bernoulliPowerSeries ℚ - 1) = -1 / 2 := by
  rw [map_sub, bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_one, ite_eq_right one_ne_zero, sub_zero,
    Nat.factorial_one, Nat.cast_one, div_one, bernoulli_one]

private lemma rescale_neg_one_bernoulliPowerSeries :
    PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ) =
      bernoulliPowerSeries ℚ * PowerSeries.exp ℚ := by
  let G := bernoulliPowerSeries ℚ
  let E := PowerSeries.exp ℚ
  have hres := congrArg (PowerSeries.rescale (-1 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one] at hres
  have hexp_inv : E * PowerSeries.rescale (-1 : ℚ) E = 1 := by
    have h1 := PowerSeries.exp_mul_exp_eq_exp_add (A := ℚ) (1 : ℚ) (-1 : ℚ)
    simpa [PowerSeries.rescale_one, PowerSeries.rescale_zero] using h1
  have hmul : PowerSeries.rescale (-1 : ℚ) G * (E - 1) = PowerSeries.X * E := by
    linear_combination -E * hres + PowerSeries.rescale (-1 : ℚ) G * hexp_inv
  rw [← PowerSeries.X_mul_inj]
  linear_combination G * hmul - PowerSeries.rescale (-1 : ℚ) G *
    bernoulliPowerSeries_mul_exp_sub_one ℚ

private lemma coeff_bernoulliPowerSeries_pow_succ_mul_exp {r : ℕ} (hr : 1 ≤ r) :
    PowerSeries.coeff r (bernoulliPowerSeries ℚ ^ (r + 1) * PowerSeries.exp ℚ) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  let G : PowerSeries ℚ := bernoulliPowerSeries ℚ
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  have h1 : G * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hderiv := congrArg (PowerSeries.derivative (R := ℚ)) h1
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    sub_zero, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at hderiv
  have hG : PowerSeries.X * d⁄dX G + G ^ 2 * E = G := by
    linear_combination G * hderiv - d⁄dX G * h1
  have hpow_deriv : d⁄dX (G ^ (m + 1)) = ((m + 1 : ℕ) : PowerSeries ℚ) * G ^ m * d⁄dX G := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
  have hrel : PowerSeries.X * d⁄dX (G ^ (m + 1)) +
      ((m + 1 : ℕ) : PowerSeries ℚ) * (G ^ (m + 2) * E) =
      ((m + 1 : ℕ) : PowerSeries ℚ) * G ^ (m + 1) := by
    rw [hpow_deriv]
    have hmul := congrArg (((m + 1 : ℕ) : PowerSeries ℚ) * G ^ m * ·) hG
    have hp1 : G ^ m * G = G ^ (m + 1) := (pow_succ G m).symm
    have hp2 : G ^ m * G ^ 2 = G ^ (m + 2) := (pow_add G m 2).symm
    linear_combination hmul + ((m + 1 : ℕ) : PowerSeries ℚ) * E * hp2 -
      ((m + 1 : ℕ) : PowerSeries ℚ) * hp1
  have hc := congrArg (PowerSeries.coeff (m + 1)) hrel
  rw [map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    ← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    Nat.cast_add, Nat.cast_one] at hc
  have hzero : ((m + 1 : ℕ) : ℚ) * PowerSeries.coeff (m + 1) (G ^ (m + 2) * E) = 0 := by
    push_cast at hc ⊢; linear_combination hc
  exact (mul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

private lemma coeff_eq_coeff_subst_exp_sub_one_mul (F : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n F =
      PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.exp ℚ - 1) F * PowerSeries.exp ℚ *
          bernoulliPowerSeries ℚ ^ (n + 1)) := by
  let U : PowerSeries ℚ := PowerSeries.exp ℚ - 1
  let H : PowerSeries ℚ := PowerSeries.exp ℚ * bernoulliPowerSeries ℚ ^ (n + 1)
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, PowerSeries.constantCoeff_exp]
  have hsub : ∀ j ≤ n, PowerSeries.coeff j (PowerSeries.subst U F) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff j (U ^ k) :=
    fun j hj ↦ by
      rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one,
        finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
      · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
      · intro k hk
        rw [Function.mem_support, smul_eq_mul] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hkn
        have hord : (j : ℕ∞) < PowerSeries.order (U ^ k) :=
          (Nat.cast_lt.mpr (by omega : j < k)).trans_le
            (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hU0)
        rw [PowerSeries.coeff_of_lt_order _ hord, mul_zero] at hk
        exact hk rfl
  have htrunc : PowerSeries.coeff n (PowerSeries.subst U F * H) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (U ^ k * H) := by
    rw [PowerSeries.coeff_mul, Finset.sum_congr rfl fun p hp ↦ by
      have hp1 : p.1 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hsub p.1 hp1, Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change PowerSeries.coeff n F =
    PowerSeries.coeff n (PowerSeries.subst U F * PowerSeries.exp ℚ *
      bernoulliPowerSeries ℚ ^ (n + 1))
  rw [mul_assoc (PowerSeries.subst U F), htrunc, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n, PowerSeries.coeff k F * PowerSeries.coeff n (U ^ k * H) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk
      have hprod : U ^ k * H =
          PowerSeries.X ^ k * (bernoulliPowerSeries ℚ ^ (n - k + 1) * PowerSeries.exp ℚ) := by
        dsimp only [U, H]
        have hpow : bernoulliPowerSeries ℚ ^ (n + 1) =
            bernoulliPowerSeries ℚ ^ k * bernoulliPowerSeries ℚ ^ (n - k + 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (PowerSeries.exp ℚ - 1) ^ k * (PowerSeries.exp ℚ * bernoulliPowerSeries ℚ ^ (n + 1))
              = (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) ^ k *
                  (bernoulliPowerSeries ℚ ^ (n - k + 1) * PowerSeries.exp ℚ) := by
                rw [hpow, mul_pow]; ring
          _ = PowerSeries.X ^ k * (bernoulliPowerSeries ℚ ^ (n - k + 1) * PowerSeries.exp ℚ) := by
                rw [bernoulliPowerSeries_mul_exp_sub_one]
      rw [hprod, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn.le,
        coeff_bernoulliPowerSeries_pow_succ_mul_exp (by omega : 1 ≤ n - k), mul_zero]
  have htop : PowerSeries.coeff n (U ^ n * H) = 1 := by
    have hprod : U ^ n * H =
        PowerSeries.X ^ n * (bernoulliPowerSeries ℚ * PowerSeries.exp ℚ) := by
      dsimp only [U, H]
      calc
        (PowerSeries.exp ℚ - 1) ^ n * (PowerSeries.exp ℚ * bernoulliPowerSeries ℚ ^ (n + 1))
            = (bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1)) ^ n *
                (bernoulliPowerSeries ℚ * PowerSeries.exp ℚ) := by
              rw [pow_succ, mul_pow]; ring
        _ = PowerSeries.X ^ n * (bernoulliPowerSeries ℚ * PowerSeries.exp ℚ) := by
              rw [bernoulliPowerSeries_mul_exp_sub_one]
    rw [hprod, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_exp, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, PowerSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_zero, Nat.cast_one, bernoulli_zero,
      div_one]
  rw [hlow, zero_add, htop, mul_one]

private noncomputable def logOverXSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (-1 : ℚ) ^ n / ((n + 1 : ℕ) : ℚ)

private lemma X_mul_logOverXSeries : PowerSeries.X * logOverXSeries = PowerSeries.log ℚ := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, logOverXSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero n), Algebra.algebraMap_self,
      RingHom.id_apply]
    congr 1
    rw [add_assoc, pow_add]; norm_num

private lemma subst_logOverXSeries_exp_sub_one :
    PowerSeries.subst (PowerSeries.exp ℚ - 1) logOverXSeries = bernoulliPowerSeries ℚ := by
  have hsub := congrArg (PowerSeries.subst (PowerSeries.exp ℚ - 1)) X_mul_logOverXSeries
  rw [PowerSeries.subst_mul PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_X PowerSeries.HasSubst.exp_sub_one,
    PowerSeries.subst_log_exp_sub_one ℚ] at hsub
  rw [← PowerSeries.X_mul_inj]
  linear_combination bernoulliPowerSeries ℚ * hsub -
    PowerSeries.subst (PowerSeries.exp ℚ - 1) logOverXSeries *
      bernoulliPowerSeries_mul_exp_sub_one ℚ

private lemma coeff_logOverXSeries_pow (k n : ℕ) :
    PowerSeries.coeff n (logOverXSeries ^ k) =
      PowerSeries.coeff n (bernoulliPowerSeries ℚ ^ (n + k + 1) * PowerSeries.exp ℚ) := by
  rw [coeff_eq_coeff_subst_exp_sub_one_mul (logOverXSeries ^ k) n,
    PowerSeries.subst_pow PowerSeries.HasSubst.exp_sub_one, subst_logOverXSeries_exp_sub_one]
  have hpow : bernoulliPowerSeries ℚ ^ (n + k + 1) =
      bernoulliPowerSeries ℚ ^ k * bernoulliPowerSeries ℚ ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; ring_nf

/-- Auxiliary degree-$\ell$ polynomial interpolating $\frac{s(m, m - \ell)}{\binom{m}{\ell}}$
at integers $m \ge \ell$. -/
noncomputable def stirlingAuxPoly (ℓ : ℕ) : Polynomial ℚ :=
  (ℓ.factorial : ℚ) • ∑ j ∈ Finset.range (ℓ + 1),
    Polynomial.C (PowerSeries.coeff ℓ ((bernoulliPowerSeries ℚ - 1) ^ j * PowerSeries.exp ℚ) /
      (j.factorial : ℚ)) * (descPochhammer ℚ j).comp (Polynomial.X + 1)

/-- Definitional unfolding of `stirlingAuxPoly`. -/
theorem stirlingAuxPoly_def (ℓ : ℕ) :
    stirlingAuxPoly ℓ =
      (ℓ.factorial : ℚ) • ∑ j ∈ Finset.range (ℓ + 1),
        Polynomial.C (PowerSeries.coeff ℓ ((bernoulliPowerSeries ℚ - 1) ^ j * PowerSeries.exp ℚ) /
          (j.factorial : ℚ)) * (descPochhammer ℚ j).comp (Polynomial.X + 1) := rfl

private lemma eval_stirlingAuxPoly (ℓ m : ℕ) :
    (stirlingAuxPoly ℓ).eval (m : ℚ) =
      (ℓ.factorial : ℚ) *
        PowerSeries.coeff ℓ (bernoulliPowerSeries ℚ ^ (m + 1) * PowerSeries.exp ℚ) := by
  let W : PowerSeries ℚ := bernoulliPowerSeries ℚ - 1
  have hW : bernoulliPowerSeries ℚ = 1 + W := by ring
  have hpow : bernoulliPowerSeries ℚ ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℚ) • W ^ j := by
    rw [hW, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, Algebra.smul_def, map_natCast, mul_comm]
  have hexp : bernoulliPowerSeries ℚ ^ (m + 1) * PowerSeries.exp ℚ =
      ∑ j ∈ Finset.range (m + 2), ((m + 1).choose j : ℚ) • (W ^ j * PowerSeries.exp ℚ) := by
    rw [hpow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
  have hcoeff : PowerSeries.coeff ℓ (bernoulliPowerSeries ℚ ^ (m + 1) * PowerSeries.exp ℚ) =
      ∑ j ∈ Finset.range (ℓ + 1),
        ((m + 1).choose j : ℚ) * PowerSeries.coeff ℓ (W ^ j * PowerSeries.exp ℚ) := by
    rw [hexp, map_sum]
    have hsplit : ∀ j, ℓ < j → PowerSeries.coeff ℓ (W ^ j * PowerSeries.exp ℚ) = 0 := by
      intro j hj
      have hord : (ℓ : ℕ∞) < PowerSeries.order (W ^ j * PowerSeries.exp ℚ) := by
        have h1 : (j : ℕ∞) ≤ PowerSeries.order (W ^ j) :=
          PowerSeries.le_order_pow_of_constantCoeff_eq_zero j
            bernoulliPowerSeries_sub_one_constantCoeff
        have h2 : PowerSeries.order (W ^ j) ≤ PowerSeries.order (W ^ j * PowerSeries.exp ℚ) := by
          have := PowerSeries.le_order_mul (W ^ j) (PowerSeries.exp ℚ)
          exact le_trans (by simp) this
        exact (Nat.cast_lt.mpr hj).trans_le (h1.trans h2)
      exact PowerSeries.coeff_of_lt_order _ hord
    rcases le_or_gt (m + 1) ℓ with hmℓ | hmℓ
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 2 ≤ ℓ + 1))]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
      · intro j hj1 hj2
        rw [Finset.mem_range] at hj1 hj2
        have hch : (m + 1).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch]
    · rw [← Finset.sum_subset (Finset.range_mono (by omega : ℓ + 1 ≤ m + 2))]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]
      · intro j _ hj2
        rw [Finset.mem_range] at hj2
        simp [hsplit j (by omega), smul_eq_mul]
  rw [stirlingAuxPoly, Polynomial.eval_smul, Polynomial.eval_finsetSum, hcoeff, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one,
    show (m : ℚ) + 1 = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hj0]; ring

private lemma eval_stirlingAuxPoly_eq_signedStirlingFirst_div {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    (stirlingAuxPoly ℓ).eval (m : ℚ) =
      (Nat.signedStirlingFirst m (m - ℓ) : ℚ) / (m.choose ℓ : ℚ) := by
  have hm_eq : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓm
  rw [eval_stirlingAuxPoly]
  have hexp_eq : m + 1 = ℓ + (m - ℓ) + 1 := by omega
  rw [hexp_eq, ← coeff_logOverXSeries_pow (m - ℓ) ℓ]
  have hlog : PowerSeries.coeff ℓ (logOverXSeries ^ (m - ℓ)) =
      ((m - ℓ).factorial : ℚ) *
        PowerSeries.coeff m (PowerSeries.stirlingFirstPow ℚ (m - ℓ)) := by
    have hpowX : PowerSeries.X ^ (m - ℓ) * logOverXSeries ^ (m - ℓ) =
        PowerSeries.log ℚ ^ (m - ℓ) := by
      rw [← mul_pow, X_mul_logOverXSeries]
    have hc := congrArg (PowerSeries.coeff m) hpowX
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.sub_le m ℓ)] at hc
    have hsub_eq : m - (m - ℓ) = ℓ := by omega
    rw [hsub_eq, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow] at hc
    simpa [smul_eq_mul] using hc
  rw [hlog, PowerSeries.coeff_stirlingFirstPow, Algebra.algebraMap_self, RingHom.id_apply]
  have hch : (m.choose ℓ : ℚ) * (ℓ.factorial : ℚ) * ((m - ℓ).factorial : ℚ) =
      (m.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hℓm
  have hne1 : (m.choose ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hℓm))
  have hne2 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hne1, hne2]
  rw [← hch]; ring

private lemma natDegree_stirlingAuxPoly (ℓ : ℕ) : (stirlingAuxPoly ℓ).natDegree = ℓ := by
  let W : PowerSeries ℚ := bernoulliPowerSeries ℚ - 1
  have htop_c : PowerSeries.coeff ℓ (W ^ ℓ * PowerSeries.exp ℚ) = (-1 / 2 : ℚ) ^ ℓ := by
    have hcW : ∀ r : ℕ, PowerSeries.coeff r (W ^ r) = (-1 / 2 : ℚ) ^ r := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_eq_single r]
        · dsimp only
          rw [Nat.add_sub_cancel_left, ih, coeff_one_bernoulliPowerSeries_sub_one, pow_succ]
        · intro i hi hne
          have hir : i < r + 1 + 1 := Finset.mem_range.mp hi
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hord : (i : ℕ∞) < PowerSeries.order (W ^ r) :=
              (Nat.cast_lt.mpr hlt).trans_le
                (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r
                  bernoulliPowerSeries_sub_one_constantCoeff)
            dsimp only
            rw [PowerSeries.coeff_of_lt_order _ hord, zero_mul]
          · have hr1 : i = r + 1 := by omega
            dsimp only
            rw [hr1, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
              bernoulliPowerSeries_sub_one_constantCoeff, mul_zero]
        · intro hrmem
          exact (hrmem (Finset.mem_range.mpr (by omega))).elim
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single ℓ]
    · dsimp only
      rw [Nat.sub_self, hcW ℓ, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_exp, mul_one]
    · intro i hi hne
      have hiℓ : i < ℓ := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
      have hord : (i : ℕ∞) < PowerSeries.order (W ^ ℓ) :=
        (Nat.cast_lt.mpr hiℓ).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero ℓ
            bernoulliPowerSeries_sub_one_constantCoeff)
      dsimp only
      rw [PowerSeries.coeff_of_lt_order _ hord, zero_mul]
    · intro hℓmem
      exact (hℓmem (Finset.mem_range_succ_iff.mpr le_rfl)).elim
  let term : ℕ → Polynomial ℚ := fun j ↦
    Polynomial.C (PowerSeries.coeff ℓ (W ^ j * PowerSeries.exp ℚ) / (j.factorial : ℚ)) *
      (descPochhammer ℚ j).comp (Polynomial.X + 1)
  have hdeg_xp1 : (Polynomial.X + (1 : Polynomial ℚ)).natDegree = 1 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℚ)
  have hdeg_term : ∀ j : ℕ, (term j).natDegree ≤ j := fun j ↦ by
    dsimp [term]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, descPochhammer_natDegree, hdeg_xp1, mul_one]
  have htop_deg : (term ℓ).natDegree = ℓ := by
    dsimp [term]
    have hne : PowerSeries.coeff ℓ (W ^ ℓ * PowerSeries.exp ℚ) / (ℓ.factorial : ℚ) ≠ 0 := by
      rw [htop_c]
      positivity
    rw [Polynomial.natDegree_C_mul hne, Polynomial.natDegree_comp, descPochhammer_natDegree,
      hdeg_xp1, mul_one]
  have hsum_deg : (∑ j ∈ Finset.range (ℓ + 1), term j).natDegree = ℓ := by
    rw [Finset.sum_range_succ]
    have hlow_deg : (∑ j ∈ Finset.range ℓ, term j).natDegree < (term ℓ).natDegree ∨
        ∑ j ∈ Finset.range ℓ, term j = 0 := by
      cases ℓ with
      | zero => right; simp
      | succ r =>
        left
        rw [htop_deg]
        refine (Polynomial.natDegree_sum_le_of_forall_le (Finset.range (r + 1)) term (n := r)
          fun j hj ↦ ?_).trans_lt (Nat.lt_succ_self r)
        exact (hdeg_term j).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rcases hlow_deg with hlt | h0
    · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, htop_deg]
    · rw [h0, zero_add, htop_deg]
  rw [stirlingAuxPoly]
  change ((ℓ.factorial : ℚ) • ∑ j ∈ Finset.range (ℓ + 1), term j).natDegree = ℓ
  rw [Polynomial.natDegree_smul _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)), hsum_deg]

private lemma X_sub_nat_dvd_stirlingAuxPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Polynomial.X - Polynomial.C (ℓ : ℚ) ∣ stirlingAuxPoly ℓ := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_stirlingAuxPoly_eq_signedStirlingFirst_div
    le_rfl, Nat.sub_self, Nat.choose_self, Nat.cast_one, div_one,
    signedStirlingFirst_left_pos_zero hℓ, Int.cast_zero]

/-- Ratio polynomial $r_{\ell}(X) \in \mathbb{Q}[X]$ for $\ell \ge 1$ satisfying
$s(k, k - \ell) = (-1)^{\ell} \binom{k}{\ell + 1} r_{\ell}(k)$ (and $0$ at $\ell = 0$),
displayed in Table 3 of Section 3. -/
noncomputable def stirlingRatioPoly (ℓ : ℕ) : Polynomial ℚ :=
  if ℓ = 0 then 0
  else (-1 : ℚ) ^ ℓ • ((ℓ + 1 : ℚ) •
    (stirlingAuxPoly ℓ /ₘ (Polynomial.X - Polynomial.C (ℓ : ℚ))))

/-- Definitional formula for `stirlingRatioPoly` at $\ell + 1$. -/
theorem stirlingRatioPoly_def (ℓ : ℕ) :
    stirlingRatioPoly (ℓ + 1) =
      (-1 : ℚ) ^ (ℓ + 1) • (((ℓ + 1 : ℕ) + 1 : ℚ) •
        (stirlingAuxPoly (ℓ + 1) /ₘ (Polynomial.X - Polynomial.C ((ℓ + 1 : ℕ) : ℚ)))) := by
  simp [stirlingRatioPoly]

private lemma X_sub_nat_mul_stirlingRatioPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Polynomial.X - Polynomial.C (ℓ : ℚ)) * stirlingRatioPoly ℓ =
      (-1 : ℚ) ^ ℓ • ((ℓ + 1 : ℚ) • stirlingAuxPoly ℓ) := by
  have h0 : ℓ ≠ 0 := by omega
  rw [stirlingRatioPoly, ite_eq_right h0]
  have hmon : (Polynomial.X - Polynomial.C (ℓ : ℚ)).Monic := Polynomial.monic_X_sub_C _
  have hdvd : (Polynomial.X - Polynomial.C (ℓ : ℚ)) *
      (stirlingAuxPoly ℓ /ₘ (Polynomial.X - Polynomial.C (ℓ : ℚ))) = stirlingAuxPoly ℓ := by
    have hm :=
      Polynomial.modByMonic_add_div (stirlingAuxPoly ℓ) (Polynomial.X - Polynomial.C (ℓ : ℚ))
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (X_sub_nat_dvd_stirlingAuxPoly hℓ),
      zero_add] at hm
    exact hm
  calc
    (Polynomial.X - Polynomial.C (ℓ : ℚ)) *
        ((-1 : ℚ) ^ ℓ • ((ℓ + 1 : ℚ) •
          (stirlingAuxPoly ℓ /ₘ (Polynomial.X - Polynomial.C (ℓ : ℚ)))))
        = (-1 : ℚ) ^ ℓ • ((ℓ + 1 : ℚ) •
            ((Polynomial.X - Polynomial.C (ℓ : ℚ)) *
              (stirlingAuxPoly ℓ /ₘ (Polynomial.X - Polynomial.C (ℓ : ℚ))))) := by
            simp only [Polynomial.smul_eq_C_mul]; ring
    _ = (-1 : ℚ) ^ ℓ • ((ℓ + 1 : ℚ) • stirlingAuxPoly ℓ) := by rw [hdvd]

/-- Polynomial-ratio representation for signed Stirling numbers of the first kind: for all
$\ell \ge 1$ and $k \ge 1$,
$s(k, k - \ell) = (-1)^{\ell} \binom{k}{\ell + 1} r_{\ell}(k)$. -/
theorem signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly {ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : 1 ≤ k) :
    (Nat.signedStirlingFirst k (k - ℓ) : ℚ) =
      (-1 : ℚ) ^ ℓ * (k.choose (ℓ + 1) : ℚ) * (stirlingRatioPoly ℓ).eval (k : ℚ) := by
  rcases lt_or_ge k (ℓ + 1) with hlt | hge
  · have hkl : k - ℓ = 0 := by omega
    rw [hkl, signedStirlingFirst_left_pos_zero hk, Nat.choose_eq_zero_of_lt hlt]
    simp
  · have hℓk : ℓ ≤ k := by omega
    have hev := congrArg (Polynomial.eval (k : ℚ)) (X_sub_nat_mul_stirlingRatioPoly hℓ)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_smul, Polynomial.eval_smul, smul_eq_mul, smul_eq_mul,
      eval_stirlingAuxPoly_eq_signedStirlingFirst_div hℓk] at hev
    have hkℓ : (k : ℚ) - (ℓ : ℚ) ≠ 0 := by
      have h1 : (ℓ : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : ℓ < k)
      linarith
    have hch_rel : (k.choose (ℓ + 1) : ℚ) * ((ℓ : ℚ) + 1) =
        (k.choose ℓ : ℚ) * ((k : ℚ) - (ℓ : ℚ)) := by
      have hn : k.choose (ℓ + 1) * (ℓ + 1) = k.choose ℓ * (k - ℓ) := by
        have h1 := Nat.descFactorial_eq_factorial_mul_choose k (ℓ + 1)
        have h2 := Nat.descFactorial_eq_factorial_mul_choose k ℓ
        rw [Nat.descFactorial_succ, h2, Nat.factorial_succ] at h1
        have h3 : ℓ.factorial * (k.choose (ℓ + 1) * (ℓ + 1)) =
            ℓ.factorial * (k.choose ℓ * (k - ℓ)) := by
          calc
            ℓ.factorial * (k.choose (ℓ + 1) * (ℓ + 1))
                = (ℓ + 1) * ℓ.factorial * k.choose (ℓ + 1) := by ring
            _ = (k - ℓ) * (ℓ.factorial * k.choose ℓ) := h1.symm
            _ = ℓ.factorial * (k.choose ℓ * (k - ℓ)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos ℓ) h3
      have hq : (k.choose (ℓ + 1) : ℚ) * ((ℓ + 1 : ℕ) : ℚ) =
          (k.choose ℓ : ℚ) * ((k - ℓ : ℕ) : ℚ) := by exact_mod_cast hn
      rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hℓk] at hq
    have hrat_eval : (stirlingRatioPoly ℓ).eval (k : ℚ) =
        (-1 : ℚ) ^ ℓ * ((ℓ : ℚ) + 1) * (Nat.signedStirlingFirst k (k - ℓ) : ℚ) /
          ((k.choose ℓ : ℚ) * ((k : ℚ) - (ℓ : ℚ))) := by
      have hch0 : (k.choose ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hℓk))
      field_simp [hkℓ, hch0] at hev ⊢
      linear_combination hev
    rw [hrat_eval]
    have hch0 : (k.choose ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hℓk))
    have hsign : (-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hlhs : (-1 : ℚ) ^ ℓ * (k.choose (ℓ + 1) : ℚ) *
        ((-1 : ℚ) ^ ℓ * ((ℓ : ℚ) + 1) * (Nat.signedStirlingFirst k (k - ℓ) : ℚ) /
          ((k.choose ℓ : ℚ) * ((k : ℚ) - (ℓ : ℚ)))) =
        ((-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ) * ((k.choose (ℓ + 1) : ℚ) * ((ℓ : ℚ) + 1)) *
          (Nat.signedStirlingFirst k (k - ℓ) : ℚ) /
          ((k.choose ℓ : ℚ) * ((k : ℚ) - (ℓ : ℚ))) := by ring
    rw [hlhs, hsign, one_mul, hch_rel]
    have hden : (k.choose ℓ : ℚ) * ((k : ℚ) - (ℓ : ℚ)) ≠ 0 := mul_ne_zero hch0 hkℓ
    field_simp [hden]

/-- Exact degree formula for the Table 3 polynomials: for all $\ell \ge 1$,
$\deg r_{\ell} = \ell - 1$. -/
@[simp]
theorem natDegree_stirlingRatioPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (stirlingRatioPoly ℓ).natDegree = ℓ - 1 := by
  have h0 : ℓ ≠ 0 := by omega
  rw [stirlingRatioPoly, ite_eq_right h0,
    Polynomial.natDegree_smul _ (pow_ne_zero ℓ (by norm_num)),
    Polynomial.natDegree_smul _ (by positivity),
    Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C _),
    natDegree_stirlingAuxPoly, Polynomial.natDegree_X_sub_C]

/-- Common factor $k(k - 1)$ for odd $\ell \ge 3$:
`Polynomial.X * (Polynomial.X - 1) ∣ stirlingRatioPoly ℓ`. -/
theorem X_mul_X_sub_one_dvd_stirlingRatioPoly_of_odd {ℓ : ℕ} (hℓ : Odd ℓ) (h3 : 3 ≤ ℓ) :
    Polynomial.X * (Polynomial.X - 1) ∣ stirlingRatioPoly ℓ := by
  have h1 : 1 ≤ ℓ := by omega
  have h_even_pow_E : ∀ f : PowerSeries ℚ,
      PowerSeries.rescale (-1 : ℚ) (f * PowerSeries.rescale (-1 : ℚ) f) =
        f * PowerSeries.rescale (-1 : ℚ) f := fun f ↦ by
    rw [map_mul, PowerSeries.rescale_rescale, neg_one_mul, neg_neg, PowerSeries.rescale_one,
      RingHom.id_apply, mul_comm]
  have haux0 : (stirlingAuxPoly ℓ).eval 0 = 0 := by
    rw [← Nat.cast_zero, eval_stirlingAuxPoly, zero_add, pow_one,
      ← rescale_neg_one_bernoulliPowerSeries, PowerSeries.coeff_rescale,
      bernoulliPowerSeries, PowerSeries.coeff_mk, Algebra.algebraMap_self, RingHom.id_apply,
      bernoulli_eq_zero_of_odd hℓ (by omega)]
    simp
  have haux1 : (stirlingAuxPoly ℓ).eval 1 = 0 := by
    rw [← Nat.cast_one, eval_stirlingAuxPoly,
      show bernoulliPowerSeries ℚ ^ (1 + 1) * PowerSeries.exp ℚ =
        bernoulliPowerSeries ℚ * (bernoulliPowerSeries ℚ * PowerSeries.exp ℚ) by ring,
      ← rescale_neg_one_bernoulliPowerSeries]
    set F := bernoulliPowerSeries ℚ * PowerSeries.rescale (-1 : ℚ) (bernoulliPowerSeries ℚ)
    have hc := congrArg (PowerSeries.coeff ℓ) (h_even_pow_E (bernoulliPowerSeries ℚ))
    change PowerSeries.coeff ℓ (PowerSeries.rescale (-1 : ℚ) F) = PowerSeries.coeff ℓ F at hc
    rw [PowerSeries.coeff_rescale, hℓ.neg_one_pow] at hc
    have h0 : PowerSeries.coeff ℓ F = 0 := by linarith
    rw [h0, mul_zero]
  have hr0 : (stirlingRatioPoly ℓ).eval 0 = 0 := by
    have hev := congrArg (Polynomial.eval (0 : ℚ)) (X_sub_nat_mul_stirlingRatioPoly h1)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_smul, Polynomial.eval_smul, haux0, smul_zero, smul_zero] at hev
    have hne : (0 : ℚ) - (ℓ : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 0 < ℓ)
      linarith
    exact (mul_eq_zero.mp hev).resolve_left hne
  have hr1 : (stirlingRatioPoly ℓ).eval 1 = 0 := by
    have hev := congrArg (Polynomial.eval (1 : ℚ)) (X_sub_nat_mul_stirlingRatioPoly h1)
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_smul, Polynomial.eval_smul, haux1, smul_zero, smul_zero] at hev
    have hne : (1 : ℚ) - (ℓ : ℚ) ≠ 0 := by
      have : (1 : ℚ) < (ℓ : ℚ) := by exact_mod_cast (by omega : 1 < ℓ)
      linarith
    exact (mul_eq_zero.mp hev).resolve_left hne
  have hdvdX : Polynomial.X ∣ stirlingRatioPoly ℓ := by
    simpa using (Polynomial.dvd_iff_isRoot (a := (0 : ℚ))).mpr hr0
  rcases hdvdX with ⟨Q, hQ⟩
  have hQ1 : Q.eval 1 = 0 := by
    have := congrArg (Polynomial.eval (1 : ℚ)) hQ
    rw [hr1, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at this
    exact this.symm
  have hdvd1 : Polynomial.X - 1 ∣ Q := by
    simpa using (Polynomial.dvd_iff_isRoot (a := (1 : ℚ))).mpr hQ1
  rcases hdvd1 with ⟨R, rfl⟩
  exact ⟨R, by rw [hQ]; ring⟩

private noncomputable def stirlingRecOp (ℓ : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  (Polynomial.X + 1) * P.comp (Polynomial.X + 1) -
    (Polynomial.X - Polynomial.C ((ℓ : ℚ) + 1)) * P

private lemma stirlingRecOp_sub (ℓ : ℕ) (P Q : Polynomial ℚ) :
    stirlingRecOp ℓ P - stirlingRecOp ℓ Q = stirlingRecOp ℓ (P - Q) := by
  dsimp [stirlingRecOp]
  rw [Polynomial.sub_comp]
  ring

private lemma stirlingRecOp_injective (ℓ : ℕ) : Function.Injective (stirlingRecOp ℓ) := by
  intro P Q hPQ
  have hzero : stirlingRecOp ℓ (P - Q) = 0 := by rw [← stirlingRecOp_sub, hPQ, sub_self]
  refine sub_eq_zero.mp ?_
  by_contra hne
  set R := P - Q
  set d := R.natDegree
  have hc_sum : (stirlingRecOp ℓ R).coeff d =
      ∑ i ∈ Finset.range (d + 1), R.coeff i *
        (((Polynomial.X + 1 : Polynomial ℚ) ^ (i + 1)).coeff d -
          (Polynomial.X ^ (i + 1) - Polynomial.C ((ℓ : ℚ) + 1) * Polynomial.X ^ i).coeff d) := by
    have hR : R = ∑ i ∈ Finset.range (d + 1), Polynomial.C (R.coeff i) * Polynomial.X ^ i := by
      simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
        R.as_sum_range' (d + 1) (Nat.lt_succ_self d)
    have h1 : (Polynomial.X + 1) * R.comp (Polynomial.X + 1) =
        ∑ i ∈ Finset.range (d + 1),
          Polynomial.C (R.coeff i) * (Polynomial.X + 1 : Polynomial ℚ) ^ (i + 1) := by
      conv_lhs => rw [hR]
      rw [Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        pow_succ']
      ring
    have h2 : (Polynomial.X - Polynomial.C ((ℓ : ℚ) + 1)) * R =
        ∑ i ∈ Finset.range (d + 1),
          Polynomial.C (R.coeff i) *
            (Polynomial.X ^ (i + 1) - Polynomial.C ((ℓ : ℚ) + 1) * Polynomial.X ^ i) := by
      conv_lhs => rw [hR]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [stirlingRecOp, h1, h2, Polynomial.coeff_sub, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]; ring
  have hterm : ∀ i ∈ Finset.range (d + 1),
      R.coeff i * (((Polynomial.X + 1 : Polynomial ℚ) ^ (i + 1)).coeff d -
        (Polynomial.X ^ (i + 1) - Polynomial.C ((ℓ : ℚ) + 1) * Polynomial.X ^ i).coeff d) =
      if i = d then R.leadingCoeff * ((d : ℚ) + (ℓ : ℚ) + 2) else 0 := fun i hi ↦ by
    have hid : i ≤ d := Finset.mem_range_succ_iff.mp hi
    have hLHS : ((Polynomial.X + 1 : Polynomial ℚ) ^ (i + 1)).coeff d = ((i + 1).choose d : ℚ) :=
      Polynomial.coeff_X_add_one_pow ℚ (i + 1) d
    have hRHS : (Polynomial.X ^ (i + 1) - Polynomial.C ((ℓ : ℚ) + 1) * Polynomial.X ^ i).coeff d =
        (if d = i + 1 then (1 : ℚ) else 0) - (if d = i then (ℓ : ℚ) + 1 else 0) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [hLHS, hRHS]
    rcases eq_or_lt_of_le hid with rfl | hlt
    · rw [ite_eq_left rfl, Nat.choose_succ_self_right, ite_eq_right (by omega : d ≠ d + 1),
        ite_eq_left rfl, zero_sub, sub_neg_eq_add, Polynomial.coeff_natDegree]
      push_cast; ring
    · rw [ite_eq_right hlt.ne, ite_eq_right (by omega : d ≠ i)]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hs | hslt
      · rw [← hs, Nat.choose_self, ite_eq_left rfl]; ring
      · rw [Nat.choose_eq_zero_of_lt hslt, ite_eq_right (by omega : d ≠ i + 1)]; ring
  have hcoeff_d : (stirlingRecOp ℓ R).coeff d = R.leadingCoeff * ((d : ℚ) + (ℓ : ℚ) + 2) := by
    rw [hc_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range_succ_iff.mpr le_rfl)]
  rw [hzero, Polynomial.coeff_zero] at hcoeff_d
  have hlead : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hpos : (d : ℚ) + (ℓ : ℚ) + 2 ≠ 0 := by positivity
  exact mul_ne_zero hlead hpos hcoeff_d.symm

private lemma stirlingRecOp_stirlingRatioPoly {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    stirlingRecOp ℓ (stirlingRatioPoly (ℓ + 1)) =
      Polynomial.C ((ℓ : ℚ) + 2) * Polynomial.X * stirlingRatioPoly ℓ := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have hev : ∀ k : ℕ, ℓ + 1 ≤ k →
      (stirlingRecOp ℓ (stirlingRatioPoly (ℓ + 1))).eval (k : ℚ) =
        (Polynomial.C ((ℓ : ℚ) + 2) * Polynomial.X * stirlingRatioPoly ℓ).eval (k : ℚ) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hrec := signedStirlingFirst_succ_left_sub k (by omega : 1 ≤ k - ℓ)
    have hsub1 : k - ℓ - 1 = k - (ℓ + 1) := by omega
    have hsub2 : k - ℓ = (k + 1) - (ℓ + 1) := by omega
    rw [hsub1] at hrec
    have hrecQ : (Nat.signedStirlingFirst (k + 1) (k + 1 - (ℓ + 1)) : ℚ) =
        (Nat.signedStirlingFirst k (k - (ℓ + 1)) : ℚ) -
          (k : ℚ) * (Nat.signedStirlingFirst k (k - ℓ) : ℚ) := by
      have heq : Nat.signedStirlingFirst (k + 1) (k + 1 - (ℓ + 1)) =
          Nat.signedStirlingFirst k (k - (ℓ + 1)) -
            (k : ℤ) * Nat.signedStirlingFirst k (k - ℓ) := hsub2 ▸ hrec
      exact_mod_cast heq
    rw [signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (by omega : 1 ≤ ℓ + 1)
        (by omega : 1 ≤ k + 1),
      signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (by omega : 1 ≤ ℓ + 1) hk1,
      signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly hℓ hk1] at hrecQ
    have hdesc : (k.descFactorial (ℓ + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
    have hc1 : ((k + 1).choose (ℓ + 2) : ℚ) * ((ℓ + 2).factorial : ℚ) =
        ((k : ℚ) + 1) * (k.descFactorial (ℓ + 1) : ℚ) := by
      have h1 : (k + 1).choose (ℓ + 2) * (ℓ + 2).factorial = (k + 1).descFactorial (ℓ + 2) := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (k + 1) (ℓ + 2)).symm
      rw [Nat.succ_descFactorial_succ] at h1
      exact_mod_cast h1
    have hc2 : (k.choose (ℓ + 2) : ℚ) * ((ℓ + 2).factorial : ℚ) =
        ((k : ℚ) - (ℓ : ℚ) - 1) * (k.descFactorial (ℓ + 1) : ℚ) := by
      have h1 : k.choose (ℓ + 2) * (ℓ + 2).factorial = k.descFactorial (ℓ + 2) := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose k (ℓ + 2)).symm
      rw [Nat.descFactorial_succ] at h1
      have hq : (k.choose (ℓ + 2) : ℚ) * ((ℓ + 2).factorial : ℚ) =
          ((k - (ℓ + 1) : ℕ) : ℚ) * (k.descFactorial (ℓ + 1) : ℚ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] at hq
    have hc3 : (k.choose (ℓ + 1) : ℚ) * ((ℓ + 2).factorial : ℚ) =
        ((ℓ : ℚ) + 2) * (k.descFactorial (ℓ + 1) : ℚ) := by
      have h1 : k.choose (ℓ + 1) * (ℓ + 2).factorial = (ℓ + 2) * k.descFactorial (ℓ + 1) := by
        rw [Nat.factorial_succ (ℓ + 1), mul_comm (ℓ + 2), ← mul_assoc,
          Nat.descFactorial_eq_factorial_mul_choose k (ℓ + 1), mul_comm (ℓ + 1).factorial,
          mul_assoc]
        ring
      exact_mod_cast h1
    have hmul := congrArg (((-1 : ℚ) ^ (ℓ + 1) * ((ℓ + 2).factorial : ℚ)) * ·) hrecQ
    have hsign1 : (-1 : ℚ) ^ (ℓ + 1) * (-1 : ℚ) ^ (ℓ + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hsign2 : (-1 : ℚ) ^ (ℓ + 1) * (-1 : ℚ) ^ ℓ = -1 := by
      rw [pow_succ (-1 : ℚ) ℓ]
      calc
        (-1 : ℚ) ^ ℓ * -1 * (-1 : ℚ) ^ ℓ = -((-1 : ℚ) ^ ℓ * (-1 : ℚ) ^ ℓ) := by ring
        _ = -1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only [mul_sub, Nat.cast_add, Nat.cast_one] at hmul
    have hLHS :
        (-1 : ℚ) ^ (ℓ + 1) * ((ℓ + 2).factorial : ℚ) *
            ((-1 : ℚ) ^ (ℓ + 1) * ((k + 1).choose (ℓ + 1 + 1) : ℚ) *
              (stirlingRatioPoly (ℓ + 1)).eval ((k : ℚ) + 1)) =
          (k.descFactorial (ℓ + 1) : ℚ) *
            (((k : ℚ) + 1) * (stirlingRatioPoly (ℓ + 1)).eval ((k : ℚ) + 1)) := by
      calc
        _ = ((-1 : ℚ) ^ (ℓ + 1) * (-1 : ℚ) ^ (ℓ + 1)) *
              (((k + 1).choose (ℓ + 2) : ℚ) * ((ℓ + 2).factorial : ℚ)) *
              (stirlingRatioPoly (ℓ + 1)).eval ((k : ℚ) + 1) := by ring
        _ = _ := by rw [hsign1, hc1]; ring
    have hR1 :
        (-1 : ℚ) ^ (ℓ + 1) * ((ℓ + 2).factorial : ℚ) *
            ((-1 : ℚ) ^ (ℓ + 1) * (k.choose (ℓ + 1 + 1) : ℚ) *
              (stirlingRatioPoly (ℓ + 1)).eval (k : ℚ)) =
          (k.descFactorial (ℓ + 1) : ℚ) *
            (((k : ℚ) - (ℓ : ℚ) - 1) * (stirlingRatioPoly (ℓ + 1)).eval (k : ℚ)) := by
      calc
        _ = ((-1 : ℚ) ^ (ℓ + 1) * (-1 : ℚ) ^ (ℓ + 1)) *
              ((k.choose (ℓ + 2) : ℚ) * ((ℓ + 2).factorial : ℚ)) *
              (stirlingRatioPoly (ℓ + 1)).eval (k : ℚ) := by ring
        _ = _ := by rw [hsign1, hc2]; ring
    have hR2 :
        (-1 : ℚ) ^ (ℓ + 1) * ((ℓ + 2).factorial : ℚ) *
            ((k : ℚ) * ((-1 : ℚ) ^ ℓ * (k.choose (ℓ + 1) : ℚ) *
              (stirlingRatioPoly ℓ).eval (k : ℚ))) =
          -(k.descFactorial (ℓ + 1) : ℚ) *
            (((ℓ : ℚ) + 2) * (k : ℚ) * (stirlingRatioPoly ℓ).eval (k : ℚ)) := by
      calc
        _ = ((-1 : ℚ) ^ (ℓ + 1) * (-1 : ℚ) ^ ℓ) * (k : ℚ) *
              ((k.choose (ℓ + 1) : ℚ) * ((ℓ + 2).factorial : ℚ)) *
              (stirlingRatioPoly ℓ).eval (k : ℚ) := by ring
        _ = _ := by rw [hsign2, hc3]; ring
    rw [hLHS, hR1, hR2] at hmul
    have hfact : (k.descFactorial (ℓ + 1) : ℚ) *
        (((k : ℚ) + 1) * (stirlingRatioPoly (ℓ + 1)).eval ((k : ℚ) + 1) -
          ((k : ℚ) - (ℓ : ℚ) - 1) * (stirlingRatioPoly (ℓ + 1)).eval (k : ℚ)) =
        (k.descFactorial (ℓ + 1) : ℚ) *
          (((ℓ : ℚ) + 2) * (k : ℚ) * (stirlingRatioPoly ℓ).eval (k : ℚ)) := by
      linear_combination hmul
    have heval := mul_left_cancel₀ hdesc hfact
    simp only [stirlingRecOp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp]
    linear_combination heval
  have hinf : ({x : ℚ | (stirlingRecOp ℓ (stirlingRatioPoly (ℓ + 1))).eval x =
      (Polynomial.C ((ℓ : ℚ) + 2) * Polynomial.X * stirlingRatioPoly ℓ).eval x}).Infinite := by
    refine ((Set.infinite_univ.sdiff (Set.finite_lt_nat (ℓ + 1))).image
      Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hev k (by simp at hk; omega)
  exact hinf

/-- Base case of Table 3: $r_1(X) = 1$. -/
@[simp]
theorem stirlingRatioPoly_one : stirlingRatioPoly 1 = 1 := by
  have hdeg : (stirlingRatioPoly 1).natDegree = 0 := natDegree_stirlingRatioPoly le_rfl
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg
  have hev : (stirlingRatioPoly 1).eval (2 : ℚ) = 1 := by
    have h := signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (ℓ := 1) (k := 2)
      le_rfl (by omega)
    have hs : Nat.signedStirlingFirst 2 1 = -1 := by decide
    rw [show 2 - 1 = 1 by rfl, hs] at h
    norm_num at h
    linarith
  have hc1 : c = 1 := by
    rw [← hc, Polynomial.eval_C] at hev
    exact hev
  rw [← hc, hc1, Polynomial.C_1]

/-- Unique shift-difference characterization of `stirlingRatioPoly (ℓ + 1)` from
`stirlingRatioPoly ℓ` for `ℓ ≥ 1`: if a polynomial `P` satisfies
`(X + 1) * P(X + 1) - (X - (ℓ + 1)) * P(X) = (ℓ + 2) * X * r_ℓ(X)`,
then `stirlingRatioPoly (ℓ + 1) = P`. -/
theorem stirlingRatioPoly_succ_eq_of_rec {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : Polynomial ℚ)
    (hP : (Polynomial.X + 1) * P.comp (Polynomial.X + 1) -
        (Polynomial.X - Polynomial.C ((ℓ : ℚ) + 1)) * P =
      Polynomial.C ((ℓ : ℚ) + 2) * Polynomial.X * stirlingRatioPoly ℓ) :
    stirlingRatioPoly (ℓ + 1) = P := by
  refine stirlingRecOp_injective ℓ ?_
  rw [stirlingRecOp_stirlingRatioPoly hℓ, ← hP]
  rfl

end arxiv_1702_04090

end Papers
