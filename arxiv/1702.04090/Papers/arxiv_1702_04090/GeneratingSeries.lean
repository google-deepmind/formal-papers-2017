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

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_1702_04090.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Series, Bernoulli–Zeta Identities, Analytic Convergence, and Polynomial Evaluations

Bernoulli and Riemann zeta representations of the cosecant numbers, positivity and large-$k$
asymptotics, cosecant-squared identities, formal logarithmic sinc coefficients, linear polynomial
recurrence for the generalized cosecant polynomials, complex and real analytic generating series on
$|z| < \pi$ with divergence on $\|z\| \ge \pi$, partition-contribution sign parity, and explicit
evaluations up to $k = 15$ for Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta
Function* (`arXiv:1702.04090`, submitted 2017-02-14, updated 2018-08-09), under standard Lean
axioms.

## Main declarations

- `cosecantNumber_eq_bernoulli`, `cosecantNumber_eq_riemannZeta`, `cosecantNumber_real_eq_tsum`,
  `cosecantNumber_pos`, `tendsto_cosecantNumber_mul_pi_pow`: Bernoulli and Riemann zeta identities,
  strict positivity, and large-$k$ asymptotic $c_k \pi^{2k} \to 2$.
- `genCosecant_two_eq_sum_partitionMult`, `genCosecant_two_eq_sum_partitionMult_factorial`,
  `genCosecant_two_eq_cosecantNumber`: cosecant-squared partition and closed-form identities.
- `coeff_negLogSincEvenSeries_succ`, `coeff_negLogSincEvenSeries_complex_succ`,
  `genCosecantPoly_succ`: exact Bernoulli and zeta formulas for the coefficients of
  $-\log(\mathrm{sinc}(\sqrt{X}))$ and linear convolution recurrence for `genCosecantPoly`.
- `analyticNegLogSinc`, `hasSum_genCosecant_complex`, `hasSum_cosecantNumber_mul_zpow`,
  `hasSum_cosecantNumber_sinc`, `not_summable_cosecantNumber_of_pi_le_norm`,
  `not_summable_cosecantNumber_of_pi_le_abs`, `hasSum_genCosecant_real_rpow`,
  `hasSum_genCosecant_real_div_sin`: analytic generating series on $\|z\| < \pi$, real
  fractional-power expansions on $(0, \pi)$, and complex/real divergence on $\|z\| \ge \pi$.
- `partitionContribution`, `genCosecant_eq_sum_partitionContribution`,
  `partitionContribution_pos_of_even`, `partitionContribution_neg_of_odd`: sign parity of partition
  summands for $\rho > 0$.
- `genCosecant_six_eq_pochhammer_sum`, `genCosecant_six_eq_expanded`,
  `genCosecant_table2_zero`..`genCosecant_table2_fifteen`,
  `genCosecantPoly_six_coeff_two_ne_table2`, `genCosecant_seven_eq_falling_factorial`: Table 1,
  Table 2 ($0 \le k \le 15$), $k = 6$ discrepancy witness, and $k = 7$ falling-factorial identity.

## Source correspondence

Compiled manuscript `main.tex` (Sections 1–2):

- Section 1 (Eqs. (1), (3), (4), (5), lines 101, 119–123):
  `cosecantNumber_eq_bernoulli`, `cosecantNumber_eq_riemannZeta`, `cosecantNumber_real_eq_tsum`,
  `cosecantNumber_pos`, `tendsto_cosecantNumber_mul_pi_pow`, `analyticNegLogSinc`,
  `hasSum_genCosecant_complex`, `hasSum_cosecantNumber_mul_zpow`, `hasSum_cosecantNumber_sinc`,
  `not_summable_cosecantNumber_of_pi_le_norm`, `not_summable_cosecantNumber_of_pi_le_abs`,
  `hasSum_genCosecant_real_rpow`, `hasSum_genCosecant_real_div_sin`.
- Section 2 (Eqs. (7), (9), (10), lines 229–232, Table 1, Table 2, `Out[2]`):
  `genCosecant_two_eq_sum_partitionMult`, `genCosecant_two_eq_sum_partitionMult_factorial`,
  `genCosecant_two_eq_cosecantNumber`, `coeff_negLogSincEvenSeries_succ`,
  `coeff_negLogSincEvenSeries_complex_succ`, `genCosecantPoly_succ`, `partitionContribution`,
  `genCosecant_eq_sum_partitionContribution`, `partitionContribution_pos_of_even`,
  `partitionContribution_neg_of_odd`, `genCosecant_six_eq_pochhammer_sum`,
  `genCosecant_six_eq_expanded`, `genCosecant_table2_zero`..`genCosecant_table2_fifteen`,
  `genCosecantPoly_six_coeff_two_ne_table2`, `genCosecant_seven_eq_falling_factorial`.

## Formalization notes

- In Section 2, Table 2 ($k = 6$, line 253 of `main.tex`), the coefficient of $\rho^2$ inside
  $\frac{2}{9 \cdot 15!} (\dots)$ is printed as `3327594`, whereas the exact coefficient matching
  Eq. (10) (line 235) is `3327584` (`genCosecant_table2_six`,
  `genCosecantPoly_six_coeff_two_ne_table2`).
- In Section 2 (lines 229–232 of `main.tex`), the partition sign-alternation rule requires
  $\rho > 0$ so that $(\rho)_{N_k} > 0$ (`partitionContribution_pos_of_even`,
  `partitionContribution_neg_of_odd`).
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

open scoped PowerSeries ENNReal NNReal Topology
open PowerSeries (HasSubst coeff constantCoeff derivative)

/-! ### 1. Formal Hyperbolic–Trigonometric Bernoulli Identities -/
private noncomputable def sinhEvenPosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ 1 / ((2 * k + 1).factorial : ℚ)
private noncomputable def coshEvenPosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ 1 / ((2 * k).factorial : ℚ)
private noncomputable def cscEvenPosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ (2 - 2 ^ (2 * k)) * bernoulli (2 * k) / ((2 * k).factorial : ℚ)
private noncomputable def cotEvenPosSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ 2 ^ (2 * k) * bernoulli (2 * k) / ((2 * k).factorial : ℚ)
private noncomputable def cotEvenAltSeries : PowerSeries ℚ :=
  PowerSeries.rescale (-1 : ℚ) cotEvenPosSeries
private lemma rescale_neg_one_sinhEvenPosSeries :
    PowerSeries.rescale (-1 : ℚ) sinhEvenPosSeries = sincEvenSeries ℚ := by
  ext k; rw [PowerSeries.coeff_rescale, sinhEvenPosSeries, PowerSeries.coeff_mk,
    coeff_sincEvenSeries]; simp [div_eq_mul_inv]
private lemma rescale_neg_one_coshEvenPosSeries :
    PowerSeries.rescale (-1 : ℚ) coshEvenPosSeries = cosEvenSeries ℚ := by
  ext k; rw [PowerSeries.coeff_rescale, coshEvenPosSeries, PowerSeries.coeff_mk,
    coeff_cosEvenSeries]; simp [div_eq_mul_inv]
private lemma coeff_succ_two_X_mul (P : PowerSeries ℚ) (m : ℕ) :
    coeff (m + 1) ((2 : PowerSeries ℚ) * PowerSeries.X * P) = 2 * coeff m P := by
  have hm : (2 : PowerSeries ℚ) * PowerSeries.X * P =
      PowerSeries.X * (PowerSeries.C (2 : ℚ) * P) := by rw [map_ofNat]; ring
  rw [hm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
private lemma coeff_zero_two_X_mul (P : PowerSeries ℚ) :
    coeff 0 ((2 : PowerSeries ℚ) * PowerSeries.X * P) = 0 := by
  have hm : (2 : PowerSeries ℚ) * PowerSeries.X * P =
      PowerSeries.X * ((2 : PowerSeries ℚ) * P) := by ring
  rw [hm, PowerSeries.coeff_zero_X_mul]
private lemma two_X_mul_sinhSubstSq_eq_exp_sub :
    (2 : PowerSeries ℚ) * PowerSeries.X * sinhEvenPosSeries.subst (PowerSeries.X ^ 2) =
      PowerSeries.exp ℚ - PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n; cases n with
  | zero => rw [coeff_zero_two_X_mul, map_sub, PowerSeries.coeff_rescale]; simp
  | succ m =>
    rw [coeff_succ_two_X_mul, PowerSeries.coeff_subst_X_pow h2, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
        sinhEvenPosSeries, PowerSeries.coeff_mk, hodd, one_div]; ring
    · have hev : (-1 : ℚ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
      simp [show ¬(2 ∣ 2 * k + 1) by omega, hev]
private lemma two_mul_coshSubstSq_eq_exp_add :
    (2 : PowerSeries ℚ) * coshEvenPosSeries.subst (PowerSeries.X ^ 2) =
      PowerSeries.exp ℚ + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n
  have hmul : (2 : PowerSeries ℚ) * coshEvenPosSeries.subst (PowerSeries.X ^ 2) =
      PowerSeries.C (2 : ℚ) * coshEvenPosSeries.subst (PowerSeries.X ^ 2) := by rw [map_ofNat]
  rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_subst_X_pow h2, map_add,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hev : (-1 : ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
      coshEvenPosSeries, PowerSeries.coeff_mk, hev, one_div]; ring
  · have hodd : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    simp [show ¬(2 ∣ 2 * k + 1) by omega, hodd]
private lemma cscSubstSq_eq_bernoulli_diff :
    cscEvenPosSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      (2 : PowerSeries ℚ) * bernoulliPowerSeries ℚ -
        PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n
  have hmul : (2 : PowerSeries ℚ) * bernoulliPowerSeries ℚ =
      PowerSeries.C (2 : ℚ) * bernoulliPowerSeries ℚ := by rw [map_ofNat]
  rw [PowerSeries.coeff_subst_X_pow h2, map_sub, hmul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
      cscEvenPosSeries, PowerSeries.coeff_mk]; ring
  · simp only [show ¬(2 ∣ 2 * k + 1) by omega, ↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · rw [bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]; ring
private lemma cotSubstSq_eq_X_add_rescale_bernoulli :
    cotEvenPosSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext n
  rw [PowerSeries.coeff_subst_X_pow h2, map_add, PowerSeries.coeff_X, PowerSeries.coeff_rescale,
    bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2),
      cotEvenPosSeries, PowerSeries.coeff_mk, ite_eq_right (by omega : 2 * k ≠ 1)]; ring
  · simp only [show ¬(2 ∣ 2 * k + 1) by omega, ↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num [Nat.factorial]
    · rw [ite_eq_right (by omega : 2 * k + 1 ≠ 1),
        bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)]; ring
private lemma eq_of_two_X_mul_eq {F G : PowerSeries ℚ}
    (h : (2 : PowerSeries ℚ) * PowerSeries.X * F =
      (2 : PowerSeries ℚ) * PowerSeries.X * G) : F = G := by
  ext n; have hn := congrArg (coeff (n + 1)) h
  rw [coeff_succ_two_X_mul, coeff_succ_two_X_mul] at hn; linarith
private lemma eq_of_subst_X_sq_eq {F G : PowerSeries ℚ}
    (h : F.subst (PowerSeries.X ^ 2 : PowerSeries ℚ) =
      G.subst (PowerSeries.X ^ 2 : PowerSeries ℚ)) : F = G := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  ext k; simpa [PowerSeries.coeff_subst_X_pow h2, Nat.mul_div_right _ (by decide : 0 < 2)] using
    congrArg (coeff (2 * k)) h
private lemma rescale_two_bernoulli_mul_exp_sq :
    PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) * (PowerSeries.exp ℚ ^ 2 - 1) =
      (2 : PowerSeries ℚ) * PowerSeries.X := by
  have hE2 : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 := by
    simpa using (PowerSeries.exp_pow_eq_rescale_exp (2 : ℕ) (A := ℚ)).symm
  have hr := congrArg (PowerSeries.rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  rw [map_mul, map_sub, map_one, hE2, PowerSeries.rescale_X, map_ofNat] at hr; exact hr
private lemma cscEvenPosSeries_mul_sinhEvenPosSeries :
    cscEvenPosSeries * sinhEvenPosSeries = 1 := by
  have hX2 : HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) := HasSubst.X_pow (by decide)
  refine eq_of_subst_X_sq_eq ?_
  rw [PowerSeries.subst_mul hX2, PowerSeries.subst_one]
  refine eq_of_two_X_mul_eq ?_
  have hmul : (2 : PowerSeries ℚ) * PowerSeries.X *
      (cscEvenPosSeries.subst (PowerSeries.X ^ 2) * sinhEvenPosSeries.subst (PowerSeries.X ^ 2)) =
      cscEvenPosSeries.subst (PowerSeries.X ^ 2) *
        ((2 : PowerSeries ℚ) * PowerSeries.X * sinhEvenPosSeries.subst (PowerSeries.X ^ 2)) := by
    ring
  rw [hmul, cscSubstSq_eq_bernoulli_diff, two_X_mul_sinhSubstSq_eq_exp_sub]
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  let Em : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) E
  have hE_Em : E * Em = 1 := PowerSeries.exp_mul_exp_neg_eq_one
  have hdiff : E - Em = (E ^ 2 - 1) * Em := by
    linear_combination -E * hE_Em
  change ((2 : PowerSeries ℚ) * bernoulliPowerSeries ℚ -
      PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) * (E - Em) =
      (2 : PowerSeries ℚ) * PowerSeries.X * 1
  rw [hdiff]
  linear_combination
    2 * (E + 1) * Em * bernoulliPowerSeries_mul_exp_sub_one ℚ -
      Em * rescale_two_bernoulli_mul_exp_sq + 2 * PowerSeries.X * hE_Em
private lemma cotEvenPosSeries_mul_sinhEvenPosSeries :
    cotEvenPosSeries * sinhEvenPosSeries = coshEvenPosSeries := by
  have hX2 : HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) := HasSubst.X_pow (by decide)
  refine eq_of_subst_X_sq_eq ?_
  rw [PowerSeries.subst_mul hX2]
  refine eq_of_two_X_mul_eq ?_
  have hmul : (2 : PowerSeries ℚ) * PowerSeries.X *
      (cotEvenPosSeries.subst (PowerSeries.X ^ 2) * sinhEvenPosSeries.subst (PowerSeries.X ^ 2)) =
      cotEvenPosSeries.subst (PowerSeries.X ^ 2) *
        ((2 : PowerSeries ℚ) * PowerSeries.X * sinhEvenPosSeries.subst (PowerSeries.X ^ 2)) := by
    ring
  have hrhs : (2 : PowerSeries ℚ) * PowerSeries.X * coshEvenPosSeries.subst (PowerSeries.X ^ 2) =
      PowerSeries.X * ((2 : PowerSeries ℚ) * coshEvenPosSeries.subst (PowerSeries.X ^ 2)) := by
    ring
  rw [hmul, hrhs, cotSubstSq_eq_X_add_rescale_bernoulli, two_X_mul_sinhSubstSq_eq_exp_sub,
    two_mul_coshSubstSq_eq_exp_add]
  let E : PowerSeries ℚ := PowerSeries.exp ℚ
  let Em : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) E
  have hE_Em : E * Em = 1 := PowerSeries.exp_mul_exp_neg_eq_one
  have hdiff : E - Em = (E ^ 2 - 1) * Em := by linear_combination -E * hE_Em
  change (PowerSeries.X + PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ)) * (E - Em) =
      PowerSeries.X * (E + Em)
  rw [hdiff]
  linear_combination Em * rescale_two_bernoulli_mul_exp_sq + PowerSeries.X * E * hE_Em
private lemma cotEvenAltSeries_mul_sincEvenSeries :
    cotEvenAltSeries * sincEvenSeries ℚ = cosEvenSeries ℚ := by
  have h := congrArg (PowerSeries.rescale (-1 : ℚ)) cotEvenPosSeries_mul_sinhEvenPosSeries
  rwa [map_mul, rescale_neg_one_sinhEvenPosSeries, rescale_neg_one_coshEvenPosSeries] at h

/-! ### 2. Bernoulli and Riemann Zeta Formulas, Positivity, and Asymptotics -/

/-- Bernoulli-number formula for the cosecant numbers:
$$c_k = \frac{(-1)^{k + 1}}{(2k)!}\, (2^{2k} - 2)\, B_{2k}.$$ -/
theorem cosecantNumber_eq_bernoulli (k : ℕ) :
    cosecantNumber k =
      (-1 : ℚ) ^ (k + 1) / ((2 * k).factorial : ℚ) * (2 ^ (2 * k) - 2) * bernoulli (2 * k) := by
  have hmul : PowerSeries.rescale (-1 : ℚ) cscEvenPosSeries * sincEvenSeries ℚ = 1 := by
    have h := congrArg (PowerSeries.rescale (-1 : ℚ)) cscEvenPosSeries_mul_sinhEvenPosSeries
    rwa [map_mul, map_one, rescale_neg_one_sinhEvenPosSeries] at h
  have hser : genCosecantSeries (1 : ℚ) = PowerSeries.rescale (-1 : ℚ) cscEvenPosSeries := by
    linear_combination
      -genCosecantSeries (1 : ℚ) * hmul + PowerSeries.rescale (-1 : ℚ) cscEvenPosSeries *
          sincEvenSeries_mul_genCosecantSeries_one (R := ℚ)
  have hk := congrArg (coeff k) hser
  rw [coeff_genCosecantSeries, ← cosecantNumber_def, PowerSeries.coeff_rescale,
    cscEvenPosSeries, PowerSeries.coeff_mk] at hk
  rw [hk, pow_succ (-1 : ℚ)]; ring

/-- Riemann zeta formula for the cosecant numbers for all $k \ge 0$:
$$c_k = 2 \bigl(1 - 2^{1 - 2k}\bigr) \frac{\zeta(2k)}{\pi^{2k}}.$$ -/
theorem cosecantNumber_eq_riemannZeta (k : ℕ) :
    ((cosecantNumber k : ℚ) : ℂ) =
      2 * (1 - (2 : ℂ) ^ (1 - 2 * (k : ℤ))) * (riemannZeta (2 * k) / (Real.pi : ℂ) ^ (2 * k)) := by
  have hpi : (Real.pi : ℂ) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hzeta : riemannZeta (2 * (k : ℂ)) / (Real.pi : ℂ) ^ (2 * k) =
      (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) * (bernoulli (2 * k) : ℂ) /
        ((2 * k).factorial : ℂ) := by rw [riemannZeta_two_mul_nat']; field_simp [hpi]
  have hzpow : 2 * (1 - (2 : ℂ) ^ (1 - 2 * (k : ℤ))) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) =
      (2 : ℂ) ^ (2 * k) - 2 := by
    have hprod : (2 : ℂ) ^ (1 - 2 * (k : ℤ)) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) = 1 := by
      rw [← zpow_add₀ (two_ne_zero' ℂ), show (1 - 2 * (k : ℤ)) + (2 * (k : ℤ) - 1) = 0 by ring,
        zpow_zero]
    have h2k : (2 : ℂ) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) = (2 : ℂ) ^ (2 * k) := by
      rw [← zpow_one_add₀ (two_ne_zero' ℂ),
        show 1 + (2 * (k : ℤ) - 1) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    linear_combination -2 * hprod + h2k
  rw [hzeta, cosecantNumber_eq_bernoulli]; push_cast
  linear_combination
    -((-1 : ℂ) ^ (k + 1) * (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) * hzpow
private lemma hasSum_inv_succ_pow_two_mul {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 * k)))
      ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hk)
  have h0 : ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ (2 * k) = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), div_zero]
  rw [h0, sub_zero] at hz; exact hz.congr_fun fun _ ↦ by push_cast; rfl
private lemma riemannZeta_two_mul_eq_ofReal_tsum {k : ℕ} (hk : k ≠ 0) :
    riemannZeta (2 * (k : ℂ)) = ((∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * k)) : ℝ) : ℂ) := by
  rw [(hasSum_inv_succ_pow_two_mul hk).tsum_eq, riemannZeta_two_mul_nat hk]; push_cast; rfl

/-- Real Dirichlet-series formula for $c_k$ for all $1 \le k$:
$$c_k = 2 \bigl(1 - 2^{1 - 2k}\bigr) \frac{\sum_{n=0}^{\infty} (n + 1)^{-2k}}{\pi^{2k}}.$$ -/
theorem cosecantNumber_real_eq_tsum {k : ℕ} (hk : 1 ≤ k) :
    (cosecantNumber k : ℝ) = 2 * (1 - (2 : ℝ) ^ (1 - 2 * (k : ℤ))) *
        ((∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * k))) / Real.pi ^ (2 * k)) := by
  refine Complex.ofReal_inj.mp ?_
  have hc := cosecantNumber_eq_riemannZeta k
  rw [riemannZeta_two_mul_eq_ofReal_tsum (by omega : k ≠ 0)] at hc; push_cast at hc ⊢; exact hc

/-- Every classical cosecant number $c_k$ is strictly positive. -/
theorem cosecantNumber_pos (k : ℕ) : 0 < cosecantNumber k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [← Rat.cast_pos (K := ℝ), cosecantNumber_real_eq_tsum (Nat.one_le_iff_ne_zero.mpr hk0)]
    have hfac : 0 < 1 - (2 : ℝ) ^ (1 - 2 * (k : ℤ)) :=
      sub_pos.mpr (zpow_lt_one_of_neg₀ one_lt_two (by omega))
    have hsum_ge : 1 ≤ ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * k)) := by
      simpa using (hasSum_inv_succ_pow_two_mul hk0).summable.le_tsum 0 (fun _ _ ↦ by positivity)
    have hpi : 0 < Real.pi ^ (2 * k) := pow_pos Real.pi_pos _; positivity

/-- Large-$k$ asymptotic of the cosecant numbers: $\lim_{k \to \infty} c_k \pi^{2k} = 2$. -/
theorem tendsto_cosecantNumber_mul_pi_pow :
    Filter.Tendsto (fun k : ℕ ↦ (cosecantNumber k : ℝ) * Real.pi ^ (2 * k))
      Filter.atTop (nhds 2) := by
  have hq0 : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hzeta_lim :
      Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * k)))
        Filter.atTop (nhds 1) := by
    have hsum2 : Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) ^ 2)) := by
      have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_inv_succ_pow_two_mul one_ne_zero)
      exact hs.summable.congr fun n ↦ by push_cast; ring_nf
    let C : ℝ := ∑' n : ℕ, 1 / ((n + 2 : ℝ) ^ 2)
    have hupper : Filter.Tendsto (fun k : ℕ ↦ 1 + C * (1 / 4 : ℝ) ^ (k - 1))
        Filter.atTop (nhds 1) := by
      have hp_sub : Filter.Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k - 1)) Filter.atTop (nhds 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mp (by simpa using hq0)
      simpa using tendsto_const_nhds.add (hp_sub.const_mul C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      simpa using (hasSum_inv_succ_pow_two_mul (by omega : k ≠ 0)).summable.le_tsum 0
        (fun _ _ ↦ by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hs1 := (hasSum_inv_succ_pow_two_mul (by omega : k ≠ 0)).summable
      rw [hs1.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, one_pow, div_one]
      have hterm : ∀ n : ℕ, 1 / ((↑(n + 1) + 1 : ℝ) ^ (2 * k)) ≤
            (1 / 4 : ℝ) ^ (k - 1) * (1 / ((n + 2 : ℝ) ^ 2)) := fun n ↦ by
        have hn2 : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h4 : (4 : ℝ) ^ (k - 1) ≤ ((n + 2 : ℝ) ^ 2) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) (k - 1)
        have hpow_eq : (n + 2 : ℝ) ^ (2 * k) = ((n + 2 : ℝ) ^ 2) ^ (k - 1) * (n + 2 : ℝ) ^ 2 := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [show (↑(n + 1) + 1 : ℝ) = (n + 2 : ℝ) by push_cast; ring, hpow_eq, one_div_pow,
          one_div ((4 : ℝ) ^ (k - 1)), one_div (((n + 2 : ℝ) ^ 2) ^ (k - 1) * _), mul_inv_rev,
          mul_comm (((n + 2 : ℝ) ^ 2)⁻¹), ← one_div ((n + 2 : ℝ) ^ 2)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h4) (by positivity)
      have htsum_le := ((summable_nat_add_iff 1).mpr hs1).tsum_le_tsum hterm (hsum2.mul_left _)
      rw [tsum_mul_left] at htsum_le
      linarith [show (1 / 4 : ℝ) ^ (k - 1) * C = C * (1 / 4 : ℝ) ^ (k - 1) by ring]
  have hfac_lim :
      Filter.Tendsto (fun k : ℕ ↦ 2 * (1 - (2 : ℝ) ^ (1 - 2 * (k : ℤ))))
        Filter.atTop (nhds 2) := by
    have hp : Filter.Tendsto (fun k : ℕ ↦ 2 * (1 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      simpa using hq0.const_mul 2
    have heq : ∀ k : ℕ, (2 : ℝ) ^ (1 - 2 * (k : ℤ)) = 2 * (1 / 4 : ℝ) ^ k := fun k ↦ by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one,
        show -(2 * (k : ℤ)) = (-2 : ℤ) * (k : ℤ) by ring, zpow_mul, zpow_natCast]; norm_num
    simp_rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul 2
  have hprod := hfac_lim.mul hzeta_lim; rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hpi : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  rw [cosecantNumber_real_eq_tsum hk]; field_simp [hpi]

/-! ### 3. Cosecant-Squared Numbers ($\rho = 2$) -/

/-- Partition-multiplicity representation of the cosecant-squared numbers $c_{2, k}$ with
rising Pochhammer factor $(2)_{N_k}$. -/
theorem genCosecant_two_eq_sum_partitionMult (k : ℕ) :
    genCosecant (2 : ℚ) k = (-1 : ℚ) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : ℚ) ^ partitionLength m * (ascPochhammer ℚ (partitionLength m)).eval 2 *
          ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i *
            (1 / ((m i).factorial : ℚ)) := by
  simpa using genCosecant_eq_sum_partitionMult (2 : ℚ) k
private lemma ascPochhammer_eval_two_eq_succ_mul_factorial (n : ℕ) :
    (ascPochhammer ℚ n).eval 2 = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]; push_cast; ring

/-- Partition-multiplicity representation of the cosecant-squared numbers $c_{2, k}$ with
$(2)_{N_k} = (N_k + 1)\, N_k!$. -/
theorem genCosecant_two_eq_sum_partitionMult_factorial (k : ℕ) :
    genCosecant (2 : ℚ) k = (-1 : ℚ) ^ k * ∑ m ∈ partitionMultFinset k,
        (-1 : ℚ) ^ partitionLength m *
          (((partitionLength m + 1 : ℕ) : ℚ) * ((partitionLength m).factorial : ℚ)) *
          ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℚ)) ^ m i *
            (1 / ((m i).factorial : ℚ)) := by
  rw [genCosecant_two_eq_sum_partitionMult]; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ascPochhammer_eval_two_eq_succ_mul_factorial]
private lemma two_X_mul_derivative_sincEvenSeries :
    (2 : PowerSeries ℚ) * PowerSeries.X * derivative (sincEvenSeries ℚ) +
      sincEvenSeries ℚ = cosEvenSeries ℚ := by
  ext k; cases k with
  | zero =>
    rw [map_add, coeff_zero_two_X_mul, zero_add, coeff_sincEvenSeries, coeff_cosEvenSeries]; simp
  | succ m =>
    rw [map_add, coeff_succ_two_X_mul, PowerSeries.coeff_derivative, coeff_sincEvenSeries,
      coeff_cosEvenSeries]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : ((2 * (m + 1) + 1).factorial : ℚ) =
        ((2 * (m + 1) + 1 : ℕ) : ℚ) * ((2 * (m + 1)).factorial : ℚ) :=
      mod_cast Nat.factorial_succ (2 * (m + 1))
    have hne1 : ((2 * (m + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hne2 : ((2 * (m + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]; push_cast; field_simp
private lemma two_mul_derivative_cosEvenSeries :
    (2 : PowerSeries ℚ) * derivative (cosEvenSeries ℚ) = -sincEvenSeries ℚ := by
  ext m
  have hm : (2 : PowerSeries ℚ) * derivative (cosEvenSeries ℚ) =
      PowerSeries.C (2 : ℚ) * derivative (cosEvenSeries ℚ) := by rw [map_ofNat]
  rw [hm, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative, map_neg, coeff_cosEvenSeries,
    coeff_sincEvenSeries]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ (2 * m + 1),
    pow_succ (-1 : ℚ)]
  have hne1 : ((2 * m + 1 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast; field_simp; ring
private lemma cosEvenSeries_sq_add_X_mul_sincEvenSeries_sq :
    cosEvenSeries ℚ ^ 2 + PowerSeries.X * sincEvenSeries ℚ ^ 2 = 1 := by
  have : HasUniqueDiv ℚ := .of_module_rat ℚ
  refine PowerSeries.derivative.ext ?_ (by simp)
  rw [map_add, PowerSeries.derivative_one, PowerSeries.derivative_pow,
    Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_pow]
  simp only [smul_eq_mul, Nat.cast_ofNat, mul_one]
  linear_combination
    cosEvenSeries ℚ * two_mul_derivative_cosEvenSeries +
      sincEvenSeries ℚ * two_X_mul_derivative_sincEvenSeries
private lemma genCosecantSeries_two_eq_cot_sub_deriv :
    genCosecantSeries (2 : ℚ) =
      cotEvenAltSeries - (2 : PowerSeries ℚ) * PowerSeries.X * derivative cotEvenAltSeries := by
  let S : PowerSeries ℚ := sincEvenSeries ℚ
  let C_s : PowerSeries ℚ := cosEvenSeries ℚ
  let G₁ : PowerSeries ℚ := genCosecantSeries (1 : ℚ)
  have hSG1 : S * G₁ = 1 := sincEvenSeries_mul_genCosecantSeries_one
  have hcot : cotEvenAltSeries * S = C_s := cotEvenAltSeries_mul_sincEvenSeries
  have hdiff : cotEvenAltSeries * derivative S + S * derivative cotEvenAltSeries =
      derivative C_s := by
    have h := congrArg derivative hcot
    rwa [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have hS2_eq : (cotEvenAltSeries - (2 : PowerSeries ℚ) * PowerSeries.X *
      derivative cotEvenAltSeries) * S ^ 2 = 1 := by
    linear_combination
      -(2 : PowerSeries ℚ) * PowerSeries.X * S * hdiff +
        cotEvenAltSeries * S * two_X_mul_derivative_sincEvenSeries -
        PowerSeries.X * S * two_mul_derivative_cosEvenSeries +
        C_s * hcot + cosEvenSeries_sq_add_X_mul_sincEvenSeries_sq
  have hG2 : genCosecantSeries (2 : ℚ) = G₁ ^ 2 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, genCosecantSeries_add, sq]
  have hSG2 : S ^ 2 * G₁ ^ 2 = 1 := by rw [← mul_pow, hSG1, one_pow]
  rw [hG2]
  linear_combination
    -G₁ ^ 2 * hS2_eq +
      (cotEvenAltSeries - (2 : PowerSeries ℚ) * PowerSeries.X * derivative cotEvenAltSeries) * hSG2

/-- Closed-form relation between the cosecant-squared numbers $c_{2, k}$ and $c_k$ for all
$k \ge 0$:
$$c_{2, k} = \frac{2k - 1}{1 - 2^{1 - 2k}}\, c_k.$$ -/
theorem genCosecant_two_eq_cosecantNumber (k : ℕ) :
    genCosecant (2 : ℚ) k =
      ((2 * (k : ℚ) - 1) / (1 - (2 : ℚ) ^ (1 - 2 * (k : ℤ)))) * cosecantNumber k := by
  have hk := congrArg (coeff k) genCosecantSeries_two_eq_cot_sub_deriv
  have hderiv_coeff : coeff k ((2 : PowerSeries ℚ) * PowerSeries.X * derivative cotEvenAltSeries) =
      2 * (k : ℚ) * coeff k cotEvenAltSeries := by
    cases k with
    | zero => rw [coeff_zero_two_X_mul]; simp
    | succ m => rw [coeff_succ_two_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  rw [coeff_genCosecantSeries, map_sub, hderiv_coeff] at hk
  have hcot_k : coeff k cotEvenAltSeries =
      (-1 : ℚ) ^ k * 2 ^ (2 * k) * bernoulli (2 * k) / ((2 * k).factorial : ℚ) := by
    rw [cotEvenAltSeries, PowerSeries.coeff_rescale, cotEvenPosSeries, PowerSeries.coeff_mk]; ring
  rw [hk, hcot_k, cosecantNumber_eq_bernoulli]
  have hden : 1 - (2 : ℚ) ^ (1 - 2 * (k : ℤ)) = (2 ^ (2 * k) - 2) / 2 ^ (2 * k) := by
    have hz : (2 : ℚ) ^ (1 - 2 * (k : ℤ)) = 2 / 2 ^ (2 * k) := by
      rw [sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_one, zpow_neg,
        show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]; ring
    rw [hz]; field_simp [pow_ne_zero (2 * k) (two_ne_zero' ℚ)]
  have hnum_ne : (2 : ℚ) ^ (2 * k) - 2 ≠ 0 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · linarith [lt_of_lt_of_le (by norm_num : (2 : ℚ) < 2 ^ 2)
        (pow_le_pow_right₀ (by norm_num) (by omega : 2 ≤ 2 * k))]
  have h2pow_ne : (2 : ℚ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac_ne : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hden, pow_succ (-1 : ℚ)]; field_simp [hnum_ne, h2pow_ne, hfac_ne]; ring

/-! ### 4. Logarithmic Sinc Coefficients and Polynomial Recurrence -/
private lemma sincEvenSeries_mul_derivative_negLogSincEvenSeries :
    sincEvenSeries ℚ * derivative (negLogSincEvenSeries ℚ) = -derivative (sincEvenSeries ℚ) := by
  let S : PowerSeries ℚ := sincEvenSeries ℚ
  have hsub : HasSubst (S - 1) := HasSubst.of_constantCoeff_zero' (by simp [S])
  have hlog_inv : ((derivative (PowerSeries.log ℚ)).subst (S - 1)) * S = 1 := by
    have h1 : S = (1 + PowerSeries.X : PowerSeries ℚ).subst (S - 1) := by
      rw [PowerSeries.subst_add hsub, PowerSeries.subst_one, PowerSeries.subst_X hsub]; ring
    calc
      ((derivative (PowerSeries.log ℚ)).subst (S - 1)) * S
        = ((derivative (PowerSeries.log ℚ)).subst (S - 1)) *
            ((1 + PowerSeries.X : PowerSeries ℚ).subst (S - 1)) := by rw [← h1]
      _ = 1 := by
        rw [← PowerSeries.subst_mul hsub, PowerSeries.derivative_log_mul_one_add_X,
          PowerSeries.subst_one]
  rw [negLogSincEvenSeries_def, map_neg, PowerSeries.derivative_subst hsub, map_sub,
    PowerSeries.derivative_one, sub_zero]
  change S * -((derivative (PowerSeries.log ℚ)).subst (S - 1) * derivative S) = -derivative S
  linear_combination -derivative S * hlog_inv

/-- Exact rational Bernoulli formula for the $(m + 1)$-st coefficient of
`negLogSincEvenSeries ℚ`:
$$[X^{m+1}]\bigl(-\log(\mathrm{sinc}(\sqrt{X}))\bigr)
  = \frac{(-1)^m 2^{2m + 1} B_{2(m + 1)}}{(m + 1)\,(2(m + 1))!}.$$ -/
theorem coeff_negLogSincEvenSeries_succ (m : ℕ) :
    PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℚ) =
      (-1 : ℚ) ^ m * 2 ^ (2 * m + 1) * bernoulli (2 * (m + 1)) /
        (((m + 1 : ℕ) : ℚ) * ((2 * (m + 1)).factorial : ℚ)) := by
  have h2X : (2 : PowerSeries ℚ) * PowerSeries.X * derivative (negLogSincEvenSeries ℚ) =
      1 - cotEvenAltSeries := by
    have hmul : sincEvenSeries ℚ *
        ((2 : PowerSeries ℚ) * PowerSeries.X * derivative (negLogSincEvenSeries ℚ)) =
        sincEvenSeries ℚ * (1 - cotEvenAltSeries) := by
      linear_combination
        (2 : PowerSeries ℚ) * PowerSeries.X * sincEvenSeries_mul_derivative_negLogSincEvenSeries -
          two_X_mul_derivative_sincEvenSeries + cotEvenAltSeries_mul_sincEvenSeries
    linear_combination
      genCosecantSeries (1 : ℚ) * hmul -
        ((2 : PowerSeries ℚ) * PowerSeries.X * derivative (negLogSincEvenSeries ℚ) -
          (1 - cotEvenAltSeries)) * sincEvenSeries_mul_genCosecantSeries_one (R := ℚ)
  have hc := congrArg (coeff (m + 1)) h2X
  rw [coeff_succ_two_X_mul, PowerSeries.coeff_derivative, map_sub, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero m), zero_sub, cotEvenAltSeries, PowerSeries.coeff_rescale,
    cotEvenPosSeries, PowerSeries.coeff_mk] at hc
  have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac_ne : ((2 * (m + 1)).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (2 : ℚ) ^ (2 * (m + 1)) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, mul_comm]
  rw [pow_succ (-1 : ℚ), hpow] at hc; field_simp [hm_ne, hfac_ne] at hc ⊢
  push_cast at hc ⊢; linear_combination hc

/-- Complex Riemann zeta representation of the $(m + 1)$-st coefficient of
`negLogSincEvenSeries ℚ`:
$$[X^{m+1}]\bigl(-\log(\mathrm{sinc}(\sqrt{X}))\bigr)
  = \frac{\zeta(2(m + 1))}{(m + 1)\,\pi^{2(m + 1)}}.$$ -/
theorem coeff_negLogSincEvenSeries_complex_succ (m : ℕ) :
    ((PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℚ) : ℚ) : ℂ) =
      riemannZeta (2 * (m + 1)) / (((m + 1 : ℕ) : ℂ) * (Real.pi : ℂ) ^ (2 * (m + 1))) := by
  have hzeta := riemannZeta_two_mul_nat (Nat.succ_ne_zero m)
  have hpi : (Real.pi : ℂ) ^ (2 * (m + 1)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hfac_ne : ((2 * (m + 1)).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcast_arg : riemannZeta (2 * (m + 1)) = riemannZeta (2 * ((m + 1 : ℕ) : ℂ)) := by
    push_cast; rfl
  rw [hcast_arg, hzeta, coeff_negLogSincEvenSeries_succ]
  rw [show (-1 : ℂ) ^ (m + 1 + 1) = (-1 : ℂ) ^ m by rw [pow_add (-1 : ℂ) m 2]; norm_num,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  push_cast; field_simp [hpi, hm_ne, hfac_ne]
private lemma eval_genCosecantPoly_succ_rat (k : ℕ) (q : ℚ) :
    ((k + 1 : ℕ) : ℚ) * (genCosecantPoly (k + 1)).eval q = q * ∑ j ∈ Finset.range (k + 1),
        ((j + 1 : ℕ) : ℚ) * PowerSeries.coeff (j + 1) (negLogSincEvenSeries ℚ) *
          (genCosecantPoly (k - j)).eval q := by
  let U : PowerSeries ℚ := PowerSeries.C q * negLogSincEvenSeries ℚ
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have hd : derivative (genCosecantSeries q) =
      PowerSeries.C q * (derivative (negLogSincEvenSeries ℚ) * genCosecantSeries q) := by
    conv_lhs => rw [genCosecantSeries_eq_subst_exp]
    rw [PowerSeries.derivative_subst hU, PowerSeries.derivative_exp,
      ← genCosecantSeries_eq_subst_exp]
    have hdU : derivative U = PowerSeries.C q * derivative (negLogSincEvenSeries ℚ) := by
      dsimp [U]
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul]
    rw [hdU]; ring
  have hk := congrArg (coeff k) hd
  rw [PowerSeries.coeff_derivative, coeff_genCosecantSeries, genCosecant_rat,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hk
  simp_rw [coeff_genCosecantSeries, PowerSeries.coeff_derivative, genCosecant_rat] at hk
  push_cast at hk ⊢
  rw [mul_comm ((k : ℚ) + 1), hk]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma rat_poly_eq_of_eval (p₁ p₂ : Polynomial ℚ)
    (h : ∀ q : ℚ, p₁.eval q = p₂.eval q) : p₁ = p₂ :=
  Polynomial.eq_of_infinite_eval_eq p₁ p₂ (by simpa [h] using Set.infinite_univ)

/-- Linear convolution recurrence for the generalized cosecant polynomials in $\mathbb{Q}[X]$:
$$(k + 1)\, c_{X, k + 1} = X \sum_{j=0}^{k} (j + 1)\,
  [T^{j+1}]\bigl(-\log(\mathrm{sinc}(\sqrt{T}))\bigr)\, c_{X, k - j}.$$ -/
theorem genCosecantPoly_succ (k : ℕ) :
    ((k + 1 : ℕ) : Polynomial ℚ) * genCosecantPoly (k + 1) =
      Polynomial.X * ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (((j + 1 : ℕ) : ℚ) * PowerSeries.coeff (j + 1) (negLogSincEvenSeries ℚ)) *
          genCosecantPoly (k - j) := by
  refine rat_poly_eq_of_eval _ _ fun q ↦ ?_
  have haeval : ∀ P : Polynomial ℚ, P.eval q = Polynomial.aeval q P := fun P ↦ by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [Polynomial.eval_mul, Polynomial.eval_natCast, eval_genCosecantPoly_succ_rat k q,
    haeval (Polynomial.X * _), map_mul, Polynomial.aeval_X, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← haeval, mul_assoc]

/-! ### 5. Analytic Generating Series on $\|z\| < \pi$ and Divergence on $|x| \ge \pi$ -/

/-- Complex analytic log-sinc series
$\sum_{m=0}^{\infty} [X^m]\bigl(-\log(\mathrm{sinc}(\sqrt{X}))\bigr)\, z^{2m}$, converging to
$\log(z / \sin z)$ on the open disk $\|z\| < \pi$. -/
noncomputable def analyticNegLogSinc (z : ℂ) : ℂ :=
  ∑' m : ℕ, PowerSeries.coeff m (negLogSincEvenSeries ℂ) * z ^ (2 * m)

/-- Definitional unfolding of `analyticNegLogSinc`. -/
theorem analyticNegLogSinc_def (z : ℂ) :
    analyticNegLogSinc z =
      ∑' m : ℕ, PowerSeries.coeff m (negLogSincEvenSeries ℂ) * z ^ (2 * m) := rfl

/-- At the origin $z = 0$, `analyticNegLogSinc 0 = 0`. -/
@[simp]
theorem analyticNegLogSinc_zero : analyticNegLogSinc 0 = 0 := by
  rw [analyticNegLogSinc_def]
  have h0 : ∀ m : ℕ, PowerSeries.coeff m (negLogSincEvenSeries ℂ) * (0 : ℂ) ^ (2 * m) = 0 := by
    intro m; cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_negLogSincEvenSeries, zero_mul]
    | succ m => simp
  simp_rw [h0, tsum_zero]
private noncomputable def evenNegLogSinc (w : ℂ) : ℂ :=
  ∑' m : ℕ, PowerSeries.coeff m (negLogSincEvenSeries ℂ) * w ^ m
private lemma analyticNegLogSinc_eq_even (z : ℂ) :
    analyticNegLogSinc z = evenNegLogSinc (z ^ 2) := by
  rw [analyticNegLogSinc_def, evenNegLogSinc]; congr 1; ext m; rw [← pow_mul]
private lemma coeff_negLogSincEvenSeries_complex_eq_ofReal (m : ℕ) :
    PowerSeries.coeff m (negLogSincEvenSeries ℂ) =
      ((PowerSeries.coeff m (negLogSincEvenSeries ℝ) : ℝ) : ℂ) := by
  rw [← map_negLogSincEvenSeries Complex.ofRealHom, PowerSeries.coeff_map]; rfl
private lemma coeff_negLogSincEvenSeries_real_succ (m : ℕ) :
    PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℝ) =
      (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * (m + 1)))) /
        (((m + 1 : ℕ) : ℝ) * Real.pi ^ (2 * (m + 1))) := by
  refine Complex.ofReal_inj.mp ?_
  have hc := coeff_negLogSincEvenSeries_complex_succ m
  have hq : ((PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℚ) : ℚ) : ℂ) =
      ((PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℝ) : ℝ) : ℂ) := by
    rw [← coeff_negLogSincEvenSeries_complex_eq_ofReal,
      ← map_negLogSincEvenSeries (algebraMap ℚ ℂ), PowerSeries.coeff_map, eq_ratCast]
  have hz : riemannZeta (2 * (m + 1)) =
      ((∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * (m + 1))) : ℝ) : ℂ) := by
    have h1 := riemannZeta_two_mul_eq_ofReal_tsum (k := m + 1) (Nat.succ_ne_zero m)
    push_cast at h1 ⊢; exact h1
  rw [hq, hz] at hc; push_cast at hc ⊢; exact hc
private lemma norm_coeff_negLogSincEvenSeries_mul_pi_sq_pow_le (m : ℕ) :
    ‖PowerSeries.coeff m (negLogSincEvenSeries ℂ)‖ * (Real.pi ^ 2) ^ m ≤ Real.pi ^ 2 / 6 := by
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_negLogSincEvenSeries, norm_zero,
      zero_mul]; positivity
  | succ m =>
    have hnonneg : 0 ≤ PowerSeries.coeff (m + 1) (negLogSincEvenSeries ℝ) := by
      rw [coeff_negLogSincEvenSeries_real_succ]
      exact div_nonneg (tsum_nonneg fun _ ↦ by positivity)
        (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) (pow_pos Real.pi_pos _)).le
    rw [coeff_negLogSincEvenSeries_complex_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg hnonneg, coeff_negLogSincEvenSeries_real_succ, ← pow_mul]
    have hpi : Real.pi ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
    have hmul : (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * (m + 1)))) /
        (((m + 1 : ℕ) : ℝ) * Real.pi ^ (2 * (m + 1))) * Real.pi ^ (2 * (m + 1)) =
        (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * (m + 1)))) / ((m + 1 : ℕ) : ℝ) := by field_simp [hpi]
    rw [hmul]
    have hle_zeta2 : (∑' n : ℕ, 1 / ((n + 1 : ℝ) ^ (2 * (m + 1)))) ≤ Real.pi ^ 2 / 6 := by
      have hs_m := (hasSum_inv_succ_pow_two_mul (Nat.succ_ne_zero m)).summable
      have hs_1 := hasSum_inv_succ_pow_two_mul one_ne_zero
      have h1_val : (-1 : ℝ) ^ (1 + 1) * (2 : ℝ) ^ (2 * 1 - 1) * Real.pi ^ (2 * 1) *
          (bernoulli (2 * 1) : ℝ) / ((2 * 1).factorial : ℝ) = Real.pi ^ 2 / 6 := by
        norm_num [Nat.factorial, bernoulli_two]; ring
      rw [h1_val] at hs_1; rw [← hs_1.tsum_eq]
      refine hs_m.tsum_le_tsum (fun n ↦ ?_) hs_1.summable
      rw [one_div, one_div]; exact inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact le_trans (div_le_div_of_nonneg_left (tsum_nonneg fun _ ↦ by positivity) zero_lt_one hm1)
      (by linarith)
private lemma hasFPowerSeriesOnBall_evenNegLogSinc :
    HasFPowerSeriesOnBall evenNegLogSinc
      (FormalMultilinearSeries.ofScalars ℂ
        (fun m ↦ PowerSeries.coeff m (negLogSincEvenSeries ℂ)))
      0 (ENNReal.ofReal (Real.pi ^ 2)) := by
  let c : ℕ → ℂ := fun m ↦ PowerSeries.coeff m (negLogSincEvenSeries ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let rNN : ℝ≥0 := ⟨Real.pi ^ 2, sq_nonneg _⟩
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (Real.pi ^ 2 / 6) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact norm_coeff_negLogSincEvenSeries_mul_pi_sq_pow_le m
  have hr_eq : ENNReal.ofReal (Real.pi ^ 2) = (rNN : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
  have hr_pos : 0 < ENNReal.ofReal (Real.pi ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos Real.pi_pos)
  have hp_ball := (p.hasFPowerSeriesOnBall (hr_pos.trans_le (hr_eq ▸ hrad))).mono hr_pos
    (hr_eq ▸ hrad)
  refine hp_ball.congr fun w _ ↦ ?_
  rw [FormalMultilinearSeries.sum, evenNegLogSinc]; congr 1; ext m; simp [p, c, mul_comm]

/-- `analyticNegLogSinc` is complex differentiable on the open disk `Metric.ball 0 Real.pi`. -/
theorem differentiableOn_analyticNegLogSinc :
    DifferentiableOn ℂ analyticNegLogSinc (Metric.ball 0 Real.pi) := by
  have hd_even : DifferentiableOn ℂ evenNegLogSinc (Metric.ball 0 (Real.pi ^ 2)) := fun _ hw ↦
    (hasFPowerSeriesOnBall_evenNegLogSinc.analyticAt_of_mem
      (by rwa [Metric.eball_ofReal])).differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z ^ 2) (Metric.ball 0 Real.pi)
      (Metric.ball 0 (Real.pi ^ 2)) := fun z hz ↦ by
    simp only [Metric.mem_ball, dist_zero_right, norm_pow] at hz ⊢
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg z), abs_of_pos Real.pi_pos])
  exact (hd_even.comp ((differentiable_id.pow 2).differentiableOn) hmaps).congr
    fun z _ ↦ analyticNegLogSinc_eq_even z
private lemma analyticAt_iterate_dslope {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    AnalyticAt ℂ ((Function.swap dslope 0)^[n] F) 0 := by
  induction n generalizing F with
  | zero => exact hF
  | succ n ih => simp only [Function.iterate_succ_apply]; exact ih (hF.dslope 0)
private lemma taylorSeries_comp_zero {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) :
    TauCeti.taylorSeries (fun z ↦ F (G z)) 0 =
      (TauCeti.taylorSeries F 0).subst (TauCeti.taylorSeries G 0) := by
  have hcG : constantCoeff (TauCeti.taylorSeries G 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries]; exact hG0
  ext k; rw [PowerSeries.coeff_subst_eq_sum_range _ hcG k]
  let P_k : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j (TauCeti.taylorSeries F 0) * G z ^ j
  let R_k : ℂ → ℂ := fun z ↦ (dslope G 0 z) ^ (k + 1) * ((Function.swap dslope 0)^[k + 1] F (G z))
  have hFG_eq : (fun z ↦ F (G z)) = fun z ↦ P_k z + z ^ (k + 1) * R_k z := by
    ext z
    have hrem := TauCeti.sum_add_pow_sub_smul_iterate_dslope F 0 (G z) (k + 1)
    have hGz : G z = z * dslope G 0 z := by
      simpa [hG0, smul_eq_mul] using (sub_smul_dslope G 0 z).symm
    have hpow : G z ^ (k + 1) = z ^ (k + 1) * dslope G 0 z ^ (k + 1) := by rw [hGz, mul_pow]
    rw [← hrem]; simp only [sub_zero, smul_eq_mul, P_k, R_k, TauCeti.coeff_taylorSeries]
    rw [hpow, mul_assoc]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hPk_an : AnalyticAt ℂ P_k 0 :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hG.pow j)
  have hRk_an : AnalyticAt ℂ R_k 0 := by
    have hF_it : AnalyticAt ℂ ((Function.swap dslope 0)^[k + 1] F) (G 0) := by
      rw [hG0]; exact analyticAt_iterate_dslope hF (k + 1)
    exact ((hG.dslope 0).pow (k + 1)).mul (hF_it.comp hG)
  have hId_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  have ht_id : TauCeti.taylorSeries (fun z : ℂ ↦ z) 0 = PowerSeries.X := by
    simpa using (TauCeti.taylorSeries_sub_const (𝕜 := ℂ) (a := 0))
  have ht_rem : PowerSeries.coeff k
      (TauCeti.taylorSeries (fun z ↦ z ^ (k + 1) * R_k z) 0) = 0 := by
    have hmul := TauCeti.taylorSeries_mul (hId_an.pow (k + 1)) hRk_an
    change TauCeti.taylorSeries (fun z ↦ z ^ (k + 1) * R_k z) 0 = _ at hmul
    rw [hmul, TauCeti.taylorSeries_pow hId_an, ht_id, mul_comm,
      PowerSeries.coeff_mul_X_pow', ite_eq_right (by omega)]
  have ht_sum : ∀ n : ℕ, TauCeti.taylorSeries
        (fun z ↦ ∑ j ∈ Finset.range n,
          PowerSeries.coeff j (TauCeti.taylorSeries F 0) * G z ^ j) 0 = ∑ j ∈ Finset.range n,
          PowerSeries.C (PowerSeries.coeff j (TauCeti.taylorSeries F 0)) *
            TauCeti.taylorSeries G 0 ^ j := fun n ↦ by
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, TauCeti.taylorSeries_const, map_zero]
    | succ n ih =>
      have han_n : AnalyticAt ℂ
          (fun z ↦ ∑ j ∈ Finset.range n,
            PowerSeries.coeff j (TauCeti.taylorSeries F 0) * G z ^ j) 0 :=
        Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul (hG.pow j)
      have han_term : AnalyticAt ℂ
          (fun z ↦ PowerSeries.coeff n (TauCeti.taylorSeries F 0) * G z ^ n) 0 :=
        analyticAt_const.mul (hG.pow n)
      simp only [Finset.sum_range_succ]
      have hadd := TauCeti.taylorSeries_add han_n han_term
      change TauCeti.taylorSeries (fun z : ℂ ↦ (_ : ℂ) + _) 0 = _ at hadd
      rw [hadd, ih]; congr 1
      have hmul := TauCeti.taylorSeries_mul
        (f := fun _ : ℂ ↦ PowerSeries.coeff n (TauCeti.taylorSeries F 0))
        (g := G ^ n) (a := 0) analyticAt_const (hG.pow n)
      rw [TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hG] at hmul; exact hmul
  have hadd_main := TauCeti.taylorSeries_add hPk_an ((hId_an.pow (k + 1)).mul hRk_an)
  change TauCeti.taylorSeries (fun z ↦ P_k z + z ^ (k + 1) * R_k z) 0 =
    TauCeti.taylorSeries P_k 0 + TauCeti.taylorSeries (fun z ↦ z ^ (k + 1) * R_k z) 0 at hadd_main
  rw [hFG_eq, hadd_main, map_add, ht_rem, add_zero, ht_sum (k + 1), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_C_mul, smul_eq_mul, mul_comm]
private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (1 : ℂ) / (n.factorial : ℂ)
  have hp : HasFPowerSeriesOnBall Complex.exp p 0 ⊤ := by
    have hrad : p.radius = ⊤ := by
      refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦ ?_
      exact (Real.summable_pow_div_factorial r).congr fun n ↦ by simp [p, div_eq_inv_mul]
    refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {y} _ ↦ ?_⟩
    rw [zero_add, Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) y).congr_fun fun n ↦ by
      simp [p, div_eq_inv_mul, mul_comm]
  ext n; rw [hp.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_exp]; simp

/-- On the open disk $\|z\| < \pi$, the generalized cosecant power series converges to
$\exp(\rho \cdot \mathrm{analyticNegLogSinc}(z))$ for every complex exponent $\rho \in \mathbb{C}$:
$$\sum_{k=0}^{\infty} c_{\rho, k}\, z^{2k} =
  \exp\bigl(\rho \cdot \mathrm{analyticNegLogSinc}(z)\bigr).$$ -/
theorem hasSum_genCosecant_complex {z : ℂ} (hz : ‖z‖ < Real.pi) (ρ : ℂ) :
    HasSum (fun k : ℕ ↦ genCosecant ρ k * z ^ (2 * k))
      (Complex.exp (ρ * analyticNegLogSinc z)) := by
  let H : ℂ → ℂ := fun w ↦ Complex.exp (ρ * evenNegLogSinc w)
  have hd_even : DifferentiableOn ℂ evenNegLogSinc (Metric.ball 0 (Real.pi ^ 2)) := fun _ hw ↦
    (hasFPowerSeriesOnBall_evenNegLogSinc.analyticAt_of_mem
      (by rwa [Metric.eball_ofReal])).differentiableAt.differentiableWithinAt
  have hd_H : DifferentiableOn ℂ H (Metric.ball 0 (Real.pi ^ 2)) :=
    Complex.differentiable_exp.comp_differentiableOn (hd_even.const_mul ρ)
  have han_even0 : AnalyticAt ℂ evenNegLogSinc 0 := hasFPowerSeriesOnBall_evenNegLogSinc.analyticAt
  have ht_even0 : TauCeti.taylorSeries evenNegLogSinc 0 = negLogSincEvenSeries ℂ := by
    ext m; rw [hasFPowerSeriesOnBall_evenNegLogSinc.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]
  have ht_H : TauCeti.taylorSeries H 0 = genCosecantSeries ρ := by
    have hG0 : ρ * evenNegLogSinc 0 = 0 := by
      have hz0 := analyticNegLogSinc_zero
      rw [analyticNegLogSinc_eq_even, sq, zero_mul] at hz0; rw [hz0, mul_zero]
    have hG_an : AnalyticAt ℂ (fun w ↦ ρ * evenNegLogSinc w) 0 := analyticAt_const.mul han_even0
    have ht_comp := taylorSeries_comp_zero (Complex.differentiable_exp.analyticAt 0) hG_an hG0
    dsimp [H]; rw [ht_comp, taylorSeries_complex_exp_zero]
    have hmul := TauCeti.taylorSeries_mul (f := fun _ : ℂ ↦ ρ) (g := evenNegLogSinc) (a := 0)
      analyticAt_const han_even0
    change TauCeti.taylorSeries (fun w ↦ ρ * evenNegLogSinc w) 0 = _ at hmul
    rw [hmul, TauCeti.taylorSeries_const, ht_even0, ← genCosecantSeries_eq_subst_exp]
  have hz_sq : ‖z ^ 2‖ < Real.pi ^ 2 := by
    rw [norm_pow]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg z), abs_of_pos Real.pi_pos])
  let R_real : ℝ := (‖z ^ 2‖ + Real.pi ^ 2) / 2
  have hR_pos : 0 < R_real := by positivity
  let R : ℝ≥0 := ⟨R_real, hR_pos.le⟩
  have hR_nnpos : 0 < R := hR_pos
  have hsub_ball : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (Real.pi ^ 2) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw; rw [Metric.mem_ball, dist_zero_right]
    change ‖w‖ ≤ R_real at hw; dsimp [R_real] at hw; linarith
  have hcauchy := (hd_H.mono hsub_ball).hasFPowerSeriesOnBall hR_nnpos
  have hz_mem : z ^ 2 ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right]
    change ‖z ^ 2‖ < R_real; dsimp [R_real]; linarith
  have hsum := hcauchy.hasSum hz_mem; rw [zero_add] at hsum
  rw [show Complex.exp (ρ * analyticNegLogSinc z) = H (z ^ 2) by
    dsimp [H]; rw [analyticNegLogSinc_eq_even]]
  refine hsum.congr_fun fun k ↦ ?_
  have hc_k : (cauchyPowerSeries H 0 R).coeff k = genCosecant ρ k := by
    rw [← hcauchy.hasFPowerSeriesAt.coeff_taylorSeries, ht_H, coeff_genCosecantSeries]
  rw [(cauchyPowerSeries H 0 R).apply_eq_pow_smul_coeff, hc_k, smul_eq_mul, ← pow_mul, mul_comm]

/-- Exponential recovery of the divided difference of $\sin$ on $\|z\| < \pi$:
$\exp(-\mathrm{analyticNegLogSinc}(z)) = \mathrm{dslope}\,\sin\,0\,z$. -/
theorem exp_neg_analyticNegLogSinc {z : ℂ} (hz : ‖z‖ < Real.pi) :
    Complex.exp (-analyticNegLogSinc z) = dslope Complex.sin 0 z := by
  have hs1 := hasSum_genCosecant_complex hz (-1 : ℂ); rw [neg_one_mul] at hs1
  refine hs1.unique ?_
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, Complex.deriv_sin, Complex.cos_zero]
    refine (hasSum_single (0 : ℕ) fun k hk ↦ ?_).trans (by simp [genCosecant_zero_right])
    rw [zero_pow (by omega : 2 * k ≠ 0), mul_zero]
  · rw [dslope_of_ne _ hz0, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]
    refine ((Complex.hasSum_sin z).div_const z).congr_fun fun k ↦ ?_
    rw [genCosecant_neg_one]; simp only [map_div₀, map_one, map_natCast, pow_succ z (2 * k)]
    field_simp [hz0]

/-- On the punctured disk $0 < \|z\| < \pi$, $\exp(\mathrm{analyticNegLogSinc}(z)) = z / \sin z$. -/
theorem exp_analyticNegLogSinc {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    Complex.exp (analyticNegLogSinc z) = z / Complex.sin z := by
  have hneg := exp_neg_analyticNegLogSinc hz
  rw [dslope_of_ne _ hz0, slope_def_field, Complex.sin_zero, sub_zero, sub_zero] at hneg
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_div] at hneg; exact Complex.exp_ne_zero _ hneg
  have hprod : Complex.exp (analyticNegLogSinc z) * (Complex.sin z / z) = 1 := by
    rw [← hneg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  field_simp [hz0, hsin_ne] at hprod ⊢; linear_combination hprod

/-- Complex power-series expansion of $z / \sin z$ on $0 < \|z\| < \pi$:
$$\sum_{k=0}^{\infty} c_k\, z^{2k} = \frac{z}{\sin z}.$$ -/
theorem hasSum_cosecantNumber_sinc {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    HasSum (fun k : ℕ ↦ (cosecantNumber k : ℂ) * z ^ (2 * k)) (z / Complex.sin z) := by
  have hs := hasSum_genCosecant_complex hz (1 : ℂ)
  rw [one_mul, exp_analyticNegLogSinc hz0 hz] at hs
  exact hs.congr_fun fun k ↦ by rw [genCosecant_one, eq_ratCast]

/-- Laurent-series expansion of $\csc z = 1 / \sin z$ on the punctured disk $0 < \|z\| < \pi$:
$$\sum_{k=0}^{\infty} c_k\, z^{2k - 1} = \frac{1}{\sin z}.$$ -/
theorem hasSum_cosecantNumber_mul_zpow {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi) :
    HasSum (fun k : ℕ ↦ (cosecantNumber k : ℂ) * z ^ (2 * (k : ℤ) - 1))
      (1 / Complex.sin z) := by
  have hs := (hasSum_cosecantNumber_sinc hz0 hz).div_const z
  rw [div_right_comm, div_self hz0] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [mul_div_assoc]; congr 1
  rw [zpow_sub_one₀ hz0, show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, div_eq_mul_inv]

/-- Divergence of the complex cosecant Laurent series $\sum_{k=0}^{\infty} c_k z^{2k - 1}$ for
every $z \in \mathbb{C}$ with $\|z\| \ge \pi$. -/
theorem not_summable_cosecantNumber_of_pi_le_norm {z : ℂ} (hz : Real.pi ≤ ‖z‖) :
    ¬ Summable (fun k : ℕ ↦ (cosecantNumber k : ℂ) * z ^ (2 * (k : ℤ) - 1)) := by
  intro hsum
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le Real.pi_pos hz
  have hlim0 := hsum.norm.tendsto_atTop_zero
  have hlim_low := tendsto_cosecantNumber_mul_pi_pow.div_const ‖z‖
  have hle : ∀ᶠ k : ℕ in Filter.atTop, ((cosecantNumber k : ℝ) * Real.pi ^ (2 * k)) / ‖z‖ ≤
        ‖(cosecantNumber k : ℂ) * z ^ (2 * (k : ℤ) - 1)‖ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hc_pos : 0 < (cosecantNumber k : ℝ) := Rat.cast_pos.mpr (cosecantNumber_pos k)
    have hnorm_c : ‖(cosecantNumber k : ℂ)‖ = (cosecantNumber k : ℝ) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    rw [norm_mul, hnorm_c, show 2 * (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) by omega,
      zpow_natCast, norm_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    rw [div_le_iff₀ hz_pos, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    exact pow_le_pow_left₀ Real.pi_pos.le hz (2 * k)
  linarith [le_of_tendsto_of_tendsto hlim_low hlim0 hle, div_pos (zero_lt_two' ℝ) hz_pos]

/-- Divergence of the cosecant Laurent series $\sum_{k=0}^{\infty} c_k x^{2k - 1}$ for real $x$
with $|x| \ge \pi$. -/
theorem not_summable_cosecantNumber_of_pi_le_abs {x : ℝ} (hx : Real.pi ≤ |x|) :
    ¬ Summable (fun k : ℕ ↦ (cosecantNumber k : ℝ) * x ^ (2 * (k : ℤ) - 1)) := by
  intro hsum
  have hz : Real.pi ≤ ‖(x : ℂ)‖ := by simpa [Real.norm_eq_abs] using hx
  refine not_summable_cosecantNumber_of_pi_le_norm hz ?_
  exact (Complex.summable_ofReal.mpr hsum).congr fun k ↦ by push_cast; rfl

/-- Real power-series expansion of $(x / \sin x)^{\rho}$ on $0 < |x| < \pi$ for every real
exponent $\rho \in \mathbb{R}$:
$$\sum_{k=0}^{\infty} c_{\rho, k}\, x^{2k} = \left(\frac{x}{\sin x}\right)^{\rho}.$$ -/
theorem hasSum_genCosecant_real_div_sin {x : ℝ} (hx : |x| < Real.pi) (hx0 : x ≠ 0) (ρ : ℝ) :
    HasSum (fun k : ℕ ↦ genCosecant ρ k * x ^ (2 * k)) ((x / Real.sin x) ^ ρ) := by
  have hzx : ‖(x : ℂ)‖ < Real.pi := by simpa [Real.norm_eq_abs] using hx
  have hzx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  let L_R : ℝ := ∑' m : ℕ, PowerSeries.coeff m (negLogSincEvenSeries ℝ) * x ^ (2 * m)
  have hL_eq : analyticNegLogSinc (x : ℂ) = (L_R : ℂ) := by
    rw [analyticNegLogSinc_def]; dsimp [L_R]; rw [Complex.ofReal_tsum]
    congr 1; ext m; rw [coeff_negLogSincEvenSeries_complex_eq_ofReal]; push_cast; rfl
  have hexp_L : Real.exp L_R = x / Real.sin x := Complex.ofReal_inj.mp (by
    have hc := exp_analyticNegLogSinc hzx0 hzx
    rwa [hL_eq, ← Complex.ofReal_exp, ← Complex.ofReal_sin, ← Complex.ofReal_div] at hc)
  have hrpow : Real.exp (ρ * L_R) = (x / Real.sin x) ^ ρ := by
    rw [Real.rpow_def_of_pos (hexp_L ▸ Real.exp_pos L_R), ← hexp_L, Real.log_exp, mul_comm]
  have hs_c := hasSum_genCosecant_complex hzx (ρ : ℂ)
  rw [hL_eq, ← Complex.ofReal_mul, ← Complex.ofReal_exp, hrpow] at hs_c
  refine Complex.hasSum_ofReal.mp (hs_c.congr_fun fun k ↦ ?_)
  have hgk := map_genCosecant Complex.ofRealHom ρ k
  rw [Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe] at hgk; rw [← hgk]; push_cast; rfl

/-- Real fractional-power expansion of $\csc^{\rho} x = (\sin x)^{-\rho}$ on $(0, \pi)$ for every
real exponent $\rho \in \mathbb{R}$:
$$\sum_{k=0}^{\infty} c_{\rho, k}\, x^{2k - \rho} = (\sin x)^{-\rho}.$$ -/
theorem hasSum_genCosecant_real_rpow {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) (ρ : ℝ) :
    HasSum (fun k : ℕ ↦ genCosecant ρ k * x ^ (2 * (k : ℝ) - ρ))
      ((Real.sin x) ^ (-ρ)) := by
  have hx_abs : |x| < Real.pi := by rw [abs_of_pos hx.1]; exact hx.2
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hs := (hasSum_genCosecant_real_div_sin hx_abs hx.1.ne' ρ).mul_right (x ^ (-ρ))
  rw [Real.div_rpow hx.1.le hsin_pos.le ρ, div_mul_eq_mul_div, ← Real.rpow_add hx.1,
    add_neg_cancel, Real.rpow_zero, one_div, ← Real.rpow_neg hsin_pos.le] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [mul_assoc]; congr 1
  rw [← Real.rpow_natCast x (2 * k), ← Real.rpow_add hx.1]; congr 1; push_cast; ring

/-! ### 6. Sign Parity of Partition Contributions -/

/-- Individual partition contribution to $c_{\rho, k}$ for $\rho \in \mathbb{R}$ and
multiplicity tuple $m : \mathrm{Fin}\, k \to \mathbb{N}$. -/
noncomputable def partitionContribution (ρ : ℝ) {k : ℕ} (m : Fin k → ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + partitionLength m) * (ascPochhammer ℝ (partitionLength m)).eval ρ *
    ∏ i : Fin k, (1 / ((2 * (i.1 + 1) + 1).factorial : ℝ)) ^ m i * (1 / ((m i).factorial : ℝ))

/-- Definitional unfolding of `partitionContribution`. -/
theorem partitionContribution_def (ρ : ℝ) {k : ℕ} (m : Fin k → ℕ) :
    partitionContribution ρ m =
      (-1 : ℝ) ^ (k + partitionLength m) * (ascPochhammer ℝ (partitionLength m)).eval ρ *
        ∏ i : Fin k,
          (1 / ((2 * (i.1 + 1) + 1).factorial : ℝ)) ^ m i * (1 / ((m i).factorial : ℝ)) := rfl

/-- Decomposition of $c_{\rho, k}$ over `partitionMultFinset k` via `partitionContribution`. -/
theorem genCosecant_eq_sum_partitionContribution (ρ : ℝ) (k : ℕ) :
    genCosecant ρ k = ∑ m ∈ partitionMultFinset k, partitionContribution ρ m := by
  rw [genCosecant_eq_sum_partitionMult, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [partitionContribution_def, pow_add (-1 : ℝ) k (partitionLength m)]
  simp only [map_div₀, map_one, map_natCast]; ring
private lemma ascPochhammer_eval_pos_of_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])
private lemma partitionContribution_prod_pos {k : ℕ} (m : Fin k → ℕ) :
    0 < ∏ i : Fin k,
      (1 / ((2 * (i.1 + 1) + 1).factorial : ℝ)) ^ m i * (1 / ((m i).factorial : ℝ)) :=
  Finset.prod_pos fun i _ ↦ by
    have h1 : 0 < ((2 * (i.1 + 1) + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2 : 0 < ((m i).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _); positivity

/-- For $\rho > 0$, `partitionContribution ρ m` is strictly positive when $k + N_k$ is even. -/
theorem partitionContribution_pos_of_even {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} {m : Fin k → ℕ}
    (heven : Even (k + partitionLength m)) : 0 < partitionContribution ρ m := by
  rw [partitionContribution_def, heven.neg_one_pow, one_mul]
  exact mul_pos (ascPochhammer_eval_pos_of_pos hρ _) (partitionContribution_prod_pos m)

/-- For $\rho > 0$, `partitionContribution ρ m` is strictly negative when $k + N_k$ is odd. -/
theorem partitionContribution_neg_of_odd {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} {m : Fin k → ℕ}
    (hodd : Odd (k + partitionLength m)) : partitionContribution ρ m < 0 := by
  rw [partitionContribution_def, hodd.neg_one_pow, neg_one_mul, neg_mul]; exact neg_lt_zero.mpr
    (mul_pos (ascPochhammer_eval_pos_of_pos hρ _) (partitionContribution_prod_pos m))

/-! ### 7. Explicit Pochhammer, Monomial, and Falling-Factorial Evaluations ($k \le 15$) -/
private noncomputable def lsw (m : ℕ) : ℚ := (m : ℚ) * PowerSeries.coeff m (negLogSincEvenSeries ℚ)
private lemma lsw_succ (n : ℕ) :
    lsw (n + 1) = -((n + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (n + 1) / ((2 * (n + 1) + 1).factorial : ℚ)) -
        ∑ j ∈ Finset.range n,
          lsw (j + 1) * ((-1 : ℚ) ^ (n - j) / ((2 * (n - j) + 1).factorial : ℚ)) := by
  have h := congrArg (coeff n) sincEvenSeries_mul_derivative_negLogSincEvenSeries
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ] at h; dsimp only at h
  rw [Nat.sub_self, coeff_sincEvenSeries, map_neg, PowerSeries.coeff_derivative,
    PowerSeries.coeff_derivative, coeff_sincEvenSeries] at h
  simp only [Algebra.algebraMap_self, RingHom.id_apply, pow_zero, Nat.mul_zero, zero_add,
    Nat.factorial_one, Nat.cast_one, div_one, mul_one] at h
  have hsum : ∑ j ∈ Finset.range n,
      coeff j (derivative (negLogSincEvenSeries ℚ)) * coeff (n - j) (sincEvenSeries ℚ) =
      ∑ j ∈ Finset.range n,
        lsw (j + 1) * ((-1 : ℚ) ^ (n - j) / ((2 * (n - j) + 1).factorial : ℚ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [PowerSeries.coeff_derivative, coeff_sincEvenSeries, lsw]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; push_cast; ring
  have hlast : (coeff (n + 1) (negLogSincEvenSeries ℚ)) * ((n : ℚ) + 1) =
      lsw (n + 1) := by rw [lsw]; push_cast; ring
  rw [hsum, hlast] at h; push_cast at h ⊢; linarith
private lemma genCosecant_succ_smul {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecant ρ (k + 1) = (1 / ((k + 1 : ℕ) : ℚ)) •
        (ρ * ∑ j ∈ Finset.range (k + 1), lsw (j + 1) • genCosecant ρ (k - j)) := by
  have h := congrArg (Polynomial.aeval ρ) (genCosecantPoly_succ k)
  rw [map_mul, map_natCast, ← genCosecant_def, map_mul, Polynomial.aeval_X, map_sum] at h
  have hsum : ∑ x ∈ Finset.range (k + 1), (Polynomial.aeval ρ)
        (Polynomial.C (((x + 1 : ℕ) : ℚ) * coeff (x + 1) (negLogSincEvenSeries ℚ)) *
          genCosecantPoly (k - x)) =
      ∑ j ∈ Finset.range (k + 1), lsw (j + 1) • genCosecant ρ (k - j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [map_mul, Polynomial.aeval_C, ← genCosecant_def, ← Algebra.smul_def, lsw]
  rw [hsum, show ((k + 1 : ℕ) : R) * genCosecant ρ (k + 1) =
      ((k + 1 : ℕ) : ℚ) • genCosecant ρ (k + 1) by rw [Algebra.smul_def, map_natCast]] at h
  have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  calc
    genCosecant ρ (k + 1) = (1 : ℚ) • genCosecant ρ (k + 1) := (one_smul _ _).symm
    _ = ((1 / ((k + 1 : ℕ) : ℚ)) * ((k + 1 : ℕ) : ℚ)) • genCosecant ρ (k + 1) := by
          rw [one_div_mul_cancel hne]
    _ = _ := by rw [mul_smul, h]

section Table2Eval

@[local simp] private lemma rho_mul_self {R : Type*} [CommSemiring R] (ρ : R) :
    ρ * ρ = ρ ^ 2 := (sq ρ).symm
@[local simp] private lemma rho_mul_pow {R : Type*} [CommSemiring R] (ρ : R) (n : ℕ) :
    ρ * ρ ^ n = ρ ^ (n + 1) := (pow_succ' ρ n).symm
@[local simp] private lemma rho_mul_smul_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (ρ : R) (q : ℚ) (x : R) : ρ * (q • x) = q • (ρ * x) := mul_smul_comm q ρ x
private lemma ofNat_mul_smul {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) [n.AtLeastTwo] (x : R) : no_index (OfNat.ofNat n) * x = (OfNat.ofNat n : ℚ) • x := by
  rw [Algebra.smul_def, map_ofNat]
@[local simp] private lemma mul_algebraMap_eq_smul {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (q : ℚ) : x * algebraMap ℚ R q = q • x := by rw [mul_comm, Algebra.smul_def]
@[local simp] private lemma fac_3 : (Nat.factorial 3 : ℚ) = 6 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_6 : (Nat.factorial 6 : ℚ) = 720 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_9 : (Nat.factorial 9 : ℚ) = 362880 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_10 : (Nat.factorial 10 : ℚ) = 3628800 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_12 : (Nat.factorial 12 : ℚ) =
    479001600 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_15 : (Nat.factorial 15 : ℚ) =
    1307674368000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_18 : (Nat.factorial 18 : ℚ) =
    6402373705728000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_21 : (Nat.factorial 21 : ℚ) =
    51090942171709440000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_22 : (Nat.factorial 22 : ℚ) =
    1124000727777607680000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_25 : (Nat.factorial 25 : ℚ) =
    15511210043330985984000000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_27 : (Nat.factorial 27 : ℚ) =
    10888869450418352160768000000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_30 : (Nat.factorial 30 : ℚ) =
    265252859812191058636308480000000 := by norm_num [Nat.factorial]
@[local simp] private lemma fac_35 : (Nat.factorial 35 : ℚ) =
    10333147966386144929666651337523200000000 := by norm_num [Nat.factorial]
@[local simp] private lemma w_1 : lsw 1 = 1 / 6 := by rw [lsw_succ 0]; norm_num [Nat.factorial]
@[local simp] private lemma w_2 : lsw 2 = 1 / 90 := by
  rw [lsw_succ 1]; simp; norm_num [Nat.factorial]
@[local simp] private lemma w_3 : lsw 3 = 1 / 945 := by
  rw [lsw_succ 2]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_4 : lsw 4 = 1 / 9450 := by
  rw [lsw_succ 3]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_5 : lsw 5 = 1 / 93555 := by
  rw [lsw_succ 4]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_6 : lsw 6 = 691 / 638512875 := by
  rw [lsw_succ 5]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_7 : lsw 7 = 2 / 18243225 := by
  rw [lsw_succ 6]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_8 : lsw 8 = 3617 / 325641566250 := by
  rw [lsw_succ 7]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_9 : lsw 9 = 43867 / 38979295480125 := by
  rw [lsw_succ 8]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_10 : lsw 10 = 174611 / 1531329465290625 := by
  rw [lsw_succ 9]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_11 : lsw 11 = 155366 / 13447856940643125 := by
  rw [lsw_succ 10]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_12 : lsw 12 = 236364091 / 201919571963756521875 := by
  rw [lsw_succ 11]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_13 : lsw 13 = 1315862 / 11094481976030578125 := by
  rw [lsw_succ 12]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_14 : lsw 14 = 6785560294 / 564653660170076273671875 := by
  rw [lsw_succ 13]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]
@[local simp] private lemma w_15 :
    lsw 15 = 6892673020804 / 5660878804669082674070015625 := by
  rw [lsw_succ 14]; simp [Finset.sum_range_succ]; norm_num [Nat.factorial]

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Eleven-partition rising-Pochhammer expansion of $c_{\rho, 6}$. -/
theorem genCosecant_six_eq_pochhammer_sum (ρ : R) :
    genCosecant ρ 6 = -(ascPochhammer R 1).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 13 : ℚ)) +
      (ascPochhammer R 2).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 2 : ℚ) *
        ((Nat.factorial 2 : ℚ) / ((Nat.factorial 1 : ℚ) * (Nat.factorial 1 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) * (Nat.factorial 11 : ℚ)))) +
      (ascPochhammer R 2).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 2 : ℚ) *
        ((Nat.factorial 2 : ℚ) / ((Nat.factorial 1 : ℚ) * (Nat.factorial 1 : ℚ))) *
        (1 / ((Nat.factorial 5 : ℚ) * (Nat.factorial 9 : ℚ)))) -
      (ascPochhammer R 3).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 3 : ℚ) *
        ((Nat.factorial 3 : ℚ) / ((Nat.factorial 1 : ℚ) * (Nat.factorial 2 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) ^ 2 * (Nat.factorial 9 : ℚ)))) +
      (ascPochhammer R 2).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 2 : ℚ) *
        ((Nat.factorial 2 : ℚ) / (Nat.factorial 2 : ℚ)) * (1 / (Nat.factorial 7 : ℚ) ^ 2)) -
      (ascPochhammer R 3).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 3 : ℚ) *
        ((Nat.factorial 3 : ℚ) /
          ((Nat.factorial 1 : ℚ) * (Nat.factorial 1 : ℚ) * (Nat.factorial 1 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) * (Nat.factorial 5 : ℚ) * (Nat.factorial 7 : ℚ)))) +
      (ascPochhammer R 4).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 4 : ℚ) *
        ((Nat.factorial 4 : ℚ) / ((Nat.factorial 1 : ℚ) * (Nat.factorial 3 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) ^ 3 * (Nat.factorial 7 : ℚ)))) -
      (ascPochhammer R 3).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 3 : ℚ) *
        ((Nat.factorial 3 : ℚ) / (Nat.factorial 3 : ℚ)) * (1 / (Nat.factorial 5 : ℚ) ^ 3)) +
      (ascPochhammer R 4).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 4 : ℚ) *
        ((Nat.factorial 4 : ℚ) / ((Nat.factorial 2 : ℚ) * (Nat.factorial 2 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) ^ 2 * (Nat.factorial 5 : ℚ) ^ 2))) -
      (ascPochhammer R 5).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 5 : ℚ) *
        ((Nat.factorial 5 : ℚ) / ((Nat.factorial 4 : ℚ) * (Nat.factorial 1 : ℚ))) *
        (1 / ((Nat.factorial 3 : ℚ) ^ 4 * (Nat.factorial 5 : ℚ)))) +
      (ascPochhammer R 6).eval ρ * algebraMap ℚ R (1 / (Nat.factorial 6 : ℚ) *
        ((Nat.factorial 6 : ℚ) / (Nat.factorial 6 : ℚ)) * (1 / (Nat.factorial 3 : ℚ) ^ 6)) := by
  rw [← brcpPartitionSum_eq_genCosecant ρ 6, brcpPartitionSum_six]
  have hp : ∀ i : ℕ, (-1 : R) ^ (i + 1) * algebraMap ℚ R (1 / ((2 * i + 1).factorial : ℚ)) =
      ((-1 : ℚ) ^ (i + 1) * (1 / ((2 * i + 1).factorial : ℚ))) • (1 : R) := fun i ↦ by
    have hm1 : (-1 : R) = algebraMap ℚ R (-1) := by simp
    rw [hm1, ← map_pow, ← map_mul, Algebra.algebraMap_eq_smul_one]
  simp_rw [hp]
  simp only [mul_algebraMap_eq_smul, ofNat_mul_smul (R := R), smul_pow, one_pow, mul_one,
    one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_neg]
  norm_num [Nat.factorial]; module

/-- Explicit evaluation at $k = 0$: $c_{\rho, 0} = 1$. -/
@[local simp]
theorem genCosecant_table2_zero (ρ : R) : genCosecant ρ 0 = 1 := genCosecant_zero_right ρ

/-- Explicit monomial polynomial evaluation of $c_{\rho, 1}$. -/
@[local simp] theorem genCosecant_table2_one (ρ : R) :
    genCosecant ρ 1 = algebraMap ℚ R (1 / (Nat.factorial 3 : ℚ)) * ρ := by
  rw [genCosecant_succ_smul ρ 0]; simp [← Algebra.smul_def, smul_smul]

/-- Explicit monomial polynomial evaluation of $c_{\rho, 2}$. -/
@[local simp] theorem genCosecant_table2_two (ρ : R) :
    genCosecant ρ 2 = algebraMap ℚ R (2 / (Nat.factorial 6 : ℚ)) * ( 2 * ρ + 5 * ρ ^ 2) := by
  rw [genCosecant_succ_smul ρ 1]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 3}$. -/
@[local simp] theorem genCosecant_table2_three (ρ : R) :
    genCosecant ρ 3 = algebraMap ℚ R (8 / (Nat.factorial 9 : ℚ)) * (
      16 * ρ + 42 * ρ ^ 2 + 35 * ρ ^ 3) := by
  rw [genCosecant_succ_smul ρ 2]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 4}$. -/
@[local simp] theorem genCosecant_table2_four (ρ : R) :
    genCosecant ρ 4 = algebraMap ℚ R (2 / (3 * (Nat.factorial 10 : ℚ))) * (
      144 * ρ + 404 * ρ ^ 2 + 420 * ρ ^ 3 + 175 * ρ ^ 4) := by
  rw [genCosecant_succ_smul ρ 3]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 5}$. -/
@[local simp] theorem genCosecant_table2_five (ρ : R) :
    genCosecant ρ 5 = algebraMap ℚ R (4 / (3 * (Nat.factorial 12 : ℚ))) * (
      768 * ρ + 2288 * ρ ^ 2 + 2684 * ρ ^ 3 + 1540 * ρ ^ 4 + 385 * ρ ^ 5) := by
  rw [genCosecant_succ_smul ρ 4]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 6}$. -/
@[local simp] theorem genCosecant_table2_six (ρ : R) :
    genCosecant ρ 6 = algebraMap ℚ R (2 / (9 * (Nat.factorial 15 : ℚ))) * (
      1061376 * ρ + 3327584 * ρ ^ 2 + 4252248 * ρ ^ 3 + 2862860 * ρ ^ 4 + 1051050 * ρ ^ 5 +
      175175 * ρ ^ 6) := by
  rw [genCosecant_succ_smul ρ 5]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 7}$. -/
@[local simp] theorem genCosecant_table2_seven (ρ : R) :
    genCosecant ρ 7 = algebraMap ℚ R (1 / (27 * (Nat.factorial 15 : ℚ))) * (
      552960 * ρ + 1810176 * ρ ^ 2 + 2471456 * ρ ^ 3 + 1849848 * ρ ^ 4 + 820820 * ρ ^ 5 +
      210210 * ρ ^ 6 + 25025 * ρ ^ 7) := by
  rw [genCosecant_succ_smul ρ 6]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 8}$. -/
@[local simp] theorem genCosecant_table2_eight (ρ : R) :
    genCosecant ρ 8 = algebraMap ℚ R (2 / (45 * (Nat.factorial 18 : ℚ))) * (
      200005632 * ρ + 679395072 * ρ ^ 2 + 978649472 * ρ ^ 3 + 792548432 * ρ ^ 4 +
      397517120 * ρ ^ 5 + 125925800 * ρ ^ 6 + 23823800 * ρ ^ 7 + 2127125 * ρ ^ 8) := by
  rw [genCosecant_succ_smul ρ 7]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 9}$. -/
@[local simp] theorem genCosecant_table2_nine (ρ : R) :
    genCosecant ρ 9 = algebraMap ℚ R (4 / (81 * (Nat.factorial 21 : ℚ))) * (
      129369047040 * ρ + 453757851648 * ρ ^ 2 + 683526873856 * ρ ^ 3 + 589153364352 * ρ ^ 4 +
      323159810064 * ρ ^ 5 + 117327450240 * ρ ^ 6 + 27973905960 * ρ ^ 7 + 4073869800 * ρ ^ 8 +
      282907625 * ρ ^ 9) := by
  rw [genCosecant_succ_smul ρ 8]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 10}$. -/
@[local simp] theorem genCosecant_table2_ten (ρ : R) :
    genCosecant ρ 10 = algebraMap ℚ R (2 / (6075 * (Nat.factorial 22 : ℚ))) * (
      38930128699392 * ρ + 140441050828800 * ρ ^ 2 + 219792161825280 * ρ ^ 3 +
      199416835425280 * ρ ^ 4 + 117302530691808 * ρ ^ 5 + 47005085727600 * ρ ^ 6 +
      12995644662000 * ρ ^ 7 + 2422012593000 * ρ ^ 8 + 280078548750 * ρ ^ 9 +
      15559919375 * ρ ^ 10) := by
  rw [genCosecant_succ_smul ρ 9]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 11}$. -/
@[local simp] theorem genCosecant_table2_eleven (ρ : R) :
    genCosecant ρ 11 = algebraMap ℚ R (8 / (243 * (Nat.factorial 25 : ℚ))) * (
      494848416153600 * ρ + 1830317979303936 * ρ ^ 2 + 2961137042841600 * ρ ^ 3 +
      2805729689044480 * ρ ^ 4 + 1747214980192000 * ρ ^ 5 + 755817391389984 * ρ ^ 6 +
      232489541684400 * ρ ^ 7 + 50749166067600 * ρ ^ 8 + 7607466867000 * ρ ^ 9 +
      715756291250 * ρ ^ 10 + 32534376875 * ρ ^ 11) := by
  rw [genCosecant_succ_smul ρ 10]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 12}$. -/
@[local simp] theorem genCosecant_table2_twelve (ρ : R) :
    genCosecant ρ 12 = algebraMap ℚ R (2 / (2835 * (Nat.factorial 27 : ℚ))) * (
      1505662706987827200 * ρ + 5695207005856038912 * ρ ^ 2 + 9487372599204065280 * ρ ^ 3 +
      9332354263294766080 * ρ ^ 4 + 6096633539052376320 * ρ ^ 5 + 2806128331871953088 * ρ ^ 6 +
      937291839756592320 * ρ ^ 7 + 229239926321406000 * ρ ^ 8 + 40598842049766000 * ρ ^ 9 +
      5005999501002500 * ρ ^ 10 + 390802935022500 * ρ ^ 11 + 14803141478125 * ρ ^ 12) := by
  rw [genCosecant_succ_smul ρ 11]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 13}$. -/
@[local simp] theorem genCosecant_table2_thirteen (ρ : R) :
    genCosecant ρ 13 = algebraMap ℚ R (232 / (81 * (Nat.factorial 30 : ℚ))) * (
      844922884529848320 * ρ + 3261358271400247296 * ρ ^ 2 + 5576528334428209152 * ρ ^ 3 +
      5668465199488266240 * ρ ^ 4 + 3858582205451484160 * ρ ^ 5 + 1870620248833400064 * ρ ^ 6 +
      667822651436228288 * ρ ^ 7 + 178292330746770240 * ρ ^ 8 + 35600276746834800 * ρ ^ 9 +
      5225593531158000 * ρ ^ 10 + 539680243602500 * ρ ^ 11 + 35527539547500 * ρ ^ 12 +
      1138703190625 * ρ ^ 13) := by
  rw [genCosecant_succ_smul ρ 12]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 14}$. -/
@[local simp] theorem genCosecant_table2_fourteen (ρ : R) :
    genCosecant ρ 14 = algebraMap ℚ R (2 / (1215 * (Nat.factorial 30 : ℚ))) * (
      138319015041155727360 * ρ + 543855095595477762048 * ρ ^ 2 + 952027796641042464768 * ρ ^ 3 +
      996352286992030556160 * ρ ^ 4 + 703040965960031795200 * ρ ^ 5 +
      356312537387839432192 * ρ ^ 6 + 134466795172062184832 * ρ ^ 7 +
      38526945410311117760 * ρ ^ 8 + 8436987713444690400 * ρ ^ 9 + 1404048942958662000 * ρ ^ 10 +
      173777038440005000 * ρ ^ 11 + 15258232341852500 * ρ ^ 12 + 858582205731250 * ρ ^ 13 +
      23587423234375 * ρ ^ 14) := by
  rw [genCosecant_succ_smul ρ 13]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Explicit monomial polynomial evaluation of $c_{\rho, 15}$. -/
theorem genCosecant_table2_fifteen (ρ : R) :
    genCosecant ρ 15 = algebraMap ℚ R (1088 / (729 * (Nat.factorial 35 : ℚ))) * (
      562009739464769840087040 * ρ + 2247511941596311764074496 * ρ ^ 2 +
      4019108379306905439830016 * ρ ^ 3 + 4317745925208072594259968 * ρ ^ 4 +
      3145163776677939429416960 * ρ ^ 5 + 1656917203539032341530624 * ρ ^ 6 +
      655643919364420586023424 * ρ ^ 7 + 199227919419039256217472 * ρ ^ 8 +
      46995751664475880185920 * ρ ^ 9 + 8614026107092938211680 * ρ ^ 10 +
      1214778349162323946000 * ρ ^ 11 + 128587452922193265000 * ρ ^ 12 +
      9720180867524627500 * ρ ^ 13 + 472946705787806250 * ρ ^ 14 +
      11260635852090625 * ρ ^ 15) := by
  rw [genCosecant_succ_smul ρ 14]; simp [Finset.sum_range_succ, ← Algebra.smul_def,
    ofNat_mul_smul (R := R), mul_add, smul_add, smul_smul]; module

/-- Expanded rational-polynomial evaluation of $c_{\rho, 6}$ with denominator $5884534656000$. -/
theorem genCosecant_six_eq_expanded (ρ : R) :
    genCosecant ρ 6 = algebraMap ℚ R (1 / 5884534656000) *
      (1061376 * ρ + 3327584 * ρ ^ 2 + 4252248 * ρ ^ 3 + 2862860 * ρ ^ 4 +
        1051050 * ρ ^ 5 + 175175 * ρ ^ 6) := by
  rw [genCosecant_table2_six, fac_15, ← Algebra.smul_def, ← Algebra.smul_def]; module

/-- The quadratic coefficient of `genCosecantPoly 6` is not `(2 / (9 * 15!)) * 3327594`. -/
theorem genCosecantPoly_six_coeff_two_ne_table2 :
    (genCosecantPoly 6).coeff 2 ≠ (2 / (9 * (Nat.factorial 15 : ℚ))) * 3327594 := by
  have h6 := genCosecant_table2_six (Polynomial.X : Polynomial ℚ)
  rw [genCosecant_X, Polynomial.algebraMap_eq] at h6
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 2) h6
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, fac_15] at hc
  norm_num at hc; rw [hc]; norm_num [fac_15]

/-- Falling-factorial (`FactorialPower`) representation of $c_{\rho, 7}$. -/
theorem genCosecant_seven_eq_falling_factorial (ρ : R) :
    genCosecant ρ 7 = algebraMap ℚ R (8191 / 37362124800) * ρ +
      algebraMap ℚ R (15019 / 12454041600) * ((-1 + ρ) * ρ) +
      algebraMap ℚ R (517457 / 301771008000) * ((-2 + ρ) * (-1 + ρ) * ρ) +
      algebraMap ℚ R (169 / 183708000) * ((-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ) +
      algebraMap ℚ R (83 / 391910400) * ((-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ) +
      algebraMap ℚ R (7 / 335923200) * ((-5 + ρ) * (-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ) +
      algebraMap ℚ R (1 / 1410877440) *
        ((-6 + ρ) * (-5 + ρ) * (-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ) := by
  rw [genCosecant_table2_seven, fac_15]
  have e2 : (-1 + ρ) * ρ = -ρ + ρ ^ 2 := by ring
  have e3 : (-2 + ρ) * (-1 + ρ) * ρ = 2 * ρ - 3 * ρ ^ 2 + ρ ^ 3 := by ring
  have e4 : (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ = -6 * ρ + 11 * ρ ^ 2 - 6 * ρ ^ 3 + ρ ^ 4 := by ring
  have e5 : (-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ =
      24 * ρ - 50 * ρ ^ 2 + 35 * ρ ^ 3 - 10 * ρ ^ 4 + ρ ^ 5 := by ring
  have e6 : (-5 + ρ) * (-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ =
      -120 * ρ + 274 * ρ ^ 2 - 225 * ρ ^ 3 + 85 * ρ ^ 4 - 15 * ρ ^ 5 + ρ ^ 6 := by ring
  have e7 : (-6 + ρ) * (-5 + ρ) * (-4 + ρ) * (-3 + ρ) * (-2 + ρ) * (-1 + ρ) * ρ =
      720 * ρ - 1764 * ρ ^ 2 + 1624 * ρ ^ 3 - 735 * ρ ^ 4 + 175 * ρ ^ 5 - 21 * ρ ^ 6 + ρ ^ 7 := by
    ring
  rw [e2, e3, e4, e5, e6, e7]
  simp only [← Algebra.smul_def, ofNat_mul_smul (R := R), neg_mul, smul_add, smul_sub,
    smul_neg, smul_smul]; module
end Table2Eval

end Papers.arxiv_1702_04090

end
