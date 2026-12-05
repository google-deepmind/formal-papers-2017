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
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_1702_04090.GeneratingSeries
public import Papers.arxiv_1702_04090.PolynomialCoeffs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum

/-!
# Leading Polynomial Coefficients, Table 3 Polynomials, and Large-Parameter Asymptotics

This module formalizes the second half of Section 3 ("Coefficients of the Generalized Cosecant
Numbers") of Victor Kowalenko, *Generalized Cosecant Numbers and the Hurwitz Zeta Function*
(`arXiv:1702.04090`, submitted 2017-02-14, updated 2018-08-09), under standard Lean axioms.

## Main declarations

- `stirlingRatioPoly_two`–`stirlingRatioPoly_ten`: explicit Table 3 polynomials $r_{\ell}(k)$
  ($\ell = 2, \dots, 10$), together with `table4_row8_counterexample` and
  `table4_row9_counterexample` witnessing the discrepancies in rows $\ell = 8, 9$ of compiled
  Table 3 (source TeX label `table4`).
- `signedStirlingFirst_self_eq`, `signedStirlingFirst_sub_one_eq`,
  `signedStirlingFirst_sub_two_eq`, `signedStirlingFirst_sub_three_eq`,
  `signedStirlingFirst_sub_four_eq`: explicit closed forms Eq. (17) for $s(k, k - j)$
  ($j = 0, \dots, 4$).
- `cosecantPolyCoeff_self`, `cosecantPolyCoeff_sub_one`,
  `cosecantPolyCoeff_sub_one_eq_two_partitions`, `cosecantPolyCoeff_sub_one_ne_paper_mid`,
  `cosecantPolyCoeff_sub_two_eq_stirling`, `cosecantPolyCoeff_sub_two`,
  `cosecantPolyCoeff_sub_three`, `cosecantPolyCoeff_sub_three_system`,
  `cosecantPolyCoeff_eight_five`, `cosecantPolyCoeff_sub_four`, `cosecantPolyCoeff_nine_five`:
  closed-form leading polynomial coefficients $C_{k, k - \ell}$ ($\ell = 0, \dots, 4$)
  (Eqs. (12)–(13), (18)–(26)), and witness for the dropped factorial in the intermediate display
  of Eq. (13).
- `genCosecantApprox`, `genCosecantApprox_def`, `genCosecantRatio`, `genCosecantRatio_def`,
  `genCosecant_four_eq_genCosecantApprox`, `genCosecant_sub_approx_isBigO_cobounded`,
  `tendsto_genCosecantRatio_atTop`, `tendsto_genCosecantRatio_cobounded_complex`,
  `genCosecantRatio_pos_and_lt_one`, `genCosecantRatio_table3_k6`, `genCosecantRatio_table3_k8`,
  `genCosecantRatio_table3_k10`, `genCosecantRatio_table3_k12`, `genCosecantRatio_table3_k15`,
  `genCosecantRatio_table3_checks`, `table3_errata_counterexamples`: four-term large-$|\rho|$
  asymptotic approximation Eq. (27), $O(|\rho|^{k-4})$ remainder bound, limit
  $\beta(\rho, k) \to 1$, strict bounds $0 < \beta(\rho, k) < 1$ for $\rho > 0$ and $k \ge 5$,
  exact 6-decimal-interval verification of all 35 compiled Table 4 entries (source TeX label
  `table3`), monotonicity comparisons, and counterexamples to the 3 misprinted Table 4 entries.

## Source correspondence

- Compiled manuscript `main.tex`, Section 3 (Eqs. (12)–(13), Eq. (17), compiled Table 3,
  Eqs. (18)–(27), compiled Table 4).

## Formalization notes

- In Eq. (13) (line 365 of `main.tex`), the factorial on $5!$ is omitted in the intermediate
  expression ($1/(5 \cdot (3!)^{k-2}(k-2)!)$ instead of $1/(5! \cdot (3!)^{k-2}(k-2)!)$), though
  the final RHS $1/(5 \cdot (3!)^k (k-2)!)$ is exact (`cosecantPolyCoeff_sub_one_ne_paper_mid`).
  In prose on line 362, $(3!)^{k-1}$ is also printed for $(3!)^{k-2}$.
- In compiled Table 3 (source TeX label `table4`, lines 421–423 of `main.tex`):
  - Row $\ell = 8$ prints $-66262636 k + 596367504$ in place of $+404 k + 144$ (agreeing only
    at $k = 9$, and failing for all $k \ge 10$; `table4_row8_counterexample`).
  - Row $\ell = 9$ prints $\frac{1}{768} k(k-1)(15 k^7 - 180 k^6 + 630 k^5 - 448 k^4 - 665 k^3 +
    100 k^2 + 404 k - 144)$ (degree $9$ instead of degree $8$) in place of $\frac{1}{768} k(k-1)
    (15 k^6 - 165 k^5 + 465 k^4 + 17 k^3 - 648 k^2 - 548 k - 144)$ (`table4_row9_counterexample`).
- In compiled Table 4 (source TeX label `table3`, lines 501–517 of `main.tex`), three entries
  disagree with the true ratio even under 6-decimal rounding (`table3_errata_counterexamples`):
  - $(\rho, k) = (10, 12)$ prints `0.801477` whereas $\beta(10, 12) \in (0.801417, 0.801418)$;
  - $(\rho, k) = (100, 12)$ prints `0.999676` whereas $\beta(100, 12) \in (0.999875, 0.999876)$;
  - $(\rho, k) = (100, 15)$ prints `0.992370` whereas $\beta(100, 15) \in (0.999236, 0.999237)$.
  (Additionally, 10 other entries are rounded rather than truncated despite line 502 stating
  "with no rounding-off"; all 35 exact 6-decimal intervals are proved in
  `genCosecantRatio_table3_k6`..`genCosecantRatio_table3_k15`.)
-/

@[expose] public section

namespace Papers.arxiv_1702_04090

/-! ### 1. Table 3 Explicit Polynomials ($r_2 \dots r_{10}$) and Closed-Form Stirling Numbers -/

private lemma poly_eq_of_forall_eval_rat {P Q : Polynomial ℚ}
    (h : ∀ x : ℚ, P.eval x = Q.eval x) : P = Q :=
  Polynomial.eq_of_infinite_eval_eq P Q (Set.infinite_univ.mono fun x _ ↦ h x)

/-- Table 3 row $\ell = 2$: $r_2(X) = \frac{1}{4}(3X - 1)$. -/
theorem stirlingRatioPoly_two :
    stirlingRatioPoly 2 = Polynomial.C (1 / 4 : ℚ) * (3 * Polynomial.X - 1) := by
  refine stirlingRatioPoly_succ_eq_of_rec le_rfl _ ?_
  rw [stirlingRatioPoly_one]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Nat.cast_one, mul_one]
  ring

/-- Table 3 row $\ell = 3$: $r_3(X) = \frac{1}{2} X (X - 1)$. -/
theorem stirlingRatioPoly_three :
    stirlingRatioPoly 3 = Polynomial.C (1 / 2 : ℚ) * (Polynomial.X * (Polynomial.X - 1)) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_two]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Nat.cast_ofNat]
  ring

/-- Table 3 row $\ell = 4$: $r_4(X) = \frac{1}{48}(15 X^3 - 30 X^2 + 5 X + 2)$. -/
theorem stirlingRatioPoly_four :
    stirlingRatioPoly 4 = Polynomial.C (1 / 48 : ℚ) *
      (15 * Polynomial.X ^ 3 - 30 * Polynomial.X ^ 2 + 5 * Polynomial.X + 2) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_three]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Table 3 row $\ell = 5$: $r_5(X) = \frac{1}{16} X (X - 1)(3 X^2 - 7 X - 2)$. -/
theorem stirlingRatioPoly_five :
    stirlingRatioPoly 5 = Polynomial.C (1 / 16 : ℚ) *
      (Polynomial.X * (Polynomial.X - 1) * (3 * Polynomial.X ^ 2 - 7 * Polynomial.X - 2)) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_four]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Table 3 row $\ell = 6$:
$r_6(X) = \frac{1}{576}(63 X^5 - 315 X^4 + 315 X^3 + 91 X^2 - 42 X - 16)$. -/
theorem stirlingRatioPoly_six :
    stirlingRatioPoly 6 = Polynomial.C (1 / 576 : ℚ) *
      (63 * Polynomial.X ^ 5 - 315 * Polynomial.X ^ 4 + 315 * Polynomial.X ^ 3 +
        91 * Polynomial.X ^ 2 - 42 * Polynomial.X - 16) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_five]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Table 3 row $\ell = 7$:
$r_7(X) = \frac{1}{144} X (X - 1)(9 X^4 - 54 X^3 + 51 X^2 + 58 X + 16)$. -/
theorem stirlingRatioPoly_seven :
    stirlingRatioPoly 7 = Polynomial.C (1 / 144 : ℚ) *
      (Polynomial.X * (Polynomial.X - 1) *
        (9 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 3 + 51 * Polynomial.X ^ 2 +
          58 * Polynomial.X + 16)) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_six]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Adjusted Table 3 row $\ell = 8$:
$r_8(X) = \frac{1}{3840}(135 X^7 - 1260 X^6 + 3150 X^5 - 840 X^4 - 2345 X^3 - 540 X^2 +
404 X + 144)$. -/
theorem stirlingRatioPoly_eight :
    stirlingRatioPoly 8 = Polynomial.C (1 / 3840 : ℚ) *
      (135 * Polynomial.X ^ 7 - 1260 * Polynomial.X ^ 6 + 3150 * Polynomial.X ^ 5 -
        840 * Polynomial.X ^ 4 - 2345 * Polynomial.X ^ 3 - 540 * Polynomial.X ^ 2 +
        404 * Polynomial.X + 144) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_seven]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Adjusted Table 3 row $\ell = 9$:
$r_9(X) = \frac{1}{768} X (X - 1)(15 X^6 - 165 X^5 + 465 X^4 + 17 X^3 - 648 X^2 - 548 X - 144)$.
-/
theorem stirlingRatioPoly_nine :
    stirlingRatioPoly 9 = Polynomial.C (1 / 768 : ℚ) *
      (Polynomial.X * (Polynomial.X - 1) *
        (15 * Polynomial.X ^ 6 - 165 * Polynomial.X ^ 5 + 465 * Polynomial.X ^ 4 +
          17 * Polynomial.X ^ 3 - 648 * Polynomial.X ^ 2 - 548 * Polynomial.X - 144)) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_eight]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Table 3 row $\ell = 10$:
$r_{10}(X) = \frac{1}{9216}(99 X^9 - 1485 X^8 + 6930 X^7 - 8778 X^6 - 8085 X^5 + 8195 X^4 +
11792 X^3 + 2068 X^2 - 2288 X - 768)$. -/
theorem stirlingRatioPoly_ten :
    stirlingRatioPoly 10 = Polynomial.C (1 / 9216 : ℚ) *
      (99 * Polynomial.X ^ 9 - 1485 * Polynomial.X ^ 8 + 6930 * Polynomial.X ^ 7 -
        8778 * Polynomial.X ^ 6 - 8085 * Polynomial.X ^ 5 + 8195 * Polynomial.X ^ 4 +
        11792 * Polynomial.X ^ 3 + 2068 * Polynomial.X ^ 2 - 2288 * Polynomial.X - 768) := by
  refine stirlingRatioPoly_succ_eq_of_rec (by omega) _ ?_
  rw [stirlingRatioPoly_nine]
  refine poly_eq_of_forall_eval_rat fun x ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Nat.cast_ofNat]
  ring

/-- Counterexample at $k = 10$ witnessing the misprinted linear and constant terms in row $\ell = 8$
of Table 3 (`-66262636 k + 596367504` vs `+404 k + 144`; at $k = 9$ both expressions happen to
agree, $-66262636 \cdot 9 + 596367504 = 3780 = 404 \cdot 9 + 144$, while for all $k \ge 10$ they
diverge). -/
theorem table4_row8_counterexample :
    (stirlingRatioPoly 8).eval (10 : ℚ) ≠
      (1 / 3840 : ℚ) * (135 * 10 ^ 7 - 1260 * 10 ^ 6 + 3150 * 10 ^ 5 - 840 * 10 ^ 4 -
        2345 * 10 ^ 3 - 540 * 10 ^ 2 - 66262636 * 10 + 596367504) := by
  rw [stirlingRatioPoly_eight]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num

/-- Counterexample at $k = 10$ (and degree mismatch $9 \ne 8$) witnessing the misprinted degree-$7$
inner factor in row $\ell = 9$ of Table 3. -/
theorem table4_row9_counterexample :
    (stirlingRatioPoly 9).eval (10 : ℚ) ≠
      (1 / 768 : ℚ) * (10 * (10 - 1) * (15 * 10 ^ 7 - 180 * 10 ^ 6 + 630 * 10 ^ 5 -
        448 * 10 ^ 4 - 665 * 10 ^ 3 + 100 * 10 ^ 2 + 404 * 10 - 144)) := by
  rw [stirlingRatioPoly_nine]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num

/-- Base closed form in Eq. (17): $s(k, k) = 1$ for all $k \in \mathbb{N}$. -/
theorem signedStirlingFirst_self_eq (k : ℕ) : Nat.signedStirlingFirst k k = 1 :=
  Nat.signedStirlingFirst_self k

/-- Second closed form in Eq. (17): $s(k, k - 1) = -\binom{k}{2}$ for $k \ge 1$. -/
theorem signedStirlingFirst_sub_one_eq {k : ℕ} (hk : 1 ≤ k) :
    Nat.signedStirlingFirst k (k - 1) = -(k.choose 2 : ℤ) := by
  have h := signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (ℓ := 1) le_rfl hk
  rw [stirlingRatioPoly_one, Polynomial.eval_one] at h
  norm_num at h
  exact_mod_cast h

/-- Third closed form in Eq. (17):
$s(k, k - 2) = \frac{3k - 1}{4} \binom{k}{3}$ for $k \ge 1$ (equivalently
$4\, s(k, k - 2) = (3k - 1) \binom{k}{3}$ in $\mathbb{Z}$). -/
theorem signedStirlingFirst_sub_two_eq {k : ℕ} (hk : 1 ≤ k) :
    (Nat.signedStirlingFirst k (k - 2) : ℚ) =
      ((3 * (k : ℚ) - 1) / 4) * (k.choose 3 : ℚ) := by
  have h := signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (ℓ := 2) (by omega) hk
  rw [stirlingRatioPoly_two, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one] at h
  rw [h]; ring

/-- Fourth closed form in Eq. (17):
$s(k, k - 3) = -\binom{k}{2} \binom{k}{4}$ for $k \ge 1$. -/
theorem signedStirlingFirst_sub_three_eq {k : ℕ} (hk : 1 ≤ k) :
    Nat.signedStirlingFirst k (k - 3) = -((k.choose 2 : ℤ) * (k.choose 4 : ℤ)) := by
  have h := signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (ℓ := 3) (by omega) hk
  rw [stirlingRatioPoly_three, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at h
  have hch : (k.choose 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_eq : (k * (k - 1) : ℕ) / 2 * 2 = k * (k - 1) :=
        Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      have hq : ((k * (k - 1) / 2 : ℕ) : ℚ) * 2 = (k : ℚ) * ((k : ℚ) - 1) := by
        have := congrArg (Nat.cast (R := ℚ)) hk_eq
        simpa [Nat.cast_sub hk] using this
      linarith
  have hq : (Nat.signedStirlingFirst k (k - 3) : ℚ) = -((k.choose 2 : ℚ) * (k.choose 4 : ℚ)) := by
    rw [h, hch]; ring
  exact_mod_cast hq

/-- Fifth closed form in Eq. (17):
$s(k, k - 4) = \frac{1}{48}(15 k^3 - 30 k^2 + 5 k + 2)\binom{k}{5}$ for $k \ge 1$. -/
theorem signedStirlingFirst_sub_four_eq {k : ℕ} (hk : 1 ≤ k) :
    (Nat.signedStirlingFirst k (k - 4) : ℚ) =
      (1 / 48 : ℚ) * (15 * (k : ℚ) ^ 3 - 30 * (k : ℚ) ^ 2 + 5 * (k : ℚ) + 2) *
        (k.choose 5 : ℚ) := by
  have h := signedStirlingFirst_sub_eq_choose_mul_stirlingRatioPoly (ℓ := 4) (by omega) hk
  rw [stirlingRatioPoly_four] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X] at h
  rw [h]; ring

/-! ### 2. Closed-Form Leading Polynomial Coefficients $C_{k, k - \ell}$ ($\ell = 0, \dots, 4$) -/

private noncomputable def negLogSincShift : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (negLogSincEvenSeries ℚ)

private noncomputable def negLogSincUnit : PowerSeries ℚ :=
  (6 : ℚ) • negLogSincShift - 1

private lemma X_mul_negLogSincShift : PowerSeries.X * negLogSincShift = negLogSincEvenSeries ℚ := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, negLogSincShift, PowerSeries.coeff_mk]

private lemma coeff_one_through_five_negLogSincEvenSeries :
    PowerSeries.coeff 1 (negLogSincEvenSeries ℚ) = 1 / 6 ∧
    PowerSeries.coeff 2 (negLogSincEvenSeries ℚ) = 1 / 180 ∧
    PowerSeries.coeff 3 (negLogSincEvenSeries ℚ) = 1 / 2835 ∧
    PowerSeries.coeff 4 (negLogSincEvenSeries ℚ) = 1 / 37800 ∧
    PowerSeries.coeff 5 (negLogSincEvenSeries ℚ) = 1 / 467775 := by
  have hc : ∀ k, PowerSeries.coeff k (negLogSincEvenSeries ℚ) = (genCosecantPoly k).coeff 1 :=
    fun k ↦ by
      change PowerSeries.coeff k (negLogSincEvenSeries ℚ) = cosecantPolyCoeff k 1
      rw [cosecantPolyCoeff_eq_exp_coeff]
      simp
  have h1 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (genCosecant_table2_one Polynomial.X)
  have h2 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (genCosecant_table2_two Polynomial.X)
  have h3 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (genCosecant_table2_three Polynomial.X)
  have h4 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (genCosecant_table2_four Polynomial.X)
  have h5 := congrArg (fun p : Polynomial ℚ ↦ p.coeff 1) (genCosecant_table2_five Polynomial.X)
  simp only [genCosecant_X, Polynomial.algebraMap_eq] at h1 h2 h3 h4 h5
  simp only [hc, h1, h2, h3, h4, h5, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num [Nat.factorial]

private lemma negLogSincUnit_constantCoeff : PowerSeries.constantCoeff negLogSincUnit = 0 := by
  rw [negLogSincUnit, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_smul, smul_eq_mul, negLogSincShift, PowerSeries.coeff_mk]
  change 6 * PowerSeries.coeff 1 (negLogSincEvenSeries ℚ) - 1 = 0
  rw [coeff_one_through_five_negLogSincEvenSeries.1]
  norm_num

private lemma coeff_negLogSincUnit_one_to_four :
    PowerSeries.coeff 1 negLogSincUnit = 1 / 30 ∧
    PowerSeries.coeff 2 negLogSincUnit = 2 / 945 ∧
    PowerSeries.coeff 3 negLogSincUnit = 1 / 6300 ∧
    PowerSeries.coeff 4 negLogSincUnit = 2 / 155925 := by
  have hU : ∀ r ≥ 1, PowerSeries.coeff r negLogSincUnit =
      6 * PowerSeries.coeff (r + 1) (negLogSincEvenSeries ℚ) := fun r hr ↦ by
    rw [negLogSincUnit, map_sub, PowerSeries.coeff_smul, smul_eq_mul, negLogSincShift,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right (by omega : r ≠ 0)]
    change 6 * PowerSeries.coeff (r + 1) (negLogSincEvenSeries ℚ) - 0 = _
    ring
  obtain ⟨_, h2, h3, h4, h5⟩ := coeff_one_through_five_negLogSincEvenSeries
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU 1 le_rfl, h2]; norm_num
  · rw [hU 2 (by omega), h3]; norm_num
  · rw [hU 3 (by omega), h4]; norm_num
  · rw [hU 4 (by omega), h5]; norm_num

private lemma coeff_negLogSincUnit_pow :
    PowerSeries.coeff 1 (negLogSincUnit ^ 1) = 1 / 30 ∧
    PowerSeries.coeff 2 (negLogSincUnit ^ 1) = 2 / 945 ∧
    PowerSeries.coeff 2 (negLogSincUnit ^ 2) = 1 / 900 ∧
    PowerSeries.coeff 3 (negLogSincUnit ^ 1) = 1 / 6300 ∧
    PowerSeries.coeff 3 (negLogSincUnit ^ 2) = 2 / 14175 ∧
    PowerSeries.coeff 3 (negLogSincUnit ^ 3) = 1 / 27000 ∧
    PowerSeries.coeff 4 (negLogSincUnit ^ 1) = 2 / 155925 ∧
    PowerSeries.coeff 4 (negLogSincUnit ^ 2) = 269 / 17860500 ∧
    PowerSeries.coeff 4 (negLogSincUnit ^ 3) = 1 / 141750 ∧
    PowerSeries.coeff 4 (negLogSincUnit ^ 4) = 1 / 810000 := by
  have hc0 : PowerSeries.constantCoeff negLogSincUnit = 0 := negLogSincUnit_constantCoeff
  have h0 : PowerSeries.coeff 0 negLogSincUnit = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hc0]
  obtain ⟨u1, u2, u3, u4⟩ := coeff_negLogSincUnit_one_to_four
  have hsq0 : PowerSeries.coeff 0 (negLogSincUnit ^ 2) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hc0, zero_pow (by decide)]
  have hsq1 : PowerSeries.coeff 1 (negLogSincUnit ^ 2) = 0 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0]
  have hsq2 : PowerSeries.coeff 2 (negLogSincUnit ^ 2) = 1 / 900 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, u1]; norm_num
  have hsq3 : PowerSeries.coeff 3 (negLogSincUnit ^ 2) = 2 / 14175 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, u1, u2]; norm_num
  have hsq4 : PowerSeries.coeff 4 (negLogSincUnit ^ 2) = 269 / 17860500 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [h0, u1, u2, u3]; norm_num
  have hcu0 : PowerSeries.coeff 0 (negLogSincUnit ^ 3) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hc0, zero_pow (by decide)]
  have hcu1 : PowerSeries.coeff 1 (negLogSincUnit ^ 3) = 0 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, hsq0, hsq1]
  have hcu2 : PowerSeries.coeff 2 (negLogSincUnit ^ 3) = 0 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, hsq0, hsq1]
  have hcu3 : PowerSeries.coeff 3 (negLogSincUnit ^ 3) = 1 / 27000 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, u1, hsq0, hsq1, hsq2]; norm_num
  have hcu4 : PowerSeries.coeff 4 (negLogSincUnit ^ 3) = 1 / 141750 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [h0, u1, u2, hsq0, hsq1, hsq2, hsq3]; norm_num
  have hq4 : PowerSeries.coeff 4 (negLogSincUnit ^ 4) = 1 / 810000 := by
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [h0, u1, hcu0, hcu1, hcu2, hcu3]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [u1, u2, u3, u4, hsq2, hsq3, hsq4,
    hcu3, hcu4, hq4]

private lemma cosecantPolyCoeff_sub_eq_sum {k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hk : ℓ + 1 ≤ k) :
    cosecantPolyCoeff k (k - ℓ) =
      (1 / ((6 : ℚ) ^ (k - ℓ) * ((k - ℓ - 1).factorial : ℚ))) *
        ∑ r ∈ Finset.Icc 1 ℓ,
          (((k - ℓ - 1).descFactorial (r - 1) : ℚ) / (r.factorial : ℚ)) *
            PowerSeries.coeff ℓ (negLogSincUnit ^ r) := by
  set m := k - ℓ
  have hm1 : 1 ≤ m := by omega
  have hmk : m + ℓ = k := Nat.sub_add_cancel (by omega)
  have hL : negLogSincEvenSeries ℚ =
      (1 / 6 : ℚ) • (PowerSeries.X * (1 + negLogSincUnit)) := by
    rw [negLogSincUnit, show (1 + ((6 : ℚ) • negLogSincShift - 1)) =
        (6 : ℚ) • negLogSincShift by ring, mul_smul_comm, X_mul_negLogSincShift, smul_smul]
    norm_num
  rw [cosecantPolyCoeff_eq_exp_coeff, hL, smul_pow, mul_pow, map_smul, smul_eq_mul,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : m ≤ k), show k - m = ℓ by omega,
    add_comm (1 : PowerSeries ℚ) negLogSincUnit, add_pow]
  have hsplit : PowerSeries.coeff ℓ (∑ r ∈ Finset.range (m + 1),
      negLogSincUnit ^ r * (1 : PowerSeries ℚ) ^ (m - r) * ((m.choose r : ℕ) : PowerSeries ℚ)) =
      ∑ r ∈ Finset.Icc 1 ℓ, (m.choose r : ℚ) * PowerSeries.coeff ℓ (negLogSincUnit ^ r) := by
    rw [map_sum]
    have hkill : ∀ r, ℓ < r → PowerSeries.coeff ℓ (negLogSincUnit ^ r) = 0 := fun r hr ↦ by
      have hord : (ℓ : ℕ∞) < PowerSeries.order (negLogSincUnit ^ r) :=
        (Nat.cast_lt.mpr hr).trans_le
          (PowerSeries.le_order_pow_of_constantCoeff_eq_zero r negLogSincUnit_constantCoeff)
      exact PowerSeries.coeff_of_lt_order _ hord
    have hℓ0 : ℓ ≠ 0 := by omega
    have h0 : PowerSeries.coeff ℓ (negLogSincUnit ^ 0 * (1 : PowerSeries ℚ) ^ (m - 0) *
        ((m.choose 0 : ℕ) : PowerSeries ℚ)) = 0 := by
      simp [PowerSeries.coeff_one, hℓ0]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < m + 1), h0, zero_add,
      ← Finset.Ico_add_one_right_eq_Icc]
    have hterm : ∀ r, PowerSeries.coeff ℓ (negLogSincUnit ^ r * (1 : PowerSeries ℚ) ^ (m - r) *
        ((m.choose r : ℕ) : PowerSeries ℚ)) =
        (m.choose r : ℚ) * PowerSeries.coeff ℓ (negLogSincUnit ^ r) := fun r ↦ by
      rw [one_pow, mul_one, ← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_mul_C]
      change PowerSeries.coeff ℓ (negLogSincUnit ^ r) * (m.choose r : ℚ) = _
      ring
    simp_rw [hterm]
    rcases le_or_gt m ℓ with hmℓ | hmℓ
    · refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : m + 1 ≤ ℓ + 1)) ?_
      intro r hr hnot
      rw [Finset.mem_Ico] at hr hnot
      have hm_lt_r : m < r := by omega
      simp [Nat.choose_eq_zero_of_lt hm_lt_r]
    · symm
      refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega : ℓ + 1 ≤ m + 1)) ?_
      intro r hr hnot
      rw [Finset.mem_Ico] at hr hnot
      rw [hkill r (by omega), mul_zero]
  rw [hsplit, show (1 / 6 : ℚ) ^ m = ((6 : ℚ) ^ m)⁻¹ by rw [one_div, inv_pow],
    ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrel : (m.choose r : ℚ) / (m.factorial : ℚ) =
      ((m - 1).descFactorial (r - 1) : ℚ) / (((m - 1).factorial : ℚ) * (r.factorial : ℚ)) := by
    rcases le_or_gt r m with hrm | hrm
    · have h1 : m.choose r * r.factorial * (m - r).factorial = m.factorial :=
        Nat.choose_mul_factorial_mul_factorial hrm
      have h2 : (m - 1).descFactorial (r - 1) * (m - r).factorial = (m - 1).factorial := by
        have hsub : (m - 1) - (r - 1) = m - r := by omega
        have := Nat.factorial_mul_descFactorial (by omega : r - 1 ≤ m - 1)
        rw [hsub, mul_comm] at this
        exact this
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1_ne : ((m - 1).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
      have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hmr_ne : ((m - r).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
      have h1Q : (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) =
          (m.factorial : ℚ) := mod_cast h1
      have h2Q : ((m - 1).descFactorial (r - 1) : ℚ) * ((m - r).factorial : ℚ) =
          ((m - 1).factorial : ℚ) := mod_cast h2
      field_simp [hm_ne, hm1_ne, hr_ne]
      calc
        (m.choose r : ℚ) * ((m - 1).factorial : ℚ) * (r.factorial : ℚ)
            = ((m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ)) *
                ((m - 1).factorial : ℚ) / ((m - r).factorial : ℚ) := by
                field_simp [hmr_ne]
        _ = (m.factorial : ℚ) * ((m - 1).factorial : ℚ) / ((m - r).factorial : ℚ) := by
                rw [h1Q]
        _ = (m.factorial : ℚ) * (((m - 1).descFactorial (r - 1) : ℚ) * ((m - r).factorial : ℚ)) /
              ((m - r).factorial : ℚ) := by rw [h2Q]
        _ = (m.factorial : ℚ) * ((m - 1).descFactorial (r - 1) : ℚ) := by
                field_simp [hmr_ne]
    · have hch0 : m.choose r = 0 := Nat.choose_eq_zero_of_lt hrm
      have hdesc0 : (m - 1).descFactorial (r - 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [hch0, hdesc0]
  calc
    1 / (m.factorial : ℚ) * ((6 : ℚ) ^ m)⁻¹ * ((m.choose r : ℚ) *
        PowerSeries.coeff ℓ (negLogSincUnit ^ r))
        = (1 / (6 : ℚ) ^ m) * ((m.choose r : ℚ) / (m.factorial : ℚ)) *
            PowerSeries.coeff ℓ (negLogSincUnit ^ r) := by ring
    _ = (1 / (6 : ℚ) ^ m) *
          (((m - 1).descFactorial (r - 1) : ℚ) / (((m - 1).factorial : ℚ) * (r.factorial : ℚ))) *
          PowerSeries.coeff ℓ (negLogSincUnit ^ r) := by rw [hrel]
    _ = 1 / ((6 : ℚ) ^ m * ((m - 1).factorial : ℚ)) *
          (((m - 1).descFactorial (r - 1) : ℚ) / (r.factorial : ℚ) *
            PowerSeries.coeff ℓ (negLogSincUnit ^ r)) := by ring

/-- Leading coefficient formula Eq. (12):
$C_{k, k} = \frac{1}{(3!)^k\, k!}$ for all $k \in \mathbb{N}$. -/
theorem cosecantPolyCoeff_self (k : ℕ) :
    cosecantPolyCoeff k k = 1 / (((Nat.factorial 3 : ℚ) ^ k) * (k.factorial : ℚ)) := by
  rw [cosecantPolyCoeff_eq_exp_coeff]
  have hL : negLogSincEvenSeries ℚ =
      (1 / 6 : ℚ) • (PowerSeries.X * (1 + negLogSincUnit)) := by
    rw [negLogSincUnit, show (1 + ((6 : ℚ) • negLogSincShift - 1)) =
        (6 : ℚ) • negLogSincShift by ring, mul_smul_comm, X_mul_negLogSincShift, smul_smul]
    norm_num
  rw [hL, smul_pow, mul_pow, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_add,
    map_one, negLogSincUnit_constantCoeff, add_zero, one_pow, mul_one,
    show (1 / 6 : ℚ) ^ k = ((6 : ℚ) ^ k)⁻¹ by rw [one_div, inv_pow]]
  norm_num [Nat.factorial, one_div]

/-- Second leading coefficient formula Eq. (13):
$C_{k, k - 1} = \frac{1}{5 \cdot (3!)^k\, (k - 2)!}$ for $k \ge 2$. -/
theorem cosecantPolyCoeff_sub_one {k : ℕ} (hk : 2 ≤ k) :
    cosecantPolyCoeff k (k - 1) =
      1 / (5 * ((Nat.factorial 3 : ℚ) ^ k) * ((k - 2).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_eq_sum le_rfl hk, show Finset.Icc 1 1 = {1} by decide,
    Finset.sum_singleton, show k - 1 - 1 = k - 2 by omega, Nat.sub_self,
    Nat.descFactorial_zero, Nat.cast_one, Nat.factorial_one, Nat.cast_one, div_one, one_mul,
    coeff_negLogSincUnit_pow.1]
  have hpow : (6 : ℚ) ^ k = 6 * (6 : ℚ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  norm_num [Nat.factorial]
  rw [hpow]
  ring

/-- Two-partition formula (Eq. (13)) for $C_{k, k - 1}$ ($k \ge 2$):
$$C_{k, k-1} = \frac{1}{(3!)^k k!} \sum_{i=1}^{k-1} i -
  \frac{1}{5! \cdot (3!)^{k-2} (k-2)!}.$$ -/
theorem cosecantPolyCoeff_sub_one_eq_two_partitions {k : ℕ} (hk : 2 ≤ k) :
    cosecantPolyCoeff k (k - 1) =
      (1 / ((Nat.factorial 3 : ℚ) ^ k * (k.factorial : ℚ))) *
          ∑ i ∈ Finset.Ico 1 k, (i : ℚ) -
        1 / ((Nat.factorial 5 : ℚ) * (Nat.factorial 3 : ℚ) ^ (k - 2) *
          ((k - 2).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_one hk]
  have hsum : ∑ i ∈ Finset.Ico 1 k, (i : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    have h0 : (∑ i ∈ Finset.range k, i) * 2 = k * (k - 1) := Finset.sum_range_id_mul_two k
    have h0' : (∑ i ∈ Finset.Ico 1 k, i) * 2 = k * (k - 1) := by
      rw [← h0, Finset.sum_range_eq_add_Ico _ (by omega : 0 < k), zero_add]
    have hq : (∑ i ∈ Finset.Ico 1 k, (i : ℚ)) * 2 = (k : ℚ) * ((k : ℚ) - 1) := by
      have := congrArg (Nat.cast (R := ℚ)) h0'
      rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at this
      simpa using this
    linarith
  have hfac_k : (k.factorial : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k - 2).factorial : ℚ) := by
    have h1 : k.factorial = k * (k - 1) * (k - 2).factorial := by
      have hA : k.factorial = k * (k - 1).factorial :=
        (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hB : (k - 1).factorial = (k - 1) * (k - 2).factorial :=
        (Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)).symm
      rw [hA, hB]; ring
    have := congrArg (Nat.cast (R := ℚ)) h1
    simpa [Nat.cast_sub (by omega : 1 ≤ k)] using this
  have hpow : (6 : ℚ) ^ k = 36 * (6 : ℚ) ^ (k - 2) := by
    conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    ring
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hfac_ne : ((k - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6_ne : (6 : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  norm_num [Nat.factorial]
  rw [hsum, hfac_k, hpow]
  field_simp [hk_ne, hk1_ne, hfac_ne, h6_ne]
  ring

/-- Counterexample at $k = 2$ witnessing that the middle expression in Eq. (13)
is missing the factorial on `5!` (`1 / (5 * (3!)^(k-2) * (k-2)!)` vs
`1 / (5! * (3!)^(k-2) * (k-2)!)`). -/
theorem cosecantPolyCoeff_sub_one_ne_paper_mid :
    cosecantPolyCoeff 2 1 ≠
      (1 / ((Nat.factorial 3 : ℚ) ^ 2 * (Nat.factorial 2 : ℚ))) *
          ∑ i ∈ Finset.Ico (1 : ℕ) 2, (i : ℚ) -
        1 / (5 * (Nat.factorial 3 : ℚ) ^ (2 - 2) * ((2 - 2).factorial : ℚ)) := by
  have h := cosecantPolyCoeff_sub_one (k := 2) le_rfl
  norm_num [Nat.factorial, Finset.sum_Ico_succ_top] at h ⊢
  rw [h]
  norm_num

/-- Four-partition Stirling identity Eq. (18) for $C_{k, k - 2}$ ($k \ge 4$):
$$C_{k, k-2} = \frac{s(k, k-2)}{(3!)^k k!} + \frac{s(k-1, k-2)}{5! (3!)^{k-2}(k-2)!}
  + \frac{s(k-2, k-2)}{7! (3!)^{k-3}(k-3)!}
  + \frac{s(k-2, k-2)}{2! (5!)^2 (3!)^{k-4}(k-4)!}.$$ -/
theorem cosecantPolyCoeff_sub_two_eq_stirling {k : ℕ} (hk : 4 ≤ k) :
    cosecantPolyCoeff k (k - 2) =
      (Nat.signedStirlingFirst k (k - 2) : ℚ) /
          ((Nat.factorial 3 : ℚ) ^ k * (k.factorial : ℚ)) +
        (Nat.signedStirlingFirst (k - 1) (k - 2) : ℚ) /
          ((Nat.factorial 5 : ℚ) * (Nat.factorial 3 : ℚ) ^ (k - 2) *
            ((k - 2).factorial : ℚ)) +
        (Nat.signedStirlingFirst (k - 2) (k - 2) : ℚ) /
          ((Nat.factorial 7 : ℚ) * (Nat.factorial 3 : ℚ) ^ (k - 3) *
            ((k - 3).factorial : ℚ)) +
        (Nat.signedStirlingFirst (k - 2) (k - 2) : ℚ) /
          ((Nat.factorial 2 : ℚ) * (Nat.factorial 5 : ℚ) ^ 2 * (Nat.factorial 3 : ℚ) ^ (k - 4) *
            ((k - 4).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_eq_sum (by omega : 1 ≤ 2) (by omega : 2 + 1 ≤ k),
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide), show k - 2 - 1 = k - 3 by omega]
  simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.factorial_one,
    show Nat.factorial 2 = 2 by decide, Nat.cast_one, Nat.cast_ofNat, div_one, one_mul,
    coeff_negLogSincUnit_pow.2.1, coeff_negLogSincUnit_pow.2.2.1]
  rw [signedStirlingFirst_sub_two_eq (by omega : 1 ≤ k)]
  have hs2 : Nat.signedStirlingFirst (k - 1) (k - 2) = -((k - 1).choose 2 : ℤ) := by
    have h := signedStirlingFirst_sub_one_eq (k := k - 1) (by omega)
    simpa [show k - 1 - 1 = k - 2 by omega] using h
  rw [hs2, signedStirlingFirst_self_eq]
  have hch3 : (k.choose 3 : ℚ) =
      (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
    have h1 : k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose k 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at this
      have hf3 : Nat.factorial 3 = 6 := by decide
      rw [hf3] at this; linarith
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at this
    linarith
  have hch2 : ((k - 1).choose 2 : ℚ) = ((k : ℚ) - 1) * ((k : ℚ) - 2) / 2 := by
    have h1 : (k - 1).choose 2 * 2 = (k - 1) * (k - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (k - 1) 2
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, show k - 1 - 1 = k - 2 by omega] at this
      have hf2 : Nat.factorial 2 = 2 := by decide
      rw [hf2] at this; linarith
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k)] at this
    linarith
  have hk_fac : (k.factorial : ℚ) =
      (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) * ((k : ℚ) - 3) * ((k - 4).factorial : ℚ) := by
    have h1 : k.factorial = k * (k - 1) * (k - 2) * (k - 3) * (k - 4).factorial := by
      have f1 := (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have f2 := (Nat.mul_factorial_pred (by omega : k - 1 ≠ 0)).symm
      have f3 := (Nat.mul_factorial_pred (by omega : k - 2 ≠ 0)).symm
      have f4 := (Nat.mul_factorial_pred (by omega : k - 3 ≠ 0)).symm
      rw [show k - 1 - 1 = k - 2 by omega] at f2
      rw [show k - 2 - 1 = k - 3 by omega] at f3
      rw [show k - 3 - 1 = k - 4 by omega] at f4
      rw [f1, f2, f3, f4]; ring
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ k)] at this
    exact this
  have hk2_fac : ((k - 2).factorial : ℚ) =
      ((k : ℚ) - 2) * ((k : ℚ) - 3) * ((k - 4).factorial : ℚ) := by
    have h1 : (k - 2).factorial = (k - 2) * (k - 3) * (k - 4).factorial := by
      have f3 := (Nat.mul_factorial_pred (by omega : k - 2 ≠ 0)).symm
      have f4 := (Nat.mul_factorial_pred (by omega : k - 3 ≠ 0)).symm
      rw [show k - 2 - 1 = k - 3 by omega] at f3
      rw [show k - 3 - 1 = k - 4 by omega] at f4
      rw [f3, f4]; ring
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k)] at this
    exact this
  have hk3_fac : ((k - 3).factorial : ℚ) = ((k : ℚ) - 3) * ((k - 4).factorial : ℚ) := by
    have h1 : (k - 3).factorial = (k - 3) * (k - 4).factorial := by
      have f4 := (Nat.mul_factorial_pred (by omega : k - 3 ≠ 0)).symm
      rwa [show k - 3 - 1 = k - 4 by omega] at f4
    have := congrArg (Nat.cast (R := ℚ)) h1
    push_cast [Nat.cast_sub (by omega : 3 ≤ k)] at this
    exact this
  have hp_k : (6 : ℚ) ^ k = 1296 * (6 : ℚ) ^ (k - 4) := by
    conv_lhs => rw [show k = (k - 4) + 4 by omega, pow_add]
    ring
  have hp_k2 : (6 : ℚ) ^ (k - 2) = 36 * (6 : ℚ) ^ (k - 4) := by
    conv_lhs => rw [show k - 2 = (k - 4) + 2 by omega, pow_add]
    ring
  have hp_k3 : (6 : ℚ) ^ (k - 3) = 6 * (6 : ℚ) ^ (k - 4) := by
    conv_lhs => rw [show k - 3 = (k - 4) + 1 by omega, pow_succ, mul_comm]
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hk2_ne : (k : ℚ) - 2 ≠ 0 := by
    have : (2 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 2 < k)
    linarith
  have hk3_ne : (k : ℚ) - 3 ≠ 0 := by
    have : (3 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 3 < k)
    linarith
  have hf_ne : ((k - 4).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6_ne : (6 : ℚ) ^ (k - 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  norm_num [Nat.factorial]
  rw [hch3, hch2, hk_fac, hk2_fac, hk3_fac, hp_k, hp_k2, hp_k3,
    show ((k - 3 : ℕ) : ℚ) = (k : ℚ) - 3 by rw [Nat.cast_sub (by omega)]; norm_num]
  field_simp [hk_ne, hk1_ne, hk2_ne, hk3_ne, hf_ne, h6_ne]
  ring

/-- Third leading coefficient formula Eq. (19):
$C_{k, k - 2} = \frac{21 k + 17}{175 \cdot (3!)^{k + 1} (k - 3)!}$ for $k \ge 3$. -/
theorem cosecantPolyCoeff_sub_two {k : ℕ} (hk : 3 ≤ k) :
    cosecantPolyCoeff k (k - 2) =
      (21 * (k : ℚ) + 17) /
        (175 * ((Nat.factorial 3 : ℚ) ^ (k + 1)) * ((k - 3).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_eq_sum (by omega : 1 ≤ 2) hk,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    show k - 2 - 1 = k - 3 by omega, Nat.sub_self, Nat.descFactorial_zero,
    show 2 - 1 = 1 by rfl, Nat.descFactorial_one,
    Nat.factorial_one, show Nat.factorial 2 = 2 by decide, Nat.cast_one, Nat.cast_ofNat, div_one,
    one_mul, coeff_negLogSincUnit_pow.2.1, coeff_negLogSincUnit_pow.2.2.1,
    Nat.cast_sub (by omega : 3 ≤ k)]
  have hp1 : (6 : ℚ) ^ (k + 1) = 6 ^ 3 * (6 : ℚ) ^ (k - 2) := by
    conv_lhs => rw [show k + 1 = (k - 2) + 3 by omega, pow_add, mul_comm]
  norm_num [Nat.factorial]
  rw [hp1]
  have hf_ne : ((k - 3).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6_ne : (6 : ℚ) ^ (k - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf_ne, h6_ne]
  ring

/-- Fourth leading coefficient formula Eq. (24):
$C_{k, k - 3} = \frac{k^2 + 17 k / 7}{125 \cdot (3!)^{k + 1} (k - 4)!}$ for $k \ge 4$. -/
theorem cosecantPolyCoeff_sub_three {k : ℕ} (hk : 4 ≤ k) :
    cosecantPolyCoeff k (k - 3) =
      ((k : ℚ) ^ 2 + 17 * (k : ℚ) / 7) /
        (125 * ((Nat.factorial 3 : ℚ) ^ (k + 1)) * ((k - 4).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_eq_sum (by omega : 1 ≤ 3) hk,
    show Finset.Icc 1 3 = {1, 2, 3} by decide]
  have hsum : ∑ r ∈ ({1, 2, 3} : Finset ℕ),
      (((k - 3 - 1).descFactorial (r - 1) : ℚ) / (r.factorial : ℚ)) *
        PowerSeries.coeff 3 (negLogSincUnit ^ r) =
      1 / 6300 + ((k - 4 : ℚ) / 2) * (2 / 14175) +
        ((k - 4 : ℚ) * (k - 5 : ℚ) / 6) * (1 / 27000) := by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show k - 3 - 1 = k - 4 by omega, Nat.sub_self, Nat.descFactorial_zero,
      show 2 - 1 = 1 by rfl, Nat.descFactorial_one,
      show 3 - 1 = 2 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
      Nat.factorial_one, show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide,
      coeff_negLogSincUnit_pow.2.2.2.1, coeff_negLogSincUnit_pow.2.2.2.2.1,
      coeff_negLogSincUnit_pow.2.2.2.2.2.1]
    rcases eq_or_ne k 4 with rfl | hk4
    · norm_num
    · rw [show k - 4 - 1 = k - 5 by omega, Nat.cast_mul, Nat.cast_sub (by omega : 4 ≤ k),
        Nat.cast_sub (by omega : 5 ≤ k)]
      push_cast; ring
  rw [hsum, show k - 3 - 1 = k - 4 by omega]
  have hp1 : (6 : ℚ) ^ (k + 1) = 6 ^ 4 * (6 : ℚ) ^ (k - 3) := by
    conv_lhs => rw [show k + 1 = (k - 3) + 4 by omega, pow_add, mul_comm]
  norm_num [Nat.factorial]
  rw [hp1]
  have hf_ne : ((k - 4).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6_ne : (6 : ℚ) ^ (k - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf_ne, h6_ne]
  ring

/-- Linear system Eqs. (21)–(23) determining $(a, b, c) = (6/125, 102/875, 0)$ in
Eq. (20) from $C_{4, 1}, C_{5, 2}, C_{6, 3}$. -/
theorem cosecantPolyCoeff_sub_three_system :
    let a : ℚ := 6 / 125
    let b : ℚ := 102 / 875
    let c : ℚ := 0
    cosecantPolyCoeff 4 1 =
        (16 * a + 4 * b + c) / ((Nat.factorial 3 : ℚ) ^ 6 * (Nat.factorial 0 : ℚ)) ∧
    cosecantPolyCoeff 5 2 =
        (25 * a + 5 * b + c) / ((Nat.factorial 3 : ℚ) ^ 7 * (Nat.factorial 1 : ℚ)) ∧
    cosecantPolyCoeff 6 3 =
        (36 * a + 6 * b + c) / ((Nat.factorial 3 : ℚ) ^ 8 * (Nat.factorial 2 : ℚ)) ∧
    16 * a + 4 * b + c = 216 / 175 ∧
    25 * a + 5 * b + c = 312 / 175 ∧
    36 * a + 6 * b + c = 2124 / 875 := by
  have h4 := cosecantPolyCoeff_sub_three (k := 4) le_rfl
  have h5 := cosecantPolyCoeff_sub_three (k := 5) (by omega)
  have h6 := cosecantPolyCoeff_sub_three (k := 6) (by omega)
  norm_num [Nat.factorial] at h4 h5 h6
  dsimp only
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩ <;> linarith

/-- Spot check at $k = 8$ for Eq. (24) matching Table 2:
$C_{8, 5} = \frac{73}{26453952000} = \frac{2}{45 \cdot 18!} \cdot 397517120$. -/
theorem cosecantPolyCoeff_eight_five :
    cosecantPolyCoeff 8 5 = 73 / 26453952000 ∧
      (73 / 26453952000 : ℚ) = (2 / (45 * (Nat.factorial 18 : ℚ))) * 397517120 := by
  have h := cosecantPolyCoeff_sub_three (k := 8) (by omega)
  norm_num [Nat.factorial] at h
  exact ⟨h, by norm_num [Nat.factorial]⟩

/-- Fifth leading coefficient formula Eq. (26):
$C_{k, k - 4} =
\frac{3(3 k^3 + \frac{102}{7} k^2 + \frac{289}{49} k - \frac{11170}{539})}{625\, (3!)^{k+3} (k-5)!}$
for $k \ge 5$. -/
theorem cosecantPolyCoeff_sub_four {k : ℕ} (hk : 5 ≤ k) :
    cosecantPolyCoeff k (k - 4) =
      3 * (3 * (k : ℚ) ^ 3 + 102 * (k : ℚ) ^ 2 / 7 + 289 * (k : ℚ) / 49 - 11170 / 539) /
        (625 * ((Nat.factorial 3 : ℚ) ^ (k + 3)) * ((k - 5).factorial : ℚ)) := by
  rw [cosecantPolyCoeff_sub_eq_sum (by omega : 1 ≤ 4) hk,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  have hsum : ∑ r ∈ ({1, 2, 3, 4} : Finset ℕ),
      (((k - 4 - 1).descFactorial (r - 1) : ℚ) / (r.factorial : ℚ)) *
        PowerSeries.coeff 4 (negLogSincUnit ^ r) =
      2 / 155925 +
        ((k - 5 : ℚ) / 2) * (269 / 17860500) +
        ((k - 5 : ℚ) * (k - 6 : ℚ) / 6) * (1 / 141750) +
        ((k - 5 : ℚ) * (k - 6 : ℚ) * (k - 7 : ℚ) / 24) * (1 / 810000) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show k - 4 - 1 = k - 5 by omega, Nat.sub_self, Nat.descFactorial_zero,
      show 2 - 1 = 1 by rfl, Nat.descFactorial_one,
      show 3 - 1 = 2 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one,
      show 4 - 1 = 3 by rfl, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.factorial_one,
      show Nat.factorial 2 = 2 by decide, show Nat.factorial 3 = 6 by decide,
      show Nat.factorial 4 = 24 by decide,
      coeff_negLogSincUnit_pow.2.2.2.2.2.2.1,
      coeff_negLogSincUnit_pow.2.2.2.2.2.2.2.1,
      coeff_negLogSincUnit_pow.2.2.2.2.2.2.2.2.1,
      coeff_negLogSincUnit_pow.2.2.2.2.2.2.2.2.2]
    rcases eq_or_ne k 5 with rfl | hk5
    · norm_num
    · rcases eq_or_ne k 6 with rfl | hk6
      · norm_num
      · rw [show k - 5 - 1 = k - 6 by omega, show k - 5 - 2 = k - 7 by omega,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 5 ≤ k), Nat.cast_sub (by omega : 6 ≤ k),
          Nat.cast_sub (by omega : 7 ≤ k)]
        push_cast; ring
  rw [hsum, show k - 4 - 1 = k - 5 by omega]
  have hp1 : (6 : ℚ) ^ (k + 3) = 6 ^ 7 * (6 : ℚ) ^ (k - 4) := by
    conv_lhs => rw [show k + 3 = (k - 4) + 7 by omega, pow_add, mul_comm]
  norm_num [Nat.factorial]
  rw [hp1]
  have hf_ne : ((k - 5).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h6_ne : (6 : ℚ) ^ (k - 4) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hf_ne, h6_ne]
  ring

/-- Spot check at $k = 9$ for Eq. (26) matching Table 2:
$C_{9, 5} = \frac{229051}{733303549440000}$. -/
theorem cosecantPolyCoeff_nine_five :
    cosecantPolyCoeff 9 5 = 229051 / 733303549440000 := by
  have h := cosecantPolyCoeff_sub_four (k := 9) (by omega)
  norm_num [Nat.factorial] at h ⊢
  exact h

/-! ### 3. Four-Term Large-$|\rho|$ Asymptotic Approximation Eq. (27) and Table 4 -/

/-- Four-term large-$|\rho|$ asymptotic approximation Eq. (27) to $c_{\rho, k}$
for $k \ge 4$ (for $k < 4$, only the defined leading terms are nonvanishing via truncated
subtraction, and all theorems below restrict to $k \ge 4$):
$$\frac{\rho^k}{(3!)^k k!} + \frac{\rho^{k-1}}{5 (3!)^k (k-2)!} +
  \frac{(21k + 17) \rho^{k-2}}{175 (3!)^{k+1} (k-3)!} +
  \frac{(k^2 + 17k/7) \rho^{k-3}}{125 (3!)^{k+1} (k-4)!}.$$ -/
noncomputable def genCosecantApprox {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) : R :=
  algebraMap ℚ R (1 / ((Nat.factorial 3 : ℚ) ^ k * (k.factorial : ℚ))) * ρ ^ k +
    algebraMap ℚ R (1 / (5 * (Nat.factorial 3 : ℚ) ^ k * ((k - 2).factorial : ℚ))) * ρ ^ (k - 1) +
    algebraMap ℚ R ((21 * (k : ℚ) + 17) /
      (175 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 3).factorial : ℚ))) * ρ ^ (k - 2) +
    algebraMap ℚ R (((k : ℚ) ^ 2 + 17 * (k : ℚ) / 7) /
      (125 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 4).factorial : ℚ))) * ρ ^ (k - 3)

/-- Definitional expansion of `genCosecantApprox`. -/
theorem genCosecantApprox_def {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecantApprox ρ k =
      algebraMap ℚ R (1 / ((Nat.factorial 3 : ℚ) ^ k * (k.factorial : ℚ))) * ρ ^ k +
        algebraMap ℚ R (1 / (5 * (Nat.factorial 3 : ℚ) ^ k * ((k - 2).factorial : ℚ))) *
          ρ ^ (k - 1) +
        algebraMap ℚ R ((21 * (k : ℚ) + 17) /
          (175 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 3).factorial : ℚ))) * ρ ^ (k - 2) +
        algebraMap ℚ R (((k : ℚ) ^ 2 + 17 * (k : ℚ) / 7) /
          (125 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 4).factorial : ℚ))) * ρ ^ (k - 3) :=
  rfl

/-- Ratio $\beta(\rho, k)$ comparing the four-term approximation `genCosecantApprox ρ k` to
`genCosecant ρ k`. -/
noncomputable def genCosecantRatio {R : Type*} [Field R] [Algebra ℚ R] (ρ : R) (k : ℕ) : R :=
  genCosecantApprox ρ k / genCosecant ρ k

/-- Definitional formula for `genCosecantRatio`. -/
theorem genCosecantRatio_def {R : Type*} [Field R] [Algebra ℚ R] (ρ : R) (k : ℕ) :
    genCosecantRatio ρ k = genCosecantApprox ρ k / genCosecant ρ k := rfl

private lemma genCosecant_sub_approx_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R)
    {k : ℕ} (hk : 4 ≤ k) :
    genCosecant ρ k - genCosecantApprox ρ k =
      ∑ i ∈ Finset.Icc 1 (k - 4), algebraMap ℚ R (cosecantPolyCoeff k i) * ρ ^ i := by
  rw [genCosecant_eq_sum_Icc ρ (by omega : 1 ≤ k), genCosecantApprox_def,
    ← cosecantPolyCoeff_self k, ← cosecantPolyCoeff_sub_one (by omega),
    ← cosecantPolyCoeff_sub_two (by omega), ← cosecantPolyCoeff_sub_three hk]
  have h1 : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h2 : Finset.Icc 1 (k - 1) = insert (k - 1) (Finset.Icc 1 (k - 2)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h3 : Finset.Icc 1 (k - 2) = insert (k - 2) (Finset.Icc 1 (k - 3)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h4 : Finset.Icc 1 (k - 3) = insert (k - 3) (Finset.Icc 1 (k - 4)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp; omega),
    h2, Finset.sum_insert (by simp; omega),
    h3, Finset.sum_insert (by simp; omega),
    h4, Finset.sum_insert (by simp; omega)]
  ring

/-- At $k = 4$, the four-term asymptotic approximation Eq. (27) is exact. -/
theorem genCosecant_four_eq_genCosecantApprox {R : Type*} [CommRing R] [Algebra ℚ R] (ρ : R) :
    genCosecant ρ 4 = genCosecantApprox ρ 4 := by
  have h := genCosecant_sub_approx_eq_sum ρ (k := 4) le_rfl
  rw [Nat.sub_self, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty] at h
  exact sub_eq_zero.mp h

/-- Remainder estimate for Eq. (27): for fixed $k \ge 4$,
$c_{\rho, k} - \mathrm{approx}(\rho, k) = O(\|\rho\|^{k - 4})$ as $\|\rho\| \to \infty$ in
$\mathbb{C}$. -/
theorem genCosecant_sub_approx_isBigO_cobounded (k : ℕ) (hk : 4 ≤ k) :
    (fun ρ : ℂ ↦ genCosecant ρ k - genCosecantApprox ρ k) =O[Bornology.cobounded ℂ]
      (fun ρ : ℂ ↦ ‖ρ‖ ^ (k - 4)) := by
  let C : ℝ := ∑ i ∈ Finset.Icc 1 (k - 4), ‖(cosecantPolyCoeff k i : ℂ)‖
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)] with ρ (hρ1 : 1 ≤ ‖ρ‖)
  rw [genCosecant_sub_approx_eq_sum ρ hk]
  have hle : ‖∑ i ∈ Finset.Icc 1 (k - 4), (cosecantPolyCoeff k i : ℂ) * ρ ^ i‖ ≤
      ∑ i ∈ Finset.Icc 1 (k - 4), ‖(cosecantPolyCoeff k i : ℂ)‖ * ‖ρ‖ ^ (k - 4) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hik4 : i ≤ k - 4 := (Finset.mem_Icc.mp hi).2
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ1 hik4) (norm_nonneg _)
  have hnonneg : 0 ≤ ‖ρ‖ ^ (k - 4) := pow_nonneg (norm_nonneg ρ) _
  calc
    ‖∑ i ∈ Finset.Icc 1 (k - 4), ((algebraMap ℚ ℂ) (cosecantPolyCoeff k i) * ρ ^ i)‖
        ≤ ∑ i ∈ Finset.Icc 1 (k - 4), ‖(cosecantPolyCoeff k i : ℂ)‖ * ‖ρ‖ ^ (k - 4) := by
          simpa using hle
    _ = C * ‖ρ‖ ^ (k - 4) := (Finset.sum_mul _ _ _).symm
    _ = C * ‖‖ρ‖ ^ (k - 4)‖ := by rw [Real.norm_of_nonneg hnonneg]

private lemma tendsto_genCosecant_div_pow_cobounded (k : ℕ) :
    Filter.Tendsto (fun ρ : ℂ ↦ genCosecant ρ k / ρ ^ k) (Bornology.cobounded ℂ)
      (nhds ((cosecantPolyCoeff k k : ℚ) : ℂ)) := by
  cases k with
  | zero => simp [genCosecant_zero_right, cosecantPolyCoeff_zero_zero]
  | succ k =>
    have hsplit : ∀ ρ : ℂ, ρ ≠ 0 →
        genCosecant ρ (k + 1) / ρ ^ (k + 1) =
          (cosecantPolyCoeff (k + 1) (k + 1) : ℂ) +
            ∑ i ∈ Finset.Icc 1 k, (cosecantPolyCoeff (k + 1) i : ℂ) * ρ⁻¹ ^ (k + 1 - i) := by
      intro ρ hρ
      rw [genCosecant_eq_sum_Icc ρ (Nat.succ_pos k),
        show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_div, Finset.sum_div,
        mul_div_cancel_right₀ _ (pow_ne_zero (k + 1) hρ)]
      simp only [eq_ratCast]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      rw [mul_div_assoc]
      congr 1
      have hpow : ρ ^ (k + 1) = ρ ^ i * ρ ^ (k + 1 - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero i hρ), one_div, inv_pow]
    have hinv : Filter.Tendsto (fun ρ : ℂ ↦ ρ⁻¹) (Bornology.cobounded ℂ) (nhds 0) :=
      Filter.tendsto_inv₀_cobounded
    have hsum_lim : Filter.Tendsto (fun ρ : ℂ ↦
        ∑ i ∈ Finset.Icc 1 k, (cosecantPolyCoeff (k + 1) i : ℂ) * ρ⁻¹ ^ (k + 1 - i))
        (Bornology.cobounded ℂ) (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ _i ∈ Finset.Icc 1 k, (0 : ℂ) := (Finset.sum_const_zero).symm
      rw [h0]
      refine tendsto_finsetSum _ fun i hi ↦ ?_
      have hik : 1 ≤ k + 1 - i := by have := (Finset.mem_Icc.mp hi).2; omega
      simpa [zero_pow (by omega : k + 1 - i ≠ 0)] using
        tendsto_const_nhds.mul (hinv.pow (k + 1 - i))
    have hev : ∀ᶠ ρ : ℂ in Bornology.cobounded ℂ,
        genCosecant ρ (k + 1) / ρ ^ (k + 1) =
          (cosecantPolyCoeff (k + 1) (k + 1) : ℂ) +
            ∑ i ∈ Finset.Icc 1 k, (cosecantPolyCoeff (k + 1) i : ℂ) * ρ⁻¹ ^ (k + 1 - i) := by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with ρ
        (hρ : 0 < ‖ρ‖)
      exact hsplit ρ (norm_pos_iff.mp hρ)
    rw [Filter.tendsto_congr' hev]
    simpa using tendsto_const_nhds.add hsum_lim

/-- Complex cobounded limit $\beta(\rho, k) \to 1$ as $\|\rho\| \to \infty$ for $k \ge 4$. -/
theorem tendsto_genCosecantRatio_cobounded_complex {k : ℕ} (hk : 4 ≤ k) :
    Filter.Tendsto (fun ρ : ℂ ↦ genCosecantRatio ρ k) (Bornology.cobounded ℂ) (nhds 1) := by
  have hrem_div : Filter.Tendsto
      (fun ρ : ℂ ↦ (genCosecant ρ k - genCosecantApprox ρ k) / ρ ^ k)
      (Bornology.cobounded ℂ) (nhds 0) := by
    have hO := (genCosecant_sub_approx_isBigO_cobounded k hk).norm_right
    have hO_inv : (fun ρ : ℂ ↦ (ρ ^ k)⁻¹) =O[Bornology.cobounded ℂ]
        (fun ρ : ℂ ↦ (‖ρ‖ ^ k)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards with ρ
      simp [norm_inv, norm_pow]
    have hO' :
        (fun ρ : ℂ ↦ (genCosecant ρ k - genCosecantApprox ρ k) / ρ ^ k) =O[Bornology.cobounded ℂ]
        (fun ρ : ℂ ↦ ‖ρ‖ ^ (k - 4) * (‖ρ‖ ^ k)⁻¹) := by
      simpa [div_eq_mul_inv] using hO.mul hO_inv
    have hpow_lim : Filter.Tendsto (fun ρ : ℂ ↦ ‖ρ‖ ^ (k - 4) * (‖ρ‖ ^ k)⁻¹)
        (Bornology.cobounded ℂ) (nhds 0) := by
      have hev : ∀ᶠ ρ : ℂ in Bornology.cobounded ℂ,
          ‖ρ‖ ^ (k - 4) * (‖ρ‖ ^ k)⁻¹ = 1 / ‖ρ‖ ^ 4 := by
        filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with ρ
          (hρ : 0 < ‖ρ‖)
        have h1 : ‖ρ‖ ^ (k - 4) ≠ 0 := pow_ne_zero _ hρ.ne'
        have h2 : ‖ρ‖ ^ 4 ≠ 0 := pow_ne_zero _ hρ.ne'
        have hpow : ‖ρ‖ ^ k = ‖ρ‖ ^ (k - 4) * ‖ρ‖ ^ 4 := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [h1, h2]
      rw [Filter.tendsto_congr' hev]
      exact tendsto_const_nhds.div_atTop
        ((Filter.tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_norm_cobounded_atTop)
    exact hO'.trans_tendsto hpow_lim
  have hden := tendsto_genCosecant_div_pow_cobounded k
  have hnum : Filter.Tendsto (fun ρ : ℂ ↦ genCosecantApprox ρ k / ρ ^ k)
      (Bornology.cobounded ℂ) (nhds ((cosecantPolyCoeff k k : ℚ) : ℂ)) := by
    have heq : (fun ρ : ℂ ↦ genCosecantApprox ρ k / ρ ^ k) =
        fun ρ : ℂ ↦ genCosecant ρ k / ρ ^ k -
          (genCosecant ρ k - genCosecantApprox ρ k) / ρ ^ k := by
      ext ρ; ring
    rw [heq]
    simpa using hden.sub hrem_div
  have hlead_ne : ((cosecantPolyCoeff k k : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (cosecantPolyCoeff_pos (by omega) le_rfl).ne'
  have hquot := hnum.div hden hlead_ne
  rw [div_self hlead_ne] at hquot
  have hev : ∀ᶠ ρ : ℂ in Bornology.cobounded ℂ,
      genCosecantRatio ρ k = (genCosecantApprox ρ k / ρ ^ k) / (genCosecant ρ k / ρ ^ k) := by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with ρ
      (hρ : 0 < ‖ρ‖)
    have hpow_ne : ρ ^ k ≠ 0 := pow_ne_zero k (norm_pos_iff.mp hρ)
    rw [genCosecantRatio_def, div_div_div_cancel_right₀ hpow_ne]
  exact hquot.congr' (hev.mono fun _ h ↦ h.symm)

/-- Real limit $\beta(\rho, k) \to 1$ as $\rho \to +\infty$ for $k \ge 4$. -/
theorem tendsto_genCosecantRatio_atTop {k : ℕ} (hk : 4 ≤ k) :
    Filter.Tendsto (fun ρ : ℝ ↦ genCosecantRatio ρ k) Filter.atTop (nhds 1) := by
  have hcob : Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_real] using tendsto_norm_atTop_atTop
  have hC := (tendsto_genCosecantRatio_cobounded_complex hk).comp hcob
  have heq : (fun ρ : ℝ ↦ ((genCosecantRatio ρ k : ℝ) : ℂ)) =
      (fun ρ : ℂ ↦ genCosecantRatio ρ k) ∘ (fun ρ : ℝ ↦ (ρ : ℂ)) := by
    ext ρ
    simp only [Function.comp_apply, genCosecantRatio_def, genCosecantApprox_def,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    have hmap : ∀ q : ℚ, (((algebraMap ℚ ℝ) q : ℝ) : ℂ) = (algebraMap ℚ ℂ) q := fun q ↦ by
      simp
    have hgc : ((genCosecant ρ k : ℝ) : ℂ) = genCosecant (ρ : ℂ) k := by
      change (Complex.ofRealHom (genCosecant ρ k)) = genCosecant (Complex.ofRealHom ρ) k
      exact map_genCosecant Complex.ofRealHom ρ k
    simp_rw [hmap, hgc]
  have hR : Filter.Tendsto (fun ρ : ℝ ↦ (((genCosecantRatio ρ k : ℝ) : ℂ)).re)
      Filter.atTop (nhds ((1 : ℂ).re)) :=
    Complex.continuous_re.continuousAt.tendsto.comp (heq ▸ hC)
  simpa using hR

/-- For $\rho > 0$ and $k \ge 5$, the four-term approximation Eq. (27) strictly
underestimates $c_{\rho, k}$: $0 < \beta(\rho, k) < 1$. -/
theorem genCosecantRatio_pos_and_lt_one {ρ : ℝ} (hρ : 0 < ρ) {k : ℕ} (hk : 5 ≤ k) :
    0 < genCosecantRatio ρ k ∧ genCosecantRatio ρ k < 1 := by
  have hden_pos : 0 < genCosecant ρ k := by
    rw [genCosecant_eq_sum_Icc ρ (by omega : 1 ≤ k)]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
    have hcoeff : 0 < (cosecantPolyCoeff k i : ℝ) := by
      exact_mod_cast cosecantPolyCoeff_pos hi1 hik
    exact mul_pos hcoeff (pow_pos hρ i)
  have hnum_pos : 0 < genCosecantApprox ρ k := by
    rw [genCosecantApprox_def]
    have h1 : 0 < ((1 / ((Nat.factorial 3 : ℚ) ^ k * (k.factorial : ℚ)) : ℚ) : ℝ) * ρ ^ k := by
      positivity
    have h2 : 0 ≤ ((1 / (5 * (Nat.factorial 3 : ℚ) ^ k * ((k - 2).factorial : ℚ)) : ℚ) : ℝ) *
        ρ ^ (k - 1) := by positivity
    have h3 : 0 ≤ (((21 * (k : ℚ) + 17) /
        (175 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 3).factorial : ℚ)) : ℚ) : ℝ) *
        ρ ^ (k - 2) := by positivity
    have h4 : 0 ≤ ((((k : ℚ) ^ 2 + 17 * (k : ℚ) / 7) /
        (125 * (Nat.factorial 3 : ℚ) ^ (k + 1) * ((k - 4).factorial : ℚ)) : ℚ) : ℝ) *
        ρ ^ (k - 3) := by positivity
    simp only [eq_ratCast]
    linarith
  have hdiff_pos : 0 < genCosecant ρ k - genCosecantApprox ρ k := by
    rw [genCosecant_sub_approx_eq_sum ρ (by omega : 4 ≤ k)]
    refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le k 4)
    have hcoeff : 0 < (cosecantPolyCoeff k i : ℝ) := by
      exact_mod_cast cosecantPolyCoeff_pos hi1 hik
    exact mul_pos hcoeff (pow_pos hρ i)
  rw [genCosecantRatio_def]
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr (sub_pos.mp hdiff_pos)⟩

private lemma genCosecant_rat_six (ρ : ℚ) :
    genCosecant ρ 6 = (1 / 5884534656000 : ℚ) * (1061376 * ρ + 3327584 * ρ ^ 2 +
      4252248 * ρ ^ 3 + 2862860 * ρ ^ 4 + 1051050 * ρ ^ 5 + 175175 * ρ ^ 6) := by
  simpa [Polynomial.algebraMap_eq] using genCosecant_six_eq_expanded ρ

private lemma genCosecant_rat_eight (ρ : ℚ) :
    genCosecant ρ 8 = (2 / (45 * (Nat.factorial 18 : ℚ))) * (200005632 * ρ + 679395072 * ρ ^ 2 +
      978649472 * ρ ^ 3 + 792548432 * ρ ^ 4 + 397517120 * ρ ^ 5 + 125925800 * ρ ^ 6 +
      23823800 * ρ ^ 7 + 2127125 * ρ ^ 8) := by
  simpa [Polynomial.algebraMap_eq] using genCosecant_table2_eight ρ

private lemma genCosecant_rat_ten (ρ : ℚ) :
    genCosecant ρ 10 = (2 / (6075 * (Nat.factorial 22 : ℚ))) * (38930128699392 * ρ +
      140441050828800 * ρ ^ 2 + 219792161825280 * ρ ^ 3 + 199416835425280 * ρ ^ 4 +
      117302530691808 * ρ ^ 5 + 47005085727600 * ρ ^ 6 + 12995644662000 * ρ ^ 7 +
      2422012593000 * ρ ^ 8 + 280078548750 * ρ ^ 9 + 15559919375 * ρ ^ 10) := by
  simpa [Polynomial.algebraMap_eq] using genCosecant_table2_ten ρ

private lemma genCosecant_rat_twelve (ρ : ℚ) :
    genCosecant ρ 12 = (2 / (2835 * (Nat.factorial 27 : ℚ))) * (1505662706987827200 * ρ +
      5695207005856038912 * ρ ^ 2 + 9487372599204065280 * ρ ^ 3 +
      9332354263294766080 * ρ ^ 4 + 6096633539052376320 * ρ ^ 5 +
      2806128331871953088 * ρ ^ 6 + 937291839756592320 * ρ ^ 7 +
      229239926321406000 * ρ ^ 8 + 40598842049766000 * ρ ^ 9 +
      5005999501002500 * ρ ^ 10 + 390802935022500 * ρ ^ 11 + 14803141478125 * ρ ^ 12) := by
  simpa [Polynomial.algebraMap_eq] using genCosecant_table2_twelve ρ

private lemma genCosecant_rat_fifteen (ρ : ℚ) :
    genCosecant ρ 15 = (1088 / (729 * (Nat.factorial 35 : ℚ))) * (562009739464769840087040 * ρ +
      2247511941596311764074496 * ρ ^ 2 + 4019108379306905439830016 * ρ ^ 3 +
      4317745925208072594259968 * ρ ^ 4 + 3145163776677939429416960 * ρ ^ 5 +
      1656917203539032341530624 * ρ ^ 6 + 655643919364420586023424 * ρ ^ 7 +
      199227919419039256217472 * ρ ^ 8 + 46995751664475880185920 * ρ ^ 9 +
      8614026107092938211680 * ρ ^ 10 + 1214778349162323946000 * ρ ^ 11 +
      128587452922193265000 * ρ ^ 12 + 9720180867524627500 * ρ ^ 13 +
      472946705787806250 * ρ ^ 14 + 11260635852090625 * ρ ^ 15) := by
  simpa [Polynomial.algebraMap_eq] using genCosecant_table2_fifteen ρ

/-- Exact 6-decimal intervals for all $7$ entries in the $k = 6$ column of Table 4
($\rho \in \{10, 15, 20, 30, 50, 100, 1000\}$). -/
theorem genCosecantRatio_table3_k6 :
    ((998904 : ℚ) / 1000000 < genCosecantRatio (10 : ℚ) 6 ∧
      genCosecantRatio (10 : ℚ) 6 < (998905 : ℚ) / 1000000) ∧
    ((999741 : ℚ) / 1000000 < genCosecantRatio (15 : ℚ) 6 ∧
      genCosecantRatio (15 : ℚ) 6 < (999742 : ℚ) / 1000000) ∧
    ((999910 : ℚ) / 1000000 < genCosecantRatio (20 : ℚ) 6 ∧
      genCosecantRatio (20 : ℚ) 6 < (999911 : ℚ) / 1000000) ∧
    ((999980 : ℚ) / 1000000 < genCosecantRatio (30 : ℚ) 6 ∧
      genCosecantRatio (30 : ℚ) 6 < (999981 : ℚ) / 1000000) ∧
    ((999997 : ℚ) / 1000000 < genCosecantRatio (50 : ℚ) 6 ∧
      genCosecantRatio (50 : ℚ) 6 < (999998 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (100 : ℚ) 6 ∧
      genCosecantRatio (100 : ℚ) 6 < (1000000 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (1000 : ℚ) 6 ∧
      genCosecantRatio (1000 : ℚ) 6 < (1000000 : ℚ) / 1000000) := by
  simp only [genCosecantRatio_def, genCosecantApprox_def, genCosecant_rat_six,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Exact 6-decimal intervals for all $7$ entries in the $k = 8$ column of Table 4
($\rho \in \{10, 15, 20, 30, 50, 100, 1000\}$). -/
theorem genCosecantRatio_table3_k8 :
    ((985655 : ℚ) / 1000000 < genCosecantRatio (10 : ℚ) 8 ∧
      genCosecantRatio (10 : ℚ) 8 < (985656 : ℚ) / 1000000) ∧
    ((996143 : ℚ) / 1000000 < genCosecantRatio (15 : ℚ) 8 ∧
      genCosecantRatio (15 : ℚ) 8 < (996144 : ℚ) / 1000000) ∧
    ((998571 : ℚ) / 1000000 < genCosecantRatio (20 : ℚ) 8 ∧
      genCosecantRatio (20 : ℚ) 8 < (998572 : ℚ) / 1000000) ∧
    ((999668 : ℚ) / 1000000 < genCosecantRatio (30 : ℚ) 8 ∧
      genCosecantRatio (30 : ℚ) 8 < (999669 : ℚ) / 1000000) ∧
    ((999951 : ℚ) / 1000000 < genCosecantRatio (50 : ℚ) 8 ∧
      genCosecantRatio (50 : ℚ) 8 < (999952 : ℚ) / 1000000) ∧
    ((999996 : ℚ) / 1000000 < genCosecantRatio (100 : ℚ) 8 ∧
      genCosecantRatio (100 : ℚ) 8 < (999997 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (1000 : ℚ) 8 ∧
      genCosecantRatio (1000 : ℚ) 8 < (1000000 : ℚ) / 1000000) := by
  simp only [genCosecantRatio_def, genCosecantApprox_def, genCosecant_rat_eight,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Exact 6-decimal intervals for all $7$ entries in the $k = 10$ column of Table 4
($\rho \in \{10, 15, 20, 30, 50, 100, 1000\}$). -/
theorem genCosecantRatio_table3_k10 :
    ((929829 : ℚ) / 1000000 < genCosecantRatio (10 : ℚ) 10 ∧
      genCosecantRatio (10 : ℚ) 10 < (929830 : ℚ) / 1000000) ∧
    ((977941 : ℚ) / 1000000 < genCosecantRatio (15 : ℚ) 10 ∧
      genCosecantRatio (15 : ℚ) 10 < (977942 : ℚ) / 1000000) ∧
    ((991118 : ℚ) / 1000000 < genCosecantRatio (20 : ℚ) 10 ∧
      genCosecantRatio (20 : ℚ) 10 < (991119 : ℚ) / 1000000) ∧
    ((997755 : ℚ) / 1000000 < genCosecantRatio (30 : ℚ) 10 ∧
      genCosecantRatio (30 : ℚ) 10 < (997756 : ℚ) / 1000000) ∧
    ((999644 : ℚ) / 1000000 < genCosecantRatio (50 : ℚ) 10 ∧
      genCosecantRatio (50 : ℚ) 10 < (999645 : ℚ) / 1000000) ∧
    ((999974 : ℚ) / 1000000 < genCosecantRatio (100 : ℚ) 10 ∧
      genCosecantRatio (100 : ℚ) 10 < (999975 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (1000 : ℚ) 10 ∧
      genCosecantRatio (1000 : ℚ) 10 < (1000000 : ℚ) / 1000000) := by
  simp only [genCosecantRatio_def, genCosecantApprox_def, genCosecant_rat_ten,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Exact 6-decimal intervals for all $7$ entries in the $k = 12$ column of Table 4
($\rho \in \{10, 15, 20, 30, 50, 100, 1000\}$). -/
theorem genCosecantRatio_table3_k12 :
    ((801417 : ℚ) / 1000000 < genCosecantRatio (10 : ℚ) 12 ∧
      genCosecantRatio (10 : ℚ) 12 < (801418 : ℚ) / 1000000) ∧
    ((925496 : ℚ) / 1000000 < genCosecantRatio (15 : ℚ) 12 ∧
      genCosecantRatio (15 : ℚ) 12 < (925497 : ℚ) / 1000000) ∧
    ((966957 : ℚ) / 1000000 < genCosecantRatio (20 : ℚ) 12 ∧
      genCosecantRatio (20 : ℚ) 12 < (966958 : ℚ) / 1000000) ∧
    ((990752 : ℚ) / 1000000 < genCosecantRatio (30 : ℚ) 12 ∧
      genCosecantRatio (30 : ℚ) 12 < (990753 : ℚ) / 1000000) ∧
    ((998404 : ℚ) / 1000000 < genCosecantRatio (50 : ℚ) 12 ∧
      genCosecantRatio (50 : ℚ) 12 < (998405 : ℚ) / 1000000) ∧
    ((999875 : ℚ) / 1000000 < genCosecantRatio (100 : ℚ) 12 ∧
      genCosecantRatio (100 : ℚ) 12 < (999876 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (1000 : ℚ) 12 ∧
      genCosecantRatio (1000 : ℚ) 12 < (1000000 : ℚ) / 1000000) := by
  simp only [genCosecantRatio_def, genCosecantApprox_def, genCosecant_rat_twelve,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Exact 6-decimal intervals for all $7$ entries in the $k = 15$ column of Table 4
($\rho \in \{10, 15, 20, 30, 50, 100, 1000\}$). -/
theorem genCosecantRatio_table3_k15 :
    ((501086 : ℚ) / 1000000 < genCosecantRatio (10 : ℚ) 15 ∧
      genCosecantRatio (10 : ℚ) 15 < (501087 : ℚ) / 1000000) ∧
    ((751944 : ℚ) / 1000000 < genCosecantRatio (15 : ℚ) 15 ∧
      genCosecantRatio (15 : ℚ) 15 < (751945 : ℚ) / 1000000) ∧
    ((870459 : ℚ) / 1000000 < genCosecantRatio (20 : ℚ) 15 ∧
      genCosecantRatio (20 : ℚ) 15 < (870460 : ℚ) / 1000000) ∧
    ((956671 : ℚ) / 1000000 < genCosecantRatio (30 : ℚ) 15 ∧
      genCosecantRatio (30 : ℚ) 15 < (956672 : ℚ) / 1000000) ∧
    ((991291 : ℚ) / 1000000 < genCosecantRatio (50 : ℚ) 15 ∧
      genCosecantRatio (50 : ℚ) 15 < (991292 : ℚ) / 1000000) ∧
    ((999236 : ℚ) / 1000000 < genCosecantRatio (100 : ℚ) 15 ∧
      genCosecantRatio (100 : ℚ) 15 < (999237 : ℚ) / 1000000) ∧
    ((999999 : ℚ) / 1000000 < genCosecantRatio (1000 : ℚ) 15 ∧
      genCosecantRatio (1000 : ℚ) 15 < (1000000 : ℚ) / 1000000) := by
  simp only [genCosecantRatio_def, genCosecantApprox_def, genCosecant_rat_fifteen,
    Algebra.algebraMap_self, RingHom.id_apply]
  norm_num [Nat.factorial]

/-- Section 3 prose comparison on Table 4 (lines 527–533 of `main.tex`):
$\beta(10, 6) \in (0.998904, 0.998905)$ and $\beta(30, 15) < \beta(20, 10) < \beta(50, 15)$. -/
theorem genCosecantRatio_table3_checks :
    (998904 / 1000000 : ℚ) < genCosecantRatio (10 : ℚ) 6 ∧
    genCosecantRatio (10 : ℚ) 6 < (998905 / 1000000 : ℚ) ∧
    genCosecantRatio (30 : ℚ) 15 < genCosecantRatio (20 : ℚ) 10 ∧
    genCosecantRatio (20 : ℚ) 10 < genCosecantRatio (50 : ℚ) 15 := by
  have hk6 := genCosecantRatio_table3_k6.1
  have hk10 := genCosecantRatio_table3_k10.2.2.1
  have hk15_30 := genCosecantRatio_table3_k15.2.2.2.1
  have hk15_50 := genCosecantRatio_table3_k15.2.2.2.2.1
  exact ⟨hk6.1, hk6.2, by linarith [hk15_30.2, hk10.1], by linarith [hk10.2, hk15_50.1]⟩

/-- Counterexamples refuting the three misprinted values in Table 4 (`main.tex` lines
511 and 516): `(10, 12)` (`0.801477`), `(100, 12)` (`0.999676`), and `(100, 15)` (`0.992370`),
each differing from the true value by more than $5 \times 10^{-5}$. -/
theorem table3_errata_counterexamples :
    |genCosecantRatio (10 : ℚ) 12 - (801477 / 1000000 : ℚ)| > (5 / 100000 : ℚ) ∧
    |genCosecantRatio (100 : ℚ) 12 - (999676 / 1000000 : ℚ)| > (19 / 100000 : ℚ) ∧
    |genCosecantRatio (100 : ℚ) 15 - (992370 / 1000000 : ℚ)| > (68 / 10000 : ℚ) := by
  have h10_12 := genCosecantRatio_table3_k12.1
  have h100_12 := genCosecantRatio_table3_k12.2.2.2.2.2.1
  have h100_15 := genCosecantRatio_table3_k15.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_neg (by linarith [h10_12.2])]; linarith [h10_12.2]
  · rw [abs_of_pos (by linarith [h100_12.1])]; linarith [h100_12.1]
  · rw [abs_of_pos (by linarith [h100_15.1])]; linarith [h100_15.1]

end arxiv_1702_04090

end Papers
