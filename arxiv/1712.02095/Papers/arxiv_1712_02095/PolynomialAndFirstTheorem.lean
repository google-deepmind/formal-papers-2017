module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On binomial coefficients
   modulo squares of primes", arXiv:1712.02095 (v2), https://arxiv.org/abs/1712.02095. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_1712_02095.ClassicalCongruences

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Smeval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-!
# Polynomial Congruences and the First Main Congruence (Theorem 1.8)

This module formalizes the polynomial congruences (Lemma 2.17 `lem.A3`, Lemma 2.18 `lem.Aab`,
Lemma 2.19 `lem.A4`), the binomial congruence lemmas (Lemma 2.20 `lem.A5`, Lemma 2.21 `lem.A6`),
and the first main theorem (Theorem 1.8 `thm.Z1`) from Sections 1.3, 2.4, and 2.5 of Darij
Grinberg's *"On binomial coefficients modulo squares of primes"* (`arXiv:1712.02095v2`,
*Integers* 19 (2019), #A14).

## Main declarations

* `Papers.arxiv_1712_02095.sum_poly_eval_sub_modEq`: `∑_{l=0}^{p-1} (P(cp + l) - P(l)) ≡ 0`
  modulo `p^2` for `deg P < 2p - 1` (Lemma 2.17 `lem.A3`).
* `Papers.arxiv_1712_02095.sq_sub_sq_modEq`: `p ∣ (a - b) → a^2 - b^2 ≡ 2(a - b)b [ZMOD p^2]`
  (Lemma 2.18 `lem.Aab`).
* `Papers.arxiv_1712_02095.sum_poly_eval_sub_mul_modEq`:
  `∑_{l=0}^{p-1} (P(cp + l) - P(l)) P(l) ≡ 0 [ZMOD p^2]` for odd prime `p` and `deg P ≤ p - 1`
  (Lemma 2.19 `lem.A4`).
* `Papers.arxiv_1712_02095.sum_intChoose_sub_mul_modEq`:
  `∑_{l=0}^{p-1} (\binom{cp+l}{k} - \binom{l}{k}) \binom{l}{k} ≡ 0 [ZMOD p^2]` (Lemma 2.20
  `lem.A5`).
* `Papers.arxiv_1712_02095.sum_intChoose_add_two_mul_sub_modEq`:
  `∑_{l=0}^{p-1} (\binom{cp+2l}{l} - \binom{2l}{l}) ≡ 0 [ZMOD p^2]` (Lemma 2.21 `lem.A6`).
* `Papers.arxiv_1712_02095.sum_centralBinom_modEq_eta`:
  `∑_{n=0}^{p-1} \binom{2n}{n} ≡ η_p [ZMOD p^2]` for odd prime `p` (Theorem 1.8 `thm.Z1`).

## Source correspondence

Compiled source `azbincong.tex` (`arXiv:1712.02095v2`, under `\excludecomment{verlong}`),
Sections 1.3, 2.4, and 2.5.
-/

@[expose] public section

namespace Papers.arxiv_1712_02095

open Finset Polynomial

/-! ### Polynomial congruences modulo `p^2` (Lemmas 2.17–2.19) -/

private theorem add_mul_pow_sub_pow_modEq {p : ℕ} (k : ℕ) (hk : 1 ≤ k) (c l : ℤ) :
    (c * (p : ℤ) + l) ^ k - l ^ k ≡
      (k : ℤ) * c * (p : ℤ) * l ^ (k - 1) [ZMOD (p : ℤ) ^ 2] := by
  have hbin : (c * (p : ℤ) + l) ^ k =
      ∑ i ∈ Finset.range (k + 1), (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ) := by
    rw [add_pow]
  rw [hbin]
  have hsplit : ∑ i ∈ Finset.range (k + 1),
        (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ) =
      l ^ k + (k : ℤ) * c * (p : ℤ) * l ^ (k - 1) +
        ∑ i ∈ Finset.Icc 2 k, (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ) := by
    have hk1 : k + 1 = 2 + (k - 1) := by omega
    have hset : Finset.range (k + 1) =
        insert 0 (insert 1 (Finset.Icc 2 k)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 k) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 k := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert h0not, Finset.sum_insert h1not]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    ring
  rw [hsplit]
  have htail : ∑ i ∈ Finset.Icc 2 k, (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hp2 : (p : ℤ) ^ 2 ∣ (c * (p : ℤ)) ^ i := by
      rw [mul_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hi.1) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _
  have hcomb : (l ^ k + (k : ℤ) * c * (p : ℤ) * l ^ (k - 1) +
      ∑ i ∈ Finset.Icc 2 k, (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ)) - l ^ k =
      (k : ℤ) * c * (p : ℤ) * l ^ (k - 1) +
        ∑ i ∈ Finset.Icc 2 k, (c * (p : ℤ)) ^ i * l ^ (k - i) * (k.choose i : ℤ) := by ring
  rw [hcomb]
  have hadd := (Int.ModEq.refl ((k : ℤ) * c * (p : ℤ) * l ^ (k - 1))).add htail
  simpa only [add_zero] using hadd

private theorem sum_modEq_sum {α : Type*} (s : Finset α) (f g : α → ℤ) (m : ℤ)
    (h : ∀ x ∈ s, f x ≡ g x [ZMOD m]) :
    (∑ x ∈ s, f x) ≡ (∑ x ∈ s, g x) [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun x hx => Int.modEq_iff_dvd.mp (h x hx)

private theorem sum_monomial_sub_modEq {p : ℕ} (hp : p.Prime) (c : ℤ) {k : ℕ}
    (hk : k < 2 * p - 1) :
    (∑ l ∈ Finset.range p, ((c * (p : ℤ) + (l : ℤ)) ^ k - (l : ℤ) ^ k)) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hcong : ∑ l ∈ Finset.range p, ((c * (p : ℤ) + (l : ℤ)) ^ k - (l : ℤ) ^ k) ≡
        ∑ l ∈ Finset.range p, (k : ℤ) * c * (p : ℤ) * (l : ℤ) ^ (k - 1)
          [ZMOD (p : ℤ) ^ 2] :=
      sum_modEq_sum (Finset.range p) _ _ _ fun l _ => add_mul_pow_sub_pow_modEq k hkpos c (l : ℤ)
    have hfact : ∑ l ∈ Finset.range p, (k : ℤ) * c * (p : ℤ) * (l : ℤ) ^ (k - 1) =
        (k : ℤ) * c * ((p : ℤ) * ∑ l ∈ Finset.range p, (l : ℤ) ^ (k - 1)) := by
      rw [← Finset.mul_sum]
      ring
    by_cases hkp : k = p
    · have hdvd : (p : ℤ) ^ 2 ∣
          ∑ l ∈ Finset.range p, (k : ℤ) * c * (p : ℤ) * (l : ℤ) ^ (k - 1) := by
        refine Finset.dvd_sum fun l _ => ?_
        rw [hkp]
        have heq : (p : ℤ) * c * (p : ℤ) * (l : ℤ) ^ (p - 1) =
            (p : ℤ) ^ 2 * (c * (l : ℤ) ^ (p - 1)) := by ring
        rw [heq]
        exact dvd_mul_right _ _
      exact hcong.trans (Int.modEq_zero_iff_dvd.mpr hdvd)
    · have hndvd : ¬ (0 < k - 1 ∧ (p - 1) ∣ (k - 1)) := by
        rintro ⟨hk1pos, q, hq⟩
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq; omega
          · exact hqp
        have hp2 : 2 ≤ p := hp.two_le
        have hq2 : q < 2 := by
          by_contra hge
          have hge2 : 2 ≤ q := by omega
          have hmul : 2 * (p - 1) ≤ q * (p - 1) := Nat.mul_le_mul_right (p - 1) hge2
          have hmul' : (p - 1) * q = q * (p - 1) := mul_comm _ _
          omega
        have hq1 : q = 1 := by omega
        subst hq1
        omega
      have hpsum : (∑ l ∈ Finset.range p, (l : ℤ) ^ (k - 1)) ≡ 0 [ZMOD (p : ℤ)] :=
        sum_pow_modEq_zero hp hndvd
      have hmul_p : (p : ℤ) * ∑ l ∈ Finset.range p, (l : ℤ) ^ (k - 1) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
        rw [Int.modEq_zero_iff_dvd] at hpsum ⊢
        rw [sq]
        exact mul_dvd_mul_left (p : ℤ) hpsum
      have hrhs : (k : ℤ) * c * ((p : ℤ) * ∑ l ∈ Finset.range p, (l : ℤ) ^ (k - 1)) ≡
          0 [ZMOD (p : ℤ) ^ 2] := by
        simpa using hmul_p.mul_left ((k : ℤ) * c)
      rw [hfact] at hcong
      exact hcong.trans hrhs

/-- Lemma 2.17 (`lem.A3`): for a prime `p`, `c ∈ ℤ`, and polynomial `P ∈ ℤ[X]` of degree
`< 2p - 1`, `∑_{l=0}^{p-1} (P(cp + l) - P(l)) ≡ 0 [ZMOD p^2]`. -/
theorem sum_poly_eval_sub_modEq {p : ℕ} (hp : p.Prime) (c : ℤ) (P : ℤ[X])
    (hP : P.degree < ((2 * p - 1 : ℕ) : WithBot ℕ)) :
    (∑ l ∈ Finset.range p, (P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ))) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  have hPeq : P = ∑ k ∈ P.support, C (P.coeff k) * X ^ k :=
    Polynomial.as_sum_support_C_mul_X_pow P
  have heval : ∀ x : ℤ, P.eval x = ∑ k ∈ P.support, P.coeff k * x ^ k := by
    intro x
    conv_lhs => rw [hPeq]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [map_mul, map_pow]
  have hsum_eq : ∑ l ∈ Finset.range p, (P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ)) =
      ∑ k ∈ P.support, P.coeff k *
        ∑ l ∈ Finset.range p, ((c * (p : ℤ) + (l : ℤ)) ^ k - (l : ℤ) ^ k) := by
    simp only [heval, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hsum_eq, Int.modEq_zero_iff_dvd]
  refine Finset.dvd_sum fun k hk => ?_
  have hk_ne : P.coeff k ≠ 0 := Polynomial.mem_support_iff.mp hk
  have hk_deg : (k : WithBot ℕ) ≤ P.degree := Polynomial.le_degree_of_ne_zero hk_ne
  have hk_lt : k < 2 * p - 1 := by exact_mod_cast lt_of_le_of_lt hk_deg hP
  exact dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp (sum_monomial_sub_modEq hp c hk_lt)) _

/-- Lemma 2.18 (`lem.Aab`): if `p ∣ (a - b)`, then `a^2 - b^2 ≡ 2(a - b)b [ZMOD p^2]`. -/
theorem sq_sub_sq_modEq {p a b : ℤ} (h : p ∣ a - b) :
    a ^ 2 - b ^ 2 ≡ 2 * (a - b) * b [ZMOD p ^ 2] := by
  rw [Int.modEq_iff_dvd]
  have hid : 2 * (a - b) * b - (a ^ 2 - b ^ 2) = -(a - b) ^ 2 := by ring
  rw [hid, dvd_neg]
  exact pow_dvd_pow_of_dvd h 2

/-- Lemma 2.19 (`lem.A4`): for an odd prime `p`, `c ∈ ℤ`, and `P ∈ ℤ[X]` of degree `≤ p - 1`,
`∑_{l=0}^{p-1} (P(cp + l) - P(l)) P(l) ≡ 0 [ZMOD p^2]`. -/
theorem sum_poly_eval_sub_mul_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (c : ℤ) (P : ℤ[X])
    (hP : P.degree ≤ ((p - 1 : ℕ) : WithBot ℕ)) :
    (∑ l ∈ Finset.range p,
      (P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ)) * P.eval (l : ℤ)) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  have hpoint : ∀ l : ℤ,
      P.eval (c * (p : ℤ) + l) ^ 2 - P.eval l ^ 2 ≡
        2 * ((P.eval (c * (p : ℤ) + l) - P.eval l) * P.eval l) [ZMOD (p : ℤ) ^ 2] := by
    intro l
    have hdvd1 : (c * (p : ℤ) + l) - l ∣ P.eval (c * (p : ℤ) + l) - P.eval l :=
      Polynomial.sub_dvd_eval_sub (c * (p : ℤ) + l) l P
    have hdvd : (p : ℤ) ∣ P.eval (c * (p : ℤ) + l) - P.eval l := by
      have hsub : (c * (p : ℤ) + l) - l = c * (p : ℤ) := by ring
      rw [hsub] at hdvd1
      exact dvd_trans (dvd_mul_left (p : ℤ) c) hdvd1
    simpa only [mul_assoc] using sq_sub_sq_modEq hdvd
  have hdeg2 : (P ^ 2).degree < ((2 * p - 1 : ℕ) : WithBot ℕ) := by
    have hpow := Polynomial.degree_pow_le_of_le 2 hP
    have h2p : 2 ≤ p := hp.two_le
    have hlt : (2 : ℕ) * ((p - 1 : ℕ) : WithBot ℕ) < ((2 * p - 1 : ℕ) : WithBot ℕ) := by
      exact_mod_cast (by omega : 2 * (p - 1) < 2 * p - 1)
    exact lt_of_le_of_lt hpow hlt
  have hA3 := sum_poly_eval_sub_modEq hp c (P ^ 2) hdeg2
  simp only [eval_pow] at hA3
  have hsum_pt : ∑ l ∈ Finset.range p, (P.eval (c * (p : ℤ) + (l : ℤ)) ^ 2 - P.eval (l : ℤ) ^ 2) ≡
      ∑ l ∈ Finset.range p,
        2 * ((P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ)) * P.eval (l : ℤ))
        [ZMOD (p : ℤ) ^ 2] :=
    sum_modEq_sum (Finset.range p) _ _ _ fun l _ => hpoint (l : ℤ)
  have h2sum : 2 * ∑ l ∈ Finset.range p,
        (P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ)) * P.eval (l : ℤ) ≡
      2 * 0 [ZMOD (p : ℤ) ^ 2] := by
    rw [Finset.mul_sum, mul_zero]
    exact hsum_pt.symm.trans hA3
  have hcop2 : Nat.Coprime (p ^ 2) 2 :=
    (hp_odd.coprime_two_right).pow_left 2
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
    have : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    positivity
  have hc := h2sum.cancel_left_div_gcd hp2_pos
  have hgcd : Int.gcd ((p : ℤ) ^ 2) 2 = 1 := by
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) from by push_cast; ring,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
    exact hcop2
  rw [hgcd, Nat.cast_one, Int.ediv_one] at hc
  exact hc

/-! ### Proving Theorem 1.8 (Lemmas 2.20–2.21, Theorem 1.8) -/

/-- Lemma 2.20 (`lem.A5`): for an odd prime `p`, `c ∈ ℤ`, and `k ∈ {0, ..., p - 1}`,
`∑_{l=0}^{p-1} (\binom{cp + l}{k} - \binom{l}{k}) \binom{l}{k} ≡ 0 [ZMOD p^2]`. -/
theorem sum_intChoose_sub_mul_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (c : ℤ)
    {k : ℕ} (hk : k < p) :
    (∑ l ∈ Finset.range p,
      (intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) - (l.choose k : ℤ)) *
        (l.choose k : ℤ)) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  let P : ℤ[X] := descPochhammer ℤ k
  have hdeg : P.degree ≤ ((p - 1 : ℕ) : WithBot ℕ) := by
    refine Polynomial.degree_le_natDegree.trans ?_
    rw [show P.natDegree = k from descPochhammer_natDegree ℤ k]
    exact_mod_cast (by omega : k ≤ p - 1)
  have hA4 := sum_poly_eval_sub_mul_modEq hp hp_odd c P hdeg
  have hval : ∀ n : ℤ, P.eval n = (k.factorial : ℤ) * intChoose n (k : ℤ) := by
    intro n
    dsimp only [P]
    rw [Polynomial.eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
      intChoose_ofNat, nsmul_eq_mul]
  have hrew : ∑ l ∈ Finset.range p,
      (P.eval (c * (p : ℤ) + (l : ℤ)) - P.eval (l : ℤ)) * P.eval (l : ℤ) =
      (k.factorial : ℤ) ^ 2 * ∑ l ∈ Finset.range p,
        (intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) - (l.choose k : ℤ)) *
          (l.choose k : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hval, hval, intChoose_natCast]
    ring
  rw [hrew] at hA4
  have hmul : (k.factorial : ℤ) ^ 2 * ∑ l ∈ Finset.range p,
        (intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) - (l.choose k : ℤ)) *
          (l.choose k : ℤ) ≡ (k.factorial : ℤ) ^ 2 * 0 [ZMOD (p : ℤ) ^ 2] := by
    simpa only [mul_zero] using hA4
  have hcop : Nat.Coprime (p ^ 2) (k.factorial ^ 2) :=
    ((hp.coprime_factorial_of_lt hk).pow_left 2).pow_right 2
  have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by
    have : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
    positivity
  have hc := hmul.cancel_left_div_gcd hp2_pos
  have hgcd : Int.gcd ((p : ℤ) ^ 2) ((k.factorial : ℤ) ^ 2) = 1 := by
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) from by push_cast; ring,
      show (k.factorial : ℤ) ^ 2 = ((k.factorial ^ 2 : ℕ) : ℤ) from by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  rw [hgcd, Nat.cast_one, Int.ediv_one] at hc
  exact hc

/-- Lemma 2.21 (`lem.A6`): for an odd prime `p` and `c ∈ ℤ`,
`∑_{l=0}^{p-1} (\binom{cp + 2l}{l} - \binom{2l}{l}) ≡ 0 [ZMOD p^2]`. -/
theorem sum_intChoose_add_two_mul_sub_modEq {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (c : ℤ) :
    (∑ l ∈ Finset.range p,
      (intChoose (c * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) - ((2 * l).choose l : ℤ))) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  have hexpand : ∑ l ∈ Finset.range p,
        (intChoose (c * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) - ((2 * l).choose l : ℤ)) =
      ∑ k ∈ Finset.range p, ∑ l ∈ Finset.range p,
        (intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) - (l.choose k : ℤ)) *
          (l.choose k : ℤ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hc := intChoose_mul_add_two_mul c hl
    have h0 := intChoose_mul_add_two_mul (p := p) 0 hl
    simp only [zero_mul, zero_add, intChoose_natCast] at h0
    rw [hc, h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hexpand, Int.modEq_zero_iff_dvd]
  refine Finset.dvd_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact Int.modEq_zero_iff_dvd.mp (sum_intChoose_sub_mul_modEq hp hp_odd c hk)

/-- Theorem 1.8 (`thm.Z1`): for any odd prime `p`,
`∑_{n=0}^{p-1} \binom{2n}{n} ≡ η_p [ZMOD p^2]`. -/
theorem sum_centralBinom_modEq_eta {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    (∑ n ∈ Finset.range p, ((2 * n).choose n : ℤ)) ≡ eta (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hA6 := sum_intChoose_add_two_mul_sub_modEq hp hp_odd (-1)
  have hstep1 : ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ) ≡
      ∑ l ∈ Finset.range p, intChoose (-(p : ℤ) + (2 * l : ℕ)) (l : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]
    rw [Int.modEq_zero_iff_dvd] at hA6
    have heq : ∑ l ∈ Finset.range p, intChoose (-(p : ℤ) + (2 * l : ℕ)) (l : ℤ) -
          ∑ l ∈ Finset.range p, ((2 * l).choose l : ℤ) =
        ∑ l ∈ Finset.range p,
          (intChoose ((-1 : ℤ) * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) - ((2 * l).choose l : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring_nf
    rw [heq]
    exact hA6
  have hupper : ∑ l ∈ Finset.range p, intChoose (-(p : ℤ) + (2 * l : ℕ)) (l : ℤ) =
      ∑ l ∈ Finset.range p, (-1 : ℤ) ^ l * ((p - 1 - l).choose l : ℤ) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [intChoose_upper_neg]
    have hsub : (l : ℤ) - (-(p : ℤ) + (2 * l : ℕ)) - 1 = ((p - 1 - l : ℕ) : ℤ) := by omega
    rw [hsub, intChoose_natCast]
  have halt := altSum_choose_sub_self p
  have hneg1 : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
  have heta : (-1 : ℤ) *
        (if (p : ℤ) ≡ 0 [ZMOD 3] then 0 else if (p : ℤ) ≡ 1 [ZMOD 3] then -1 else 1) =
      eta (p : ℤ) := by
    rw [eta_eq_ite]
    split_ifs <;> ring
  rw [hupper, halt, hneg1, heta] at hstep1
  exact hstep1

end Papers.arxiv_1712_02095
