/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen
   Sum, "On the action of the Steenrod-Milnor operations on the invariants of the general linear
   groups", arXiv:1710.05326v1, https://arxiv.org/abs/1710.05326v1. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05326.TwoVarOperations

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Axis Actions $\mathrm{St}^{(i, 0)}$ and $\mathrm{St}^{(0, j)}$ on $Q_{2, 0}$ and $Q_{2, 1}$

This module formalizes Proposition 3.1 (Hưng--Minh [5], Sum [11]) and Theorem 3.2 (Sum [20]) of
Hoa--Minh--Sum (`arXiv:1710.05326v1`), together with the alternating Dickson basis monomials
`dicksonBasisTerm` used here and in the proof of Theorem 3.3.

## Main declarations

* `Papers.arxiv_1710_05326.dicksonBasisTerm`: the alternating Dickson monomial
  $(-1)^i Q_{2, 0}^{(k - i)p} Q_{2, 1}^{i(p + 1)}$ and its polynomial shifting identities.
* `Papers.arxiv_1710_05326.stTwo_axis_left_Q20`: explicit formula for
  $\mathrm{St}^{(i, 0)} Q_{2, 0}$ (Proposition 3.1).
* `Papers.arxiv_1710_05326.stTwo_axis_left_Q21_disproof`,
  `Papers.arxiv_1710_05326.stTwo_axis_left_Q21`: source-statement disproof at
  $(k, r) = (p - 1, p)$ ($i = p^2$) and sharp repaired formula for
  $\mathrm{St}^{(i, 0)} Q_{2, 1}$ with $0 \le r < p$ (Proposition 3.1).
* `Papers.arxiv_1710_05326.stTwo_axis_right_Q2s`,
  `Papers.arxiv_1710_05326.stTwo_axis_right_Q2s_of_eq`: explicit binomial sum formula for
  $\mathrm{St}^{(0, j)} Q_{2, s}$ ($s \in \{0, 1\}$, Theorem 3.2).

## Source correspondence

* `main.tex`:
  * `Proposition 3.1` (lines 162--170): `stTwo_axis_left_Q20`,
    `stTwo_axis_left_Q21_disproof`, `stTwo_axis_left_Q21`, `stTwo_axis_left_Q21_of_eq`;
  * `Theorem 3.2` (lines 172--178): `stTwo_axis_right_Q2s`, `stTwo_axis_right_Q2s_of_eq`.

## Formalization notes

* In `Proposition 3.1` (`main.tex:167`), the condition $r \le k + 1 \le p$ omits $r < p$. At
  $k = p - 1$, $r = p$ ($i = p^2$), $\mathrm{St}^{(p^2, 0)} Q_{2, 1} = 0$ by total-degree
  stability whereas the literal branch evaluates to $Q_{2, 0}^p \ne 0$. Disproved in
  `stTwo_axis_left_Q21_disproof` and repaired with $r < p$ in `stTwo_axis_left_Q21`.
-/

public section

namespace Papers.arxiv_1710_05326

/-! ### 1. Alternating Dickson Basis Monomials and Shifting Helpers -/

section DicksonBasis

/-- The alternating Dickson basis monomial
$(-1)^i Q_{2, 0}^{(k - i) p} Q_{2, 1}^{i (p + 1)} \in (\mathbb{Z}/p\mathbb{Z})[y_0, y_1]$. -/
noncomputable def dicksonBasisTerm (p : ℕ) [Fact p.Prime] (k i : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) :=
  (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
    MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1))

/-- Explicit unfolding of `dicksonBasisTerm`. -/
theorem dicksonBasisTerm_def (p : ℕ) [Fact p.Prime] (k i : ℕ) :
    dicksonBasisTerm p k i =
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
  rw [dicksonBasisTerm]

/-- Base value `dicksonBasisTerm p 0 0 = 1`. -/
@[simp] theorem dicksonBasisTerm_zero_zero (p : ℕ) [Fact p.Prime] :
    dicksonBasisTerm p 0 0 = 1 := by
  rw [dicksonBasisTerm_def]
  simp

/-- Shifting a Dickson basis monomial by $Q_{2, 0}^p$ when $i \le k$. -/
theorem mul_dicksonBasisTerm_zero_pow (p : ℕ) [Fact p.Prime] {k i : ℕ} (hik : i ≤ k) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p * dicksonBasisTerm p k i =
      dicksonBasisTerm p (k + 1) i := by
  rw [dicksonBasisTerm_def, dicksonBasisTerm_def]
  have hexp : p + (k - i) * p = (k + 1 - i) * p := by
    rw [Nat.sub_add_comm hik, Nat.add_mul, one_mul, add_comm]
  calc MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
        ((-1) ^ i * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)))
      = (-1) ^ i * (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p)) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by ring
    _ = (-1) ^ i * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + (k - i) * p) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
          rw [pow_add]
    _ = _ := by rw [hexp]

/-- Shifting a Dickson basis monomial by $-Q_{2, 1}^{p + 1}$. -/
theorem neg_pow_mul_dicksonBasisTerm (p : ℕ) [Fact p.Prime] (k i : ℕ) :
    -(MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) * dicksonBasisTerm p k i =
      dicksonBasisTerm p (k + 1) (i + 1) := by
  rw [dicksonBasisTerm_def, dicksonBasisTerm_def, Nat.add_sub_add_right]
  calc -(MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        ((-1) ^ i * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)))
      = ((-1) ^ i * (-1)) * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
          (MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) := by ring
    _ = (-1) ^ (i + 1) * MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ ((i + 1) * (p + 1)) := by
          rw [← pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) i, ← pow_add, Nat.add_mul, one_mul]

private lemma natCast_eq_zero_of_dvd (p m : ℕ) (hm : p ∣ m) :
    (m : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
  rw [← MvPolynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff m p).mpr hm, map_zero]

/-- Binomial power expansion in terms of `dicksonBasisTerm`:
$(Q_{2, 0}^p - Q_{2, 1}^{p + 1})^k =
\sum_{i=0}^k \binom{k}{i} \mathrm{dicksonBasisTerm}\ p\ k\ i$. -/
theorem dickson_binom_pow_eq (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ k =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p k i := by
  induction k with
  | zero => simp
  | succ k ih =>
    let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
    let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
    rw [pow_succ', ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ i ∈ Finset.range (k + 1),
        Q0 ^ p * ((Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p k i)) =
        ∑ i ∈ Finset.range (k + 2),
          (Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p (k + 1) i := by
      rw [Finset.sum_range_succ (fun i ↦
        (Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p (k + 1) i) (k + 1),
        Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_left_comm, mul_dicksonBasisTerm_zero_pow p hik]
    have h2 : (∑ i ∈ Finset.range (k + 1),
        Q1 ^ (p + 1) * ((Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p k i)) =
        - ∑ i ∈ Finset.range (k + 2),
          (if i = 0 then (0 : MvPolynomial (Fin 2) (ZMod p)) else Nat.choose k (i - 1)) *
            dicksonBasisTerm p (k + 1) i := by
      rw [Finset.sum_range_succ' (fun i ↦
        (if i = 0 then (0 : MvPolynomial (Fin 2) (ZMod p)) else Nat.choose k (i - 1)) *
          dicksonBasisTerm p (k + 1) i) (k + 1)]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_left_comm (Q1 ^ (p + 1)),
        show Q1 ^ (p + 1) * dicksonBasisTerm p k i =
          -(-(Q1 ^ (p + 1)) * dicksonBasisTerm p k i) by ring,
        neg_pow_mul_dicksonBasisTerm]
      ring
    rw [h1, h2, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with _ | i
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Shifting a linear combination of `dicksonBasisTerm p k` by $Q_{2, 0}^p$. -/
theorem mul_zero_pow_sum_dicksonBasisTerm (p : ℕ) [Fact p.Prime] (k : ℕ)
    (c : ℕ → MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
        (∑ i ∈ Finset.range (k + 1), c i * dicksonBasisTerm p k i) =
      ∑ i ∈ Finset.range (k + 2),
        (if i ≤ k then c i else 0) * dicksonBasisTerm p (k + 1) i := by
  rw [Finset.mul_sum, Finset.sum_range_succ (fun i ↦
    (if i ≤ k then c i else 0) * dicksonBasisTerm p (k + 1) i) (k + 1)]
  simp only [show ¬ k + 1 ≤ k by omega, ↓reduceIte, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ite_eq_left hik, mul_left_comm, mul_dicksonBasisTerm_zero_pow p hik]

/-- Shifting a linear combination of `dicksonBasisTerm p k` by $-Q_{2, 1}^{p + 1}$. -/
theorem neg_one_pow_mul_sum_dicksonBasisTerm (p : ℕ) [Fact p.Prime] (k : ℕ)
    (c : ℕ → MvPolynomial (Fin 2) (ZMod p)) :
    -(MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        (∑ i ∈ Finset.range (k + 1), c i * dicksonBasisTerm p k i) =
      ∑ i ∈ Finset.range (k + 2),
        (if i = 0 then 0 else c (i - 1)) * dicksonBasisTerm p (k + 1) i := by
  rw [Finset.mul_sum, Finset.sum_range_succ' (fun i ↦
    (if i = 0 then 0 else c (i - 1)) * dicksonBasisTerm p (k + 1) i) (k + 1)]
  simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, neg_pow_mul_dicksonBasisTerm]

end DicksonBasis

/-! ### 2. Proposition 3.1: Action of $\mathrm{St}^{(i, 0)}$ on $Q_{2, 0}$ and $Q_{2, 1}$ -/

section PropThreeOne

private lemma stTwo_axis_left_Q20_rec (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : 0 < i) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      -(if p ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
          stTwo p (i - p) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) -
        (if p + 1 ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p (i - (p + 1)) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) +
        (if i = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
         else if i = p ^ 2 + p then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1)
         else 0) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : 0 < p ^ 2 := by nlinarith
  have h0p : (0 : ℕ) ≠ p := by omega
  have h0p2 : (0 : ℕ) ≠ p ^ 2 := by omega
  have h0p2p : (0 : ℕ) ≠ p ^ 2 + p := by omega
  rw [stTwo_dicksonInvariant_zero_recurrence p (Or.inl hi.ne')]
  simp only [not_le.mpr (zero_lt_one), ↓reduceIte, not_le.mpr (by omega : 0 < p),
    not_le.mpr (by omega : 0 < p + 1), h0p, h0p2, h0p2p, hi.ne', and_false, and_true]
  ring

private lemma stTwo_axis_left_Q20_kr (p : ℕ) [Fact p.Prime] :
    ∀ k < p, ∀ r < p,
      stTwo p (k * p + r) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
        if r ≤ k then
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
            (Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 1) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k - r)
        else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r hr
    rcases k with _ | k
    · by_cases hr0 : r = 0
      · subst hr0
        simp only [zero_mul, add_zero, le_refl, ↓reduceIte, pow_zero, Nat.choose_self,
          Nat.cast_one, one_mul, zero_add, pow_one, Nat.sub_self, mul_one]
        exact stTwo_dicksonInvariant_zero_zero p 0
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        have hnot_le : ¬ r ≤ 0 := by omega
        rw [ite_eq_right hnot_le, zero_mul, zero_add, stTwo_axis_left_Q20_rec p hrpos]
        have hpi : ¬ p ≤ r := by omega
        have hp1i : ¬ p + 1 ≤ r := by omega
        have hne1 : r ≠ p ^ 2 := by nlinarith
        have hne2 : r ≠ p ^ 2 + p := by nlinarith
        simp [hpi, hp1i, hne1, hne2]
    · have ih' : ∀ r' < p,
          stTwo p (k * p + r') 0 Q0 =
            if r' ≤ k then
              (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
                (Nat.choose k r' : MvPolynomial (Fin 2) (ZMod p)) *
                Q0 ^ (r' + 1) * Q1 ^ (k - r')
            else 0 := fun r' hr' ↦ ih k (Nat.lt_succ_self k) (by omega) r' hr'
      have hlt_sq : (k + 1) * p + r < p ^ 2 := by nlinarith
      have hpos : 0 < (k + 1) * p + r := by nlinarith
      have hpi : p ≤ (k + 1) * p + r := by nlinarith
      have hne1 : (k + 1) * p + r ≠ p ^ 2 := by omega
      have hne2 : (k + 1) * p + r ≠ p ^ 2 + p := by omega
      rw [stTwo_axis_left_Q20_rec p hpos, ite_eq_left hpi, ite_eq_right hne1, ite_eq_right hne2,
        add_zero]
      rcases r with _ | r
      · have hsub1 : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [hsub1, ih' 0 (by omega)]
        simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one,
          zero_add, pow_one, Nat.sub_zero]
        by_cases hk0 : k = 0
        · subst hk0
          have hp1 : ¬ p + 1 ≤ (0 + 1) * p + 0 := by omega
          rw [ite_eq_right hp1, sub_zero]
          simp only [pow_zero, one_mul, pow_one, Nat.zero_add]
          ring
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hp1 : p + 1 ≤ (k + 1) * p + 0 := by nlinarith
          have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
            rcases k with _ | k'
            · contradiction
            · simp only [Nat.add_sub_cancel]; ring
          have hsub2 : (k + 1) * p + 0 - (p + 1) = (k - 1) * p + (p - 1) := by
            rw [hk_mul]; omega
          rw [ite_eq_left hp1, hsub2, ih (k - 1) (by omega) (by omega) (p - 1) (by omega),
            ite_eq_right (by omega : ¬ p - 1 ≤ k - 1), mul_zero, sub_zero, pow_succ]
          ring
      · have hp1 : p + 1 ≤ (k + 1) * p + (r + 1) := by nlinarith
        have hsub1 : (k + 1) * p + (r + 1) - p = k * p + (r + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsub2 : (k + 1) * p + (r + 1) - (p + 1) = k * p + r := by
          rw [Nat.add_mul, one_mul]; omega
        rw [ite_eq_left hp1, hsub1, hsub2, ih' (r + 1) hr, ih' r (by omega)]
        by_cases hrk : r + 1 ≤ k
        · have hrk' : r ≤ k := by omega
          rw [ite_eq_left hrk, ite_eq_left hrk', ite_eq_left (by omega : r + 1 ≤ k + 1)]
          have hsubk1 : k - (r + 1) + 1 = k - r := by omega
          have hsubk2 : k + 1 - (r + 1) = k - r := by omega
          have hq1 : Q1 ^ (k - (r + 1)) * Q1 = Q1 ^ (k - r) := by
            rw [← pow_succ, hsubk1]
          have hq0 : Q0 ^ (r + 1) * Q0 = Q0 ^ (r + 1 + 1) := by
            rw [← pow_succ]
          rw [hsubk2, Nat.choose_succ_succ, Nat.cast_add,
            pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) k]
          calc - (Q1 * ((-1) ^ k * (Nat.choose k (r + 1) : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (r + 1 + 1) * Q1 ^ (k - (r + 1)))) -
                Q0 * ((-1) ^ k * (Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (r + 1) * Q1 ^ (k - r))
              = (-1) ^ k * (-1) * (Nat.choose k (r + 1) : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (r + 1 + 1) * (Q1 ^ (k - (r + 1)) * Q1) +
                (-1) ^ k * (-1) * (Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) *
                  (Q0 ^ (r + 1) * Q0) * Q1 ^ (k - r) := by ring
            _ = (-1) ^ k * (-1) *
                  ((Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) +
                    (Nat.choose k (r + 1) : MvPolynomial (Fin 2) (ZMod p))) *
                  Q0 ^ (r + 1 + 1) * Q1 ^ (k - r) := by
                  rw [hq1, hq0]; ring
        · by_cases hrk' : r ≤ k
          · have heq : r = k := by omega
            subst heq
            rw [ite_eq_right hrk, ite_eq_left hrk', ite_eq_left (le_refl _)]
            simp only [mul_zero, Nat.choose_self, Nat.cast_one, mul_one,
              Nat.sub_self, pow_zero]
            rw [pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) r, pow_succ Q0 (r + 1)]
            ring
          · have hnot' : ¬ r + 1 ≤ k + 1 := by omega
            rw [ite_eq_right hrk, ite_eq_right hrk', ite_eq_right hnot']
            ring

private lemma neg_one_pow_prime_sub_one (p : ℕ) [Fact p.Prime] :
    (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1) = 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have hneg1z : (-1 : ZMod 2) = 1 :=
      neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
    have hneg1 : (-1 : MvPolynomial (Fin 2) (ZMod 2)) = 1 := by
      rw [← MvPolynomial.C_1, ← map_neg, hneg1z]
    simp [hneg1]
  · have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨m, hm⟩ := hodd
    have heven : Even (p - 1) := ⟨m, by omega⟩
    exact heven.neg_one_pow

/-- Proposition 3.1 (Hưng--Minh [5], Sum [11]): complete action of $\mathrm{St}^{(i, 0)}$ on
$Q_{2, 0}$. -/
theorem stTwo_axis_left_Q20 (p : ℕ) [Fact p.Prime] (i : ℕ) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      if i = p ^ 2 - 1 then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p
      else if i < p ^ 2 ∧ i % p ≤ i / p then
        let k := i / p
        let r := i % p
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
          (Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k - r)
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; nlinarith
  by_cases hi_top : i = p ^ 2 - 1
  · subst hi_top
    rw [ite_eq_left rfl]
    have heq : (p - 1) * p + (p - 1) = p ^ 2 - 1 := by
      rw [Nat.sub_mul, one_mul, ← sq]; omega
    rw [← heq, stTwo_axis_left_Q20_kr p (p - 1) (by omega) (p - 1) (by omega),
      ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one,
      Nat.sub_add_cancel (by omega : 1 ≤ p), neg_one_pow_prime_sub_one, one_mul]
  · rw [ite_eq_right hi_top]
    by_cases hlt : i < p ^ 2
    · have hdiv_lt : i / p < p := by
        rw [Nat.div_lt_iff_lt_mul hp0]; simpa [sq] using hlt
      have hmod_lt : i % p < p := Nat.mod_lt i hp0
      have hdecomp : (i / p) * p + i % p = i := by
        rw [mul_comm, Nat.div_add_mod]
      have hkr := stTwo_axis_left_Q20_kr p (i / p) hdiv_lt (i % p) hmod_lt
      rw [hdecomp] at hkr
      rw [hkr]
      by_cases hle : i % p ≤ i / p
      · simp [hlt, hle]
      · simp [hlt, hle]
    · have hnot : ¬ (i < p ^ 2 ∧ i % p ≤ i / p) := fun h ↦ hlt h.1
      rw [ite_eq_right hnot]
      apply stTwo_dicksonInvariant_zero_of_le
      omega

/-- Explicit $(k, r)$ specialization of Proposition 3.1 for $\mathrm{St}^{(kp + r, 0)} Q_{2, 0}$. -/
theorem stTwo_axis_left_Q20_of_eq (p : ℕ) [Fact p.Prime] {i k r : ℕ}
    (hrk : r ≤ k) (hkp : k < p) (hi : i = k * p + r) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
        (Nat.choose k r : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 1) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k - r) := by
  subst hi
  rw [stTwo_axis_left_Q20_kr p k hkp r (lt_of_le_of_lt hrk hkp), ite_eq_left hrk]

private lemma stTwo_axis_left_Q21_rec (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : 0 < i) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      -(if p ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 1 *
          stTwo p (i - p) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) -
        (if p + 1 ≤ i then MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p (i - (p + 1)) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) else 0) +
        (if i = 1 then MvPolynomial.dicksonInvariant (ZMod p) 2 0
         else if i = p ^ 2 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1) -
             MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p
         else if i = p ^ 2 + 1 then
           MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
             MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
         else 0) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : 1 < p ^ 2 := by nlinarith
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h0p2 : (0 : ℕ) ≠ p ^ 2 := by omega
  rw [stTwo_dicksonInvariant_one_recurrence p (Or.inl hi.ne')]
  simp only [not_le.mpr (zero_lt_one), ↓reduceIte, not_le.mpr (by omega : 0 < p),
    not_le.mpr (by omega : 0 < p + 1), h01, h0p2, hi.ne', false_and, and_false, and_true]
  ring

private lemma stTwo_axis_left_Q21_kr (p : ℕ) [Fact p.Prime] :
    ∀ k < p, ∀ r < p,
      stTwo p (k * p + r) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
        if r ≤ k + 1 then
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
            (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k + 1 - r)
        else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r hr
    rcases k with _ | k
    · by_cases hr0 : r = 0
      · subst hr0
        simp only [zero_mul, add_zero, zero_add, Nat.zero_le, ↓reduceIte, pow_zero,
          Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, Nat.sub_zero, pow_one]
        exact stTwo_dicksonInvariant_zero_zero p 1
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        rw [zero_mul, zero_add, stTwo_axis_left_Q21_rec p hrpos]
        have hpi : ¬ p ≤ r := by omega
        have hp1i : ¬ p + 1 ≤ r := by omega
        have hne2 : r ≠ p ^ 2 := by nlinarith
        have hne3 : r ≠ p ^ 2 + 1 := by nlinarith
        rw [ite_eq_right hpi, ite_eq_right hp1i, ite_eq_right hne2, ite_eq_right hne3]
        by_cases hr1 : r = 1
        · subst hr1
          simp only [↓reduceIte, neg_zero, sub_zero, zero_add, Nat.le_refl, pow_zero,
            Nat.choose_self, Nat.cast_one, one_mul, mul_one, pow_one, Nat.sub_self]
        · have hnot : ¬ r ≤ 0 + 1 := by omega
          rw [ite_eq_right hr1, ite_eq_right hnot]
          simp
    · have ih' : ∀ r' < p,
          stTwo p (k * p + r') 0 Q1 =
            if r' ≤ k + 1 then
              (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
                (Nat.choose (k + 1) r' : MvPolynomial (Fin 2) (ZMod p)) *
                Q0 ^ r' * Q1 ^ (k + 1 - r')
            else 0 := fun r' hr' ↦ ih k (Nat.lt_succ_self k) (by omega) r' hr'
      have hlt_sq : (k + 1) * p + r < p ^ 2 := by nlinarith
      have hpos : 0 < (k + 1) * p + r := by nlinarith
      have hpi : p ≤ (k + 1) * p + r := by nlinarith
      have hne1 : (k + 1) * p + r ≠ 1 := by nlinarith
      have hne2 : (k + 1) * p + r ≠ p ^ 2 := by omega
      have hne3 : (k + 1) * p + r ≠ p ^ 2 + 1 := by omega
      rw [stTwo_axis_left_Q21_rec p hpos, ite_eq_left hpi, ite_eq_right hne1, ite_eq_right hne2,
        ite_eq_right hne3, add_zero]
      rcases r with _ | r
      · have hsub1 : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [hsub1, ih' 0 (by omega)]
        simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, mul_one,
          pow_zero, Nat.sub_zero, add_zero]
        by_cases hk0 : k = 0
        · subst hk0
          have hp1 : ¬ p + 1 ≤ (0 + 1) * p := by omega
          rw [ite_eq_right hp1, sub_zero]
          simp only [pow_zero, one_mul, pow_one, Nat.zero_add]
          ring
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hp1 : p + 1 ≤ (k + 1) * p := by nlinarith
          have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
            rcases k with _ | k'
            · contradiction
            · simp only [Nat.add_sub_cancel]; ring
          have hsub2 : (k + 1) * p - (p + 1) = (k - 1) * p + (p - 1) := by
            rw [hk_mul]; omega
          have hnot : ¬ p - 1 ≤ (k - 1) + 1 := by omega
          rw [ite_eq_left hp1, hsub2, ih (k - 1) (by omega) (by omega) (p - 1) (by omega),
            ite_eq_right hnot, mul_zero, sub_zero, pow_succ]
          ring
      · have hp1 : p + 1 ≤ (k + 1) * p + (r + 1) := by nlinarith
        have hsub1 : (k + 1) * p + (r + 1) - p = k * p + (r + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsub2 : (k + 1) * p + (r + 1) - (p + 1) = k * p + r := by
          rw [Nat.add_mul, one_mul]; omega
        rw [ite_eq_left hp1, hsub1, hsub2, ih' (r + 1) hr, ih' r (by omega)]
        by_cases hrk : r + 1 ≤ k + 1
        · have hrk' : r ≤ k + 1 := by omega
          rw [ite_eq_left hrk, ite_eq_left hrk', ite_eq_left (by omega : r + 1 ≤ k + 2)]
          have hsubk1 : k + 1 - (r + 1) + 1 = k + 1 - r := by omega
          have hsubk2 : k + 1 + 1 - (r + 1) = k + 1 - r := by omega
          calc - (Q1 * ((-1) ^ k * (Nat.choose (k + 1) (r + 1) : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (r + 1) * Q1 ^ (k + 1 - (r + 1)))) -
                Q0 * ((-1) ^ k * (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ r * Q1 ^ (k + 1 - r))
              = (-1) ^ k * (-1) *
                  (Nat.choose (k + 1) (r + 1) : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (r + 1) * (Q1 ^ (k + 1 - (r + 1)) * Q1) +
                (-1) ^ k * (-1) * (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
                  (Q0 ^ r * Q0) * Q1 ^ (k + 1 - r) := by ring
            _ = (-1) ^ (k + 1) *
                  ((Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) +
                    (Nat.choose (k + 1) (r + 1) : MvPolynomial (Fin 2) (ZMod p))) *
                  Q0 ^ (r + 1) * Q1 ^ (k + 1 - r) := by
                  rw [← pow_succ Q1, hsubk1, ← pow_succ Q0 r, ← pow_succ (-1 : MvPolynomial _ _) k]
                  ring
            _ = _ := by rw [hsubk2, Nat.choose_succ_succ (k + 1) r, Nat.cast_add]
        · by_cases hrk' : r ≤ k + 1
          · have heq : r = k + 1 := by omega
            subst heq
            rw [ite_eq_right hrk, ite_eq_left hrk', ite_eq_left (le_refl _)]
            simp only [mul_zero, Nat.choose_self, Nat.cast_one, mul_one,
              Nat.sub_self, pow_zero]
            rw [pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) k, pow_succ Q0 (k + 1)]
            ring
          · have hnot : ¬ r + 1 ≤ k + 2 := by omega
            rw [ite_eq_right hrk, ite_eq_right hrk', ite_eq_right hnot]
            ring

/-- Source-statement disproof for Proposition 3.1 (`main.tex:166-168`): without the $p$-adic digit
bound $r < p$, the literal condition $r \le k + 1 \le p$ includes $(k, r) = (p - 1, p)$ at
$i = p^2 \ne p^2 - p$, predicting $(-1)^{p-1} \binom{p}{p} Q_{2, 0}^p = Q_{2, 0}^p \ne 0$ whereas
$\mathrm{St}^{(p^2, 0)} Q_{2, 1} = 0$ by total-degree stability. -/
theorem stTwo_axis_left_Q21_disproof (p : ℕ) [Fact p.Prime] :
    ¬ (∀ i k r : ℕ, i ≠ p ^ 2 - p → i = k * p + r → r ≤ k + 1 → k + 1 ≤ p →
      stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
          (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k + 1 - r)) := by
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; nlinarith
  have hp_mul : (p - 1) * p + p = p ^ 2 := by
    rw [Nat.sub_mul, one_mul, ← sq, Nat.sub_add_cancel hp2_ge]
  have hspec := h (p ^ 2) (p - 1) p (by omega) hp_mul.symm (by omega) (by omega)
  have hzero : stTwo p (p ^ 2) 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) = 0 := by
    apply stTwo_dicksonInvariant_one_of_lt
    omega
  rw [hzero, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.choose_self, Nat.cast_one, mul_one,
    Nat.sub_self, pow_zero, mul_one, neg_one_pow_prime_sub_one, one_mul] at hspec
  exact pow_ne_zero p (dicksonInvariant_two_ne_zero p 0) hspec.symm

/-- Sharp repair of Proposition 3.1 (Hưng--Minh [5], Sum [11]) for $\mathrm{St}^{(i, 0)} Q_{2, 1}$
with the $p$-adic digit bound $r < p$ restored
(equivalently $i < p^2$, $i \bmod p \le i / p + 1$). -/
theorem stTwo_axis_left_Q21 (p : ℕ) [Fact p.Prime] (i : ℕ) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      if i = p ^ 2 - p then MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p
      else if i < p ^ 2 ∧ i % p ≤ i / p + 1 then
        let k := i / p
        let r := i % p
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
          (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k + 1 - r)
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; nlinarith
  by_cases hi_top : i = p ^ 2 - p
  · subst hi_top
    rw [ite_eq_left rfl]
    have heq : (p - 1) * p + 0 = p ^ 2 - p := by rw [add_zero, sq, Nat.sub_mul, one_mul]
    rw [← heq, stTwo_axis_left_Q21_kr p (p - 1) (by omega) 0 hp0, ite_eq_left (Nat.zero_le _),
      Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, mul_one, Nat.sub_zero,
      Nat.sub_add_cancel (by omega : 1 ≤ p), neg_one_pow_prime_sub_one, one_mul]
  · rw [ite_eq_right hi_top]
    by_cases hlt : i < p ^ 2
    · have hdiv_lt : i / p < p := by
        rw [Nat.div_lt_iff_lt_mul hp0]; simpa [sq] using hlt
      have hmod_lt : i % p < p := Nat.mod_lt i hp0
      have hdecomp : (i / p) * p + i % p = i := by rw [mul_comm, Nat.div_add_mod]
      have hkr := stTwo_axis_left_Q21_kr p (i / p) hdiv_lt (i % p) hmod_lt
      rw [hdecomp] at hkr
      rw [hkr]
      by_cases hle : i % p ≤ i / p + 1
      · simp [hlt, hle]
      · simp [hlt, hle]
    · have hnot : ¬ (i < p ^ 2 ∧ i % p ≤ i / p + 1) := fun h ↦ hlt h.1
      rw [ite_eq_right hnot]
      apply stTwo_dicksonInvariant_one_of_lt
      omega

/-- Explicit $(k, r)$ specialization of repaired Proposition 3.1 for
$\mathrm{St}^{(kp + r, 0)} Q_{2, 1}$ with $r < p$ and $r \le k + 1 \le p$. -/
theorem stTwo_axis_left_Q21_of_eq (p : ℕ) [Fact p.Prime] {i k r : ℕ}
    (hrp : r < p) (hrk : r ≤ k + 1) (hkp : k + 1 ≤ p) (hi : i = k * p + r) :
    stTwo p i 0 (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
        (Nat.choose (k + 1) r : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k + 1 - r) := by
  subst hi
  rw [stTwo_axis_left_Q21_kr p k (by omega) r hrp, ite_eq_left hrk]

end PropThreeOne

/-! ### 3. Theorem 3.2: Action of $\mathrm{St}^{(0, j)}$ on $Q_{2, s}$ -/

section ThmThreeTwo

private noncomputable def axisRightPoly (p : ℕ) [Fact p.Prime] (k r : ℕ) (s : Fin 2) :
    MvPolynomial (Fin 2) (ZMod p) :=
  MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
    MvPolynomial.dicksonInvariant (ZMod p) 2 s *
    ∑ i ∈ Finset.range (k + 1),
      (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + i) i :
        MvPolynomial (Fin 2) (ZMod p)) *
        dicksonBasisTerm p k i

private lemma axisRightPoly_zero_k (p : ℕ) [Fact p.Prime] (r : ℕ) (s : Fin 2) :
    axisRightPoly p 0 r s =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
        MvPolynomial.dicksonInvariant (ZMod p) 2 s := by
  rw [axisRightPoly, Finset.range_one, Finset.sum_singleton]
  simp

private lemma axisRightPoly_r_eq_p_sub_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p)
    (s : Fin 2) :
    axisRightPoly p k (p - 1) s =
      (Nat.choose (k + (s : ℕ)) (s : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (k * p + (p - 1)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 s := by
  have hp := (Fact.out : p.Prime).two_le
  rw [axisRightPoly, Finset.sum_eq_single 0]
  · rw [zero_add, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      dicksonBasisTerm_def]
    simp only [pow_zero, Nat.sub_zero, zero_mul, mul_one, one_mul]
    rw [pow_add]
    ring
  · intro i hi hne
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hipos : 0 < i := Nat.pos_of_ne_zero hne
    have hdvd : p ∣ Nat.choose (p - 1 + i) i := by
      rw [add_comm]
      exact (Fact.out : p.Prime).dvd_choose_add (by omega) (by omega) (by omega)
    rw [natCast_eq_zero_of_dvd p _ hdvd, mul_zero, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  rcases s with ⟨_ | _ | n, h⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private lemma stTwo_axis_right_Q2s_rec (p : ℕ) [Fact p.Prime] {j : ℕ} (hj0 : 0 < j)
    (hj_lt : j < p ^ 2) (s : Fin 2) :
    stTwo p 0 j (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
          stTwo p 0 (j - 1) (MvPolynomial.dicksonInvariant (ZMod p) 2 s) +
        (if p ≤ j then
          (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
            stTwo p 0 (j - p) (MvPolynomial.dicksonInvariant (ZMod p) 2 s) else 0) -
        (if p + 1 ≤ j then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
            stTwo p 0 (j - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 s) else 0) -
        (if (s : ℕ) = 0 ∧ j = p then
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) else 0) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : 1 < p ^ 2 := by nlinarith
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have h0p : (0 : ℕ) ≠ p := by omega
  have h0p2 : (0 : ℕ) ≠ p ^ 2 := by omega
  have h0p2p : (0 : ℕ) ≠ p ^ 2 + p := by omega
  have hj0' : j ≠ 0 := hj0.ne'
  have hj_ne_p2 : j ≠ p ^ 2 := by omega
  have hj_ne_p2p : j ≠ p ^ 2 + p := by omega
  have hj_ne_p21 : j ≠ p ^ 2 + 1 := by omega
  rcases fin2_cases s with rfl | rfl
  · rw [stTwo_dicksonInvariant_zero_recurrence p (Or.inr hj0.ne'),
      ite_eq_left (by omega : 1 ≤ j)]
    simp only [not_le.mpr zero_lt_one, not_le.mpr (by omega : 0 < p),
      not_le.mpr (by omega : 0 < p + 1), ↓reduceIte, Fin.val_zero, h0p, h0p2, h0p2p,
      hj_ne_p2, hj_ne_p2p, hj0', false_and, and_false, true_and]
    by_cases hjp : j = p
    · subst hjp; simp only [↓reduceIte]; ring
    · simp only [hjp, ↓reduceIte]; ring
  · rw [stTwo_dicksonInvariant_one_recurrence p (Or.inr hj0.ne'),
      ite_eq_left (by omega : 1 ≤ j)]
    simp only [not_le.mpr zero_lt_one, not_le.mpr (by omega : 0 < p),
      not_le.mpr (by omega : 0 < p + 1), ↓reduceIte, Fin.val_one, one_ne_zero, h01, h0p2,
      hj_ne_p2, hj_ne_p21, hj0', false_and, and_false]
    ring

private lemma axisRightPoly_step_r0 (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k + 1 < p) (s : Fin 2) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 * axisRightPoly p k (p - 1) s +
      (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        axisRightPoly p k 0 s -
      (if k = 0 then 0
       else MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
         axisRightPoly p (k - 1) (p - 1) s) -
      (if (s : ℕ) = 0 ∧ k = 0 then MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) else 0) =
    axisRightPoly p (k + 1) 0 s := by
  have hp := (Fact.out : p.Prime).two_le
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  have hmain_cancel :
      Q0 * axisRightPoly p k (p - 1) s -
        (if k = 0 then 0 else Q0 ^ (p + 1) * axisRightPoly p (k - 1) (p - 1) s) -
        (if (s : ℕ) = 0 ∧ k = 0 then Q0 ^ (p + 1) else 0) =
      ((s : ℕ) : MvPolynomial (Fin 2) (ZMod p)) * Q0 ^ ((k + 1) * p) * Q1 := by
    rw [axisRightPoly_r_eq_p_sub_one p (by omega) s]
    rcases fin2_cases s with rfl | rfl
    · simp only [Fin.val_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.cast_zero, zero_mul, true_and]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, ite_eq_left rfl, sub_zero, Nat.zero_mul, Nat.zero_add]
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        change Q0 * (Q0 ^ (p - 1) * Q0) - Q0 ^ (p + 1) = 0
        rw [← pow_succ Q0 (p - 1), hp1, ← pow_succ' Q0 p, sub_self]
      · rw [ite_eq_right hk0, ite_eq_right hk0, axisRightPoly_r_eq_p_sub_one p (by omega) 0]
        simp only [Fin.val_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
          rcases k with _ | k'
          · contradiction
          · simp only [Nat.add_sub_cancel]; ring
        have hexp1 : k * p + (p - 1) + 1 = (k + 1) * p := by
          rw [Nat.add_mul, one_mul]; omega
        have hexp2 : p + 1 + ((k - 1) * p + (p - 1)) = (k + 1) * p := by
          rw [hk_mul]; omega
        have h1 : Q0 * (Q0 ^ (k * p + (p - 1)) * Q0) = Q0 ^ ((k + 1) * p) * Q0 := by
          calc Q0 * (Q0 ^ (k * p + (p - 1)) * Q0)
              = Q0 ^ (k * p + (p - 1) + 1) * Q0 := by rw [pow_succ]; ring
            _ = _ := by rw [hexp1]
        have h2 : Q0 ^ (p + 1) * (Q0 ^ ((k - 1) * p + (p - 1)) * Q0) =
            Q0 ^ ((k + 1) * p) * Q0 := by
          calc Q0 ^ (p + 1) * (Q0 ^ ((k - 1) * p + (p - 1)) * Q0)
              = Q0 ^ (p + 1 + ((k - 1) * p + (p - 1))) * Q0 := by rw [pow_add]; ring
            _ = _ := by rw [hexp2]
        rw [h1, h2]; ring
    · simp only [Fin.val_one, one_ne_zero, false_and, ↓reduceIte, sub_zero, Nat.choose_one_right,
        Nat.cast_add, Nat.cast_one, one_mul]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, sub_zero]
        simp only [Nat.cast_zero, zero_add, one_mul, Nat.zero_mul]
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        calc MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p - 1) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1)
            = (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p - 1) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 0) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 := by ring
          _ = MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p - 1 + 1) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 := by rw [← pow_succ]
          _ = MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 := by rw [hp1]
      · rw [ite_eq_right hk0, axisRightPoly_r_eq_p_sub_one p (by omega) 1]
        simp only [Fin.val_one, Nat.choose_one_right, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
          rcases k with _ | k'
          · contradiction
          · simp only [Nat.add_sub_cancel]; ring
        have hexp1 : 1 + (k * p + (p - 1)) = (k + 1) * p := by
          rw [Nat.add_mul, one_mul]; omega
        have hexp2 : p + 1 + ((k - 1) * p + (p - 1)) = (k + 1) * p := by
          rw [hk_mul]; omega
        have h1 : Q0 * (((k : MvPolynomial (Fin 2) (ZMod p)) + 1) *
              Q0 ^ (k * p + (p - 1)) * Q1) =
            ((k : MvPolynomial (Fin 2) (ZMod p)) + 1) * Q0 ^ ((k + 1) * p) * Q1 := by
          calc Q0 * (((k : MvPolynomial (Fin 2) (ZMod p)) + 1) * Q0 ^ (k * p + (p - 1)) * Q1)
              = ((k : MvPolynomial (Fin 2) (ZMod p)) + 1) *
                  (Q0 ^ 1 * Q0 ^ (k * p + (p - 1))) * Q1 := by rw [pow_one]; ring
            _ = ((k : MvPolynomial (Fin 2) (ZMod p)) + 1) *
                  Q0 ^ (1 + (k * p + (p - 1))) * Q1 := by rw [← pow_add]
            _ = _ := by rw [hexp1]
        have h2 : Q0 ^ (p + 1) *
              ((k : MvPolynomial (Fin 2) (ZMod p)) * Q0 ^ ((k - 1) * p + (p - 1)) * Q1) =
            (k : MvPolynomial (Fin 2) (ZMod p)) * Q0 ^ ((k + 1) * p) * Q1 := by
          calc Q0 ^ (p + 1) *
                ((k : MvPolynomial (Fin 2) (ZMod p)) * Q0 ^ ((k - 1) * p + (p - 1)) * Q1)
              = (k : MvPolynomial (Fin 2) (ZMod p)) *
                  (Q0 ^ (p + 1) * Q0 ^ ((k - 1) * p + (p - 1))) * Q1 := by ring
            _ = (k : MvPolynomial (Fin 2) (ZMod p)) *
                  Q0 ^ (p + 1 + ((k - 1) * p + (p - 1))) * Q1 := by rw [← pow_add]
            _ = _ := by rw [hexp2]
        change Q0 * (((k : MvPolynomial (Fin 2) (ZMod p)) + 1) *
              Q0 ^ (k * p + (p - 1)) * Q1) -
            Q0 ^ (p + 1) * ((k : MvPolynomial (Fin 2) (ZMod p)) *
              Q0 ^ ((k - 1) * p + (p - 1)) * Q1) = _
        rw [h1, h2]
        ring
  have hrearr :
      Q0 * axisRightPoly p k (p - 1) s + (Q0 ^ p - Q1 ^ (p + 1)) * axisRightPoly p k 0 s -
        (if k = 0 then 0 else Q0 ^ (p + 1) * axisRightPoly p (k - 1) (p - 1) s) -
        (if (s : ℕ) = 0 ∧ k = 0 then Q0 ^ (p + 1) else 0) =
      (Q0 * axisRightPoly p k (p - 1) s -
        (if k = 0 then 0 else Q0 ^ (p + 1) * axisRightPoly p (k - 1) (p - 1) s) -
        (if (s : ℕ) = 0 ∧ k = 0 then Q0 ^ (p + 1) else 0)) +
      (Q0 ^ p - Q1 ^ (p + 1)) * axisRightPoly p k 0 s := by ring
  rw [hrearr, hmain_cancel]
  rw [axisRightPoly, axisRightPoly]
  simp only [pow_zero, one_mul, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  rw [sub_mul, mul_left_comm (Q0 ^ p), mul_left_comm (Q1 ^ (p + 1)),
    mul_zero_pow_sum_dicksonBasisTerm,
    show Q1 ^ (p + 1) *
        (∑ i ∈ Finset.range (k + 1),
          (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p)) *
            dicksonBasisTerm p k i) =
      -(-(Q1 ^ (p + 1)) *
        (∑ i ∈ Finset.range (k + 1),
          (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p)) *
            dicksonBasisTerm p k i)) by ring,
    neg_one_pow_mul_sum_dicksonBasisTerm, ← mul_sub, sub_neg_eq_add,
    ← Finset.sum_add_distrib]
  simp_rw [← add_mul]
  have hs_term : ((s : ℕ) : MvPolynomial (Fin 2) (ZMod p)) * Q0 ^ ((k + 1) * p) * Q1 =
      MvPolynomial.dicksonInvariant (ZMod p) 2 s *
        (((s : ℕ) : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p (k + 1) 0) := by
    rw [dicksonBasisTerm_def]
    simp only [pow_zero, Nat.sub_zero, zero_mul, one_mul, mul_one]
    rcases fin2_cases s with rfl | rfl
    · simp
    · simp; ring
  rw [hs_term, ← mul_add, Finset.sum_range_succ' (fun i ↦
    ((if i ≤ k then (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p))
        else 0) +
      (if i = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
       else Nat.choose (k + (s : ℕ)) (i - 1 + (s : ℕ)))) *
      dicksonBasisTerm p (k + 1) i)]
  rw [Finset.sum_range_succ' (fun i ↦
    (Nat.choose (k + 1 + (s : ℕ)) (i + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p)) *
      dicksonBasisTerm p (k + 1) i)]
  congr 1
  simp only [Nat.zero_le, ↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
  have hhead : ((s : ℕ) : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p (k + 1) 0 +
      (Nat.choose (k + (s : ℕ)) (0 + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p)) *
        dicksonBasisTerm p (k + 1) 0 =
      (Nat.choose (k + 1 + (s : ℕ)) (0 + (s : ℕ)) : MvPolynomial (Fin 2) (ZMod p)) *
        dicksonBasisTerm p (k + 1) 0 := by
    rcases fin2_cases s with rfl | rfl
    · simp
    · simp [Nat.choose_succ_succ]; ring
  rw [add_comm (∑ i ∈ Finset.range (k + 1), _), ← add_assoc, hhead, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi1 : i + 1 ≤ k
  · rw [ite_eq_left hi1, add_assoc k 1 (s : ℕ), add_comm 1 (s : ℕ), ← add_assoc,
      Nat.add_right_comm i 1 (s : ℕ), Nat.choose_succ_succ, Nat.cast_add, add_comm]
  · have heq : i = k := by omega
    subst i
    rw [ite_eq_right hi1, zero_add, Nat.add_right_comm k 1 (s : ℕ)]
    simp only [add_assoc, Nat.choose_self]

private lemma choose_step_r_succ (k r i s : ℕ) :
    ((Nat.choose (k + s) (i + s) : ℤ) * Nat.choose (r + 1 + i) i -
        (Nat.choose (k + s) (i + s) : ℤ) * Nat.choose (r + i) i +
      (if i = 0 then (0 : ℤ)
       else (Nat.choose (k + s) (i - 1 + s) : ℤ) * Nat.choose (r + i) (i - 1)) +
      (Nat.choose (k + 1 + s) (i + s) : ℤ) * Nat.choose (r + i) i) =
    (Nat.choose (k + 1 + s) (i + s) : ℤ) * Nat.choose (r + 1 + i) i := by
  rcases i with _ | i
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hr1 : (Nat.choose (r + 1 + (i + 1)) (i + 1) : ℤ) -
        (Nat.choose (r + (i + 1)) (i + 1) : ℤ) =
        (Nat.choose (r + (i + 1)) i : ℤ) := by
      have h := Nat.choose_succ_succ (r + (i + 1)) i
      simp only [Nat.succ_eq_add_one] at h
      rw [show r + (i + 1) + 1 = r + 1 + (i + 1) by omega] at h
      omega
    have hk1 : (Nat.choose (k + s) (i + 1 + s) : ℤ) +
        (Nat.choose (k + s) (i + s) : ℤ) =
        (Nat.choose (k + 1 + s) (i + 1 + s) : ℤ) := by
      have h := Nat.choose_succ_succ (k + s) (i + s)
      simp only [Nat.succ_eq_add_one] at h
      rw [show k + s + 1 = k + 1 + s by omega, show i + s + 1 = i + 1 + s by omega] at h
      omega
    have hr2 : (Nat.choose (r + (i + 1)) i : ℤ) +
        (Nat.choose (r + (i + 1)) (i + 1) : ℤ) =
        (Nat.choose (r + 1 + (i + 1)) (i + 1) : ℤ) := by
      have h := Nat.choose_succ_succ (r + (i + 1)) i
      simp only [Nat.succ_eq_add_one] at h
      rw [show r + (i + 1) + 1 = r + 1 + (i + 1) by omega] at h
      omega
    calc (Nat.choose (k + s) (i + 1 + s) : ℤ) * Nat.choose (r + 1 + (i + 1)) (i + 1) -
          (Nat.choose (k + s) (i + 1 + s) : ℤ) * Nat.choose (r + (i + 1)) (i + 1) +
          (Nat.choose (k + s) (i + s) : ℤ) * Nat.choose (r + (i + 1)) i +
          (Nat.choose (k + 1 + s) (i + 1 + s) : ℤ) * Nat.choose (r + (i + 1)) (i + 1)
        = (Nat.choose (k + s) (i + 1 + s) : ℤ) *
            ((Nat.choose (r + 1 + (i + 1)) (i + 1) : ℤ) -
              (Nat.choose (r + (i + 1)) (i + 1) : ℤ)) +
            (Nat.choose (k + s) (i + s) : ℤ) * Nat.choose (r + (i + 1)) i +
            (Nat.choose (k + 1 + s) (i + 1 + s) : ℤ) * Nat.choose (r + (i + 1)) (i + 1) := by ring
      _ = ((Nat.choose (k + s) (i + 1 + s) : ℤ) + (Nat.choose (k + s) (i + s) : ℤ)) *
            Nat.choose (r + (i + 1)) i +
            (Nat.choose (k + 1 + s) (i + 1 + s) : ℤ) * Nat.choose (r + (i + 1)) (i + 1) := by
            rw [hr1]; ring
      _ = (Nat.choose (k + 1 + s) (i + 1 + s) : ℤ) *
            ((Nat.choose (r + (i + 1)) i : ℤ) + (Nat.choose (r + (i + 1)) (i + 1) : ℤ)) := by
            rw [hk1]; ring
      _ = _ := by rw [hr2]

private lemma axisRightPoly_step_r_succ (p : ℕ) [Fact p.Prime] (k r : ℕ) (s : Fin 2) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 * axisRightPoly p (k + 1) r s +
      (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        axisRightPoly p k (r + 1) s -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) * axisRightPoly p k r s =
    axisRightPoly p (k + 1) (r + 1) s := by
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  let c₁ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
    (Nat.choose (k + 1 + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + i) i :
      MvPolynomial (Fin 2) (ZMod p))
  let c₂ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
    (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + 1 + i) i :
      MvPolynomial (Fin 2) (ZMod p))
  let c₃ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
    (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + i) i :
      MvPolynomial (Fin 2) (ZMod p))
  have hQ : Q0 * axisRightPoly p (k + 1) r s +
      (Q0 ^ p - Q1 ^ (p + 1)) * axisRightPoly p k (r + 1) s -
      Q0 ^ (p + 1) * axisRightPoly p k r s =
      (Q0 ^ (r + 1) * MvPolynomial.dicksonInvariant (ZMod p) 2 s) *
        ((∑ i ∈ Finset.range (k + 2), c₁ i * dicksonBasisTerm p (k + 1) i) +
         (Q0 ^ p * ∑ i ∈ Finset.range (k + 1), c₂ i * dicksonBasisTerm p k i) +
         (-(Q1 ^ (p + 1)) * ∑ i ∈ Finset.range (k + 1), c₂ i * dicksonBasisTerm p k i) -
         (Q0 ^ p * ∑ i ∈ Finset.range (k + 1), c₃ i * dicksonBasisTerm p k i)) := by
    rw [axisRightPoly, axisRightPoly, axisRightPoly, pow_succ Q0 p, pow_succ Q0 r]
    ring
  rw [hQ, mul_zero_pow_sum_dicksonBasisTerm, mul_zero_pow_sum_dicksonBasisTerm,
    neg_one_pow_mul_sum_dicksonBasisTerm, axisRightPoly]
  congr 1
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hcast := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) (ZMod p))
    (choose_step_r_succ k r i (s : ℕ))
  push_cast at hcast
  have hle : i ≤ k ∨ i = k + 1 := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
  rcases hle with hik | rfl
  · rw [ite_eq_left hik, ite_eq_left hik]
    calc c₁ i * dicksonBasisTerm p (k + 1) i + c₂ i * dicksonBasisTerm p (k + 1) i +
          (if i = 0 then 0 else c₂ (i - 1)) * dicksonBasisTerm p (k + 1) i -
          c₃ i * dicksonBasisTerm p (k + 1) i
        = (c₂ i - c₃ i + (if i = 0 then 0 else c₂ (i - 1)) + c₁ i) *
            dicksonBasisTerm p (k + 1) i := by ring
      _ = _ := by
        rw [show c₂ i - c₃ i + (if i = 0 then 0 else c₂ (i - 1)) + c₁ i =
          (Nat.choose (k + 1 + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + 1 + i) i :
            MvPolynomial (Fin 2) (ZMod p)) by
          rcases i with _ | i
          · simp [c₁, c₂, c₃]
          · simpa [c₁, c₂, c₃, show r + 1 + i = r + (i + 1) by omega] using hcast]
  · rw [ite_eq_right (by omega : ¬ k + 1 ≤ k), ite_eq_right (by omega : ¬ k + 1 ≤ k)]
    calc c₁ (k + 1) * dicksonBasisTerm p (k + 1) (k + 1) +
          0 * dicksonBasisTerm p (k + 1) (k + 1) +
          (if k + 1 = 0 then 0 else c₂ (k + 1 - 1)) * dicksonBasisTerm p (k + 1) (k + 1) -
          0 * dicksonBasisTerm p (k + 1) (k + 1)
        = (0 - 0 + (if k + 1 = 0 then 0 else c₂ (k + 1 - 1)) + c₁ (k + 1)) *
            dicksonBasisTerm p (k + 1) (k + 1) := by ring
      _ = _ := by
        have hc2 : Nat.choose (k + (s : ℕ)) (k + 1 + (s : ℕ)) = 0 :=
          Nat.choose_eq_zero_of_lt (by omega)
        have hc12 :
            0 - 0 + (if k + 1 = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
              else c₂ (k + 1 - 1)) + c₁ (k + 1) =
              (Nat.choose (k + 1 + (s : ℕ)) (k + 1 + (s : ℕ)) *
                Nat.choose (r + 1 + (k + 1)) (k + 1) : MvPolynomial (Fin 2) (ZMod p)) := by
          simp only [c₁, c₂, hc2, Nat.cast_zero, zero_mul, sub_self, zero_add,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
            Nat.choose_self, Nat.cast_one, one_mul,
            show r + 1 + k = r + (k + 1) by omega] at hcast ⊢
          exact hcast
        rw [hc12]

private lemma stTwo_axis_right_Q2s_kr (p : ℕ) [Fact p.Prime] (s : Fin 2) :
    ∀ k < p, ∀ r < p,
      stTwo p 0 (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
        axisRightPoly p k r s := by
  have hp := (Fact.out : p.Prime).two_le
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r hr
    rcases k with _ | k
    · induction r with
      | zero =>
        simp only [zero_mul, zero_add, axisRightPoly_zero_k, pow_zero, one_mul]
        exact stTwo_dicksonInvariant_zero_zero p s
      | succ r ihr =>
        have hr' : r < p := by omega
        have ih_r := ihr hr'
        rw [zero_mul, zero_add] at ih_r ⊢
        rw [stTwo_axis_right_Q2s_rec p (Nat.zero_lt_succ r) (by nlinarith) s,
          Nat.succ_sub_one, ite_eq_right (by omega : ¬ p ≤ r + 1),
          ite_eq_right (by omega : ¬ p + 1 ≤ r + 1),
          ite_eq_right (by rintro ⟨_, h⟩; omega : ¬ ((s : ℕ) = 0 ∧ r + 1 = p)),
          ih_r, axisRightPoly_zero_k, axisRightPoly_zero_k, pow_succ]
        ring
    · have ihk' : ∀ r' < p,
          stTwo p 0 (k * p + r') (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
            axisRightPoly p k r' s := fun r' hr' ↦ ih k (Nat.lt_succ_self k) (by omega) r' hr'
      induction r with
      | zero =>
        have hpos : 0 < (k + 1) * p + 0 := by nlinarith
        have hlt : (k + 1) * p + 0 < p ^ 2 := by nlinarith
        have hsub1 : (k + 1) * p + 0 - 1 = k * p + (p - 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [stTwo_axis_right_Q2s_rec p hpos hlt s, hsub1, hsubp,
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + 0),
          ihk' (p - 1) (by omega), ihk' 0 (by omega)]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p + 0)]
          simp only [zero_add, one_mul, add_zero, and_true]
          simpa using axisRightPoly_step_r0 p hk s
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hp1 : p + 1 ≤ (k + 1) * p + 0 := by nlinarith
          have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
            rcases k with _ | k'
            · contradiction
            · simp only [Nat.add_sub_cancel]; ring
          have hsubp1 : (k + 1) * p + 0 - (p + 1) = (k - 1) * p + (p - 1) := by
            rw [hk_mul]; omega
          have hne_p : ¬ ((s : ℕ) = 0 ∧ (k + 1) * p + 0 = p) := by
            rintro ⟨_, h⟩; nlinarith
          rw [ite_eq_left hp1, hsubp1, ih (k - 1) (by omega) (by omega) (p - 1) (by omega),
            ite_eq_right hne_p]
          have heq := axisRightPoly_step_r0 p hk s
          simpa [hk0] using heq
      | succ r ihr =>
        have ih_r := ihr (by omega)
        have hpos : 0 < (k + 1) * p + (r + 1) := by nlinarith
        have hlt : (k + 1) * p + (r + 1) < p ^ 2 := by nlinarith
        have hpi : p ≤ (k + 1) * p + (r + 1) := by nlinarith
        have hp1i : p + 1 ≤ (k + 1) * p + (r + 1) := by nlinarith
        have hne_p : ¬ ((s : ℕ) = 0 ∧ (k + 1) * p + (r + 1) = p) := by
          rintro ⟨_, h⟩; nlinarith
        have hsub1 : (k + 1) * p + (r + 1) - 1 = (k + 1) * p + r := by omega
        have hsubp : (k + 1) * p + (r + 1) - p = k * p + (r + 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp1 : (k + 1) * p + (r + 1) - (p + 1) = k * p + r := by
          rw [Nat.add_mul, one_mul]; omega
        rw [stTwo_axis_right_Q2s_rec p hpos hlt s, ite_eq_left hpi, ite_eq_left hp1i,
          ite_eq_right hne_p, sub_zero, hsub1, hsubp, hsubp1, ih_r, ihk' (r + 1) hr,
          ihk' r (by omega)]
        exact axisRightPoly_step_r_succ p k r s

/-- Theorem 3.2 (Sum [20]): complete action of $\mathrm{St}^{(0, j)}$ on $Q_{2, s}$ for
$s \in \{0, 1\}$. -/
theorem stTwo_axis_right_Q2s (p : ℕ) [Fact p.Prime] (j : ℕ) (s : Fin 2) :
    stTwo p 0 j (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
      if j < p ^ 2 then
        let k := j / p
        let r := j % p
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
          MvPolynomial.dicksonInvariant (ZMod p) 2 s *
          ∑ i ∈ Finset.range (k + 1),
            (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
              (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + i) i :
                MvPolynomial (Fin 2) (ZMod p)) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1))
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  have hp2_ge : p ≤ p ^ 2 := by rw [sq]; nlinarith
  by_cases hj : j < p ^ 2
  · rw [ite_eq_left hj]
    have hdiv_lt : j / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp0]; simpa [sq] using hj
    have hmod_lt : j % p < p := Nat.mod_lt j hp0
    have hdecomp : (j / p) * p + j % p = j := by rw [mul_comm, Nat.div_add_mod]
    have hkr := stTwo_axis_right_Q2s_kr p s (j / p) hdiv_lt (j % p) hmod_lt
    rw [hdecomp] at hkr
    rw [hkr, axisRightPoly]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonBasisTerm_def]; ring
  · rw [ite_eq_right hj]
    rcases fin2_cases s with rfl | rfl
    · apply stTwo_dicksonInvariant_zero_of_le
      omega
    · apply stTwo_dicksonInvariant_one_of_lt
      omega

/-- Explicit $(k, r)$ specialization of Theorem 3.2 for $\mathrm{St}^{(0, kp + r)} Q_{2, s}$
when $0 \le k, r < p$. -/
theorem stTwo_axis_right_Q2s_of_eq (p : ℕ) [Fact p.Prime] {j k r : ℕ}
    (hk : k < p) (hr : r < p) (hj : j = k * p + r) (s : Fin 2) :
    stTwo p 0 j (MvPolynomial.dicksonInvariant (ZMod p) 2 s) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ r *
        MvPolynomial.dicksonInvariant (ZMod p) 2 s *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
            (Nat.choose (k + (s : ℕ)) (i + (s : ℕ)) * Nat.choose (r + i) i :
              MvPolynomial (Fin 2) (ZMod p)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
  subst hj
  rw [stTwo_axis_right_Q2s_kr p s k hk r hr, axisRightPoly]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dicksonBasisTerm_def]; ring

end ThmThreeTwo

end Papers.arxiv_1710_05326
end
