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

public import Papers.arxiv_1710_05326.AxisActions

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Theorem 3.3: Action of $\mathrm{St}^{(i, j)}$ ($i > 0$) on $Q_{2, 0}$ and $Q_{2, 1}$

This module formalizes Theorem 3.3 (parts `(i)`--`(vi)`) of Hoa--Minh--Sum
(`arXiv:1710.05326v1`), together with standard-Lean-axiom source-statement disproofs and sharp
repairs for parts `(iii)` and `(v)`, and a concrete odd-prime non-vacuity check at $p = 3$.

## Main declarations

* `Papers.arxiv_1710_05326.th33_i`: vanishing $\mathrm{St}^{(i, kp + r)} Q_{2, 0} = 0$ for
  $0 \le k < i < p$ and $0 \le r < p$.
* `Papers.arxiv_1710_05326.th33_ii`: boundary diagonal evaluation
  $\mathrm{St}^{(i, ip)} Q_{2, 0} = (-1)^i Q_{2, 0}^{i + 1} Q_{2, 1}^{ip}$ for $0 \le i < p$.
* `Papers.arxiv_1710_05326.th33_iii_disproof`, `Papers.arxiv_1710_05326.th33_iii`,
  `Papers.arxiv_1710_05326.th33_iii_of_eq`: source-statement disproof at $j = 2p + 1$ ($p \ne 2$)
  of the spurious $-\binom{k-2}{i-1}\binom{r+i}{i+1}$ term in `main.tex:190`, and sharp repaired
  formula for $\mathrm{St}^{(1, j)} Q_{2, 0}$.
* `Papers.arxiv_1710_05326.th33_iv`: vanishing $\mathrm{St}^{(i, kp + r)} Q_{2, 1} = 0$ for
  $k + 1 < i < p$ and $0 \le r < p$.
* `Papers.arxiv_1710_05326.th33_v_disproof`, `Papers.arxiv_1710_05326.th33_v`,
  `Papers.arxiv_1710_05326.th33_v_boundary`: source-statement disproof at $k = p - 1$ where
  $\mathrm{St}^{(p, (p - 1)p)} Q_{2, 1} = 0$, and sharp repaired formula for $k + 1 < p$.
* `Papers.arxiv_1710_05326.th33_vi`, `Papers.arxiv_1710_05326.th33_vi_of_eq`: complete
  formula for $\mathrm{St}^{(1, j)} Q_{2, 1}$.
* `Papers.arxiv_1710_05326.th33_nonvacuity_p3`: joint odd-prime sanity check at $p = 3$.

## Source correspondence

* `main.tex` (`Theorem 3.3`, lines 180--280):
  * Part `(i)` (lines 182--183): `th33_i`;
  * Part `(ii)` (lines 185--186): `th33_ii`;
  * Part `(iii)` (lines 188--193): `th33_iii_disproof`, `th33_iii`, `th33_iii_of_eq`;
  * Part `(iv)` (lines 195--196): `th33_iv`;
  * Part `(v)` (lines 198--199): `th33_v_disproof`, `th33_v`, `th33_v_boundary`;
  * Part `(vi)` (lines 201--206): `th33_vi`, `th33_vi_of_eq`.

## Formalization notes

* In `Theorem 3.3(iii)` (`main.tex:189--191`), the printed summand contains a spurious
  $-\binom{k - 2}{i - 1}\binom{r + i}{i + 1}$ term arising from sign/coefficient slips in the
  inductive step (`main.tex:262,267`). At $j = 2p + 1$ ($k = 2, r = 1$) for any odd prime $p$,
  the literal expression differs from $\mathrm{St}^{(1, 2p+1)} Q_{2, 0}$ by
  $-Q_{2, 0}^3 Q_{2, 1}^{2p+1} \ne 0$. Disproved in `th33_iii_disproof` and repaired in
  `th33_iii`.
* In `Theorem 3.3(v)` (`main.tex:198--199`), the bound $0 \le k < p$ includes $k = p - 1$, where
  $(p) + (p - 1)p = p^2 > p^2 - p = \deg Q_{2, 1}$ forces
  $\mathrm{St}^{(p, (p-1)p)} Q_{2, 1} = 0$, contradicting $(-1)^{p-1} Q_{2, 0}^p Q_{2, 1}^{(p-1)p}
  \ne 0$. Disproved in `th33_v_disproof` and sharpened to $k + 1 < p$ in `th33_v` (with
  `th33_v_boundary` recording the $k = p - 1$ value).
-/

public section

namespace Papers.arxiv_1710_05326

private lemma natCast_eq_zero_of_dvd (p m : ℕ) (hm : p ∣ m) :
    (m : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
  rw [← MvPolynomial.C_eq_natCast, (ZMod.natCast_eq_zero_iff m p).mpr hm, map_zero]

private lemma succ_mul_add_succ_sub_one (k p r : ℕ) :
    (k + 1) * p + (r + 1) - 1 = (k + 1) * p + r := by omega

private lemma succ_mul_add_succ_sub_prime (k p r : ℕ) :
    (k + 1) * p + (r + 1) - p = k * p + (r + 1) := by
  rw [Nat.add_mul, one_mul]; omega

private lemma succ_mul_add_succ_sub_prime_add_one (k p r : ℕ) :
    (k + 1) * p + (r + 1) - (p + 1) = k * p + r := by
  rw [Nat.add_mul, one_mul]; omega

/-! ### 1. Parts (i) and (ii): $\mathrm{St}^{(i, kp + r)} Q_{2, 0}$ for $k \le i < p$ -/

section PartsOneAndTwo

/-- Theorem 3.3(i) (`main.tex:182-183`): if $0 \le k < i < p$ and $0 \le r < p$, then
$\mathrm{St}^{(i, kp + r)} Q_{2, 0} = 0$. -/
theorem th33_i (p : ℕ) [Fact p.Prime] (i k r : ℕ)
    (hki : k < i) (hip : i < p) (hrp : r < p) :
    stTwo p i (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  induction k using Nat.strong_induction_on generalizing i r with
  | ind k ihk =>
    rcases k with _ | k
    · induction r with
      | zero =>
        rw [zero_mul, add_zero, stTwo_axis_left_Q20]
        have hlt_sq : i < p ^ 2 := lt_of_lt_of_le hip (by rw [sq]; nlinarith)
        have hne_top : i ≠ p ^ 2 - 1 := by
          have hp2_ge : i + 1 ≤ p := hip
          have hsq : p ≤ p ^ 2 := by rw [sq]; nlinarith
          rcases eq_or_lt_of_le hp2_ge with heq | hlt2
          · have : p ^ 2 - 1 = i ↔ p ^ 2 = p := by omega
            have : p < p ^ 2 := by nlinarith
            omega
          · omega
        have hdiv : i / p = 0 := Nat.div_eq_of_lt hip
        have hmod : i % p = i := Nat.mod_eq_of_lt hip
        have hnot : ¬ (i < p ^ 2 ∧ i % p ≤ i / p) := by rw [hdiv, hmod]; omega
        rw [ite_eq_right hne_top, ite_eq_right hnot]
      | succ r ihr =>
        have hr' : r < p := by omega
        have hi0 : 0 < i := by omega
        rw [zero_mul, zero_add] at ihr ⊢
        rw [stTwo_dicksonInvariant_zero_recurrence_lt p hi0 hip,
          ite_eq_left (by omega : 1 ≤ r + 1), Nat.succ_sub_one,
          ite_eq_right (by omega : ¬ p ≤ r + 1),
          ite_eq_right (by omega : ¬ p + 1 ≤ r + 1),
          ite_eq_right (by omega : ¬ p ≤ r + 1)]
        rw [ihr hr', mul_zero]
        ring
    · have hi0 : 0 < i := by omega
      have hlt_sq : (k + 1) * p + r < p ^ 2 := by nlinarith
      induction r with
      | zero =>
        have hpos : 0 < (k + 1) * p + 0 := by nlinarith
        have hpi : p ≤ (k + 1) * p + 0 := by nlinarith
        have hsub1 : (k + 1) * p + 0 - 1 = k * p + (p - 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [stTwo_dicksonInvariant_zero_recurrence_lt p hi0 hip,
          ite_eq_left (by omega : 1 ≤ (k + 1) * p + 0), ite_eq_left hpi, ite_eq_left hpi,
          hsub1, hsubp,
          ihk k (Nat.lt_succ_self k) i (p - 1) (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) i 0 (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) (i - 1) 0 (by omega) (by omega) (by omega)]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p + 0)]
          ring
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hp1 : p + 1 ≤ (k + 1) * p + 0 := by nlinarith
          have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
            rcases k with _ | k'
            · contradiction
            · simp only [Nat.add_sub_cancel]; ring
          have hsubp1 : (k + 1) * p + 0 - (p + 1) = (k - 1) * p + (p - 1) := by
            rw [hk_mul]; omega
          rw [ite_eq_left hp1, hsubp1,
            ihk (k - 1) (by omega) i (p - 1) (by omega) hip (by omega)]
          ring
      | succ r ihr =>
        have hihr := ihr (by omega) (by nlinarith)
        have hpi : p ≤ (k + 1) * p + (r + 1) := by nlinarith
        have hp1i : p + 1 ≤ (k + 1) * p + (r + 1) := by nlinarith
        rw [stTwo_dicksonInvariant_zero_recurrence_lt p hi0 hip,
          ite_eq_left (by omega : 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left hpi, ite_eq_left hp1i, ite_eq_left hpi,
          succ_mul_add_succ_sub_one k p r, succ_mul_add_succ_sub_prime k p r,
          succ_mul_add_succ_sub_prime_add_one k p r, hihr,
          ihk k (Nat.lt_succ_self k) i (r + 1) (by omega) hip hrp,
          ihk k (Nat.lt_succ_self k) i r (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) (i - 1) (r + 1) (by omega) (by omega) hrp]
        ring

/-- Theorem 3.3(ii) (`main.tex:185-186`): if $0 \le i < p$, then
$\mathrm{St}^{(i, ip)} Q_{2, 0} = (-1)^i Q_{2, 0}^{i + 1} Q_{2, 1}^{ip}$. -/
theorem th33_ii (p : ℕ) [Fact p.Prime] (i : ℕ) (hip : i < p) :
    stTwo p i (i * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (i + 1) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * p) := by
  have hp := (Fact.out : p.Prime).two_le
  induction i with
  | zero => simp
  | succ i ih =>
    have hip' : i < p := by omega
    have hih := ih hip'
    have hi0 : 0 < i + 1 := Nat.zero_lt_succ i
    have hpi : p ≤ (i + 1) * p := by nlinarith
    have hsub1 : (i + 1) * p - 1 = i * p + (p - 1) := by
      rw [Nat.add_mul, one_mul]; omega
    have hsubp : (i + 1) * p - p = i * p := by
      rw [Nat.add_mul, one_mul]; omega
    rw [stTwo_dicksonInvariant_zero_recurrence_lt p hi0 hip,
      ite_eq_left (by omega : 1 ≤ (i + 1) * p), ite_eq_left hpi, ite_eq_left hpi,
      hsub1, hsubp,
      th33_i p (i + 1) i (p - 1) (by omega) hip (by omega),
      show i * p = i * p + 0 from (add_zero _).symm,
      th33_i p (i + 1) i 0 (by omega) hip (by omega), add_zero, Nat.add_sub_cancel]
    have hthird : (if p + 1 ≤ (i + 1) * p then
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p (i + 1) ((i + 1) * p - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0)
        else 0) = 0 := by
      by_cases hi0' : i = 0
      · subst hi0'
        rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p)]
      · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0'
        have hp1 : p + 1 ≤ (i + 1) * p := by nlinarith
        have hk_mul : (i + 1) * p = (i - 1) * p + p + p := by
          rcases i with _ | i'
          · contradiction
          · simp only [Nat.add_sub_cancel]; ring
        have hsubp1 : (i + 1) * p - (p + 1) = (i - 1) * p + (p - 1) := by
          rw [hk_mul]; omega
        rw [ite_eq_left hp1, hsubp1,
          th33_i p (i + 1) (i - 1) (p - 1) (by omega) hip (by omega), mul_zero]
    rw [hthird, hih]
    rw [pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) i,
      pow_succ (MvPolynomial.dicksonInvariant (ZMod p) 2 0) (i + 1),
      Nat.add_mul, one_mul, pow_add (MvPolynomial.dicksonInvariant (ZMod p) 2 1) (i * p) p]
    ring

end PartsOneAndTwo

/-! ### 2. Part (iii): Action $\mathrm{St}^{(1, j)} Q_{2, 0}$ (Disproof and Sharp Repair) -/

section PartThree

private noncomputable def th33ThreePoly (p : ℕ) [Fact p.Prime] (k r : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) :=
  - MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 2) *
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
    ∑ i ∈ Finset.range k,
      ((k * Nat.choose (k - 1) i * Nat.choose (r + i + 1) (i + 1) : ℕ) :
          MvPolynomial (Fin 2) (ZMod p)) *
        dicksonBasisTerm p (k - 1) i

private lemma th33ThreePoly_zero_k (p : ℕ) [Fact p.Prime] (r : ℕ) :
    th33ThreePoly p 0 r = 0 := by
  simp [th33ThreePoly]

private lemma th33ThreePoly_r_eq_zero (p : ℕ) [Fact p.Prime] (k : ℕ) :
    th33ThreePoly p k 0 =
      -(k : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 2 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ (k - 1) := by
  rcases k with _ | m
  · simp [th33ThreePoly_zero_k]
  · rw [th33ThreePoly, Nat.add_sub_cancel, dickson_binom_pow_eq]
    have hsum : (∑ i ∈ Finset.range (m + 1),
        (((m + 1) * Nat.choose m i * Nat.choose (0 + i + 1) (i + 1) : ℕ) :
            MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p m i) =
        ((m + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose m i : MvPolynomial (Fin 2) (ZMod p)) * dicksonBasisTerm p m i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [zero_add, Nat.choose_self, mul_one, Nat.cast_mul, mul_assoc]
    rw [hsum]
    push_cast
    ring

private lemma th33ThreePoly_r_eq_p_sub_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    th33ThreePoly p k (p - 1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [th33ThreePoly]
  have hzero : (∑ i ∈ Finset.range k,
      ((k * Nat.choose (k - 1) i * Nat.choose (p - 1 + i + 1) (i + 1) : ℕ) :
          MvPolynomial (Fin 2) (ZMod p)) *
        dicksonBasisTerm p (k - 1) i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hdvd_choose : p ∣ Nat.choose (p - 1 + i + 1) (i + 1) := by
      rw [show p - 1 + i + 1 = (i + 1) + (p - 1) by omega]
      exact (Fact.out : p.Prime).dvd_choose_add (by omega) (by omega) (by omega)
    have hdvd : p ∣ k * Nat.choose (k - 1) i * Nat.choose (p - 1 + i + 1) (i + 1) :=
      dvd_mul_of_dvd_right hdvd_choose _
    rw [natCast_eq_zero_of_dvd p _ hdvd, zero_mul]
  rw [hzero, mul_zero]

private lemma th33ThreePoly_step_r0 (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k + 1 < p) :
    (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) * th33ThreePoly p k 0 -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        stTwo p 0 (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      th33ThreePoly p (k + 1) 0 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have h0kp := stTwo_axis_right_Q2s_of_eq p (by omega : k < p) hp0 (add_zero (k * p)).symm 0
  simp only [pow_zero, one_mul, Fin.val_zero, add_zero, zero_add, Nat.choose_self, Nat.cast_one,
    mul_one] at h0kp
  have hsum : (∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        (Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1))) =
      (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ k := by
    rw [dickson_binom_pow_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonBasisTerm_def]; ring
  rw [hsum] at h0kp
  rw [h0kp, th33ThreePoly_r_eq_zero, th33ThreePoly_r_eq_zero, Nat.add_sub_cancel]
  rcases k with _ | m
  · simp; ring
  · rw [Nat.add_sub_cancel]
    have hpow : (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ m =
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ (m + 1) := by
      rw [← pow_succ']
    push_cast
    calc (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
          (-((m : MvPolynomial (Fin 2) (ZMod p)) + 1) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 2 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ m) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ (m + 1))
        = -((m : MvPolynomial (Fin 2) (ZMod p)) + 1) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 2 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            ((MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ m) -
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 2 *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ (m + 1) := by ring
      _ = _ := by rw [hpow]; ring

private lemma th33ThreePoly_choose_id (m r i : ℕ) :
    ((m + 2 : ℤ) * Nat.choose (m + 1) i * Nat.choose (r + i + 1) (i + 1) +
        (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) else 0) +
        (if i = 0 then (0 : ℤ) else (m + 1 : ℤ) * Nat.choose m (i - 1) * Nat.choose (r + i + 1) i) -
        (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1) else 0) +
        (Nat.choose (m + 1) i : ℤ) * Nat.choose (r + 1 + i) i) =
      (m + 2 : ℤ) * Nat.choose (m + 1) i * Nat.choose (r + i + 2) (i + 1) := by
  have hdiff :
      (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) else 0) -
        (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1) else 0) =
      (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) i := by
    by_cases him : i ≤ m
    · rw [ite_eq_left him, ite_eq_left him]
      have hch : (Nat.choose (r + i + 2) (i + 1) : ℤ) -
          (Nat.choose (r + i + 1) (i + 1) : ℤ) = (Nat.choose (r + i + 1) i : ℤ) := by
        have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_succ (r + i + 1) i)
        simp only [Nat.succ_eq_add_one, Nat.cast_add] at h
        rw [show r + i + 1 + 1 = r + i + 2 by omega] at h
        omega
      calc (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) -
            (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1)
          = (m + 1 : ℤ) * Nat.choose m i *
              ((Nat.choose (r + i + 2) (i + 1) : ℤ) -
                (Nat.choose (r + i + 1) (i + 1) : ℤ)) := by ring
        _ = _ := by rw [hch]
    · have hmlt : m < i := by omega
      rw [ite_eq_right him, ite_eq_right him, sub_self, Nat.choose_eq_zero_of_lt hmlt]
      simp
  have hrearr :
      ((m + 2 : ℤ) * Nat.choose (m + 1) i * Nat.choose (r + i + 1) (i + 1) +
          (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) else 0) +
          (if i = 0 then (0 : ℤ)
           else (m + 1 : ℤ) * Nat.choose m (i - 1) * Nat.choose (r + i + 1) i) -
          (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1) else 0) +
          (Nat.choose (m + 1) i : ℤ) * Nat.choose (r + 1 + i) i) =
        (m + 2 : ℤ) * Nat.choose (m + 1) i * Nat.choose (r + i + 1) (i + 1) +
          ((if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) else 0) -
            (if i ≤ m then (m + 1 : ℤ) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1) else 0)) +
          (if i = 0 then (0 : ℤ)
           else (m + 1 : ℤ) * Nat.choose m (i - 1) * Nat.choose (r + i + 1) i) +
          (Nat.choose (m + 1) i : ℤ) * Nat.choose (r + 1 + i) i := by ring
  rw [hrearr, hdiff]
  rcases i with _ | j
  · simp
    ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hm_ch : (Nat.choose m (j + 1) : ℤ) + (Nat.choose m j : ℤ) =
        (Nat.choose (m + 1) (j + 1) : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_succ m j)
      simp only [Nat.succ_eq_add_one, Nat.cast_add] at h
      rw [add_comm (Nat.choose m j : ℤ)] at h
      exact h.symm
    have hr_ch : (Nat.choose (r + (j + 1) + 1) (j + 1) : ℤ) +
        (Nat.choose (r + (j + 1) + 1) (j + 2) : ℤ) =
        (Nat.choose (r + (j + 1) + 2) (j + 2) : ℤ) := by
      have h := congrArg (Nat.cast : ℕ → ℤ)
        (Nat.choose_succ_succ (r + (j + 1) + 1) (j + 1))
      simp only [Nat.succ_eq_add_one, Nat.cast_add] at h
      rw [show j + 1 + 1 = j + 2 by omega, show r + (j + 1) + 1 + 1 = r + (j + 1) + 2 by omega]
        at h
      exact h.symm
    rw [show r + 1 + (j + 1) = r + (j + 1) + 1 by omega]
    calc (m + 2 : ℤ) * Nat.choose (m + 1) (j + 1) * Nat.choose (r + (j + 1) + 1) (j + 2) +
          (m + 1 : ℤ) * Nat.choose m (j + 1) * Nat.choose (r + (j + 1) + 1) (j + 1) +
          (m + 1 : ℤ) * Nat.choose m j * Nat.choose (r + (j + 1) + 1) (j + 1) +
          (Nat.choose (m + 1) (j + 1) : ℤ) * Nat.choose (r + (j + 1) + 1) (j + 1)
        = (m + 2 : ℤ) * Nat.choose (m + 1) (j + 1) * Nat.choose (r + (j + 1) + 1) (j + 2) +
            ((m + 1 : ℤ) * ((Nat.choose m (j + 1) : ℤ) + (Nat.choose m j : ℤ)) *
              Nat.choose (r + (j + 1) + 1) (j + 1)) +
            (Nat.choose (m + 1) (j + 1) : ℤ) * Nat.choose (r + (j + 1) + 1) (j + 1) := by ring
      _ = (m + 2 : ℤ) * Nat.choose (m + 1) (j + 1) *
            ((Nat.choose (r + (j + 1) + 1) (j + 1) : ℤ) +
              (Nat.choose (r + (j + 1) + 1) (j + 2) : ℤ)) := by rw [hm_ch]; ring
      _ = _ := by rw [hr_ch]

private lemma th33ThreePoly_step_r_succ (p : ℕ) [Fact p.Prime] {k r : ℕ}
    (hk : k + 1 < p) (hr : r + 1 < p) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 * th33ThreePoly p (k + 1) r +
      (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) * th33ThreePoly p k (r + 1) -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) * th33ThreePoly p k r -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        stTwo p 0 (k * p + (r + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      th33ThreePoly p (k + 1) (r + 1) := by
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  have h0k := stTwo_axis_right_Q2s_of_eq p (by omega : k < p) hr rfl 0
  simp only [Fin.val_zero, add_zero] at h0k
  have h0k' : stTwo p 0 (k * p + (r + 1)) Q0 =
      Q0 ^ (r + 2) * ∑ i ∈ Finset.range (k + 1),
        ((Nat.choose k i * Nat.choose (r + 1 + i) i : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p k i := by
    have hsum : (∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
          ((Nat.choose k i : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
        ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose k i * Nat.choose (r + 1 + i) i : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
            dicksonBasisTerm p k i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dicksonBasisTerm_def, Nat.cast_mul]; ring
    rw [h0k, hsum, show r + 1 + 1 = r + 2 by omega, pow_succ Q0 (r + 1)]
  rcases k with _ | m
  · rw [th33ThreePoly_zero_k, th33ThreePoly_zero_k, mul_zero, mul_zero, add_zero, sub_zero,
      h0k', th33ThreePoly, th33ThreePoly]
    dsimp only [Q0]
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.sub_self,
      Nat.choose_zero_right, Nat.choose_one_right, one_mul, mul_one,
      dicksonBasisTerm_zero_zero, Nat.cast_one]
    rw [show r + 1 + 2 = r + 3 by omega, pow_succ _ (r + 2)]
    push_cast
    ring
  · rw [h0k']
    let c₁ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
      ((m + 2) * Nat.choose (m + 1) i * Nat.choose (r + i + 1) (i + 1) : ℕ)
    let c₂ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
      ((m + 1) * Nat.choose m i * Nat.choose (r + i + 2) (i + 1) : ℕ)
    let c₃ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
      ((m + 1) * Nat.choose m i * Nat.choose (r + i + 1) (i + 1) : ℕ)
    let c₄ : ℕ → MvPolynomial (Fin 2) (ZMod p) := fun i ↦
      (Nat.choose (m + 1) i * Nat.choose (r + 1 + i) i : ℕ)
    have hstep1 : Q0 * th33ThreePoly p (m + 2) r +
        (Q0 ^ p - Q1 ^ (p + 1)) * th33ThreePoly p (m + 1) (r + 1) -
        Q0 ^ (p + 1) * th33ThreePoly p (m + 1) r -
        Q0 * Q1 ^ p * (Q0 ^ (r + 2) * ∑ i ∈ Finset.range (m + 2),
          c₄ i * dicksonBasisTerm p (m + 1) i) =
        (- Q0 ^ (r + 3) * Q1 ^ p) *
          ((∑ i ∈ Finset.range (m + 2), c₁ i * dicksonBasisTerm p (m + 1) i) +
           (Q0 ^ p * ∑ i ∈ Finset.range (m + 1), c₂ i * dicksonBasisTerm p m i) +
           (-(Q1 ^ (p + 1)) * ∑ i ∈ Finset.range (m + 1), c₂ i * dicksonBasisTerm p m i) -
           (Q0 ^ p * ∑ i ∈ Finset.range (m + 1), c₃ i * dicksonBasisTerm p m i) +
           (∑ i ∈ Finset.range (m + 2), c₄ i * dicksonBasisTerm p (m + 1) i)) := by
      rw [th33ThreePoly, th33ThreePoly, th33ThreePoly]
      simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
        show r + 1 + 2 = r + 3 by omega,
        show ∀ i, r + 1 + i + 1 = r + i + 2 by intro i; omega]
      dsimp only [Q0, Q1, c₁, c₂, c₃, c₄]
      rw [pow_succ' _ (r + 2), pow_succ _ p]
      ring
    rw [hstep1, mul_zero_pow_sum_dicksonBasisTerm, mul_zero_pow_sum_dicksonBasisTerm,
      neg_one_pow_mul_sum_dicksonBasisTerm, th33ThreePoly]
    simp only [show m + 1 + 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
      show r + 1 + 2 = r + 3 by omega,
      show ∀ i, r + 1 + i + 1 = r + i + 2 by intro i; omega]
    congr 1
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcast := congrArg (Int.cast : ℤ → MvPolynomial (Fin 2) (ZMod p))
      (th33ThreePoly_choose_id m r i)
    push_cast at hcast
    have hc : c₁ i + (if i ≤ m then c₂ i else 0) + (if i = 0 then 0 else c₂ (i - 1)) -
        (if i ≤ m then c₃ i else 0) + c₄ i =
        (((m + 2) * Nat.choose (m + 1) i * Nat.choose (r + i + 2) (i + 1) : ℕ) :
          MvPolynomial (Fin 2) (ZMod p)) := by
      rw [show (if i ≤ m then c₂ i else 0) =
            if i ≤ m then ((m + 1 : MvPolynomial (Fin 2) (ZMod p)) * Nat.choose m i *
              Nat.choose (r + i + 2) (i + 1)) else 0 by
            by_cases h : i ≤ m <;> simp [h, c₂],
          show (if i = 0 then 0 else c₂ (i - 1)) =
            if i = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
            else ((m + 1 : MvPolynomial (Fin 2) (ZMod p)) * Nat.choose m (i - 1) *
              Nat.choose (r + i + 1) i) by
            rcases i with _ | j
            · simp
            · simp [c₂, show r + j + 2 = r + (j + 1) + 1 by omega],
          show (if i ≤ m then c₃ i else 0) =
            if i ≤ m then ((m + 1 : MvPolynomial (Fin 2) (ZMod p)) * Nat.choose m i *
              Nat.choose (r + i + 1) (i + 1)) else 0 by
            by_cases h : i ≤ m <;> simp [h, c₃]]
      dsimp only [c₁, c₄]
      push_cast
      exact hcast
    calc c₁ i * dicksonBasisTerm p (m + 1) i +
          (if i ≤ m then c₂ i else 0) * dicksonBasisTerm p (m + 1) i +
          (if i = 0 then 0 else c₂ (i - 1)) * dicksonBasisTerm p (m + 1) i -
          (if i ≤ m then c₃ i else 0) * dicksonBasisTerm p (m + 1) i +
          c₄ i * dicksonBasisTerm p (m + 1) i
        = (c₁ i + (if i ≤ m then c₂ i else 0) + (if i = 0 then 0 else c₂ (i - 1)) -
            (if i ≤ m then c₃ i else 0) + c₄ i) * dicksonBasisTerm p (m + 1) i := by ring
      _ = _ := by rw [hc]

private lemma th33_iii_kr (p : ℕ) [Fact p.Prime] :
    ∀ k < p, ∀ r < p,
      stTwo p 1 (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
        th33ThreePoly p k r := by
  have hp := (Fact.out : p.Prime).two_le
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r hr
    rcases k with _ | k
    · rw [zero_mul, zero_add, th33ThreePoly_zero_k]
      have h01 : 0 < 1 := zero_lt_one
      have h1p : 1 < p := hp
      simpa using th33_i p 1 0 r h01 h1p hr
    · have ihk' : ∀ r' < p,
          stTwo p 1 (k * p + r') (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
            th33ThreePoly p k r' := fun r' hr' ↦ ih k (Nat.lt_succ_self k) (by omega) r' hr'
      induction r with
      | zero =>
        have hsub1 : (k + 1) * p + 0 - 1 = k * p + (p - 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [stTwo_dicksonInvariant_zero_recurrence_lt p zero_lt_one hp,
          ite_eq_left (by nlinarith : 1 ≤ (k + 1) * p + 0),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + 0),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + 0),
          hsub1, hsubp, Nat.sub_self, ihk' (p - 1) (by omega), ihk' 0 (by omega),
          th33ThreePoly_r_eq_p_sub_one p (by omega), mul_zero, zero_add]
        have hthird : (if p + 1 ≤ (k + 1) * p + 0 then
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
              stTwo p 1 ((k + 1) * p + 0 - (p + 1))
                (MvPolynomial.dicksonInvariant (ZMod p) 2 0) else 0) = 0 := by
          by_cases hk0 : k = 0
          · subst hk0; rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p + 0)]
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
              rcases k with _ | k'
              · contradiction
              · simp only [Nat.add_sub_cancel]; ring
            have hsubp1 : (k + 1) * p + 0 - (p + 1) = (k - 1) * p + (p - 1) := by
              rw [hk_mul]; omega
            rw [ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + 0), hsubp1,
              ih (k - 1) (by omega) (by omega) (p - 1) (by omega),
              th33ThreePoly_r_eq_p_sub_one p (by omega), mul_zero]
        rw [hthird, sub_zero, ← th33ThreePoly_step_r0 p hk]
        simp only [add_zero]
      | succ r ihr =>
        have hihr := ihr (by omega)
        rw [stTwo_dicksonInvariant_zero_recurrence_lt p zero_lt_one hp,
          ite_eq_left (by nlinarith : 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          succ_mul_add_succ_sub_one k p r, succ_mul_add_succ_sub_prime k p r,
          succ_mul_add_succ_sub_prime_add_one k p r, Nat.sub_self, hihr,
          ihk' (r + 1) hr, ihk' r (by omega), th33ThreePoly_step_r_succ p hk hr]

/-- Source-statement disproof for Theorem 3.3(iii) (`main.tex:188-193`): for an odd prime
$p \ne 2$, at $j = 2p + 1 < p^2$ ($k = 2, r = 1$), the printed $-\binom{k-2}{i-1}\binom{r+i}{i+1}$
term in `main.tex:190` creates a spurious discrepancy $-Q_{2, 0}^3 Q_{2, 1}^{2p + 1} \ne 0$. -/
theorem th33_iii_disproof (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ¬ (∀ j : ℕ, stTwo p 1 j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      if j < p ^ 2 then (
        let k := j / p;
        let r := j % p;
        -MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 2) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
          ∑ i ∈ Finset.range k,
            (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
              (((k * Nat.choose (k - 1) i * Nat.choose (r + i + 1) (i + 1) : ℤ) -
                ((if i = 0 ∨ k < 2 then 0 else Nat.choose (k - 2) (i - 1)) *
                  Nat.choose (r + i) (i + 1) : ℤ)) : MvPolynomial (Fin 2) (ZMod p)) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - 1 - i) * p) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)))
      else 0) := by
  intro h
  have hp2 : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have hlt : 2 * p + 1 < p ^ 2 := by nlinarith
  have hdiv : (2 * p + 1) / p = 2 := by
    rw [add_comm (2 * p) 1, Nat.add_mul_div_right _ _ (by omega : 0 < p),
      Nat.div_eq_of_lt (by omega : 1 < p), zero_add]
  have hmod : (2 * p + 1) % p = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
  have hspec := h (2 * p + 1)
  rw [ite_eq_left hlt] at hspec
  dsimp only at hspec
  rw [hdiv, hmod, Finset.sum_range_succ, Finset.sum_range_one] at hspec
  have htrue := th33_iii_kr p 2 (by omega) 1 (by omega)
  rw [hspec, th33ThreePoly, Finset.sum_range_succ, Finset.sum_range_one] at htrue
  simp only [pow_zero, one_mul, pow_one, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right,
    ↓reduceIte, lt_self_iff_false, or_false] at htrue
  have hdiff :
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 3 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (2 * p + 1) = 0 := by
    let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
    let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
    have hcalc : Q0 ^ 3 * Q1 ^ (2 * p + 1) =
        (-Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 6 * Q1 ^ (p + 1))) -
        (-Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 5 * Q1 ^ (p + 1))) := by
      rw [show 2 * p + 1 = p + (p + 1) by omega, pow_add]
      ring
    rw [hcalc]
    have hlhs : -Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 5 * Q1 ^ (p + 1)) =
        -Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 6 * Q1 ^ (p + 1)) := by
      rw [dicksonBasisTerm_def, dicksonBasisTerm_def,
        show Nat.choose (1 + 1 + 1) (1 + 1) = 3 by decide,
        show (if (1 : ℕ) = 0 then (0 : ℕ) else 1) = 1 from rfl,
        show (2 - 1) * p = p by omega,
        show (2 - 1 - 1) * p = 0 by omega] at htrue
      push_cast at htrue
      have hL : -Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 5 * Q1 ^ (p + 1)) =
          -MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 3 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            (((4 : MvPolynomial (Fin 2) (ZMod p)) - 0) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (0 * (p + 1)) +
              -1 * ((6 : MvPolynomial (Fin 2) (ZMod p)) - 1) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 0 *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) := by
        dsimp only [Q0, Q1]
        rw [show (0 * (p + 1) : ℕ) = 0 by omega, pow_zero, pow_zero]
        ring
      have hR : -MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 3 *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
            ((4 : MvPolynomial (Fin 2) (ZMod p)) *
                ((-1 : MvPolynomial (Fin 2) (ZMod p)) ^ 0 *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (0 * (p + 1))) +
              (6 : MvPolynomial (Fin 2) (ZMod p)) *
                ((-1 : MvPolynomial (Fin 2) (ZMod p)) ^ 1 *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 0 *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (1 * (p + 1)))) =
          -Q0 ^ 3 * Q1 ^ p * (4 * Q0 ^ p - 6 * Q1 ^ (p + 1)) := by
        dsimp only [Q0, Q1]
        rw [show (0 * (p + 1) : ℕ) = 0 by omega, one_mul,
          pow_zero, pow_zero, pow_zero, pow_one]
        ring
      rw [hL, htrue, hR]
    rw [hlhs, sub_self]
  have hne : MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ 3 *
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (2 * p + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (dicksonInvariant_two_ne_zero p 0))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero p 1))
  exact hne hdiff

/-- Sharp repair of Theorem 3.3(iii) (`main.tex:188-193`) for $\mathrm{St}^{(1, j)} Q_{2, 0}$
without the spurious $-\binom{k-2}{i-1}\binom{r+i}{i+1}$ term. -/
theorem th33_iii (p : ℕ) [Fact p.Prime] (j : ℕ) :
    stTwo p 1 j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      if j < p ^ 2 then (
        let k := j / p;
        let r := j % p;
        -MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 2) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
          ∑ i ∈ Finset.range k,
            (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
              ((k * Nat.choose (k - 1) i * Nat.choose (r + i + 1) (i + 1) : ℕ) :
                MvPolynomial (Fin 2) (ZMod p)) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - 1 - i) * p) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)))
      else 0 := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  by_cases hj : j < p ^ 2
  · rw [ite_eq_left hj]
    have hdiv_lt : j / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp0]; simpa [sq] using hj
    have hmod_lt : j % p < p := Nat.mod_lt j hp0
    have hdecomp : (j / p) * p + j % p = j := by rw [mul_comm, Nat.div_add_mod]
    have hkr := th33_iii_kr p (j / p) hdiv_lt (j % p) hmod_lt
    rw [hdecomp] at hkr
    rw [hkr, th33ThreePoly]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dicksonBasisTerm_def]; ring
  · rw [ite_eq_right hj]
    apply stTwo_dicksonInvariant_zero_of_le
    omega

/-- Explicit $(k, r)$ specialization of repaired Theorem 3.3(iii) for
$\mathrm{St}^{(1, kp + r)} Q_{2, 0}$ with $0 \le k, r < p$. -/
theorem th33_iii_of_eq (p : ℕ) [Fact p.Prime] {j k r : ℕ}
    (hk : k < p) (hr : r < p) (hj : j = k * p + r) :
    stTwo p 1 j (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      -MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 2) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        ∑ i ∈ Finset.range k,
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
            ((k * Nat.choose (k - 1) i * Nat.choose (r + i + 1) (i + 1) : ℕ) :
              MvPolynomial (Fin 2) (ZMod p)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - 1 - i) * p) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
  subst hj
  rw [th33_iii_kr p k hk r hr, th33ThreePoly]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dicksonBasisTerm_def]; ring

end PartThree

/-! ### 3. Parts (iv) and (v): $\mathrm{St}^{(i, kp + r)} Q_{2, 1}$ for $k + 1 \le i < p$ -/

section PartsFourAndFive

/-- Theorem 3.3(iv) (`main.tex:195-196`): if $k + 1 < i < p$ and $0 \le r < p$, then
$\mathrm{St}^{(i, kp + r)} Q_{2, 1} = 0$. -/
theorem th33_iv (p : ℕ) [Fact p.Prime] (i k r : ℕ)
    (hki : k + 1 < i) (hip : i < p) (hrp : r < p) :
    stTwo p i (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  induction k using Nat.strong_induction_on generalizing i r with
  | ind k ihk =>
    rcases k with _ | k
    · induction r with
      | zero =>
        rw [zero_mul, add_zero, stTwo_axis_left_Q21]
        have hlt_sq : i < p ^ 2 := lt_of_lt_of_le hip (by rw [sq]; nlinarith)
        have hne_top : i ≠ p ^ 2 - p := by
          have : p ≤ p ^ 2 - p := by
            rw [sq]; exact Nat.le_sub_of_add_le (by nlinarith)
          omega
        have hdiv : i / p = 0 := Nat.div_eq_of_lt hip
        have hmod : i % p = i := Nat.mod_eq_of_lt hip
        have hnot : ¬ (i < p ^ 2 ∧ i % p ≤ i / p + 1) := by rw [hdiv, hmod]; omega
        rw [ite_eq_right hne_top, ite_eq_right hnot]
      | succ r ihr =>
        have hr' : r < p := by omega
        have hi0 : 0 < i := by omega
        have hlt_sq : r + 1 < p ^ 2 := lt_of_lt_of_le hrp (by rw [sq]; nlinarith)
        rw [zero_mul, zero_add] at ihr ⊢
        rw [stTwo_dicksonInvariant_one_recurrence_lt p hi0 hip hlt_sq,
          ite_eq_left (by omega : 1 ≤ r + 1), Nat.succ_sub_one,
          ite_eq_right (by omega : ¬ p ≤ r + 1),
          ite_eq_right (by omega : ¬ p + 1 ≤ r + 1),
          ite_eq_right (by omega : ¬ p ≤ r + 1),
          ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (i = 1 ∧ r + 1 = 0)),
          ihr hr', mul_zero]
        ring
    · have hi0 : 0 < i := by omega
      have hlt_sq : (k + 1) * p + r < p ^ 2 := by nlinarith
      induction r with
      | zero =>
        have hpos : 0 < (k + 1) * p + 0 := by nlinarith
        have hpi : p ≤ (k + 1) * p + 0 := by nlinarith
        have hsub1 : (k + 1) * p + 0 - 1 = k * p + (p - 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        rw [stTwo_dicksonInvariant_one_recurrence_lt p hi0 hip hlt_sq,
          ite_eq_left (by omega : 1 ≤ (k + 1) * p + 0), ite_eq_left hpi, ite_eq_left hpi,
          hsub1, hsubp,
          ite_eq_right (by rintro ⟨_, h2⟩; nlinarith : ¬ (i = 1 ∧ (k + 1) * p + 0 = 0)),
          ihk k (Nat.lt_succ_self k) i (p - 1) (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) i 0 (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) (i - 1) 0 (by omega) (by omega) (by omega)]
        by_cases hk0 : k = 0
        · subst hk0
          rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p + 0)]
          ring
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
          have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
            rcases k with _ | k'
            · contradiction
            · simp only [Nat.add_sub_cancel]; ring
          have hsubp1 : (k + 1) * p + 0 - (p + 1) = (k - 1) * p + (p - 1) := by
            rw [hk_mul]; omega
          rw [ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + 0), hsubp1,
            ihk (k - 1) (by omega) i (p - 1) (by omega) hip (by omega)]
          ring
      | succ r ihr =>
        have hihr := ihr (by omega) (by nlinarith)
        rw [stTwo_dicksonInvariant_one_recurrence_lt p hi0 hip hlt_sq,
          ite_eq_left (by omega : 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          ite_eq_right (by rintro ⟨_, h2⟩; omega : ¬ (i = 1 ∧ (k + 1) * p + (r + 1) = 0)),
          succ_mul_add_succ_sub_one k p r, succ_mul_add_succ_sub_prime k p r,
          succ_mul_add_succ_sub_prime_add_one k p r, hihr,
          ihk k (Nat.lt_succ_self k) i (r + 1) (by omega) hip hrp,
          ihk k (Nat.lt_succ_self k) i r (by omega) hip (by omega),
          ihk k (Nat.lt_succ_self k) (i - 1) (r + 1) (by omega) (by omega) hrp]
        ring

/-- Source-statement disproof for Theorem 3.3(v) (`main.tex:198-199`): at $k = p - 1 < p$,
$(k + 1) + kp = p^2 > p^2 - p = \deg Q_{2, 1}$ forces
$\mathrm{St}^{(p, (p-1)p)} Q_{2, 1} = 0$, contradicting
$(-1)^{p-1} Q_{2, 0}^p Q_{2, 1}^{(p-1)p} \ne 0$. -/
theorem th33_v_disproof (p : ℕ) [Fact p.Prime] :
    ¬ (∀ k : ℕ, k < p →
      stTwo p (k + 1) (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (k + 1) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k * p)) := by
  intro h
  have hp := (Fact.out : p.Prime).two_le
  have hspec := h (p - 1) (by omega)
  have hlt : p ^ 2 - p < (p - 1 + 1) + (p - 1) * p := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.sub_mul, one_mul, ← sq]
    have hge : p ≤ p ^ 2 := by rw [sq]; nlinarith
    rw [Nat.add_sub_cancel' hge]
    omega
  rw [stTwo_dicksonInvariant_one_of_lt p hlt] at hspec
  have hne : (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ (p - 1) *
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p - 1 + 1) *
      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ ((p - 1) * p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero p 0)))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero p 1))
  exact hne hspec.symm

/-- Exact boundary value at $k = p - 1$ for Theorem 3.3(v):
$\mathrm{St}^{(p, (p-1)p)} Q_{2, 1} = 0$. -/
theorem th33_v_boundary (p : ℕ) [Fact p.Prime] :
    stTwo p p ((p - 1) * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  apply stTwo_dicksonInvariant_one_of_lt
  rw [Nat.sub_mul, one_mul, ← sq]
  have hge : p ≤ p ^ 2 := by rw [sq]; nlinarith
  omega

/-- Sharp repair of Theorem 3.3(v) (`main.tex:198-199`): if $k + 1 < p$, then
$\mathrm{St}^{(k + 1, kp)} Q_{2, 1} = (-1)^k Q_{2, 0}^{k + 1} Q_{2, 1}^{kp}$. -/
theorem th33_v (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k + 1 < p) :
    stTwo p (k + 1) (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ k *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (k + 1) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (k * p) := by
  have hp := (Fact.out : p.Prime).two_le
  induction k with
  | zero =>
    rw [zero_add, zero_mul,
      stTwo_axis_left_Q21_of_eq p (k := 0) (r := 1) hp (le_refl 1) (by omega) (by omega)]
    simp
  | succ k ih =>
    have hih := ih (by omega)
    have hlt_sq : (k + 1) * p < p ^ 2 := by nlinarith
    have hsub1 : (k + 1) * p - 1 = k * p + (p - 1) := by
      rw [Nat.add_mul, one_mul]; omega
    have hsubp : (k + 1) * p - p = k * p := by
      rw [Nat.add_mul, one_mul]; omega
    rw [stTwo_dicksonInvariant_one_recurrence_lt p (by omega : 0 < k + 1 + 1) hk hlt_sq,
      ite_eq_left (by nlinarith : 1 ≤ (k + 1) * p),
      ite_eq_left (by nlinarith : p ≤ (k + 1) * p),
      ite_eq_left (by nlinarith : p ≤ (k + 1) * p),
      ite_eq_right (by rintro ⟨_, h2⟩; nlinarith : ¬ (k + 1 + 1 = 1 ∧ (k + 1) * p = 0)),
      hsub1, hsubp, Nat.add_sub_cancel,
      th33_iv p (k + 1 + 1) k (p - 1) (by omega) hk (by omega), add_zero]
    have hk0_term := th33_iv p (k + 1 + 1) k 0 (by omega) hk (by omega)
    rw [add_zero] at hk0_term
    rw [hk0_term]
    have hthird : (if p + 1 ≤ (k + 1) * p then
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
          stTwo p (k + 1 + 1) ((k + 1) * p - (p + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 1)
        else 0) = 0 := by
      by_cases hk0 : k = 0
      · subst hk0; rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p)]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
          rcases k with _ | k'
          · contradiction
          · simp only [Nat.add_sub_cancel]; ring
        have hsubp1 : (k + 1) * p - (p + 1) = (k - 1) * p + (p - 1) := by
          rw [hk_mul]; omega
        rw [ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p), hsubp1,
          th33_iv p (k + 1 + 1) (k - 1) (p - 1) (by omega) hk (by omega), mul_zero]
    rw [hthird, hih]
    rw [pow_succ (-1 : MvPolynomial (Fin 2) (ZMod p)) k,
      pow_succ (MvPolynomial.dicksonInvariant (ZMod p) 2 0) (k + 1),
      Nat.add_mul, one_mul, pow_add (MvPolynomial.dicksonInvariant (ZMod p) 2 1) (k * p) p]
    ring

end PartsFourAndFive

/-! ### 4. Part (vi): Complete Action $\mathrm{St}^{(1, j)} Q_{2, 1}$ -/

section PartSix

private lemma stTwo_axis_right_Q20_r_eq_p_sub_one (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    stTwo p 0 (k * p + (p - 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p) := by
  have hp := (Fact.out : p.Prime).two_le
  rw [stTwo_axis_right_Q2s_of_eq p hk (by omega) rfl 0]
  simp only [Fin.val_zero, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.choose_zero_right, mul_one, Nat.cast_one, one_mul, Nat.sub_zero,
      zero_mul]
    rw [← pow_succ (MvPolynomial.dicksonInvariant (ZMod p) 2 0) (p - 1), ← pow_add,
      show p - 1 + 1 + k * p = (k + 1) * p by rw [Nat.add_mul, one_mul]; omega]
  · intro i hi hne
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hipos : 0 < i := Nat.pos_of_ne_zero hne
    have hdvd : p ∣ Nat.choose (p - 1 + i) i := by
      rw [add_comm]
      exact (Fact.out : p.Prime).dvd_choose_add (by omega) (by omega) (by omega)
    rw [natCast_eq_zero_of_dvd p _ hdvd, mul_zero, mul_zero, zero_mul, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

private lemma stTwo_axis_right_Q20_r0 (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    stTwo p 0 (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ k := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [stTwo_axis_right_Q2s_of_eq p hk hp0 (add_zero (k * p)).symm 0]
  simp only [pow_zero, one_mul, Fin.val_zero, add_zero, zero_add, Nat.choose_self, Nat.cast_one,
    mul_one]
  congr 1
  rw [dickson_binom_pow_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dicksonBasisTerm_def]; ring

private lemma neg_mul_stTwo_axis_right_Q21_r0 (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k < p) :
    -MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        stTwo p 0 (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        ((MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ (k + 1) -
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  rw [stTwo_axis_right_Q2s_of_eq p hk hp0 (add_zero (k * p)).symm 1]
  simp only [pow_zero, one_mul, Fin.val_one, zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  have h1 : -Q0 * Q1 ^ p * (Q1 * ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        (Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
        Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
      Q0 * (-(Q1 ^ (p + 1)) * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p k i) := by
    have hsum : (∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
          (Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
          Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
        ∑ i ∈ Finset.range (k + 1),
          (Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
            dicksonBasisTerm p k i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dicksonBasisTerm_def]; ring
    rw [hsum, pow_succ Q1 p]
    ring
  rw [h1, neg_one_pow_mul_sum_dicksonBasisTerm]
  congr 1
  rw [dickson_binom_pow_eq]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  have hzero : (if (0 : ℕ) = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
      else ((Nat.choose (k + 1) (0 - 1 + 1) : ℕ) : MvPolynomial (Fin 2) (ZMod p))) *
      dicksonBasisTerm p (k + 1) 0 = 0 := by simp
  have hrest : (∑ i ∈ Finset.range (k + 1),
      (if i + 1 = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
       else ((Nat.choose (k + 1) (i + 1 - 1 + 1) : ℕ) : MvPolynomial (Fin 2) (ZMod p))) *
        dicksonBasisTerm p (k + 1) (i + 1)) =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
          dicksonBasisTerm p (k + 1) (i + 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  rw [hzero, add_zero, hrest, Nat.choose_zero_right, Nat.cast_one, one_mul, dicksonBasisTerm_def]
  simp only [pow_zero, Nat.sub_zero, zero_mul, one_mul, mul_one]
  ring

private lemma stTwo_axis_right_Q20_step_r_succ (p : ℕ) [Fact p.Prime] {k r : ℕ}
    (hk : k + 1 < p) (hr : r + 1 < p) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        stTwo p 0 ((k + 1) * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) +
      (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
          MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
        stTwo p 0 (k * p + (r + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (p + 1) *
        stTwo p 0 (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) =
      stTwo p 0 ((k + 1) * p + (r + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) := by
  have hp := (Fact.out : p.Prime).two_le
  have hp2 : p < p ^ 2 := by nlinarith
  have hpos : 0 < (k + 1) * p + (r + 1) := by nlinarith
  have hlt : (k + 1) * p + (r + 1) < p ^ 2 := by nlinarith
  rw [stTwo_dicksonInvariant_zero_recurrence p (Or.inr hpos.ne'),
    ite_eq_left (by omega : 1 ≤ (k + 1) * p + (r + 1)),
    ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
    ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + (r + 1)),
    ite_eq_right (by rintro ⟨_, h⟩; nlinarith : ¬ (0 = 0 ∧ (k + 1) * p + (r + 1) = p)),
    ite_eq_right (by omega : ¬ (0 = 0 ∧ (k + 1) * p + (r + 1) = p ^ 2)),
    ite_eq_right (by omega : ¬ (0 = 0 ∧ (k + 1) * p + (r + 1) = p ^ 2 + p)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ∧ (k + 1) * p + (r + 1) = p ^ 2)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ^ 2 ∧ (k + 1) * p + (r + 1) = 0)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ^ 2 + p ∧ (k + 1) * p + (r + 1) = 0)),
    ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (1 ≤ 0 ∧ p ≤ (k + 1) * p + (r + 1))),
    ite_eq_right (by omega : ¬ p ≤ 0),
    ite_eq_right (by omega : ¬ p + 1 ≤ 0),
    succ_mul_add_succ_sub_one k p r, succ_mul_add_succ_sub_prime k p r,
    succ_mul_add_succ_sub_prime_add_one k p r]
  ring

private lemma stTwo_axis_right_pascal_step (p : ℕ) [Fact p.Prime] {k r : ℕ}
    (hk : k + 1 < p) (hr : r + 1 < p) :
    MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        stTwo p 0 ((k + 1) * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) -
      MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
        MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
        stTwo p 0 (k * p + (r + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      stTwo p 0 ((k + 1) * p + (r + 1)) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) := by
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  rw [stTwo_axis_right_Q2s_of_eq p hk (by omega) rfl 0,
    stTwo_axis_right_Q2s_of_eq p (by omega : k < p) hr rfl 1,
    stTwo_axis_right_Q2s_of_eq p hk hr rfl 0]
  simp only [Fin.val_zero, Fin.val_one, add_zero]
  have hL : Q0 * (Q0 ^ r * Q0 * ∑ i ∈ Finset.range (k + 2),
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
          (Nat.choose (r + i) i : MvPolynomial (Fin 2) (ZMod p))) *
        Q0 ^ ((k + 1 - i) * p) * Q1 ^ (i * (p + 1))) =
      Q0 ^ (r + 2) * ∑ i ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
          (Nat.choose (r + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          dicksonBasisTerm p (k + 1) i := by
    have hsum : (∑ i ∈ Finset.range (k + 2),
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
          ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          Q0 ^ ((k + 1 - i) * p) * Q1 ^ (i * (p + 1))) =
        ∑ i ∈ Finset.range (k + 2),
          ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + i) i : MvPolynomial (Fin 2) (ZMod p))) *
            dicksonBasisTerm p (k + 1) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dicksonBasisTerm_def]; ring
    rw [hsum, pow_succ Q0 (r + 1), pow_succ Q0 r]
    ring
  have hM : Q0 * Q1 ^ p * (Q0 ^ (r + 1) * Q1 * ∑ i ∈ Finset.range (k + 1),
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        ((Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
          (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
        Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
      - (Q0 ^ (r + 2) * ∑ i ∈ Finset.range (k + 2),
        (if i = 0 then (0 : MvPolynomial (Fin 2) (ZMod p))
         else (Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
           (Nat.choose (r + i) (i - 1) : MvPolynomial (Fin 2) (ZMod p))) *
          dicksonBasisTerm p (k + 1) i) := by
    have hneg : Q0 * Q1 ^ p * (Q0 ^ (r + 1) * Q1 * ∑ i ∈ Finset.range (k + 1),
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
          ((Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
        - (Q0 ^ (r + 2) * (-(Q1 ^ (p + 1)) * ∑ i ∈ Finset.range (k + 1),
          ((Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
            dicksonBasisTerm p k i)) := by
      have hsum : (∑ i ∈ Finset.range (k + 1),
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
            ((Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
              (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
            Q0 ^ ((k - i) * p) * Q1 ^ (i * (p + 1))) =
          ∑ i ∈ Finset.range (k + 1),
            ((Nat.choose (k + 1) (i + 1) : MvPolynomial (Fin 2) (ZMod p)) *
              (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
              dicksonBasisTerm p k i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dicksonBasisTerm_def]; ring
      rw [hsum, pow_succ Q0 (r + 1), pow_succ Q1 p]
      ring
    rw [hneg, neg_one_pow_mul_sum_dicksonBasisTerm]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases i with _ | j
    · simp
    · simp [Nat.add_assoc, Nat.add_comm 1 j]
  have hR : Q0 ^ (r + 1) * Q0 * ∑ i ∈ Finset.range (k + 2),
      (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
        ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
          (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
        Q0 ^ ((k + 1 - i) * p) * Q1 ^ (i * (p + 1)) =
      Q0 ^ (r + 2) * ∑ i ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
          (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          dicksonBasisTerm p (k + 1) i := by
    have hsum : (∑ i ∈ Finset.range (k + 2),
        (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
          ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
          Q0 ^ ((k + 1 - i) * p) * Q1 ^ (i * (p + 1))) =
        ∑ i ∈ Finset.range (k + 2),
          ((Nat.choose (k + 1) i : MvPolynomial (Fin 2) (ZMod p)) *
            (Nat.choose (r + 1 + i) i : MvPolynomial (Fin 2) (ZMod p))) *
            dicksonBasisTerm p (k + 1) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dicksonBasisTerm_def]; ring
    rw [hsum, pow_succ Q0 (r + 1)]
  rw [hL, hM, hR, sub_neg_eq_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul]
  congr 1
  rcases i with _ | j
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hch := congrArg (Nat.cast : ℕ → MvPolynomial (Fin 2) (ZMod p))
      (Nat.choose_succ_succ (r + j + 1) j)
    simp only [Nat.succ_eq_add_one, Nat.cast_add] at hch
    rw [← mul_add, show r + (j + 1) = r + j + 1 by omega,
      show r + 1 + (j + 1) = r + j + 1 + 1 by omega,
      add_comm (Nat.choose (r + j + 1) (j + 1) : MvPolynomial (Fin 2) (ZMod p)), ← hch]

private lemma th33_vi_kr (p : ℕ) [Fact p.Prime] :
    ∀ k, k + 1 < p → ∀ r < p,
      stTwo p 1 (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
        ((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
          stTwo p 0 (k * p + r) (MvPolynomial.dicksonInvariant (ZMod p) 2 0) := by
  have hp := (Fact.out : p.Prime).two_le
  let Q0 := MvPolynomial.dicksonInvariant (ZMod p) 2 0
  let Q1 := MvPolynomial.dicksonInvariant (ZMod p) 2 1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk r hr
    rcases k with _ | k
    · induction r with
      | zero =>
        rw [zero_mul, zero_add, zero_add, Nat.cast_one, one_mul, stTwo_dicksonInvariant_zero_zero,
          stTwo_axis_left_Q21_of_eq p (k := 0) (r := 1) hp (le_refl 1) (by omega) (by omega)]
        simp
      | succ r ihr =>
        have hihr := ihr (by omega)
        rw [zero_mul, zero_add] at hihr ⊢
        have hlt : r + 1 < p ^ 2 := lt_of_lt_of_le hr (by rw [sq]; nlinarith)
        have h1r : stTwo p 1 (r + 1) Q1 = Q0 * stTwo p 1 r Q1 := by
          rw [stTwo_dicksonInvariant_one_recurrence_lt p zero_lt_one hp hlt,
            ite_eq_left (by omega : 1 ≤ r + 1), Nat.succ_sub_one,
            ite_eq_right (by omega : ¬ p ≤ r + 1),
            ite_eq_right (by omega : ¬ p + 1 ≤ r + 1),
            ite_eq_right (by omega : ¬ p ≤ r + 1),
            ite_eq_right (by omega : ¬ (1 = 1 ∧ r + 1 = 0))]
          ring
        have h0r : stTwo p 0 (r + 1) Q0 = Q0 * stTwo p 0 r Q0 := by
          rw [stTwo_dicksonInvariant_zero_recurrence p (Or.inr (Nat.succ_ne_zero r)),
            ite_eq_left (by omega : 1 ≤ r + 1), Nat.succ_sub_one,
            ite_eq_right (by omega : ¬ p ≤ r + 1),
            ite_eq_right (by omega : ¬ p + 1 ≤ r + 1),
            ite_eq_right (by omega : ¬ (0 = 0 ∧ r + 1 = p)),
            ite_eq_right (by omega : ¬ (0 = 0 ∧ r + 1 = p ^ 2)),
            ite_eq_right (by omega : ¬ (0 = 0 ∧ r + 1 = p ^ 2 + p)),
            ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ∧ r + 1 = p ^ 2)),
            ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ^ 2 ∧ r + 1 = 0)),
            ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (0 = p ^ 2 + p ∧ r + 1 = 0)),
            ite_eq_right (by rintro ⟨h1, _⟩; omega : ¬ (1 ≤ 0 ∧ p ≤ r + 1)),
            ite_eq_right (by omega : ¬ p ≤ 0),
            ite_eq_right (by omega : ¬ p + 1 ≤ 0)]
          ring
        rw [h1r, hihr, h0r]
        dsimp only [Q0]
        simp
    · have ihk' : ∀ r' < p,
          stTwo p 1 (k * p + r') Q1 =
            ((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) * stTwo p 0 (k * p + r') Q0 :=
        fun r' hr' ↦ ih k (Nat.lt_succ_self k) (by omega) r' hr'
      induction r with
      | zero =>
        have hlt_sq : (k + 1) * p + 0 < p ^ 2 := by nlinarith
        have hsub1 : (k + 1) * p + 0 - 1 = k * p + (p - 1) := by
          rw [Nat.add_mul, one_mul]; omega
        have hsubp : (k + 1) * p + 0 - p = k * p + 0 := by
          rw [Nat.add_mul, one_mul]; omega
        dsimp only [Q0, Q1] at ihk'
        rw [stTwo_dicksonInvariant_one_recurrence_lt p zero_lt_one hp hlt_sq,
          ite_eq_left (by nlinarith : 1 ≤ (k + 1) * p + 0),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + 0),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + 0),
          ite_eq_right (by rintro ⟨_, h2⟩; nlinarith : ¬ (1 = 1 ∧ (k + 1) * p + 0 = 0)),
          hsub1, hsubp, Nat.sub_self, ihk' (p - 1) (by omega), ihk' 0 (by omega),
          stTwo_axis_right_Q20_r_eq_p_sub_one p (by omega : k < p)]
        simp only [add_zero]
        rw [stTwo_axis_right_Q20_r0 p (by omega : k < p),
          stTwo_axis_right_Q20_r0 p (by omega : k + 1 < p)]
        have hthird : (if p + 1 ≤ (k + 1) * p then
            Q0 ^ (p + 1) * stTwo p 1 ((k + 1) * p - (p + 1)) Q1 else 0) =
            ((k : MvPolynomial (Fin 2) (ZMod p))) * Q0 ^ ((k + 1) * p + 1) := by
          by_cases hk0 : k = 0
          · subst hk0
            rw [ite_eq_right (by omega : ¬ p + 1 ≤ (0 + 1) * p), Nat.cast_zero, zero_mul]
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hk_mul : (k + 1) * p = (k - 1) * p + p + p := by
              rcases k with _ | k'
              · contradiction
              · simp only [Nat.add_sub_cancel]; ring
            have hsubp1 : (k + 1) * p - (p + 1) = (k - 1) * p + (p - 1) := by
              rw [hk_mul]; omega
            rw [ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p), hsubp1,
              ih (k - 1) (by omega) (by omega) (p - 1) (by omega),
              stTwo_axis_right_Q20_r_eq_p_sub_one p (by omega : k - 1 < p),
              Nat.sub_add_cancel hk1, pow_succ Q0 p,
              show (k + 1) * p = p + k * p by rw [Nat.add_mul, one_mul, add_comm]]
            dsimp only [Q0]
            rw [pow_succ _ (p + k * p), pow_add _ p (k * p)]
            ring
        have hneg : -(Q0 * Q1 ^ p * stTwo p 0 (k * p) Q1) =
            Q0 * ((Q0 ^ p - Q1 ^ (p + 1)) ^ (k + 1) - Q0 ^ ((k + 1) * p)) := by
          rw [show -(Q0 * Q1 ^ p * stTwo p 0 (k * p) Q1) =
            (-Q0 * Q1 ^ p * stTwo p 0 (k * p) Q1) by ring]
          exact neg_mul_stTwo_axis_right_Q21_r0 p (by omega : k < p)
        dsimp only [Q0, Q1] at hthird hneg
        rw [hthird,
          show MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p)) +
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                  MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
                (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                  (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                    (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ k)) -
              (k : MvPolynomial (Fin 2) (ZMod p)) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p + 1) -
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
                stTwo p 0 (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                  MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p)) +
              (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                  MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) *
                (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                  (MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                    (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
                      MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) ^ k)) -
              (k : MvPolynomial (Fin 2) (ZMod p)) *
                MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k + 1) * p + 1) +
              -(MvPolynomial.dicksonInvariant (ZMod p) 2 0 *
                MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ p *
                stTwo p 0 (k * p) (MvPolynomial.dicksonInvariant (ZMod p) 2 1)) by ring,
          hneg, pow_succ' (MvPolynomial.dicksonInvariant (ZMod p) 2 0) ((k + 1) * p),
          pow_succ' (MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ p -
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (p + 1)) k]
        push_cast
        ring
      | succ r ihr =>
        have hihr := ihr (by omega)
        have hlt_sq : (k + 1) * p + (r + 1) < p ^ 2 := by nlinarith
        dsimp only [Q0, Q1] at ihk'
        rw [stTwo_dicksonInvariant_one_recurrence_lt p zero_lt_one hp hlt_sq,
          ite_eq_left (by nlinarith : 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p + 1 ≤ (k + 1) * p + (r + 1)),
          ite_eq_left (by nlinarith : p ≤ (k + 1) * p + (r + 1)),
          ite_eq_right (by rintro ⟨_, h2⟩; omega : ¬ (1 = 1 ∧ (k + 1) * p + (r + 1) = 0)),
          succ_mul_add_succ_sub_one k p r, succ_mul_add_succ_sub_prime k p r,
          succ_mul_add_succ_sub_prime_add_one k p r, Nat.sub_self, hihr,
          ihk' (r + 1) hr, ihk' r (by omega), add_zero]
        have hsplit :
            Q0 * (((k + 1 + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                stTwo p 0 ((k + 1) * p + r) Q0) +
              (Q0 ^ p - Q1 ^ (p + 1)) *
                (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                  stTwo p 0 (k * p + (r + 1)) Q0) -
              Q0 ^ (p + 1) * (((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                stTwo p 0 (k * p + r) Q0) -
              Q0 * Q1 ^ p * stTwo p 0 (k * p + (r + 1)) Q1 =
            ((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
                (Q0 * stTwo p 0 ((k + 1) * p + r) Q0 +
                  (Q0 ^ p - Q1 ^ (p + 1)) * stTwo p 0 (k * p + (r + 1)) Q0 -
                  Q0 ^ (p + 1) * stTwo p 0 (k * p + r) Q0) +
              (Q0 * stTwo p 0 ((k + 1) * p + r) Q0 -
                Q0 * Q1 ^ p * stTwo p 0 (k * p + (r + 1)) Q1) := by
          push_cast; ring
        dsimp only [Q0, Q1] at hsplit
        rw [hsplit, stTwo_axis_right_Q20_step_r_succ p (by omega : k + 1 < p) hr,
          stTwo_axis_right_pascal_step p (by omega : k + 1 < p) hr]
        push_cast; ring

/-- Theorem 3.3(vi) (`main.tex:201-206`): complete action of $\mathrm{St}^{(1, j)}$ on
$Q_{2, 1}$. -/
theorem th33_vi (p : ℕ) [Fact p.Prime] (j : ℕ) :
    stTwo p 1 j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      if j < p ^ 2 then (
        let k := j / p
        let r := j % p
        ((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
          MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 1) *
          ∑ i ∈ Finset.range (k + 1),
            (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
              ((Nat.choose k i * Nat.choose (r + i) i : ℕ) :
                MvPolynomial (Fin 2) (ZMod p)) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)))
      else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp0 : 0 < p := by omega
  by_cases hj : j < p ^ 2
  · rw [ite_eq_left hj]
    have hdiv_lt : j / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp0]; simpa [sq] using hj
    have hmod_lt : j % p < p := Nat.mod_lt j hp0
    have hdecomp : (j / p) * p + j % p = j := by rw [mul_comm, Nat.div_add_mod]
    by_cases htop : j / p = p - 1
    · have hzero_cast : ((j / p + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) = 0 := by
        rw [htop, Nat.sub_add_cancel (by omega : 1 ≤ p)]
        exact natCast_eq_zero_of_dvd p p dvd_rfl
      dsimp only
      rw [hzero_cast, zero_mul, zero_mul]
      apply stTwo_dicksonInvariant_one_of_lt
      rw [← hdecomp, htop, Nat.sub_mul, one_mul, ← sq]
      have hge : p ≤ p ^ 2 := by rw [sq]; nlinarith
      omega
    · have hk1 : j / p + 1 < p := by omega
      have hkr := th33_vi_kr p (j / p) hk1 (j % p) hmod_lt
      rw [hdecomp] at hkr
      rw [hkr, stTwo_axis_right_Q2s_of_eq p hdiv_lt hmod_lt hdecomp.symm 0]
      simp only [Fin.val_zero, add_zero]
      have hsum : (∑ i ∈ Finset.range (j / p + 1),
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
            ((Nat.choose (j / p) i : MvPolynomial (Fin 2) (ZMod p)) *
              (Nat.choose (j % p + i) i : MvPolynomial (Fin 2) (ZMod p))) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((j / p - i) * p) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1))) =
          ∑ i ∈ Finset.range (j / p + 1),
            (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
              ((Nat.choose (j / p) i * Nat.choose (j % p + i) i : ℕ) :
                MvPolynomial (Fin 2) (ZMod p)) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((j / p - i) * p) *
              MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_mul]
      rw [hsum, pow_succ (MvPolynomial.dicksonInvariant (ZMod p) 2 0) (j % p)]
      ring
  · rw [ite_eq_right hj]
    apply stTwo_dicksonInvariant_one_of_lt
    have hp2 : p ≤ p ^ 2 := by rw [sq]; nlinarith
    omega

/-- Explicit $(k, r)$ specialization of Theorem 3.3(vi) for $\mathrm{St}^{(1, kp + r)} Q_{2, 1}$
with $0 \le k, r < p$. -/
theorem th33_vi_of_eq (p : ℕ) [Fact p.Prime] {j k r : ℕ}
    (hk : k < p) (hr : r < p) (hj : j = k * p + r) :
    stTwo p 1 j (MvPolynomial.dicksonInvariant (ZMod p) 2 1) =
      ((k + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod p)) *
        MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ (r + 1) *
        ∑ i ∈ Finset.range (k + 1),
          (-1 : MvPolynomial (Fin 2) (ZMod p)) ^ i *
            ((Nat.choose k i * Nat.choose (r + i) i : ℕ) :
              MvPolynomial (Fin 2) (ZMod p)) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 0 ^ ((k - i) * p) *
            MvPolynomial.dicksonInvariant (ZMod p) 2 1 ^ (i * (p + 1)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hj_lt : j < p ^ 2 := by
    rw [hj, sq]
    have : k ≤ p - 1 := by omega
    have : r ≤ p - 1 := by omega
    nlinarith
  have hdiv : j / p = k := by
    rw [hj, add_comm (k * p) r, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hr, zero_add]
  have hmod : j % p = r := by
    rw [hj, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
  rw [th33_vi p j, ite_eq_left hj_lt]
  dsimp only
  rw [hdiv, hmod]

end PartSix

/-! ### 5. Joint Odd-Prime Non-Vacuity Witness ($p = 3$) -/

section NonVacuity

private lemma zmod3_eval_ne_zero : (2 : ZMod 3) * 1 * (1 ^ 3 - 0 ^ 4) ≠ 0 := by decide

/-- Concrete joint odd-prime non-vacuity check at $p = 3$: $3$ is an odd prime, the
source-statement disproofs apply at $p = 3$, and the nonzero branches of Theorem 3.3 produce
genuinely non-vanishing polynomial invariants in $(\mathbb{Z}/3\mathbb{Z})[y_0, y_1]$. -/
theorem th33_nonvacuity_p3 :
    Fact (Nat.Prime 3) ∧ (3 : ℕ) ≠ 2 ∧
      stTwo 3 1 (1 * 3) (MvPolynomial.dicksonInvariant (ZMod 3) 2 0) ≠ 0 ∧
      stTwo 3 1 (2 * 3 + 1) (MvPolynomial.dicksonInvariant (ZMod 3) 2 0) ≠ 0 ∧
      stTwo 3 2 (1 * 3) (MvPolynomial.dicksonInvariant (ZMod 3) 2 1) ≠ 0 ∧
      stTwo 3 1 (1 * 3 + 0) (MvPolynomial.dicksonInvariant (ZMod 3) 2 1) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨inferInstance, by decide, ?_, ?_, ?_, ?_⟩
  · rw [th33_ii 3 1 (by decide)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 0)))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 1))
  · rw [th33_iii_of_eq 3 (by decide : 2 < 3) (by decide : 1 < 3) rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, zero_add, Nat.sub_self, Nat.choose_zero_right,
      Nat.choose_one_right, mul_one, pow_one]
    have h6 : ((2 * (2 - 1) * Nat.choose (1 + 1 + 1) (1 + 1) : ℕ) :
        MvPolynomial (Fin 2) (ZMod 3)) = 0 :=
      natCast_eq_zero_of_dvd 3 _ (by decide)
    have h4 : ((2 * (1 + 0 + 1) : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) = 1 := by
      rw [← MvPolynomial.C_eq_natCast]
      change MvPolynomial.C (4 : ZMod 3) = 1
      rw [show (4 : ZMod 3) = 1 from rfl, MvPolynomial.C_1]
    rw [h4, h6, show (1 + 2 : ℕ) = 3 from rfl, show ((2 - 1 - 0) * 3 : ℕ) = 3 from rfl,
      show (0 * (3 + 1) : ℕ) = 0 from rfl, show (3 + 1 : ℕ) = 4 from rfl, pow_zero, pow_zero]
    have hsimp : -MvPolynomial.dicksonInvariant (ZMod 3) 2 0 ^ 3 *
          MvPolynomial.dicksonInvariant (ZMod 3) 2 1 ^ 3 *
        (1 * MvPolynomial.dicksonInvariant (ZMod 3) 2 0 ^ 3 * 1 +
          -1 * 0 * 1 * MvPolynomial.dicksonInvariant (ZMod 3) 2 1 ^ 4) =
        -(MvPolynomial.dicksonInvariant (ZMod 3) 2 0 ^ 6 *
          MvPolynomial.dicksonInvariant (ZMod 3) 2 1 ^ 3) := by ring
    rw [hsimp, neg_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 0))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 1))
  · rw [th33_v 3 1 (by decide : 1 + 1 < 3)]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 0)))
      (pow_ne_zero _ (dicksonInvariant_two_ne_zero 3 1))
  · rw [th33_vi_of_eq 3 (by decide : 1 < 3) (by decide : 0 < 3) rfl,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, zero_add, Nat.choose_zero_right,
      Nat.choose_self, mul_one, pow_one]
    let P : MvPolynomial (Fin 2) (ZMod 3) :=
      (2 : MvPolynomial (Fin 2) (ZMod 3)) * MvPolynomial.X 0 *
        (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 4)
    have hPne : P ≠ 0 := by
      intro h0
      have hev := congrArg
        (MvPolynomial.eval fun i : Fin 2 ↦ if i = 0 then (1 : ZMod 3) else 0) h0
      simp only [P, map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.eval_X, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, map_zero] at hev
      exact zmod3_eval_ne_zero hev
    have haeval : MvPolynomial.aeval (MvPolynomial.dicksonInvariant (ZMod 3) 2) P =
        ((1 + 1 : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) *
          MvPolynomial.dicksonInvariant (ZMod 3) 2 0 *
          (((1 : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) *
              MvPolynomial.dicksonInvariant (ZMod 3) 2 0 ^ 3 *
              MvPolynomial.dicksonInvariant (ZMod 3) 2 1 ^ (0 * (3 + 1)) +
            -1 * ((1 : ℕ) : MvPolynomial (Fin 2) (ZMod 3)) *
              MvPolynomial.dicksonInvariant (ZMod 3) 2 0 ^ (0 * 3) *
              MvPolynomial.dicksonInvariant (ZMod 3) 2 1 ^ (3 + 1)) := by
      simp only [P, map_mul, map_sub, map_pow, map_ofNat, MvPolynomial.aeval_X,
        show (0 * (3 + 1) : ℕ) = 0 from rfl, pow_zero, Nat.cast_one]
      push_cast
      ring
    rw [← haeval]
    exact aeval_dicksonInvariant_two_ne_zero 3 hPne

end NonVacuity

end Papers.arxiv_1710_05326
end
