module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zelinsky, "An improvement of an
   inequality of Ochem and Rao concerning odd perfect numbers", arXiv:1706.07009 (v3),
   https://arxiv.org/abs/1706.07009. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Prime Divisors and Shared Prime Bounds for $x^2 + x + 1$

Formalization under standard Lean axioms of the elementary cyclotomic divisibility lemmas,
$3$-adic valuation bounds, shared prime divisor inequalities, and Ochem–Rao cubic-factor
exclusion for integers of the form $x^2 + x + 1$, together with concrete witnesses and sharpness
examples, from Joshua Zelinsky's *An improvement of an inequality of Ochem and Rao concerning odd
perfect numbers* (`arXiv:1706.07009v3`).

## Main declarations

- `odd_sq_add_add_one`: parity preservation for $x^2 + x + 1$ when $x$ is odd.
- `prime_mod_three_eq_one_of_dvd_sq_add_add_one`: every prime divisor $p \ne 3$ of $x^2 + x + 1$
  satisfies $p \equiv 1 \pmod{3}$.
- `not_nine_dvd_sq_add_add_one`: $9 \nmid x^2 + x + 1$ for all $x \in \mathbb{N}$.
- `factorization_three_sq_add_add_one_le_one`, `factorization_three_sq_add_add_one_eq_one`:
  exact $3$-adic valuation $v_3(x^2 + x + 1) \le 1$, with equality when $x \equiv 1 \pmod{3}$.
- `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two`,
  `shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_two`,
  `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one`,
  `shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_one`,
  `shared_prime_dvd_sq_add_add_one_lt_max`: upper bounds $p \le (a + b + 1)/5$ and
  $p \le (a + b + 1)/3$ (and hence $p < \max(a, b)$) for primes $p$ dividing both $a^2 + a + 1$
  and $b^2 + b + 1$ when $a \equiv b \pmod{3}$.
- `not_odd_prime_of_sq_add_add_one_eq_three_mul`: impossibility of $p^2 + p + 1 = r$ and
  $q^2 + q + 1 = 3r$ when $p$ is an odd prime.
- `shared_prime_witness_mod_two`, `shared_prime_witness_mod_one`,
  `shared_prime_mixed_mod_sharpness`, `ochemRao_even_prime_witness`,
  `ochemRao_odd_composite_witness`: concrete numerical witnesses and sharpness examples.

## Source correspondence

- `main.tex` (`arXiv:1706.07009v3`), Section 2, Lemma 2 (`\label{smallsharedprimes}`):
  `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two`,
  `shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_two`,
  `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one`,
  `shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_one`, and
  `shared_prime_dvd_sq_add_add_one_lt_max`.
- `main.tex` (`arXiv:1706.07009v3`), Section 2 (mixed-residue sharpness remark and Lemma 3,
  Ochem–Rao): `shared_prime_mixed_mod_sharpness` and
  `not_odd_prime_of_sq_add_add_one_eq_three_mul`.
-/

@[expose] public section

namespace Papers.arxiv_1706_07009

/-- If $x$ is odd, then $x^2 + x + 1$ is odd. -/
theorem odd_sq_add_add_one {x : ℕ} (hx : Odd x) : Odd (x ^ 2 + x + 1) := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩

/-- Every prime $p \ne 3$ dividing $x^2 + x + 1$ satisfies $p \equiv 1 \pmod{3}$. -/
theorem prime_mod_three_eq_one_of_dvd_sq_add_add_one {x p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hdvd : p ∣ x ^ 2 + x + 1) : p % 3 = 1 := by
  obtain ⟨m, r, hpm, hr_lt⟩ : ∃ m r, p = 3 * m + r ∧ r < 3 :=
    ⟨p / 3, p % 3, (Nat.div_add_mod p 3).symm, Nat.mod_lt p (by norm_num)⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · have h3p : 3 ∣ p := ⟨m, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 3 h3p with h1 | h3
    · omega
    · exact absurd h3.symm hp3
  · omega
  · exfalso
    have hpx : ¬ p ∣ x := fun hdiv ↦ by
      have hsq : p ∣ x ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hdiv x
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_add hsq hdiv)).mp hdvd
      exact hp.not_dvd_one h1
    have hcop : x.Coprime p := (hp.coprime_iff_not_dvd.mpr hpx).symm
    have hfermat : x ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    have hp1 : p - 1 = 3 * m + 1 := by omega
    rw [hp1] at hfermat
    have h1 : x ^ 3 + (x ^ 2 + x) ≡ 0 [MOD p] := by
      rw [Nat.modEq_zero_iff_dvd]
      have hmul : x ^ 3 + (x ^ 2 + x) = x * (x ^ 2 + x + 1) := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_right hdvd x
    have h2 : 1 + (x ^ 2 + x) ≡ 0 [MOD p] := by
      rw [Nat.modEq_zero_iff_dvd, add_comm]
      exact hdvd
    have hx3 : x ^ 3 ≡ 1 [MOD p] := Nat.ModEq.add_right_cancel' (x ^ 2 + x) (h1.trans h2.symm)
    have hx3m : (x ^ 3) ^ m * x ≡ 1 ^ m * x [MOD p] := (hx3.pow m).mul_right x
    have hpow : x ^ (3 * m + 1) = (x ^ 3) ^ m * x := by ring
    rw [← hpow, one_pow, one_mul] at hx3m
    have hx1 : x ≡ 1 [MOD p] := hx3m.symm.trans hfermat
    have hsum : x ^ 2 + x + 1 ≡ 1 ^ 2 + 1 + 1 [MOD p] := ((hx1.pow 2).add hx1).add_right 1
    have hzero : x ^ 2 + x + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have hthree : 3 ≡ 0 [MOD p] := by simpa using hsum.symm.trans hzero
    have hp3_dvd : p ∣ 3 := Nat.modEq_zero_iff_dvd.mp hthree
    rcases Nat.prime_three.eq_one_or_self_of_dvd p hp3_dvd with h1 | h3
    · exact hp.ne_one h1
    · exact hp3 h3

/-- Nine never divides $x^2 + x + 1$ for any natural number $x$. -/
theorem not_nine_dvd_sq_add_add_one (x : ℕ) : ¬ 9 ∣ x ^ 2 + x + 1 := by
  obtain ⟨q, r, hxq, hr_lt⟩ : ∃ q r, x = 3 * q + r ∧ r < 3 :=
    ⟨x / 3, x % 3, (Nat.div_add_mod x 3).symm, Nat.mod_lt x (by norm_num)⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · have h : x ^ 2 + x + 1 = 3 * (3 * q ^ 2 + q) + 1 := by rw [hxq]; ring
    omega
  · have h : x ^ 2 + x + 1 = 9 * (q ^ 2 + q) + 3 := by rw [hxq]; ring
    omega
  · have h : x ^ 2 + x + 1 = 3 * (3 * q ^ 2 + 5 * q + 2) + 1 := by rw [hxq]; ring
    omega

/-- The $3$-adic valuation of $x^2 + x + 1$ is at most $1$. -/
theorem factorization_three_sq_add_add_one_le_one (x : ℕ) :
    (x ^ 2 + x + 1).factorization 3 ≤ 1 := by
  by_contra! h
  have hne : x ^ 2 + x + 1 ≠ 0 := by omega
  have h9 : 3 ^ 2 ∣ x ^ 2 + x + 1 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hne).mpr h
  exact not_nine_dvd_sq_add_add_one x (by simpa using h9)

/-- If $x \equiv 1 \pmod{3}$, then the $3$-adic valuation of $x^2 + x + 1$ equals $1$. -/
theorem factorization_three_sq_add_add_one_eq_one {x : ℕ} (hx : x % 3 = 1) :
    (x ^ 2 + x + 1).factorization 3 = 1 := by
  refine le_antisymm (factorization_three_sq_add_add_one_le_one x) ?_
  have hne : x ^ 2 + x + 1 ≠ 0 := by omega
  obtain ⟨q, hq⟩ : ∃ q, x = 3 * q + 1 := ⟨x / 3, by omega⟩
  have h3 : 3 ^ 1 ∣ x ^ 2 + x + 1 := ⟨3 * q ^ 2 + 3 * q + 1, by rw [hq]; ring⟩
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp h3

private lemma shared_prime_aux_of_lt {a b p : ℕ} (hba : b < a)
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hp : p.Prime) (hp3 : p ≠ 3)
    (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1) (hmod : a % 3 = b % 3) :
    6 * p ≤ a + b + 1 ∨ ∃ k, a + b + 1 = p * k ∧ k % 6 = (a + b + 1) % 6 := by
  have hp3_mod : p % 3 = 1 := prime_mod_three_eq_one_of_dvd_sq_add_add_one hp hp3 hpa
  have hp2 : p ≠ 2 := fun h2 ↦ by
    subst h2
    obtain ⟨k, hk⟩ := odd_sq_add_add_one ha_odd
    omega
  have hp2_mod : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · exact hodd
  have hp6 : p % 6 = 1 := by omega
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
  have hd_pos : 0 < d := by omega
  have halg : (b + d) ^ 2 + (b + d) + 1 = (b ^ 2 + b + 1) + d * (b + d + b + 1) := by ring
  rw [halg] at hpa
  have hpdvd : p ∣ d * (b + d + b + 1) := (Nat.dvd_add_right hpb).mp hpa
  rcases hp.dvd_mul.mp hpdvd with hpd | hp_sum
  · left
    obtain ⟨ka, hka⟩ := ha_odd
    obtain ⟨kb, hkb⟩ := hb_odd
    have hd6 : 6 ∣ d := ⟨d / 6, by omega⟩
    have hcop6 : p.Coprime 6 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
      have h23 : p ∣ 2 * 3 := h
      rcases hp.dvd_mul.mp h23 with h2 | h3
      · exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
      · exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p h3).resolve_left hp.ne_one)
    have hle : p * 6 ≤ d := Nat.le_of_dvd hd_pos (hcop6.mul_dvd_of_dvd_of_dvd hpd hd6)
    omega
  · right
    obtain ⟨k, hk⟩ := hp_sum
    refine ⟨k, hk, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, p = 6 * m + 1 := ⟨p / 6, by omega⟩
    have hpk : p * k = 6 * (m * k) + k := by rw [hm]; ring
    omega

private lemma shared_prime_aux {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hp3 : p ≠ 3) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (hmod : a % 3 = b % 3) :
    6 * p ≤ a + b + 1 ∨ ∃ k, a + b + 1 = p * k ∧ k % 6 = (a + b + 1) % 6 := by
  rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
  · rw [add_comm a b]
    exact shared_prime_aux_of_lt hab_lt hb ha hb_odd ha_odd hp hp3 hpb hpa hmod.symm
  · exact shared_prime_aux_of_lt hba_lt ha hb ha_odd hb_odd hp hp3 hpa hpb hmod

/-- If $a$ and $b$ are distinct odd primes with $a \equiv b \equiv 2 \pmod{3}$ and $p$ is a prime
dividing both $a^2 + a + 1$ and $b^2 + b + 1$, then $5 p \le a + b + 1$. -/
theorem shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) : 5 * p ≤ a + b + 1 := by
  have hp3 : p ≠ 3 := fun h3 ↦ by
    subst h3
    obtain ⟨q, hq⟩ : ∃ q, a = 3 * q + 2 := ⟨a / 3, by omega⟩
    have halg : a ^ 2 + a + 1 = 3 * (3 * q ^ 2 + 5 * q + 2) + 1 := by rw [hq]; ring
    omega
  rcases shared_prime_aux ha hb ha_odd hb_odd hab hp hp3 hpa hpb (ha3.trans hb3.symm) with
    h6 | ⟨k, hk, hkmod⟩
  · omega
  · obtain ⟨ka, hka⟩ := ha_odd
    obtain ⟨kb, hkb⟩ := hb_odd
    have hk5 : 5 ≤ k := by omega
    have hmul : 5 * p ≤ k * p := Nat.mul_le_mul_right p hk5
    rw [mul_comm k p, ← hk] at hmul
    exact hmul

/-- Rational division form of `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two`:
$p \le (a + b + 1) / 5$. -/
theorem shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_two {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (ha3 : a % 3 = 2) (hb3 : b % 3 = 2) : (p : ℚ) ≤ ((a : ℚ) + b + 1) / 5 := by
  have hnat : 5 * p ≤ a + b + 1 :=
    shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two
      ha hb ha_odd hb_odd hab hp hpa hpb ha3 hb3
  have hrat : (5 : ℚ) * p ≤ (a : ℚ) + b + 1 := by exact_mod_cast hnat
  linarith

/-- If $a$ and $b$ are distinct odd primes with $a \equiv b \equiv 1 \pmod{3}$ and $p$ is a prime
dividing both $a^2 + a + 1$ and $b^2 + b + 1$, then $3 p \le a + b + 1$. -/
theorem shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (ha3 : a % 3 = 1) (hb3 : b % 3 = 1) : 3 * p ≤ a + b + 1 := by
  obtain ⟨ka, hka⟩ := ha_odd
  obtain ⟨kb, hkb⟩ := hb_odd
  by_cases hp3 : p = 3
  · have ha_pos : 0 < a := ha.pos
    have hb_pos : 0 < b := hb.pos
    omega
  · rcases shared_prime_aux ha hb ⟨ka, hka⟩ ⟨kb, hkb⟩ hab hp hp3 hpa hpb (ha3.trans hb3.symm) with
      h6 | ⟨k, hk, hkmod⟩
    · omega
    · have hk3 : 3 ≤ k := by omega
      have hmul : 3 * p ≤ k * p := Nat.mul_le_mul_right p hk3
      rw [mul_comm k p, ← hk] at hmul
      exact hmul

/-- Rational division form of `shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one`:
$p \le (a + b + 1) / 3$. -/
theorem shared_prime_dvd_sq_add_add_one_rat_of_mod_three_eq_one {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (ha3 : a % 3 = 1) (hb3 : b % 3 = 1) : (p : ℚ) ≤ ((a : ℚ) + b + 1) / 3 := by
  have hnat : 3 * p ≤ a + b + 1 :=
    shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one
      ha hb ha_odd hb_odd hab hp hpa hpb ha3 hb3
  have hrat : (3 : ℚ) * p ≤ (a : ℚ) + b + 1 := by exact_mod_cast hnat
  linarith

/-- If $a$ and $b$ are distinct odd primes with $a \equiv b \pmod{3}$ and $p$ is a prime dividing
both $a^2 + a + 1$ and $b^2 + b + 1$, then $p < \max(a, b)$. -/
theorem shared_prime_dvd_sq_add_add_one_lt_max {a b p : ℕ}
    (ha : a.Prime) (hb : b.Prime) (ha_odd : Odd a) (hb_odd : Odd b) (hab : a ≠ b)
    (hp : p.Prime) (hpa : p ∣ a ^ 2 + a + 1) (hpb : p ∣ b ^ 2 + b + 1)
    (hmod : a % 3 = b % 3) : p < max a b := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨r, hr, hr_lt⟩ : ∃ r, a % 3 = r ∧ r < 3 := ⟨a % 3, rfl, Nat.mod_lt a (by norm_num)⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · obtain ⟨qa, hqa⟩ : ∃ qa, a = 3 * qa := ⟨a / 3, by omega⟩
    obtain ⟨qb, hqb⟩ : ∃ qb, b = 3 * qb := ⟨b / 3, by omega⟩
    have ha3 : 3 = a := (ha.eq_one_or_self_of_dvd 3 ⟨qa, hqa⟩).resolve_left (by norm_num)
    have hb3 : 3 = b := (hb.eq_one_or_self_of_dvd 3 ⟨qb, hqb⟩).resolve_left (by norm_num)
    exact absurd (ha3.symm.trans hb3) hab
  · have hbound : 3 * p ≤ a + b + 1 :=
      shared_prime_dvd_sq_add_add_one_of_mod_three_eq_one
        ha hb ha_odd hb_odd hab hp hpa hpb hr (hmod.symm.trans hr)
    omega
  · have hbound : 5 * p ≤ a + b + 1 :=
      shared_prime_dvd_sq_add_add_one_of_mod_three_eq_two
        ha hb ha_odd hb_odd hab hp hpa hpb hr (hmod.symm.trans hr)
    omega

/-- For positive integers $p, q, r$ satisfying $p^2 + p + 1 = r$ and $q^2 + q + 1 = 3r$, $p$
cannot be an odd prime. -/
theorem not_odd_prime_of_sq_add_add_one_eq_three_mul {p q r : ℕ}
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hr_pos : 0 < r)
    (hpr : p ^ 2 + p + 1 = r) (hqr : q ^ 2 + q + 1 = 3 * r) :
    ¬ (Odd p ∧ p.Prime) := by
  rintro ⟨hp_odd, hp_prime⟩
  obtain ⟨s, rem, hqm, hrem_lt⟩ : ∃ s rem, q = 3 * s + rem ∧ rem < 3 :=
    ⟨q / 3, q % 3, (Nat.div_add_mod q 3).symm, Nat.mod_lt q (by norm_num)⟩
  have hrem1 : rem = 1 := by
    rcases (by omega : rem = 0 ∨ rem = 1 ∨ rem = 2) with rfl | rfl | rfl
    · have halg : q ^ 2 + q + 1 = 3 * (3 * s ^ 2 + s) + 1 := by rw [hqm]; ring
      omega
    · rfl
    · have halg : q ^ 2 + q + 1 = 3 * (3 * s ^ 2 + 5 * s + 2) + 1 := by rw [hqm]; ring
      omega
  have hq_eq : q = 3 * s + 1 := by omega
  have hr_eq : 3 * r = 3 * (3 * (s * (s + 1)) + 1) := by rw [← hqr, hq_eq]; ring
  have hr1 : r = 3 * (s * (s + 1)) + 1 := by omega
  have hp_sq : p ^ 2 + p + 1 = p * (p + 1) + 1 := by ring
  have heq : 3 * (s * (s + 1)) = p * (p + 1) := by linarith
  have hs_pos : 0 < s := by
    have h3r : 3 ≤ 3 * r := by omega
    have hr2 : 2 ≤ r := by nlinarith
    have hq_ne_one : q ≠ 1 := fun hq1 ↦ by
      rw [hq1] at hqr
      omega
    have hq2 : 2 ≤ q := Nat.lt_of_le_of_ne hq_pos hq_ne_one.symm
    omega
  obtain ⟨kp, hkp⟩ := hp_odd
  have hp2 : 2 ≤ p := hp_prime.two_le
  by_cases hp3 : p = 3
  · subst hp3
    have hs4 : s * (s + 1) = 4 := by omega
    rcases Nat.lt_or_ge s 2 with hs_lt | hs_ge
    · have hs1 : s = 1 := by omega
      rw [hs1] at hs4
      norm_num at hs4
    · have h6 : 2 * 3 ≤ s * (s + 1) := Nat.mul_le_mul hs_ge (by omega)
      linarith
  · have hp5 : 5 ≤ p := by omega
    have hp_not_dvd_3 : ¬ p ∣ 3 := fun hdiv ↦ by
      rcases Nat.prime_three.eq_one_or_self_of_dvd p hdiv with h1 | h3
      · exact hp_prime.ne_one h1
      · exact hp3 h3
    have hp_dvd_prod : p ∣ 3 * (s * (s + 1)) := by
      rw [heq]
      exact dvd_mul_right p (p + 1)
    have hp_dvd_s_prod : p ∣ s * (s + 1) :=
      (hp_prime.dvd_mul.mp hp_dvd_prod).resolve_left hp_not_dvd_3
    rcases hp_prime.dvd_mul.mp hp_dvd_s_prod with hps | hps1
    · have hle : p ≤ s := Nat.le_of_dvd hs_pos hps
      have hmul_le : p * (p + 1) ≤ s * (s + 1) := Nat.mul_le_mul hle (by omega)
      have hs_prod_pos : 0 < s * (s + 1) := Nat.mul_pos hs_pos (Nat.succ_pos s)
      linarith
    · have hle : p ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) hps1
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hp5
      have hs_eq : s = v + 4 + u := by omega
      have hstrict : (5 + v) * (5 + v + 1) < 3 * (s * (s + 1)) := by
        rw [hs_eq]
        have hexp : 3 * ((v + 4 + u) * (v + 4 + u + 1)) =
            (5 + v) * (5 + v + 1) +
              (2 * v ^ 2 + 16 * v + 30 + 6 * v * u + 27 * u + 3 * u ^ 2) := by
          ring
        omega
      linarith

/-- Concrete witness for the $2 \pmod{3}$ shared-prime bound: $a = 23$, $b = 11$, $p = 7$ achieves
equality $5 \cdot 7 = 23 + 11 + 1$. -/
theorem shared_prime_witness_mod_two :
    (23 : ℕ).Prime ∧ (11 : ℕ).Prime ∧ (7 : ℕ).Prime ∧
      7 ∣ 23 ^ 2 + 23 + 1 ∧ 7 ∣ 11 ^ 2 + 11 + 1 ∧ 5 * 7 = 23 + 11 + 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨79, by norm_num⟩, ⟨19, by norm_num⟩,
    by norm_num⟩

/-- Concrete witness for the $1 \pmod{3}$ shared-prime bound: $a = 13$, $b = 7$, $p = 3$ satisfies
$3 \cdot 3 \le 13 + 7 + 1$. -/
theorem shared_prime_witness_mod_one :
    (13 : ℕ).Prime ∧ (7 : ℕ).Prime ∧ (3 : ℕ).Prime ∧
      3 ∣ 13 ^ 2 + 13 + 1 ∧ 3 ∣ 7 ^ 2 + 7 + 1 ∧ 3 * 3 ≤ 13 + 7 + 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨61, by norm_num⟩, ⟨19, by norm_num⟩,
    by norm_num⟩

/-- Sharpness example in the mixed residue case $a \equiv 1 \pmod{3}$, $b \equiv 2 \pmod{3}$:
$a = 7$, $b = 11$, $p = 19$ achieves $p = a + b + 1$. -/
theorem shared_prime_mixed_mod_sharpness :
    (7 : ℕ).Prime ∧ (11 : ℕ).Prime ∧ (19 : ℕ).Prime ∧
      19 ∣ 7 ^ 2 + 7 + 1 ∧ 19 ∣ 11 ^ 2 + 11 + 1 ∧ 19 = 7 + 11 + 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩, ⟨7, by norm_num⟩,
    by norm_num⟩

/-- Witness showing that the even prime $p = 2$ satisfies $2^2 + 2 + 1 = 7$ and
$4^2 + 4 + 1 = 3 \cdot 7$. -/
theorem ochemRao_even_prime_witness :
    0 < 2 ∧ 0 < 4 ∧ 0 < 7 ∧ 2 ^ 2 + 2 + 1 = 7 ∧ 4 ^ 2 + 4 + 1 = 3 * 7 ∧ (2 : ℕ).Prime := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Witness showing that the odd composite $p = 9$ satisfies $9^2 + 9 + 1 = 91$ and
$16^2 + 16 + 1 = 3 \cdot 91$. -/
theorem ochemRao_odd_composite_witness :
    0 < 9 ∧ 0 < 16 ∧ 0 < 91 ∧ 9 ^ 2 + 9 + 1 = 91 ∧ 16 ^ 2 + 16 + 1 = 3 * 91 ∧ Odd 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4, rfl⟩⟩

end Papers.arxiv_1706_07009
