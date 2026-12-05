module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On binomial coefficients
   modulo squares of primes", arXiv:1712.02095 (v2), https://arxiv.org/abs/1712.02095. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1712_02095.BinomialBasic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Classical Binomial Congruences, Alternating Sums, and Power Sums

This module formalizes Lucas's theorem (Theorem 1.5, `thm.lucas`) and Babbage's theorem
(Theorem 1.6, `thm.p2cong`) for arbitrary integer parameters (following the companion note
`anc/lucascong.tex`), the alternating binomial sum identity (Corollary 2.8, `cor.ps2.2.S.-1`),
the prime-modulus power-sum congruence (Theorem 2.10, `thm.powersums.p`), and Bailey's congruence
(Theorem 2.16, `thm.bailey`) from `azbincong.tex`.

## Main declarations

* `Papers.arxiv_1712_02095.modEq_mul_intChoose_of_recurrence`: general congruence lemma by
  Pascal recurrence (`anc/lucascong.tex`, Lemma 2.5 `lem.cong-lem`).
* `Papers.arxiv_1712_02095.intChoose_add_prime_modEq`: prime-shift congruence
  (`anc/lucascong.tex`, Corollary 2.4 `cor.vandermonde.p`).
* `Papers.arxiv_1712_02095.intChoose_lucas_modEq`: Lucas's theorem for integer upper/lower
  indices (Theorem 1.5 `thm.lucas`).
* `Papers.arxiv_1712_02095.intChoose_babbage_modEq`: Babbage's modulo-`p^2` theorem for
  integer indices (Theorem 1.6 `thm.p2cong`).
* `Papers.arxiv_1712_02095.altSum_choose_sub_self`, `altSum_intChoose_sub_self`: alternating
  binomial sum formula (Corollary 2.8 `cor.ps2.2.S.-1`).
* `Papers.arxiv_1712_02095.sum_pow_modEq_zero`: prime-modulus power sums (Theorem 2.10
  `thm.powersums.p`).
* `Papers.arxiv_1712_02095.bailey_add_modEq`, `bailey_sub_modEq`,
  `bailey_add_add_sub_modEq`, `thm_bailey`: Bailey's congruences modulo `p^2` (Theorem 2.16
  `thm.bailey`).

## Source correspondence

Compiled source `azbincong.tex` (`arXiv:1712.02095v2`, under `\excludecomment{verlong}`),
Sections 1.2, 2.1, and 2.3 (proving Theorems 1.5 and 1.6 via the Pascal-recurrence method of
the cited companion note `anc/lucascong.tex`).
-/

@[expose] public section

namespace Papers.arxiv_1712_02095

open Finset

/-! ### Lucas's theorem and Babbage's theorem for integers -/

/-- General congruence lemma (`anc/lucascong.tex`, Lemma 2.5 `lem.cong-lem`): if
`A : ℤ × ℤ → ℤ` satisfies Pascal's recurrence and the boundary conditions modulo `N`, then
`A a b ≡ u \binom{a}{b} [ZMOD N]` for all `a, b ∈ ℤ`. -/
theorem modEq_mul_intChoose_of_recurrence (A : ℤ → ℤ → ℤ) (N u : ℤ)
    (hrec : ∀ a b : ℤ, A a b ≡ A (a - 1) b + A (a - 1) (b - 1) [ZMOD N])
    (h00 : A 0 0 ≡ u [ZMOD N])
    (hneg : ∀ a b : ℤ, b < 0 → A a b ≡ 0 [ZMOD N])
    (hpos : ∀ b : ℤ, 0 < b → A 0 b ≡ 0 [ZMOD N])
    (a b : ℤ) : A a b ≡ u * intChoose a b [ZMOD N] := by
  have hzero : ∀ b : ℤ, A 0 b ≡ u * intChoose 0 b [ZMOD N] := by
    intro b
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [intChoose_neg 0 hb, mul_zero]
      exact hneg 0 b hb
    · rw [intChoose_zero_right, mul_one]
      exact h00
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hb.le
      have hk : 0 < k := by omega
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, intChoose_ofNat_eq_zero_of_lt hk, mul_zero]
      exact hpos k hb
  have hnat : ∀ (k : ℕ) (b : ℤ), A (k : ℤ) b ≡ u * intChoose (k : ℤ) b [ZMOD N] := by
    intro k
    induction k with
    | zero =>
      intro b
      simpa using hzero b
    | succ k ih =>
      intro b
      have h1 := hrec ((k + 1 : ℕ) : ℤ) b
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsub] at h1
      have h2 := (ih b).add (ih (b - 1))
      have h3 : u * intChoose (k : ℤ) b + u * intChoose (k : ℤ) (b - 1) =
          u * intChoose ((k + 1 : ℕ) : ℤ) b := by
        rw [intChoose_eq_add ((k + 1 : ℕ) : ℤ) b, hsub]
        ring
      exact (h1.trans h2).trans (by rw [h3])
  have hbound : ∀ (h : ℕ) (a b : ℤ), b - a < (h : ℤ) → A a b ≡ u * intChoose a b [ZMOD N] := by
    intro h
    induction h with
    | zero =>
      intro a b hab
      rw [Nat.cast_zero] at hab
      by_cases ha : 0 ≤ a
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
        exact hnat k b
      · have hba : b < 0 := by omega
        rw [intChoose_neg a hba, mul_zero]
        exact hneg a b hba
    | succ h ih =>
      intro a b hab
      have hab1 : b - (a + 1) < (h : ℤ) := by omega
      have hab2 : (b - 1) - a < (h : ℤ) := by omega
      have hstep := hrec (a + 1) b
      rw [add_sub_cancel_right] at hstep
      have hsub : A a b ≡ A (a + 1) b - A a (b - 1) [ZMOD N] := by
        have ht := hstep.symm.sub_right (A a (b - 1))
        simpa [add_sub_cancel_right] using ht
      have hrhs : A (a + 1) b - A a (b - 1) ≡ u * intChoose (a + 1) b - u * intChoose a (b - 1)
          [ZMOD N] := (ih (a + 1) b hab1).sub (ih a (b - 1) hab2)
      have hid : u * intChoose (a + 1) b - u * intChoose a (b - 1) = u * intChoose a b := by
        have hch := intChoose_eq_add (a + 1) b
        rw [add_sub_cancel_right] at hch
        linear_combination u * hch
      exact (hsub.trans hrhs).trans (by rw [hid])
  exact hbound (Int.toNat (max 0 (b - a + 1))) a b (by omega)

/-- Corollary 2.4 (`cor.vandermonde.p`, `anc/lucascong.tex`):
`\binom{x + p}{n} ≡ \binom{x}{n} + \binom{x}{n - p} [ZMOD p]` for any prime `p` and
`x, n ∈ ℤ`. -/
theorem intChoose_add_prime_modEq {p : ℕ} (hp : p.Prime) (x n : ℤ) :
    intChoose (x + (p : ℤ)) n ≡ intChoose x n + intChoose x (n - (p : ℤ)) [ZMOD (p : ℤ)] := by
  rw [intChoose_add_natCast_eq]
  have hp0 : 0 < p := hp.pos
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert p (Finset.Icc 1 (p - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hpnot : p ∉ Finset.Icc 1 (p - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert hpnot]
  simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.choose_self]
  have hmid : ∑ i ∈ Finset.Icc 1 (p - 1), intChoose x (n - (i : ℤ)) * (p.choose i : ℤ) ≡
      0 [ZMOD (p : ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hdvd : (p : ℤ) ∣ (p.choose i : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
    exact dvd_mul_of_dvd_right hdvd _
  have hsum := ((Int.ModEq.refl (intChoose x n)).add
    ((Int.ModEq.refl (intChoose x (n - (p : ℤ)))).add hmid))
  simpa [add_assoc, add_comm, add_left_comm] using hsum

/-- Theorem 1.5 (`thm.lucas`, Lucas's theorem for integers): for a prime `p`, `a, b ∈ ℤ`, and
`c, d ∈ {0, 1, ..., p - 1}`,
`\binom{ap + c}{bp + d} ≡ \binom{a}{b} \binom{c}{d} [ZMOD p]`. -/
theorem intChoose_lucas_modEq {p : ℕ} (hp : p.Prime) (a b : ℤ) {c d : ℕ}
    (hc : c < p) (hd : d < p) :
    intChoose (a * (p : ℤ) + (c : ℤ)) (b * (p : ℤ) + (d : ℤ)) ≡
      intChoose a b * (Nat.choose c d : ℤ) [ZMOD (p : ℤ)] := by
  let A : ℤ → ℤ → ℤ := fun x y => intChoose (x * (p : ℤ) + (c : ℤ)) (y * (p : ℤ) + (d : ℤ))
  have hrec : ∀ x y : ℤ, A x y ≡ A (x - 1) y + A (x - 1) (y - 1) [ZMOD (p : ℤ)] := by
    intro x y
    dsimp only [A]
    have hx : x * (p : ℤ) + (c : ℤ) = ((x - 1) * (p : ℤ) + (c : ℤ)) + (p : ℤ) := by ring
    have hy : (y - 1) * (p : ℤ) + (d : ℤ) = y * (p : ℤ) + (d : ℤ) - (p : ℤ) := by ring
    rw [hx, hy]
    exact intChoose_add_prime_modEq hp ((x - 1) * (p : ℤ) + (c : ℤ)) (y * (p : ℤ) + (d : ℤ))
  have h00 : A 0 0 ≡ (Nat.choose c d : ℤ) [ZMOD (p : ℤ)] := by
    dsimp only [A]
    simp only [zero_mul, zero_add, intChoose_natCast, Int.ModEq.rfl]
  have hneg : ∀ x y : ℤ, y < 0 → A x y ≡ 0 [ZMOD (p : ℤ)] := by
    intro x y hy
    dsimp only [A]
    have hlt : y * (p : ℤ) + (d : ℤ) < 0 := by nlinarith
    rw [intChoose_neg _ hlt]
  have hpos : ∀ y : ℤ, 0 < y → A 0 y ≡ 0 [ZMOD (p : ℤ)] := by
    intro y hy
    dsimp only [A]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hy.le
    have hk : 1 ≤ k := by omega
    have hlt : c < k * p + d := by nlinarith
    have hcast : (k : ℤ) * (p : ℤ) + (d : ℤ) = ((k * p + d : ℕ) : ℤ) := by push_cast; ring
    rw [zero_mul, zero_add, hcast, intChoose_ofNat_eq_zero_of_lt hlt]
  have hres := modEq_mul_intChoose_of_recurrence A (p : ℤ) (Nat.choose c d : ℤ)
    hrec h00 hneg hpos a b
  simpa only [A, mul_comm (Nat.choose c d : ℤ) (intChoose a b)] using hres

private theorem prime_dvd_intChoose_mul_add {p : ℕ} (hp : p.Prime) (r s : ℤ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ℤ) ∣ intChoose (r * (p : ℤ)) (s * (p : ℤ) + (k : ℤ)) := by
  have hluc := intChoose_lucas_modEq hp r s hp.pos hkp
  rw [Nat.choose_eq_zero_of_lt hk1, Nat.cast_zero, mul_zero, add_zero] at hluc
  exact Int.modEq_zero_iff_dvd.mp hluc

private theorem intChoose_add_one_mul_prime_modEq {p : ℕ} (hp : p.Prime) (r b : ℤ) :
    intChoose ((r + 1) * (p : ℤ)) (b * (p : ℤ)) ≡
      intChoose (r * (p : ℤ)) (b * (p : ℤ)) + intChoose (r * (p : ℤ)) ((b - 1) * (p : ℤ))
        [ZMOD (p : ℤ) ^ 2] := by
  have hx : (r + 1) * (p : ℤ) = r * (p : ℤ) + (p : ℤ) := by ring
  rw [hx, intChoose_add_natCast_eq]
  have hp0 : 0 < p := hp.pos
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Icc 1 (p - 1))) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0not : (0 : ℕ) ∉ insert p (Finset.Icc 1 (p - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hpnot : p ∉ Finset.Icc 1 (p - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert h0not, Finset.sum_insert hpnot]
  simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.choose_self]
  have hsub : b * (p : ℤ) - (p : ℤ) = (b - 1) * (p : ℤ) := by ring
  rw [hsub]
  have hmid : ∑ i ∈ Finset.Icc 1 (p - 1), intChoose (r * (p : ℤ)) (b * (p : ℤ) - (i : ℤ)) *
      (p.choose i : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hd1 : (p : ℤ) ∣ intChoose (r * (p : ℤ)) (b * (p : ℤ) - (i : ℤ)) := by
      have heq : b * (p : ℤ) - (i : ℤ) = (b - 1) * (p : ℤ) + ((p - i : ℕ) : ℤ) := by omega
      rw [heq]
      exact prime_dvd_intChoose_mul_add hp r (b - 1) (by omega) (by omega)
    have hd2 : (p : ℤ) ∣ (p.choose i : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hp.dvd_choose_self (by omega) (by omega))
    rw [sq]
    exact mul_dvd_mul hd1 hd2
  have hsum := ((Int.ModEq.refl (intChoose (r * (p : ℤ)) (b * (p : ℤ)))).add
    ((Int.ModEq.refl (intChoose (r * (p : ℤ)) ((b - 1) * (p : ℤ)))).add hmid))
  simpa [add_assoc, add_comm, add_left_comm] using hsum

/-- Theorem 1.6 (`thm.p2cong`, Babbage's theorem for integers): for any prime `p` and any
`a, b ∈ ℤ`, `\binom{ap}{bp} ≡ \binom{a}{b} [ZMOD p^2]`. -/
theorem intChoose_babbage_modEq {p : ℕ} (hp : p.Prime) (a b : ℤ) :
    intChoose (a * (p : ℤ)) (b * (p : ℤ)) ≡ intChoose a b [ZMOD (p : ℤ) ^ 2] := by
  let A : ℤ → ℤ → ℤ := fun x y => intChoose (x * (p : ℤ)) (y * (p : ℤ))
  have hrec : ∀ x y : ℤ, A x y ≡ A (x - 1) y + A (x - 1) (y - 1) [ZMOD (p : ℤ) ^ 2] := by
    intro x y
    dsimp only [A]
    simpa [sub_add_cancel] using intChoose_add_one_mul_prime_modEq hp (x - 1) y
  have h00 : A 0 0 ≡ 1 [ZMOD (p : ℤ) ^ 2] := by
    dsimp only [A]
    simp only [zero_mul, intChoose_zero_right, Int.ModEq.rfl]
  have hneg : ∀ x y : ℤ, y < 0 → A x y ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
    intro x y hy
    dsimp only [A]
    have hlt : y * (p : ℤ) < 0 := mul_neg_of_neg_of_pos hy (by exact_mod_cast hp.pos)
    rw [intChoose_neg _ hlt]
  have hpos : ∀ y : ℤ, 0 < y → A 0 y ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
    intro y hy
    dsimp only [A]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hy.le
    have hk : 0 < k * p := Nat.mul_pos (by omega) hp.pos
    have hcast : (k : ℤ) * (p : ℤ) = ((k * p : ℕ) : ℤ) := by push_cast; ring
    rw [zero_mul, hcast, ← Int.natCast_zero, intChoose_ofNat_eq_zero_of_lt hk]
    rfl
  have hres := modEq_mul_intChoose_of_recurrence A ((p : ℤ) ^ 2) 1 hrec h00 hneg hpos a b
  simpa only [A, one_mul] using hres

/-! ### Alternating binomial sum and power sums modulo a prime -/

private def altBinomSum (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * ((n - 1 - i).choose i : ℤ)

private theorem altBinomSum_zero : altBinomSum 0 = 0 := by simp [altBinomSum]

private theorem altBinomSum_one : altBinomSum 1 = 1 := by simp [altBinomSum]

private theorem altBinomSum_two : altBinomSum 2 = 1 := by
  simp [altBinomSum, Finset.sum_range_succ]

private theorem altBinomSum_recurrence (n : ℕ) :
    altBinomSum (n + 2) = altBinomSum (n + 1) - altBinomSum n := by
  cases n with
  | zero => simp [altBinomSum_zero, altBinomSum_one, altBinomSum_two]
  | succ m =>
    unfold altBinomSum
    have htop : (-1 : ℤ) ^ (m + 2) * (((m + 3 - 1 - (m + 2)).choose (m + 2)) : ℤ) = 0 := by
      have hsub : m + 3 - 1 - (m + 2) = 0 := by omega
      rw [hsub, Nat.choose_zero_succ, Nat.cast_zero, mul_zero]
    rw [Finset.sum_range_succ, Nat.add_sub_cancel_right]
    erw [htop]
    rw [add_zero, Finset.sum_range_succ']
    have h0 : (-1 : ℤ) ^ 0 * (((m + 3 - 1 - 0).choose 0) : ℤ) = 1 := by simp
    rw [h0]
    have hsplit : ∑ x ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (x + 1) * (((m + 3 - 1 - (x + 1)).choose (x + 1)) : ℤ) =
        (∑ x ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (x + 1) * (((m - x).choose x) : ℤ)) +
        ∑ x ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (x + 1) * (((m - x).choose (x + 1)) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have hsub : m + 3 - 1 - (x + 1) = (m - x) + 1 := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, mul_add]
    have hs1 : ∑ x ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (x + 1) * (((m - x).choose x) : ℤ) =
        - ∑ x ∈ Finset.range (m + 1), (-1 : ℤ) ^ x * (((m + 1 - 1 - x).choose x) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : m + 1 - 1 - x = m - x := by omega
      rw [hsub, pow_succ']
      ring
    have hs2 : (∑ x ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ (x + 1) * (((m - x).choose (x + 1)) : ℤ)) + 1 =
        ∑ i ∈ Finset.range (m + 2), (-1 : ℤ) ^ i * (((m + 1 - i).choose i) : ℤ) := by
      have hs2' : ∑ i ∈ Finset.range (m + 2),
          (-1 : ℤ) ^ i * (((m + 1 - i).choose i) : ℤ) =
          1 + ∑ x ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (x + 1) * (((m - x).choose (x + 1)) : ℤ) := by
        rw [Finset.sum_range_succ']
        have h0' : (-1 : ℤ) ^ 0 * (((m + 1 - 0).choose 0) : ℤ) = 1 := by simp
        rw [h0', add_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsub : m + 1 - (x + 1) = m - x := by omega
        rw [hsub]
      linarith
    rw [hsplit, hs1, add_assoc, hs2]
    have hsub2 : ∑ i ∈ Finset.range (m + 2), (-1 : ℤ) ^ i * (((m + 1 - i).choose i) : ℤ) =
        ∑ i ∈ Finset.range (m + 1 + 1), (-1 : ℤ) ^ i * (((m + 1 - i).choose i) : ℤ) := rfl
    rw [hsub2]
    ring

private def altBinomRhs (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n *
    (if (n : ℤ) ≡ 0 [ZMOD 3] then 0 else if (n : ℤ) ≡ 1 [ZMOD 3] then -1 else 1)

private theorem altBinomRhs_recurrence (n : ℕ) :
    altBinomRhs (n + 2) = altBinomRhs (n + 1) - altBinomRhs n := by
  unfold altBinomRhs
  have hiff : ∀ k : ℕ, ((k : ℤ) ≡ 0 [ZMOD 3] ↔ k % 3 = 0) ∧
      ((k : ℤ) ≡ 1 [ZMOD 3] ↔ k % 3 = 1) := by
    intro k
    constructor <;> (rw [Int.ModEq]; omega)
  simp only [hiff]
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (n + 1) % 3 = 1 := by omega
    have h2 : (n + 2) % 3 = 2 := by omega
    simp [h, h1, h2, pow_succ]
  · have h1 : (n + 1) % 3 = 2 := by omega
    have h2 : (n + 2) % 3 = 0 := by omega
    simp [h, h1, h2, pow_succ]
  · have h1 : (n + 1) % 3 = 0 := by omega
    have h2 : (n + 2) % 3 = 1 := by omega
    simp [h, h1, h2, pow_succ]

/-- Corollary 2.8 (`cor.ps2.2.S.-1`): for each `n ∈ ℕ`,
`∑_{i=0}^{n-1} (-1)^i \binom{n - 1 - i}{i}` equals `(-1)^n` times `0, -1, 1`
according to `n % 3`. -/
theorem altSum_choose_sub_self (n : ℕ) :
    (∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * ((n - 1 - i).choose i : ℤ)) =
      (-1 : ℤ) ^ n *
        (if (n : ℤ) ≡ 0 [ZMOD 3] then 0 else if (n : ℤ) ≡ 1 [ZMOD 3] then -1 else 1) := by
  have hpair : ∀ m : ℕ,
      altBinomSum m = altBinomRhs m ∧ altBinomSum (m + 1) = altBinomRhs (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [altBinomSum_zero, altBinomRhs], ?_⟩
      simp [altBinomSum_one, altBinomRhs, Int.ModEq]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [altBinomSum_recurrence, altBinomRhs_recurrence, ih.1, ih.2]
  exact (hpair n).1

theorem altSum_intChoose_sub_self (n : ℕ) :
    (∑ i ∈ Finset.range n, (-1 : ℤ) ^ i * intChoose ((n : ℤ) - 1 - (i : ℤ)) (i : ℤ)) =
      (-1 : ℤ) ^ n *
        (if (n : ℤ) ≡ 0 [ZMOD 3] then 0 else if (n : ℤ) ≡ 1 [ZMOD 3] then -1 else 1) := by
  rw [← altSum_choose_sub_self n]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hsub : (n : ℤ) - 1 - (i : ℤ) = ((n - 1 - i : ℕ) : ℤ) := by omega
  rw [hsub, intChoose_natCast]

/-- Theorem 2.10 (`thm.powersums.p`): for any prime `p` and `k ∈ ℕ` that is not a positive
multiple of `p - 1`, `∑_{l=0}^{p-1} l^k ≡ 0 [ZMOD p]`. -/
theorem sum_pow_modEq_zero {p : ℕ} (hp : p.Prime) {k : ℕ}
    (hk : ¬ (0 < k ∧ (p - 1) ∣ k)) :
    (∑ l ∈ Finset.range p, (l : ℤ) ^ k) ≡ 0 [ZMOD (p : ℤ)] := by
  have hfact : Fact p.Prime := ⟨hp⟩
  rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ZMod.natCast_self]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hndvd : ¬ (p - 1) ∣ k := fun hd => hk ⟨hkpos, hd⟩
    have hp0 : 0 < p := hp.pos
    have hsplit : ∑ l ∈ Finset.range p, (l : ZMod p) ^ k =
        (0 : ZMod p) ^ k + ∑ l ∈ Finset.Ico 1 p, (l : ZMod p) ^ k := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp0, Nat.cast_zero]
    rw [hsplit, zero_pow hk0, zero_add]
    have hbij : ∑ l ∈ Finset.Ico 1 p, (l : ZMod p) ^ k = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k := by
      refine Finset.sum_bij'
        (fun v hv => Units.mk0 (v : ZMod p) (mt (ZMod.natCast_eq_zero_iff v p).mp (by
          rw [Finset.mem_Ico] at hv
          exact Nat.not_dvd_of_pos_of_lt hv.1 hv.2)))
        (fun u _ => (u : ZMod p).val)
        (fun _ _ => Finset.mem_univ _)
        (fun u _ => by
          rw [Finset.mem_Ico]
          exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero (u : ZMod p)).mpr (Units.ne_zero u)),
            ZMod.val_lt _⟩)
        (fun v hv => by
          rw [Finset.mem_Ico] at hv
          simp [ZMod.val_cast_of_lt hv.2])
        (fun u _ => Units.ext (ZMod.natCast_zmod_val _))
        (fun _ _ => rfl)
    rw [hbij]
    have hunits := FiniteField.sum_pow_units (ZMod p) k
    rw [ZMod.card] at hunits
    simp only [hndvd, ite_false] at hunits
    exact hunits

/-! ### Bailey's congruences modulo `p^2` -/

/-- Theorem 2.16 (`thm.bailey`) (a): for a prime `p`, `N, K ∈ ℤ`, and `i ∈ {1, ..., p - 1}`,
`\binom{Np}{Kp + i} ≡ N \binom{N - 1}{K} \binom{p}{i} [ZMOD p^2]`. -/
theorem bailey_add_modEq {p : ℕ} (hp : p.Prime) (N K : ℤ) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) :
    intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      N * intChoose (N - 1) K * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have h1 : (K * (p : ℤ) + (i : ℤ)) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) =
      N * (p : ℤ) * intChoose (N * (p : ℤ) - 1) (K * (p : ℤ) + (i : ℤ) - 1) :=
    mul_intChoose_eq (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ))
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by have := hp.pos; omega
  have hre1 : N * (p : ℤ) - 1 = (N - 1) * (p : ℤ) + ((p - 1 : ℕ) : ℤ) := by rw [hp1]; ring
  have hi1_cast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  have hre2 : K * (p : ℤ) + (i : ℤ) - 1 = K * (p : ℤ) + ((i - 1 : ℕ) : ℤ) := by
    rw [hi1_cast]; ring
  have hluc : intChoose (N * (p : ℤ) - 1) (K * (p : ℤ) + (i : ℤ) - 1) ≡
      intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ) [ZMOD (p : ℤ)] := by
    rw [hre1, hre2]
    exact intChoose_lucas_modEq hp (N - 1) K (by omega) (by omega)
  have hmul_p : (p : ℤ) * intChoose (N * (p : ℤ) - 1) (K * (p : ℤ) + (i : ℤ) - 1) ≡
      (p : ℤ) * (intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    rw [sq]
    exact hluc.mul_left'
  have h0 : (K * (p : ℤ) + (i : ℤ)) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      N * ((p : ℤ) * (intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ)))
        [ZMOD (p : ℤ) ^ 2] := by
    rw [h1, mul_assoc N (p : ℤ)]
    exact hmul_p.mul_left N
  have hmodp : (i : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      0 [ZMOD (p : ℤ)] := by
    have h0p := h0.of_dvd (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
    have hkp : (K * (p : ℤ) + (i : ℤ)) ≡ (i : ℤ) [ZMOD (p : ℤ)] := by
      rw [Int.ModEq, Int.mul_add_emod_self_right]
    have hnrhs : N * ((p : ℤ) * (intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ))) ≡
        0 [ZMOD (p : ℤ)] := by
      rw [Int.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact ((hkp.symm.mul_right _).trans h0p).trans hnrhs
  have hcop : Nat.Coprime p i :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hip)
  have hp_pos_int : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hdvd_p : (p : ℤ) ∣ intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) := by
    have hmodp' : (i : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
        (i : ℤ) * 0 [ZMOD (p : ℤ)] := by simpa using hmodp
    have hc := hmodp'.cancel_left_div_gcd hp_pos_int
    have hgcd : Int.gcd (p : ℤ) (i : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact hcop
    rw [hgcd, Nat.cast_one, Int.ediv_one, Int.modEq_zero_iff_dvd] at hc
    exact hc
  have hkp2 : (K * (p : ℤ) + (i : ℤ)) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      (i : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    rw [add_mul, mul_assoc K (p : ℤ)]
    have hd : (p : ℤ) ^ 2 ∣ K * ((p : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ))) := by
      rw [sq]
      exact dvd_mul_of_dvd_right (mul_dvd_mul_left (p : ℤ) hdvd_p) K
    have hzero := (Int.modEq_zero_iff_dvd.mpr hd).add_right
      ((i : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)))
    simpa [zero_add] using hzero
  have habs : (p : ℤ) * ((p - 1).choose (i - 1) : ℤ) = (i : ℤ) * (p.choose i : ℤ) := by
    have h := mul_intChoose_eq (p : ℤ) (i : ℤ)
    rw [intChoose_natCast, ← hp1, ← hi1_cast, intChoose_natCast] at h
    exact h.symm
  have hcomb : (i : ℤ) * intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      (i : ℤ) * (N * intChoose (N - 1) K * (p.choose i : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    have hrhs : N * ((p : ℤ) * (intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ))) =
        (i : ℤ) * (N * intChoose (N - 1) K * (p.choose i : ℤ)) := by
      calc
        N * ((p : ℤ) * (intChoose (N - 1) K * ((p - 1).choose (i - 1) : ℤ)))
          = N * intChoose (N - 1) K * ((p : ℤ) * ((p - 1).choose (i - 1) : ℤ)) := by ring
        _ = N * intChoose (N - 1) K * ((i : ℤ) * (p.choose i : ℤ)) := by rw [habs]
        _ = (i : ℤ) * (N * intChoose (N - 1) K * (p.choose i : ℤ)) := by ring
    rw [← hrhs]
    exact hkp2.symm.trans h0
  have hcop2 : Nat.Coprime (p ^ 2) i := hcop.pow_left 2
  have hfin := hcomb.cancel_left_div_gcd (by positivity)
  have hgcd2 : Int.gcd ((p : ℤ) ^ 2) (i : ℤ) = 1 := by
    rw [show (p : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) from by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop2
  rw [hgcd2, Nat.cast_one, Int.ediv_one] at hfin
  exact hfin

/-- Theorem 2.16 (`thm.bailey`) (b): for a prime `p`, `N, K ∈ ℤ`, and `i ∈ {1, ..., p - 1}`,
`\binom{Np}{Kp - i} ≡ N \binom{N - 1}{K - 1} \binom{p}{i} [ZMOD p^2]`. -/
theorem bailey_sub_modEq {p : ℕ} (hp : p.Prime) (N K : ℤ) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) :
    intChoose (N * (p : ℤ)) (K * (p : ℤ) - (i : ℤ)) ≡
      N * intChoose (N - 1) (K - 1) * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have h := bailey_add_modEq hp N (K - 1) (i := p - i) (by omega) (by omega)
  have hpi : ((p - i : ℕ) : ℤ) = (p : ℤ) - (i : ℤ) := by omega
  have hidx : (K - 1) * (p : ℤ) + ((p - i : ℕ) : ℤ) = K * (p : ℤ) - (i : ℤ) := by
    rw [hpi]; ring
  rw [hidx, Nat.choose_symm (by omega)] at h
  exact h

/-- Theorem 2.16 (`thm.bailey`) (c): for a prime `p`, `N, K ∈ ℤ`, and `i ∈ {1, ..., p - 1}`,
`\binom{Np}{Kp + i} + \binom{Np}{Kp - i} ≡ N \binom{N}{K} \binom{p}{i} [ZMOD p^2]`. -/
theorem bailey_add_add_sub_modEq {p : ℕ} (hp : p.Prime) (N K : ℤ) {i : ℕ}
    (hi1 : 1 ≤ i) (hip : i < p) :
    intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) +
        intChoose (N * (p : ℤ)) (K * (p : ℤ) - (i : ℤ)) ≡
      N * intChoose N K * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have h := (bailey_add_modEq hp N K hi1 hip).add (bailey_sub_modEq hp N K hi1 hip)
  have hid : N * intChoose (N - 1) K * (p.choose i : ℤ) +
      N * intChoose (N - 1) (K - 1) * (p.choose i : ℤ) = N * intChoose N K * (p.choose i : ℤ) := by
    rw [intChoose_eq_add N K]
    ring
  rw [hid] at h
  exact h

/-- Theorem 2.16 (`thm.bailey`): Bailey's three congruences modulo `p^2` combined. -/
theorem thm_bailey {p : ℕ} (hp : p.Prime) (N K : ℤ) {i : ℕ} (hi1 : 1 ≤ i) (hip : i < p) :
    (intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) ≡
      N * intChoose (N - 1) K * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (intChoose (N * (p : ℤ)) (K * (p : ℤ) - (i : ℤ)) ≡
      N * intChoose (N - 1) (K - 1) * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2]) ∧
    (intChoose (N * (p : ℤ)) (K * (p : ℤ) + (i : ℤ)) +
        intChoose (N * (p : ℤ)) (K * (p : ℤ) - (i : ℤ)) ≡
      N * intChoose N K * (p.choose i : ℤ) [ZMOD (p : ℤ) ^ 2]) :=
  ⟨bailey_add_modEq hp N K hi1 hip, bailey_sub_modEq hp N K hi1 hip,
    bailey_add_add_sub_modEq hp N K hi1 hip⟩

end Papers.arxiv_1712_02095
