module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "On binomial coefficients
   modulo squares of primes", arXiv:1712.02095 (v2), https://arxiv.org/abs/1712.02095. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basic Binomial Identities, Power Series, and the Legendre Symbol mod 3

This module formalizes the foundational definitions and binomial identities from Sections 1 and
2.1–2.2 of Darij Grinberg's *"On binomial coefficients modulo squares of primes"*
(`arXiv:1712.02095v2`, *Integers* 19 (2019), #A14).

## Main declarations

* `Papers.arxiv_1712_02095.intChoose`: integer-valued binomial coefficient `\binom{m}{n}` for
  `m, n : ℤ`, extending `Ring.choose` by `0` for `n < 0` (Definitions 1.1–1.2: `def.binom`,
  `def.binom.negative`).
* `Papers.arxiv_1712_02095.ratBinom`, `ratCast_intChoose_eq_ratBinom`, `ratBinom_mem_int`: the
  rational falling-factorial formula and its integrality (Definitions 1.1–1.2, Proposition 1.3
  `prop.binom.int`).
* `Papers.arxiv_1712_02095.oneAddXUnit`, `powerSeriesIntCoeff_oneAddXUnit_zpow`: formal power
  series `(1 + X)^n` in `ℤ⟦X⟧` for all `n : ℤ` (Proposition 1.4 `prop.binom.newton`).
* `Papers.arxiv_1712_02095.eta`, `eta_eq_ite`: the Legendre symbol `(p / 3)` (Definition 1.7).
* `Papers.arxiv_1712_02095.intChoose_upper_neg`, `intChoose_eq_add`, `intChoose_add_eq`,
  `mul_intChoose_eq`, `sum_intChoose_add_mul_choose`, `intChoose_add_natCast_eq`,
  `intChoose_add_two_mul_eq`, `intChoose_mul_add_two_mul`, `sum_choose_mul_choose_two_mul`:
  basic identities and Vandermonde convolution consequences (Propositions 2.1–2.7 and 2.9,
  Corollaries 2.11–2.12, and Lemmas 2.13–2.15).

## Source correspondence

Compiled source `azbincong.tex` (`arXiv:1712.02095v2`, under `\excludecomment{verlong}`),
Sections 1.1, 1.3, 2.1, and 2.2.
-/

@[expose] public section

namespace Papers.arxiv_1712_02095

open Finset Polynomial

/-! ### Integer binomial coefficients and integrality -/

/-- Definitions 1.1–1.2 (`def.binom`, `def.binom.negative`): the binomial coefficient
`\binom{m}{n}` for integers `m, n : ℤ`, extending `Ring.choose` on `ℤ` by `0` when `n < 0`. -/
def intChoose (m n : ℤ) : ℤ :=
  match n with
  | Int.ofNat k => Ring.choose m k
  | Int.negSucc _ => 0

@[simp]
theorem intChoose_ofNat (m : ℤ) (k : ℕ) : intChoose m (k : ℤ) = Ring.choose m k := rfl

@[simp]
theorem intChoose_negSucc (m : ℤ) (k : ℕ) : intChoose m (Int.negSucc k) = 0 := rfl

@[simp]
theorem intChoose_neg (m : ℤ) {n : ℤ} (hn : n < 0) : intChoose m n = 0 := by
  cases n with
  | ofNat k => exact False.elim (not_lt.mpr (Int.natCast_nonneg k) hn)
  | negSucc _ => rfl

theorem intChoose_natCast (m k : ℕ) : intChoose (m : ℤ) (k : ℤ) = (Nat.choose m k : ℤ) := by
  rw [intChoose_ofNat, Ring.choose_natCast]

/-- Proposition 2.1 (`prop.binom.00`): `\binom{m}{0} = 1` for every `m ∈ ℤ`. -/
@[simp]
theorem intChoose_zero_right (m : ℤ) : intChoose m 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, intChoose_ofNat, Ring.choose_zero_right]

@[simp]
theorem intChoose_one_right (m : ℤ) : intChoose m 1 = m := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, intChoose_ofNat, Ring.choose_one_right]

/-- Proposition 2.2 (`prop.binom.0`): `\binom{m}{n} = 0` for `m, n ∈ ℕ` with `m < n`. -/
theorem intChoose_ofNat_eq_zero_of_lt {m n : ℕ} (h : m < n) :
    intChoose (m : ℤ) (n : ℤ) = 0 := by
  rw [intChoose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- Proposition 2.3 (`prop.binom.symm`): `\binom{m}{n} = \binom{m}{m - n}` for `m, n ∈ ℕ` with
`n ≤ m`. -/
theorem intChoose_ofNat_symm {m n : ℕ} (h : n ≤ m) :
    intChoose (m : ℤ) (n : ℤ) = intChoose (m : ℤ) ((m - n : ℕ) : ℤ) := by
  rw [intChoose_natCast, intChoose_natCast, Nat.choose_symm h]

/-- Proposition 2.4 (`prop.binom.mm`): `\binom{m}{m} = 1` for every `m ∈ ℕ`. -/
theorem intChoose_self_ofNat (m : ℕ) : intChoose (m : ℤ) (m : ℤ) = 1 := by
  rw [intChoose_natCast, Nat.choose_self, Nat.cast_one]

/-- Definitions 1.1–1.2 (`def.binom`, `def.binom.negative`): the rational falling-factorial
definition of `\binom{m}{n}` for `m, n : ℤ`, equal to `m(m - 1)⋯(m - n + 1) / n!` when `0 ≤ n`
and `0` when `n < 0`. -/
def ratBinom (m n : ℤ) : ℚ :=
  match n with
  | Int.ofNat k => (∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ))) / (k.factorial : ℚ)
  | Int.negSucc _ => 0

theorem ratBinom_ofNat (m : ℤ) (k : ℕ) :
    ratBinom m (k : ℤ) = (∏ i ∈ Finset.range k, ((m : ℚ) - (i : ℚ))) / (k.factorial : ℚ) := rfl

theorem ratBinom_neg (m : ℤ) {n : ℤ} (hn : n < 0) : ratBinom m n = 0 := by
  cases n with
  | ofNat k => exact False.elim (not_lt.mpr (Int.natCast_nonneg k) hn)
  | negSucc _ => rfl

private theorem descPochhammer_smeval_eq_prod_range (x : ℚ) (k : ℕ) :
    (descPochhammer ℤ k).smeval x = ∏ i ∈ Finset.range k, (x - (i : ℚ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, Finset.prod_range_succ, smeval_sub, smeval_X,
      smeval_natCast, npow_one, npow_zero, nsmul_one]

theorem ratCast_intChoose_eq_ratBinom (m n : ℤ) : (intChoose m n : ℚ) = ratBinom m n := by
  cases n with
  | negSucc k => simp [ratBinom]
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, intChoose_ofNat, ratBinom_ofNat]
    have hmap : ((Ring.choose m k : ℤ) : ℚ) = Ring.choose (m : ℚ) k := by
      simpa using Ring.map_choose (Int.castRingHom ℚ) m k
    rw [hmap, Ring.choose_eq_smul, descPochhammer_smeval_eq_prod_range, smul_eq_mul, inv_mul_eq_div]

/-- Proposition 1.3 (`prop.binom.int`): `\binom{m}{n} ∈ ℤ` for any `m, n ∈ ℤ`. -/
theorem ratBinom_mem_int (m n : ℤ) : ∃ z : ℤ, (z : ℚ) = ratBinom m n :=
  ⟨intChoose m n, ratCast_intChoose_eq_ratBinom m n⟩

/-! ### Formal power series `(1 + X)^n` in `ℤ⟦X⟧` -/

/-- The unit `1 + X` in the ring `ℤ⟦X⟧` of formal power series. -/
noncomputable def oneAddXUnit : (PowerSeries ℤ)ˣ :=
  Units.mk (1 + PowerSeries.X) (PowerSeries.invOfUnit (1 + PowerSeries.X) 1)
    (PowerSeries.mul_invOfUnit _ 1 (by simp))
    (PowerSeries.invOfUnit_mul _ 1 (by simp))

theorem oneAddXUnit_val : (oneAddXUnit : PowerSeries ℤ) = 1 + PowerSeries.X := rfl

theorem oneAddXUnit_zpow_eq_binomialSeries (n : ℤ) :
    ((oneAddXUnit ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = PowerSeries.binomialSeries ℤ n := by
  have hnat : ∀ k : ℕ,
      ((oneAddXUnit ^ (k : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        PowerSeries.binomialSeries ℤ (k : ℤ) := by
    intro k
    rw [zpow_natCast, Units.val_pow_eq_pow_val, oneAddXUnit_val,
      ← PowerSeries.binomialSeries_nat (A := ℤ) (R := ℤ) k]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hadd : PowerSeries.binomialSeries ℤ (Int.negSucc k) *
        PowerSeries.binomialSeries ℤ ((k + 1 : ℕ) : ℤ) = 1 := by
      rw [← PowerSeries.binomialSeries_add]
      have h0 : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, PowerSeries.binomialSeries_zero]
    have hpos : ((oneAddXUnit ^ ((k + 1 : ℕ) : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        PowerSeries.binomialSeries ℤ ((k + 1 : ℕ) : ℤ) := hnat (k + 1)
    have hinv : ((oneAddXUnit ^ Int.negSucc k : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        ((oneAddXUnit ^ ((k + 1 : ℕ) : ℤ) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
      rw [← Units.val_mul, ← zpow_add]
      have h0 : Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 := by omega
      rw [show Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 from h0, zpow_zero, Units.val_one]
    rw [hpos] at hinv
    have hu : IsUnit (PowerSeries.binomialSeries ℤ ((k + 1 : ℕ) : ℤ)) := by
      rw [← hpos]
      exact Units.isUnit _
    exact hu.mul_right_cancel (hinv.trans hadd.symm)

/-- The coefficient of `X^m` in a formal power series `f : ℤ⟦X⟧` for any integer `m : ℤ`, defined
to be `0` when `m < 0`. -/
noncomputable def powerSeriesIntCoeff (f : PowerSeries ℤ) (m : ℤ) : ℤ :=
  match m with
  | Int.ofNat k => PowerSeries.coeff k f
  | Int.negSucc _ => 0

@[simp]
theorem powerSeriesIntCoeff_ofNat (f : PowerSeries ℤ) (k : ℕ) :
    powerSeriesIntCoeff f (k : ℤ) = PowerSeries.coeff k f := rfl

@[simp]
theorem powerSeriesIntCoeff_neg (f : PowerSeries ℤ) {m : ℤ} (hm : m < 0) :
    powerSeriesIntCoeff f m = 0 := by
  cases m with
  | ofNat k => exact False.elim (not_lt.mpr (Int.natCast_nonneg k) hm)
  | negSucc _ => rfl

/-- Proposition 1.4 (`prop.binom.newton`): for any `n, m ∈ ℤ`, `\binom{n}{m}` is the coefficient
of `X^m` in `(1 + X)^n ∈ ℤ⟦X⟧`. -/
theorem powerSeriesIntCoeff_oneAddXUnit_zpow (n m : ℤ) :
    powerSeriesIntCoeff ((oneAddXUnit ^ n : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) m =
      intChoose n m := by
  rw [oneAddXUnit_zpow_eq_binomialSeries]
  cases m with
  | negSucc k => simp [powerSeriesIntCoeff]
  | ofNat k => simp [powerSeriesIntCoeff]

/-! ### The Legendre symbol modulo 3 -/

/-- Definition 1.7: for any integer `p`, `eta p` is the Legendre symbol `(p / 3)`. -/
def eta (p : ℤ) : ℤ :=
  @legendreSym 3 ⟨Nat.prime_three⟩ p

theorem eta_def (p : ℤ) : eta p = @legendreSym 3 ⟨Nat.prime_three⟩ p := rfl

theorem eta_eq_ite (p : ℤ) :
    eta p = if p ≡ 0 [ZMOD 3] then 0 else if p ≡ 1 [ZMOD 3] then 1 else -1 := by
  rw [eta_def, @legendreSym.mod 3 ⟨Nat.prime_three⟩ p]
  split_ifs with h0 h1
  · have hm : p % ((3 : ℕ) : ℤ) = 0 := by simpa [Int.ModEq] using h0
    rw [hm]
    exact @legendreSym.at_zero 3 ⟨Nat.prime_three⟩
  · have hm : p % ((3 : ℕ) : ℤ) = 1 := by simpa [Int.ModEq] using h1
    rw [hm]
    exact @legendreSym.at_one 3 ⟨Nat.prime_three⟩
  · have hm0 : p % ((3 : ℕ) : ℤ) ≠ 0 := by simpa [Int.ModEq] using h0
    have hm1 : p % ((3 : ℕ) : ℤ) ≠ 1 := by simpa [Int.ModEq] using h1
    have hm2 : p % ((3 : ℕ) : ℤ) = 2 := by omega
    rw [hm2]
    have h2 : ¬ IsSquare ((2 : ℤ) : ZMod 3) := by
      rintro ⟨x, hx⟩
      fin_cases x <;> revert hx <;> decide
    exact (@legendreSym.eq_neg_one_iff 3 ⟨Nat.prime_three⟩ 2).mpr h2

theorem eta_of_modEq_zero {p : ℤ} (h : p ≡ 0 [ZMOD 3]) : eta p = 0 := by
  rw [eta_eq_ite]
  split_ifs
  rfl

theorem eta_of_modEq_one {p : ℤ} (h : p ≡ 1 [ZMOD 3]) : eta p = 1 := by
  rw [eta_eq_ite]
  split_ifs with h0
  · exact absurd (h.symm.trans h0) (by decide)
  · rfl

theorem eta_of_modEq_two {p : ℤ} (h : p ≡ 2 [ZMOD 3]) : eta p = -1 := by
  rw [eta_eq_ite]
  split_ifs with h0 h1
  · exact absurd (h.symm.trans h0) (by decide)
  · exact absurd (h.symm.trans h1) (by decide)
  · rfl

theorem eta_mem (p : ℤ) : eta p ∈ ({-1, 0, 1} : Finset ℤ) := by
  rw [eta_eq_ite]
  split_ifs <;> simp

/-! ### Identities, upper negation, absorption, and Vandermonde consequences -/

/-- Proposition 2.5 (`prop.binom.upper-neg`): `\binom{m}{n} = (-1)^n \binom{n - m - 1}{n}` for
`m ∈ ℤ` and `n ∈ ℕ`. -/
theorem intChoose_upper_neg (m : ℤ) (n : ℕ) :
    intChoose m (n : ℤ) = (-1 : ℤ) ^ n * intChoose ((n : ℤ) - m - 1) (n : ℤ) := by
  rw [intChoose_ofNat, intChoose_ofNat]
  have h := Ring.choose_neg (-m) n
  rw [neg_neg] at h
  rw [h, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  congr 2
  ring

/-- Proposition 2.6 (`prop.binom.rec.neg`): `\binom{m}{n} = \binom{m - 1}{n - 1} + \binom{m - 1}{n}`
for any `m, n ∈ ℤ`. -/
theorem intChoose_eq_add (m n : ℤ) :
    intChoose m n = intChoose (m - 1) (n - 1) + intChoose (m - 1) n := by
  cases n with
  | negSucc k =>
    have hlt : Int.negSucc k - 1 < 0 := by omega
    rw [intChoose_negSucc, intChoose_neg _ hlt, intChoose_negSucc, add_zero]
  | ofNat k =>
    cases k with
    | zero =>
      rw [show Int.ofNat 0 = (0 : ℤ) from rfl, intChoose_zero_right, zero_sub,
        intChoose_neg _ (by omega), intChoose_zero_right, zero_add]
    | succ k =>
      have hsucc : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [Int.ofNat_eq_natCast, hsucc, intChoose_ofNat, intChoose_ofNat, intChoose_ofNat]
      conv_lhs => rw [show m = (m - 1) + 1 by ring]
      rw [Ring.choose_succ_succ (m - 1) k, add_comm]

/-- Proposition 2.7 (`prop.vandermonde.consequences`): Vandermonde convolution identity
`\binom{x + y}{n} = ∑_{k=0}^{n} \binom{x}{k} \binom{y}{n - k}` for `x, y ∈ ℤ` and `n ∈ ℕ`. -/
theorem intChoose_add_eq (x y : ℤ) (n : ℕ) :
    intChoose (x + y) (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), intChoose x (k : ℤ) * intChoose y ((n - k : ℕ) : ℤ) := by
  rw [intChoose_ofNat, Ring.add_choose_eq n (Commute.all x y),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose x i * Ring.choose y j)]
  rfl

/-- Proposition 2.9 (`prop.binom.absorb`): absorption identity
`k \binom{n}{k} = n \binom{n - 1}{k - 1}` for `n, k ∈ ℤ`. -/
theorem mul_intChoose_eq (n k : ℤ) :
    k * intChoose n k = n * intChoose (n - 1) (k - 1) := by
  cases k with
  | negSucc j =>
    have hlt : Int.negSucc j - 1 < 0 := by omega
    rw [intChoose_negSucc, mul_zero, intChoose_neg _ hlt, mul_zero]
  | ofNat j =>
    cases j with
    | zero =>
      rw [show Int.ofNat 0 = (0 : ℤ) from rfl, zero_mul, zero_sub, intChoose_neg _ (by omega),
        mul_zero]
    | succ j =>
      have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      rw [Int.ofNat_eq_natCast, hsub, intChoose_ofNat, intChoose_ofNat]
      apply (nsmul_right_inj (Nat.factorial_ne_zero j)).mp
      simp only [nsmul_eq_mul]
      have h1 : (j.factorial : ℤ) * Ring.choose (n - 1) j =
          (descPochhammer ℤ j).smeval (n - 1) := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      have h2 : ((j + 1).factorial : ℤ) * Ring.choose n (j + 1) =
          (descPochhammer ℤ (j + 1)).smeval n := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
      have hfac : (j.factorial : ℤ) * ((j + 1 : ℕ) : ℤ) = ((j + 1).factorial : ℤ) := by
        rw [Nat.factorial_succ, mul_comm, Nat.cast_mul]
      calc
        (j.factorial : ℤ) * (((j + 1 : ℕ) : ℤ) * Ring.choose n (j + 1))
          = ((j.factorial : ℤ) * ((j + 1 : ℕ) : ℤ)) * Ring.choose n (j + 1) := by ring
        _ = ((j + 1).factorial : ℤ) * Ring.choose n (j + 1) := by rw [hfac]
        _ = (descPochhammer ℤ (j + 1)).smeval n := h2
        _ = n * (descPochhammer ℤ j).smeval (n - 1) := by
          rw [descPochhammer_succ_left, smeval_mul, smeval_X, npow_one, smeval_comp, smeval_sub,
            smeval_X, smeval_one, npow_one, npow_zero, one_smul]
        _ = n * ((j.factorial : ℤ) * Ring.choose (n - 1) j) := by rw [h1]
        _ = (j.factorial : ℤ) * (n * Ring.choose (n - 1) j) := by ring

/-- Corollary 2.11 (`cor.vandermonde.2`):
`∑_{m=0}^{l} \binom{u}{w + m} \binom{l}{m} = \binom{u + l}{w + l}` for `u ∈ ℤ`, `l, w ∈ ℕ`. -/
theorem sum_intChoose_add_mul_choose (u : ℤ) (l w : ℕ) :
    ∑ m ∈ Finset.range (l + 1), intChoose u ((w + m : ℕ) : ℤ) * (Nat.choose l m : ℤ) =
      intChoose (u + l) ((w + l : ℕ) : ℤ) := by
  have hv := intChoose_add_eq u (l : ℤ) (w + l)
  rw [show w + l + 1 = w + (l + 1) by omega, Finset.sum_range_add] at hv
  have hzero : ∑ x ∈ Finset.range w,
      intChoose u (x : ℤ) * intChoose (l : ℤ) ((w + l - x : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_range] at hx
    have hlt : l < w + l - x := by omega
    rw [intChoose_ofNat_eq_zero_of_lt hlt, mul_zero]
  rw [hzero, zero_add] at hv
  rw [hv]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hle : m ≤ l := Nat.le_of_lt_succ hm
  have hsub : w + l - (w + m) = l - m := by omega
  rw [hsub, intChoose_natCast, Nat.choose_symm hle]

/-- Corollary 2.12 (`cor.vandermonde.1`):
`\binom{x + y}{n} = ∑_{i=0}^{y} \binom{x}{n - i} \binom{y}{i}` for `x, n ∈ ℤ` and `y ∈ ℕ`. -/
theorem intChoose_add_natCast_eq (x n : ℤ) (y : ℕ) :
    intChoose (x + (y : ℤ)) n =
      ∑ i ∈ Finset.range (y + 1), intChoose x (n - (i : ℤ)) * (Nat.choose y i : ℤ) := by
  cases n with
  | negSucc k =>
    have hneg : Int.negSucc k < 0 := Int.negSucc_lt_zero k
    rw [intChoose_neg _ hneg]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : Int.negSucc k - (i : ℤ) < 0 := by omega
    rw [intChoose_neg _ hle, zero_mul]
  | ofNat k =>
    rw [Int.ofNat_eq_natCast]
    set g := max y k
    have hgy : y ≤ g := le_max_left y k
    have hgk : k ≤ g := le_max_right y k
    have h1 : ∑ i ∈ Finset.range (g + 1), intChoose x ((k : ℤ) - i) * (Nat.choose y i : ℤ) =
        ∑ i ∈ Finset.range (y + 1), intChoose x ((k : ℤ) - i) * (Nat.choose y i : ℤ) := by
      have hg : g + 1 = (y + 1) + (g - y) := by omega
      rw [hg, Finset.sum_range_add]
      have hz : ∑ i ∈ Finset.range (g - y),
          intChoose x ((k : ℤ) - ((y + 1 + i : ℕ) : ℤ)) * (Nat.choose y (y + 1 + i) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [hz, add_zero]
    have h2 : ∑ i ∈ Finset.range (g + 1), intChoose x ((k : ℤ) - i) * (Nat.choose y i : ℤ) =
        ∑ i ∈ Finset.range (k + 1), intChoose x ((k : ℤ) - i) * (Nat.choose y i : ℤ) := by
      have hg : g + 1 = (k + 1) + (g - k) := by omega
      rw [hg, Finset.sum_range_add]
      have hz : ∑ i ∈ Finset.range (g - k),
          intChoose x ((k : ℤ) - ((k + 1 + i : ℕ) : ℤ)) * (Nat.choose y (k + 1 + i) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hlt : (k : ℤ) - ((k + 1 + i : ℕ) : ℤ) < 0 := by omega
        rw [intChoose_neg _ hlt, zero_mul]
      rw [hz, add_zero]
    rw [← h1, h2, intChoose_add_eq]
    rw [← Finset.sum_range_reflect
      (fun i => intChoose x (i : ℤ) * intChoose (y : ℤ) ((k - i : ℕ) : ℤ)) (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hik : i ≤ k := Nat.le_of_lt_succ hi
    have hsub1 : ((k - (k + 1 - 1 - i) : ℕ) : ℤ) = (i : ℤ) := by omega
    have hsub2 : ((k + 1 - 1 - i : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
    simp only [hsub1, intChoose_natCast, hsub2]

/-- Lemma 2.13 (`lem.A1a`): `\binom{u + 2l}{w + l} = \binom{u}{w}\binom{2l}{l} +
∑_{i=1}^{l} (\binom{u}{w + i} + \binom{u}{w - i}) \binom{2l}{l - i}` for `u ∈ ℤ` and
`w, l ∈ ℕ`. -/
theorem intChoose_add_two_mul_eq (u : ℤ) (w l : ℕ) :
    intChoose (u + (2 * l : ℕ)) ((w + l : ℕ) : ℤ) =
      intChoose u (w : ℤ) * ((2 * l).choose l : ℤ) +
        ∑ i ∈ Finset.Icc 1 l,
          (intChoose u ((w + i : ℕ) : ℤ) + intChoose u ((w : ℤ) - (i : ℤ))) *
            ((2 * l).choose (l - i) : ℤ) := by
  have h := intChoose_add_natCast_eq u ((w + l : ℕ) : ℤ) (2 * l)
  rw [h]
  have hsplit : ∑ i ∈ Finset.range (2 * l + 1),
      intChoose u (((w + l : ℕ) : ℤ) - (i : ℤ)) * ((2 * l).choose i : ℤ) =
      (∑ i ∈ Finset.range l,
        intChoose u (((w + l : ℕ) : ℤ) - (i : ℤ)) * ((2 * l).choose i : ℤ)) +
      intChoose u (((w + l : ℕ) : ℤ) - (l : ℤ)) * ((2 * l).choose l : ℤ) +
      ∑ i ∈ Finset.Icc (l + 1) (2 * l),
        intChoose u (((w + l : ℕ) : ℤ) - (i : ℤ)) * ((2 * l).choose i : ℤ) := by
    have hr : Finset.range (2 * l + 1) = Finset.range (l + 1) ∪ Finset.Icc (l + 1) (2 * l) := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (l + 1)) (Finset.Icc (l + 1) (2 * l)) := by
      rw [Finset.disjoint_left]; intro x hx hx2
      simp only [Finset.mem_range] at hx
      simp only [Finset.mem_Icc] at hx2
      omega
    rw [hr, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [hsplit]
  have h0 : ((w + l : ℕ) : ℤ) - (l : ℤ) = (w : ℤ) := by omega
  rw [h0]
  have hneg : ∑ i ∈ Finset.range l,
      intChoose u (((w + l : ℕ) : ℤ) - (i : ℤ)) * ((2 * l).choose i : ℤ) =
      ∑ i ∈ Finset.Icc 1 l, intChoose u ((w + i : ℕ) : ℤ) * ((2 * l).choose (l - i) : ℤ) := by
    refine Finset.sum_bij' (fun i _ => l - i) (fun j _ => l - j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro i hi; rw [Finset.mem_range] at hi; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro i hi
      rw [Finset.mem_range] at hi
      have heq1 : ((w + l : ℕ) : ℤ) - (i : ℤ) = ((w + (l - i) : ℕ) : ℤ) := by omega
      have hsym : (2 * l).choose i = (2 * l).choose (l - (l - i)) := by
        rw [Nat.sub_sub_self hi.le]
      rw [heq1, hsym]
  have hpos : ∑ i ∈ Finset.Icc (l + 1) (2 * l),
      intChoose u (((w + l : ℕ) : ℤ) - (i : ℤ)) * ((2 * l).choose i : ℤ) =
      ∑ i ∈ Finset.Icc 1 l, intChoose u ((w : ℤ) - (i : ℤ)) * ((2 * l).choose (l - i) : ℤ) := by
    refine Finset.sum_bij' (fun i _ => i - l) (fun j _ => l + j) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have heq1 : ((w + l : ℕ) : ℤ) - (i : ℤ) = (w : ℤ) - ((i - l : ℕ) : ℤ) := by omega
      have hle : i ≤ 2 * l := hi.2
      have hsub : 2 * l - i = l - (i - l) := by omega
      rw [heq1, ← Nat.choose_symm hle, hsub]
  rw [hneg, hpos]
  calc
    (∑ i ∈ Finset.Icc 1 l, intChoose u ((w + i : ℕ) : ℤ) * ((2 * l).choose (l - i) : ℤ)) +
        intChoose u (w : ℤ) * ((2 * l).choose l : ℤ) +
        ∑ i ∈ Finset.Icc 1 l, intChoose u ((w : ℤ) - (i : ℤ)) * ((2 * l).choose (l - i) : ℤ)
      = intChoose u (w : ℤ) * ((2 * l).choose l : ℤ) +
          ((∑ i ∈ Finset.Icc 1 l, intChoose u ((w + i : ℕ) : ℤ) *
            ((2 * l).choose (l - i) : ℤ)) +
            ∑ i ∈ Finset.Icc 1 l, intChoose u ((w : ℤ) - (i : ℤ)) *
              ((2 * l).choose (l - i) : ℤ)) := by
          ring
    _ = intChoose u (w : ℤ) * ((2 * l).choose l : ℤ) +
          ∑ i ∈ Finset.Icc 1 l,
            (intChoose u ((w + i : ℕ) : ℤ) + intChoose u ((w : ℤ) - (i : ℤ))) *
              ((2 * l).choose (l - i) : ℤ) := by
          rw [← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          ring

/-- Lemma 2.14 (`lem.vandermonde.3`):
`\binom{cp + 2l}{l} = ∑_{k=0}^{p-1} \binom{cp + l}{k} \binom{l}{k}` for `p ∈ ℕ`, `c ∈ ℤ`, and
`l ∈ {0, 1, ..., p - 1}`. -/
theorem intChoose_mul_add_two_mul {p : ℕ} (c : ℤ) {l : ℕ} (hl : l < p) :
    intChoose (c * (p : ℤ) + (2 * l : ℕ)) (l : ℤ) =
      ∑ k ∈ Finset.range p, intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) * (Nat.choose l k : ℤ) := by
  have h1 := intChoose_add_natCast_eq (c * (p : ℤ) + (l : ℤ)) (l : ℤ) l
  have heq : c * (p : ℤ) + (2 * l : ℕ) = c * (p : ℤ) + (l : ℤ) + (l : ℤ) := by omega
  rw [heq, h1]
  rw [← Finset.sum_range_reflect
    (fun i => intChoose (c * (p : ℤ) + (l : ℤ)) ((l : ℤ) - (i : ℤ)) * (l.choose i : ℤ)) (l + 1)]
  have hconv : ∑ i ∈ Finset.range (l + 1),
      intChoose (c * (p : ℤ) + (l : ℤ)) ((l : ℤ) - ((l + 1 - 1 - i : ℕ) : ℤ)) *
        (l.choose (l + 1 - 1 - i) : ℤ) =
      ∑ k ∈ Finset.range (l + 1),
        intChoose (c * (p : ℤ) + (l : ℤ)) (k : ℤ) * (l.choose k : ℤ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkl : k ≤ l := Nat.le_of_lt_succ hk
    have hsub1 : (l : ℤ) - ((l + 1 - 1 - k : ℕ) : ℤ) = (k : ℤ) := by omega
    have hsub2 : l + 1 - 1 - k = l - k := by omega
    rw [hsub1, hsub2, Nat.choose_symm hkl]
  rw [hconv]
  symm
  have hp : p = (l + 1) + (p - (l + 1)) := by omega
  conv_lhs => rw [hp, Finset.sum_range_add]
  have hzero : ∑ k ∈ Finset.range (p - (l + 1)),
      intChoose (c * ((l + 1 + (p - (l + 1)) : ℕ) : ℤ) + (l : ℤ)) ((l + 1 + k : ℕ) : ℤ) *
        (l.choose (l + 1 + k) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hzero, add_zero, ← hp]

/-- Lemma 2.15 (`lem.vandermonde.4`):
`∑_{i=1}^{l} \binom{p}{i} \binom{2l}{l - i} = \binom{p + 2l}{l} - \binom{2l}{l}` for
`p, l ∈ ℕ`. -/
theorem sum_choose_mul_choose_two_mul (p l : ℕ) :
    (∑ i ∈ Finset.Icc 1 l, (Nat.choose p i * Nat.choose (2 * l) (l - i) : ℤ)) =
      (Nat.choose (p + 2 * l) l : ℤ) - (Nat.choose (2 * l) l : ℤ) := by
  have hv := intChoose_add_eq (p : ℤ) ((2 * l : ℕ) : ℤ) l
  rw [show (p : ℤ) + ((2 * l : ℕ) : ℤ) = ((p + 2 * l : ℕ) : ℤ) by omega,
    intChoose_natCast, Finset.sum_range_succ'] at hv
  simp only [intChoose_natCast, Nat.sub_zero, Nat.cast_zero, intChoose_zero_right, one_mul] at hv
  have hsum : ∑ x ∈ Finset.range l,
      (p.choose (x + 1) : ℤ) * ((2 * l).choose (l - (x + 1)) : ℤ) =
      ∑ i ∈ Finset.Icc 1 l, (p.choose i * (2 * l).choose (l - i) : ℤ) := by
    refine Finset.sum_bij' (fun x _ => x + 1) (fun i _ => i - 1) ?_ ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro x _; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro x _; exact (Nat.cast_mul _ _).symm
  rw [hsum] at hv
  omega

end Papers.arxiv_1712_02095
