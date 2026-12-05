module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snehal Shekatkar, Tian An Wong, "Shifts of
   the prime divisor function of Alladi and Erd\H{o}s", arXiv:1710.10875,
   https://arxiv.org/abs/1710.10875. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_10875.Defs
public import Mathlib.NumberTheory.LSeries.Dirichlet

import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
import PaperLib.NumberTheory.ArithmeticFunction.PrimeParitySum
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Basic
import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.HalaszTheorem
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Distribution of Shifted Prime Divisor Functions Modulo `q`

Formalizes Section 2 (`\label{dist}`, Theorem 2.3(a),(b) and Corollary 2.4) of Shekatkar and
Wong, *Shifts of the prime divisor function of Alladi and Erdős* (`arXiv:1710.10875v1`):

1. **Theorem 2.3(a)**: mod-2 equidistribution of $B_a(n)$ for all $a \in \mathbb{Z}$, the
   Alladi–Erdős $O(x \exp(-c_0 \sqrt{\log x}))$ parity cancellation bound for even $a$, the
   $O(x)$ bound for all $a$, and the compiled-source discrepancies in eqs. `(2.8)` and `(2.9)`.
2. **Theorem 2.3(b)**: unconditional modulo-$q$ uniform distribution of $B(n)$ and $B_a(n)$ for
   every $q \ge 1$ and $a \in \mathbb{Z}$, proved via Weyl's criterion and the
   Halász–Montgomery–Tenenbaum inequality combined with Dirichlet character orthogonality on primes
   $p \equiv 1 \pmod q$, together with Goldfeld's character reduction step when $q \mid h a$.
3. **Corollary 2.4**: ordered convergence $\sum_{n=1}^N (-1)^{B_a(n)} / n \to 0$ for even $a$
   (eq. `(2.11)`), divergence to $+\infty$ for odd $a$, and unconditional non-summability in
   $\mathbb{R}$.

## Main declarations

* `isUniformlyDistributedMod_shiftedSumPrimeFactors_two`,
  `exists_abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_of_even`,
  `abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_self`,
  `not_summable_neg_one_pow_shiftedSumPrimeFactors`,
  `abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_exp_pos`,
  `not_exists_exp_sqrt_log_bound_shiftedSumPrimeFactors_of_odd` (Theorem 2.3(a), eq. `(2.8)`).
* `LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors`,
  `LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_primeZeta`,
  `LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd`,
  `LSeries_neg_one_pow_shiftedSumPrimeFactors_ne_sub_two_primeZeta`,
  `LSeries_neg_one_pow_shiftedSumPrimeFactors_one_at_two_ne` (eq. `(2.9)` and erratum).
* `exp_shiftedSumPrimeFactors_eq_of_dvd`, `exp_shiftedSumPrimeFactors_mul_of_dvd`,
  `isUniformlyDistributedMod_sumPrimeFactors`, `isUniformlyDistributedMod_shiftedSumPrimeFactors`
  (Theorem 2.3(b) and Goldfeld character reduction).
* `tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_even`,
  `tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_odd`,
  `not_summable_neg_one_pow_shiftedSumPrimeFactors_div` (Corollary 2.4, eq. `(2.11)`).

## Source correspondence

* Theorem 2.3(a) (`AlladiErdos.tex`, lines 174–180, 186–191): parity bounds, eq. `(2.8)` errata,
  and eq. `(2.9)` Dirichlet series declarations listed above.
* Theorem 2.3(b) (`AlladiErdos.tex`, lines 182–183, 193–198):
  `exp_shiftedSumPrimeFactors_eq_of_dvd`, `exp_shiftedSumPrimeFactors_mul_of_dvd`,
  `isUniformlyDistributedMod_sumPrimeFactors`, `isUniformlyDistributedMod_shiftedSumPrimeFactors`.
* Corollary 2.4 (`AlladiErdos.tex`, lines 202–207, eq. `(2.11)`):
  `tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_even`,
  `tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_odd`,
  `not_summable_neg_one_pow_shiftedSumPrimeFactors_div`.

## Statement notes

* Theorem 2.3(a), eq. `(2.8)` (`AlladiErdos.tex:178`): the printed display
  $\sum_{n=1}^\infty (-1)^{B_a(n)} = O(x\exp(c_0(\log x)^{2/3})$ has an infinite upper limit
  (divergent since $|(-1)^{B_a(n)}|=1$, `not_summable_neg_one_pow_shiftedSumPrimeFactors`) and
  sign $+c_0$ (holds vacuously for all $a \in \mathbb{Z}$,
  `abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_exp_pos`). With $-c_0\sqrt{\log x}$, it holds
  for even $a$ and fails for every odd $a$.
* Theorem 2.3(a), eq. `(2.9)` (`AlladiErdos.tex:188-189`): for odd $a$, the paper prints
  $-2 P(s)$, omitting $(-1)^{B(p)} = (-1)^p$ in $(-1)^{B_a(p)} - (-1)^{B(p)} = -2(-1)^p$ ($-2$ at
  $p=2$, $+2$ at odd $p$). The true Dirichlet series adds $+2(P(s) - 2 \cdot 2^{-s})$
  (`LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd`), whereas $-2P(s)$ fails for all odd
  $a$ and $\sigma > 1$ (`LSeries_neg_one_pow_shiftedSumPrimeFactors_ne_sub_two_primeZeta`).
* Theorem 2.3(b) (`AlladiErdos.tex:182-183, 195`): eq. `(2.10)` checks one class
  $B(n) \equiv h \pmod q$ rather than all classes; moreover $B_a$ is uniformly distributed mod $q$
  for every $a \in \mathbb{Z}$ and $q \ge 1$ without $q \mid ha$ or $q > 2$.
-/

public section

open ArithmeticFunction hiding log
open Complex Filter Finset Real
open scoped BigOperators LSeries.notation Topology

namespace Papers.arxiv_1710_10875

/-! ### Theorem 2.3(a): Modulo 2 Distribution, Parity Bounds, and Eq. (2.8) -/

section Theorem23a

/-- For every integer shift `a : ℤ` (even or odd), `B_a` is uniformly distributed modulo `2`. -/
theorem isUniformlyDistributedMod_shiftedSumPrimeFactors_two (a : ℤ) :
    IsUniformlyDistributedMod (shiftedSumPrimeFactors a) 2 := by
  refine (isUniformlyDistributedMod_congr_prime (q := 2)
    (fun _ hn ↦ (shiftedSumPrimeFactors_of_not_prime a hn).symm)).mp ?_
  rw [isUniformlyDistributedMod_def]
  intro r
  simpa only [Int.cast_natCast, show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] using
    ArithmeticFunction.tendsto_card_sumPrimeFactors_mod_two_div r

/-- For every even shift `a : ℤ`, the Alladi–Erdős parity cancellation bound holds: there exist
`c₀, C > 0` such that `|∑_{1 ≤ n ≤ x} (-1)^{B_a(n)}| ≤ C * x * exp(-c₀ * √(log x))` for all
`x ≥ 2`. -/
theorem exists_abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_of_even {a : ℤ} (ha : Even a) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n| ≤
          C * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := by
  simpa only [shiftedSumPrimeFactors_eq_add_ite] using
    ArithmeticFunction.exists_abs_sum_neg_one_pow_add_even_prime_le ha

/-- Trivial `O(x)` parity sum bound valid for every shift `a : ℤ` and all `x ≥ 0`. -/
theorem abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_self (a : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n| ≤ x := by
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n|
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |(-1 : ℝ) ^ shiftedSumPrimeFactors a n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (⌊x⌋₊ : ℝ) := by
        have h1 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, |(-1 : ℝ) ^ shiftedSumPrimeFactors a n| = 1 :=
          fun n _ ↦ by rw [abs_zpow, abs_neg, abs_one, one_zpow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        simp
    _ ≤ x := Nat.floor_le hx

/-- Compiled-source erratum for eq. `(2.8)`: the infinite series
`∑_{n=1}^\infty (-1)^{B_a(n)}` diverges for every `a : ℤ`, since every term has absolute value
`1`. -/
theorem not_summable_neg_one_pow_shiftedSumPrimeFactors (a : ℤ) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℝ) ^ shiftedSumPrimeFactors a n) := by
  intro hsum
  have h0 : Filter.Tendsto (fun n : ℕ ↦ |(-1 : ℝ) ^ shiftedSumPrimeFactors a n|)
      Filter.atTop (nhds 0) := by
    simpa only [abs_zero] using hsum.tendsto_atTop_zero.abs
  have h1 : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 0) :=
    h0.congr fun n ↦ by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- Compiled-source erratum for eq. `(2.8)`: with the printed positive sign `+c₀ > 0`, the bound
`|∑_{1 ≤ n ≤ x} (-1)^{B_a(n)}| ≤ x * exp(c₀ * (log x)^{2/3})` holds vacuously for every
`a : ℤ` and every `x ≥ 1`. -/
theorem abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_exp_pos (a : ℤ) {c₀ x : ℝ}
    (hc₀ : 0 < c₀) (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n| ≤
      x * Real.exp (c₀ * (Real.log x) ^ (2 / 3 : ℝ)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hexp : 1 ≤ Real.exp (c₀ * (Real.log x) ^ (2 / 3 : ℝ)) :=
    Real.one_le_exp (mul_nonneg hc₀.le (Real.rpow_nonneg (Real.log_nonneg hx) _))
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n|
      ≤ x := abs_sum_neg_one_pow_shiftedSumPrimeFactors_le_self a hx0
    _ ≤ x * Real.exp (c₀ * (Real.log x) ^ (2 / 3 : ℝ)) := le_mul_of_one_le_right hx0 hexp

private lemma neg_one_zpow_shiftedSumPrimeFactors_of_odd {a : ℤ} (ha : Odd a) (n : ℕ) :
    (-1 : ℝ) ^ shiftedSumPrimeFactors a n =
      (-1 : ℝ) ^ (sumPrimeFactors n + if n.Prime then 1 else 0) := by
  rw [shiftedSumPrimeFactors_eq_add_ite, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, ite_eq_left hp, pow_add, pow_one, ha.neg_one_zpow]
  · rw [ite_eq_right hp, ite_eq_right hp, zpow_zero, add_zero, mul_one]

/-- Sharpness for odd shifts: for every `Odd a`, the Alladi–Erdős bound
`O(x * exp(-c₀ * √(log x)))` fails. -/
theorem not_exists_exp_sqrt_log_bound_shiftedSumPrimeFactors_of_odd {a : ℤ} (ha : Odd a) :
    ¬ ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      ∀ x : ℝ, 2 ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (-1 : ℝ) ^ shiftedSumPrimeFactors a n| ≤
          C * x * Real.exp (-c₀ * Real.sqrt (Real.log x)) := by
  simpa only [neg_one_zpow_shiftedSumPrimeFactors_of_odd ha] using
    ArithmeticFunction.not_exists_exp_sqrt_log_bound_prime_shift

end Theorem23a

/-! ### Eq. (2.9): Dirichlet Series Identity and Compiled-Source Erratum -/

section DirichletSeries

private noncomputable def parityBChar : ℕ → ℂ :=
  fun n ↦ if n = 0 then 0 else (-1 : ℂ) ^ sumPrimeFactors n

private noncomputable def parityBHom (s : ℂ) : ℕ →*₀ ℂ where
  toFun n := parityBChar n * (n : ℂ) ^ (-s)
  map_zero' := by simp [parityBChar]
  map_one' := by simp [parityBChar]
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm; · simp [parityBChar]
    rcases eq_or_ne n 0 with rfl | hn; · simp [parityBChar]
    simp only [parityBChar, mul_ne_zero hm hn, hm, hn, ↓reduceIte, sumPrimeFactors_mul hm hn,
      _root_.pow_add, Nat.cast_mul, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

private lemma LSeriesHasSum_parityBChar {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum parityBChar s
      (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s)) := by
  classical
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hP : LSeriesSummable parityBChar s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ by simp [parityBChar, hn]) hs
  have hsum_hom : Summable (fun n : ℕ ↦ ‖parityBHom s n‖) := by
    refine ((LSeriesSummable_one_iff.mpr hs).norm).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [parityBHom, parityBChar, hn, Complex.cpow_neg, div_eq_mul_inv]
  have htsum_eq : ∑' n : ℕ, parityBHom s n = LSeries parityBChar s := by
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [parityBHom, LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  have hprod_B : HasProd (fun p : Nat.Primes ↦ (1 - parityBHom s p)⁻¹)
      (LSeries parityBChar s) := by
    simpa only [htsum_eq] using EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum_hom
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let c₂ : ℂ := (1 - (2 : ℂ) ^ (-s)) * (1 + (2 : ℂ) ^ (-s))⁻¹
  have hprod_left := hprod_B.mul (hasProd_ite_eq p₂ c₂)
  have hprod_right := (riemannZeta_eulerProduct_hasProd (by simp; linarith : 1 < (2 * s).re)).div₀
    (riemannZeta_eulerProduct_hasProd hs) (riemannZeta_ne_zero_of_one_lt_re hs)
  have hterm_eq : ∀ p : Nat.Primes,
      (1 - parityBHom s p)⁻¹ * (if p = p₂ then c₂ else 1) =
        (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ / (1 - (p : ℂ) ^ (-s))⁻¹ := fun p ↦ by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.2.pos
    have hp_norm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
    have h1m_ne : 1 - (p : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
      have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
      rw [h1, norm_one] at hp_norm_lt; exact lt_irrefl 1 hp_norm_lt
    have h1p_ne : 1 + (p : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
      have h1 : (p : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h
      rw [h1, norm_neg, norm_one] at hp_norm_lt; exact lt_irrefl 1 hp_norm_lt
    have hsq_eq : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = ((2 : ℕ) : ℂ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have h1_diff : 1 - (p : ℂ) ^ (-(2 * s)) = (1 - (p : ℂ) ^ (-s)) * (1 + (p : ℂ) ^ (-s)) := by
      rw [hsq_eq]; ring
    by_cases hp : p = p₂
    · have hp_val : (p : ℕ) = 2 := congrArg Subtype.val hp
      have hB : parityBHom s p = (2 : ℂ) ^ (-s) := by
        simp [parityBHom, parityBChar, hp_val, sumPrimeFactors_apply_prime Nat.prime_two]
      rw [ite_eq_left hp, hB, hp_val]
      have h2m : 1 - (2 : ℂ) ^ (-s) ≠ 0 := by simpa [hp_val] using h1m_ne
      have h2p : 1 + (2 : ℂ) ^ (-s) ≠ 0 := by simpa [hp_val] using h1p_ne
      have h2_2s : 1 - (2 : ℂ) ^ (-(2 * s)) = (1 - (2 : ℂ) ^ (-s)) * (1 + (2 : ℂ) ^ (-s)) := by
        simpa [hp_val] using h1_diff
      simp only [Nat.cast_ofNat, c₂, h2_2s]
      field_simp [h2m, h2p]
    · have hp2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
      have hB : parityBHom s p = -((p : ℂ) ^ (-s)) := by
        simp [parityBHom, parityBChar, p.2.ne_zero, sumPrimeFactors_apply_prime p.2,
          (p.2.odd_of_ne_two hp2).neg_one_pow]
      rw [ite_eq_right hp, hB, sub_neg_eq_add, mul_one, h1_diff]
      field_simp [h1m_ne, h1p_ne]
  have heq : LSeries parityBChar s * c₂ = riemannZeta (2 * s) / riemannZeta s :=
    (hprod_left.congr_fun fun p ↦ (hterm_eq p).symm).unique hprod_right
  have h2norm : 1 < ‖(2 : ℂ) ^ s‖ := by
    rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos two_pos]
    exact Real.one_lt_rpow one_lt_two hs_pos
  have h2s_ne : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h2s_sub_ne : (2 : ℂ) ^ s - 1 ≠ 0 := fun h ↦ by
    rw [sub_eq_zero.mp h, norm_one] at h2norm; linarith
  have h2s_add_ne : (2 : ℂ) ^ s + 1 ≠ 0 := fun h ↦ by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at h2norm; linarith
  have hc2_eq : c₂ = ((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s + 1) := by
    dsimp only [c₂]; rw [Complex.cpow_neg]; field_simp [h2s_ne, h2s_add_ne]
  have hc2_ne : c₂ ≠ 0 := by rw [hc2_eq]; exact div_ne_zero h2s_sub_ne h2s_add_ne
  have hval : LSeries parityBChar s =
      ((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) := by
    calc LSeries parityBChar s
        = (LSeries parityBChar s * c₂) / c₂ := (mul_div_cancel_right₀ _ hc2_ne).symm
      _ = (riemannZeta (2 * s) / riemannZeta s) / (((2 : ℂ) ^ s - 1) / ((2 : ℂ) ^ s + 1)) := by
          rw [heq, hc2_eq]
      _ = ((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) := by
          field_simp [h2s_sub_ne, h2s_add_ne]
  rw [← hval]; exact hP.LSeriesHasSum

private lemma summable_primes_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ ↦ ‖LSeries.term 1 s n‖) := (LSeriesSummable_one_iff.mpr hs).norm
  refine (h1.of_norm.comp_injective Nat.Primes.coe_nat_injective).congr fun p ↦ ?_
  rw [Function.comp_apply, LSeries.term_of_ne_zero p.2.ne_zero, Pi.one_apply, one_div,
    Complex.cpow_neg]

private lemma tsum_primes_neg_one_pow_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s)) =
      -(∑' p : Nat.Primes, (p : ℂ) ^ (-s)) + 2 * (2 : ℂ) ^ (-s) := by
  classical
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let g : Nat.Primes → ℂ := fun p ↦ if p = p₂ then 2 * (2 : ℂ) ^ (-s) else 0
  have hg_has : HasSum g (2 * (2 : ℂ) ^ (-s)) := hasSum_ite_eq p₂ (2 * (2 : ℂ) ^ (-s))
  have hpt : ∀ p : Nat.Primes,
      (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s) = -((p : ℂ) ^ (-s)) + g p := fun p ↦ by
    dsimp only [g]
    by_cases hp : p = p₂
    · have hp_val : (p : ℕ) = 2 := congrArg Subtype.val hp
      rw [ite_eq_left hp, hp_val]; norm_num; ring
    · have hp2 : (p : ℕ) ≠ 2 := fun h ↦ hp (Subtype.ext h)
      rw [ite_eq_right hp, add_zero, (p.2.odd_of_ne_two hp2).neg_one_pow]; ring
  simp_rw [hpt]
  rw [Summable.tsum_add (summable_primes_cpow_neg hs).neg hg_has.summable, tsum_neg,
    hg_has.tsum_eq]

private lemma LSeriesHasSum_primeDiff (a : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ if n.Prime then ((-1 : ℂ) ^ a - 1) * (-1 : ℂ) ^ n else 0) s
      (((-1 : ℂ) ^ a - 1) * ∑' p : Nat.Primes, (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s)) := by
  have hsum_p : Summable (fun p : Nat.Primes ↦ (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s)) :=
    (summable_primes_cpow_neg hs).norm.of_norm_bounded fun p ↦ by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum : HasSum (fun p : Nat.Primes ↦
      ((-1 : ℂ) ^ a - 1) * (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s))
      (((-1 : ℂ) ^ a - 1) * ∑' p : Nat.Primes, (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s)) := by
    simpa only [mul_assoc] using hsum_p.hasSum.mul_left (((-1 : ℂ) ^ a - 1))
  rw [LSeriesHasSum, ← (Nat.Primes.coe_nat_injective.hasSum_iff ?_)]
  · refine hsum.congr_fun fun p ↦ ?_
    change LSeries.term (fun n ↦ if n.Prime then ((-1 : ℂ) ^ a - 1) * (-1 : ℂ) ^ n else 0)
      s (p : ℕ) = _
    rw [LSeries.term_of_ne_zero p.2.ne_zero, ite_eq_left p.2, Complex.cpow_neg,
      div_eq_mul_inv, mul_assoc]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hnp : ¬ n.Prime := fun hp ↦ hn ⟨⟨n, hp⟩, rfl⟩
      rw [LSeries.term_of_ne_zero hn0, ite_eq_right hnp, zero_div]

/-- Corrected eq. `(2.9)` Dirichlet series identity for `(-1)^{B_a(n)}` (`1 < Re(s)`):
$$\sum_{n=1}^\infty \frac{(-1)^{B_a(n)}}{n^s}
  = \frac{2^s + 1}{2^s - 1} \frac{\zeta(2s)}{\zeta(s)}
    + ((-1)^a - 1) \sum_{p} \frac{(-1)^p}{p^s}.$$ -/
theorem LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors (a : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ shiftedSumPrimeFactors a n) s
      (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) +
        ((-1 : ℂ) ^ a - 1) * ∑' p : Nat.Primes, (-1 : ℂ) ^ (p : ℕ) * (p : ℂ) ^ (-s)) := by
  have hadd := (LSeriesHasSum_parityBChar hs).add (LSeriesHasSum_primeDiff a hs)
  refine (LSeriesHasSum_congr s _ ?_).mp hadd
  intro n hn
  simp only [Pi.add_apply, parityBChar, ite_eq_right hn]
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, shiftedSumPrimeFactors_apply_prime a hp, sumPrimeFactors_apply_prime hp,
      zpow_add₀ (by norm_num), zpow_natCast]
    ring
  · rw [ite_eq_right hp, shiftedSumPrimeFactors_of_not_prime a hp, zpow_natCast, add_zero]

/-- Corrected eq. `(2.9)` Dirichlet series identity written in terms of the prime zeta function
$P(s) = \sum_p p^{-s}$:
$$\sum_{n=1}^\infty \frac{(-1)^{B_a(n)}}{n^s}
  = \frac{2^s + 1}{2^s - 1} \frac{\zeta(2s)}{\zeta(s)}
    + (1 - (-1)^a) (P(s) - 2 \cdot 2^{-s}).$$ -/
theorem LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_primeZeta (a : ℤ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ shiftedSumPrimeFactors a n) s
      (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) +
        (1 - (-1 : ℂ) ^ a) * ((∑' p : Nat.Primes, (p : ℂ) ^ (-s)) - 2 * (2 : ℂ) ^ (-s))) := by
  have h := LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors a hs
  rwa [tsum_primes_neg_one_pow_cpow_neg hs,
    show ((-1 : ℂ) ^ a - 1) * (-(∑' p : Nat.Primes, (p : ℂ) ^ (-s)) + 2 * (2 : ℂ) ^ (-s)) =
      (1 - (-1 : ℂ) ^ a) * ((∑' p : Nat.Primes, (p : ℂ) ^ (-s)) - 2 * (2 : ℂ) ^ (-s)) by ring]
    at h

/-- Specialization of eq. `(2.9)` to odd `a`:
$$\sum_{n=1}^\infty \frac{(-1)^{B_a(n)}}{n^s}
  = \frac{2^s + 1}{2^s - 1} \frac{\zeta(2s)}{\zeta(s)} + 2 (P(s) - 2 \cdot 2^{-s}).$$ -/
theorem LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd {a : ℤ} (ha : Odd a) {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ shiftedSumPrimeFactors a n) s
      (((2 : ℂ) ^ s + 1) / ((2 : ℂ) ^ s - 1) * (riemannZeta (2 * s) / riemannZeta s) +
        2 * ((∑' p : Nat.Primes, (p : ℂ) ^ (-s)) - 2 * (2 : ℂ) ^ (-s))) := by
  have h := LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_primeZeta a hs
  rwa [ha.neg_one_zpow, show (1 - (-1 : ℂ)) = 2 by norm_num] at h

/-- Compiled-source erratum counterexample for eq. `(2.9)`: for every odd `a : ℤ` and every real
`σ > 1`, the printed formula with `- 2 * P(σ)` is strictly false (the discrepancy is
`4 * ∑'_{p ≥ 3} p^{-σ} > 0`). -/
theorem LSeries_neg_one_pow_shiftedSumPrimeFactors_ne_sub_two_primeZeta {a : ℤ} (ha : Odd a)
    {σ : ℝ} (hσ : 1 < σ) :
    LSeries (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ shiftedSumPrimeFactors a n) (σ : ℂ) ≠
      ((2 : ℂ) ^ (σ : ℂ) + 1) / ((2 : ℂ) ^ (σ : ℂ) - 1) *
          (riemannZeta (2 * (σ : ℂ)) / riemannZeta (σ : ℂ)) -
        2 * ∑' p : Nat.Primes, (p : ℂ) ^ (-(σ : ℂ)) := by
  classical
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  have heq := (LSeriesHasSum_neg_one_pow_shiftedSumPrimeFactors_of_odd ha hre).LSeries_eq
  intro hprint
  have hdiff : (∑' p : Nat.Primes, (p : ℂ) ^ (-(σ : ℂ))) = (2 : ℂ) ^ (-(σ : ℂ)) := by
    have h4 : 4 * ((∑' p : Nat.Primes, (p : ℂ) ^ (-(σ : ℂ))) - (2 : ℂ) ^ (-(σ : ℂ))) = 0 := by
      linear_combination -(hprint.symm.trans heq)
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (by norm_num))
  have hsum_c : Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-(σ : ℂ))) :=
    summable_primes_cpow_neg hre
  have hsum_r : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) :=
    ((Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.Primes.coe_nat_injective).congr
      fun p ↦ by simp [Real.rpow_neg (Nat.cast_nonneg (p : ℕ))]
  have hre_eq : ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) = (2 : ℝ) ^ (-σ) := by
    have h0 := congrArg Complex.re hdiff
    rw [Complex.re_tsum hsum_c] at h0
    have hc_re : ∀ x : ℝ, 0 ≤ x → ((x : ℂ) ^ (-(σ : ℂ))).re = x ^ (-σ) := fun x hx ↦ by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hx (-σ), Complex.ofReal_re]
    have hl : (∑' p : Nat.Primes, ((p : ℂ) ^ (-(σ : ℂ))).re) =
        ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) :=
      tsum_congr fun p ↦ by rw [← Complex.ofReal_natCast]; exact hc_re p (Nat.cast_nonneg _)
    have hr : ((2 : ℂ) ^ (-(σ : ℂ))).re = (2 : ℝ) ^ (-σ) := by
      rw [← Complex.ofReal_ofNat]; exact hc_re 2 (by norm_num)
    rw [hl, hr] at h0; exact h0
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hpne : p₂ ≠ p₃ := fun h ↦ by have := congrArg Subtype.val h; norm_num [p₂, p₃] at this
  have h23 : (2 : ℝ) ^ (-σ) + (3 : ℝ) ^ (-σ) ≤ ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) := by
    have hle := hsum_r.sum_le_tsum {p₂, p₃} (fun p _ ↦ by positivity)
    rwa [Finset.sum_pair hpne] at hle
  have hpos : 0 < (3 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-- Concrete compiled-source erratum witness at `a = 1` and `s = 2` for eq. `(2.9)`. -/
theorem LSeries_neg_one_pow_shiftedSumPrimeFactors_one_at_two_ne :
    LSeries (fun n : ℕ ↦ if n = 0 then (0 : ℂ) else (-1 : ℂ) ^ shiftedSumPrimeFactors 1 n) 2 ≠
      ((2 : ℂ) ^ (2 : ℂ) + 1) / ((2 : ℂ) ^ (2 : ℂ) - 1) *
          (riemannZeta (2 * (2 : ℂ)) / riemannZeta 2) -
        2 * ∑' p : Nat.Primes, (p : ℂ) ^ (-(2 : ℂ)) := by
  simpa using LSeries_neg_one_pow_shiftedSumPrimeFactors_ne_sub_two_primeZeta odd_one one_lt_two

end DirichletSeries

/-! ### Theorem 2.3(b): Modulo-`q` Uniform Distribution via Halász's Theorem -/

section Theorem23b

private noncomputable def weylChar (k q : ℕ) : ArithmeticFunction ℂ where
  toFun n :=
    if n = 0 then 0
    else Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (sumPrimeFactors n : ℂ) / (q : ℂ))
  map_zero' := ite_eq_left rfl

private lemma weylChar_apply {k q n : ℕ} (hn : n ≠ 0) :
    weylChar k q n =
      Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ) * (sumPrimeFactors n : ℂ) / (q : ℂ)) :=
  ite_eq_right hn

private lemma weylChar_isCompletelyMultiplicative (k q : ℕ) :
    (weylChar k q).IsCompletelyMultiplicative := by
  refine IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} hm hn ↦ ?_⟩
  · simp [weylChar_apply one_ne_zero]
  · rw [weylChar_apply (mul_ne_zero hm hn), weylChar_apply hm, weylChar_apply hn,
      sumPrimeFactors_mul hm hn, Nat.cast_add, ← Complex.exp_add]
    congr 1; ring

private lemma norm_weylChar_of_ne_zero (k q : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ‖weylChar k q n‖ = 1 := by
  rw [weylChar_apply hn,
    show 2 * ↑Real.pi * Complex.I * (k : ℂ) * (sumPrimeFactors n : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (k : ℝ) * (sumPrimeFactors n : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_weylChar_le_one (k q n : ℕ) : ‖weylChar k q n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (norm_weylChar_of_ne_zero k q hn).le

private lemma weylChar_pow_eq_one {k q n : ℕ} (hq : 1 ≤ q) (hn : n ≠ 0) :
    weylChar k q n ^ q = 1 := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [weylChar_apply hn, ← Complex.exp_nat_mul,
    show (q : ℂ) * (2 * ↑Real.pi * Complex.I * (k : ℂ) * (sumPrimeFactors n : ℂ) / (q : ℂ)) =
      (((k * sumPrimeFactors n : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by
      push_cast; field_simp [hqC],
    Complex.exp_int_mul_two_pi_mul_I]

private lemma tendsto_mertensSecondSum_nat_atTop :
    Filter.Tendsto (fun N : ℕ ↦ EulerProduct.mertensSecondSum (N : ℝ))
      Filter.atTop Filter.atTop := by
  have hm := EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [Function.comp_def, sub_add_cancel] using hm.add_atTop hl

private lemma tendsto_sum_primesLE_zmod_one_div {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
        (1 : ℝ) / (p : ℝ))
      Filter.atTop Filter.atTop := by
  classical
  have hne : NeZero q := ⟨by omega⟩
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hid (N : ℕ) :
      (q.totient : ℂ) *
          ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℂ) / (p : ℂ) =
        ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ Nat.primesLE N, χ p / (p : ℂ) := by
    calc (q.totient : ℂ) *
          ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℂ) / (p : ℂ)
        = ∑ p ∈ Nat.primesLE N,
            (if (p : ZMod q) = 1 then (q.totient : ℂ) else 0) / (p : ℂ) := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
      _ = ∑ p ∈ Nat.primesLE N, (∑ χ : DirichletCharacter ℂ q, χ (p : ZMod q)) / (p : ℂ) :=
          Finset.sum_congr rfl fun p _ ↦ by
            rw [DirichletCharacter.sum_characters_eq ℂ (p : ZMod q)]
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ p ∈ Nat.primesLE N, χ p / (p : ℂ) := by
          simp_rw [Finset.sum_div]; exact Finset.sum_comm
  let C_bad : ℝ := ∑ p ∈ q.primeFactors, (1 : ℝ) / (p : ℝ)
  have h1_ge (N : ℕ) :
      EulerProduct.mertensSecondSum (N : ℝ) - C_bad ≤
        (∑ p ∈ Nat.primesLE N, ((1 : DirichletCharacter ℂ q) p / (p : ℂ))).re := by
    have hre_eq : (∑ p ∈ Nat.primesLE N, ((1 : DirichletCharacter ℂ q) p / (p : ℂ))).re =
        ∑ p ∈ Nat.primesLE N, if ¬ p ∣ q then (1 : ℝ) / (p : ℝ) else 0 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpr : p.Prime := (Finset.mem_filter.mp (Nat.primesLE_eq_filter_Icc_one N ▸ hp)).2
      by_cases hpq : p ∣ q
      · have hnu : ¬ IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime, hpr.coprime_iff_not_dvd]; exact not_not.mpr hpq
        rw [ite_eq_right (not_not.mpr hpq), MulChar.map_nonunit (1 : DirichletCharacter ℂ q) hnu,
          zero_div, Complex.zero_re]
      · have hu : IsUnit (p : ZMod q) :=
          (ZMod.isUnit_iff_coprime p q).mpr (hpr.coprime_iff_not_dvd.mpr hpq)
        rw [ite_eq_left hpq, MulChar.one_apply hu, one_div, ← Complex.ofReal_natCast,
          ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hre_eq, EulerProduct.mertensSecondSum_eq, Nat.floor_natCast]
    have hsplit : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE N, if ¬ p ∣ q then (1 : ℝ) / (p : ℝ) else 0) +
          ∑ p ∈ Nat.primesLE N, if p ∣ q then (1 : ℝ) / (p : ℝ) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> ring
    have hbad : (∑ p ∈ Nat.primesLE N, if p ∣ q then (1 : ℝ) / (p : ℝ) else 0) ≤ C_bad := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_filter, Nat.primesLE_eq_filter_Icc_one, Finset.mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
    linarith
  have h1_atTop :
      Filter.Tendsto (fun N : ℕ ↦ (∑ p ∈ Nat.primesLE N,
        ((1 : DirichletCharacter ℂ q) p / (p : ℂ))).re) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono h1_ge
      (tendsto_mertensSecondSum_nat_atTop.atTop_add tendsto_const_nhds)
  let ℓ : DirichletCharacter ℂ q → ℝ := fun χ ↦
    if hχ : χ = 1 then 0 else
      (DirichletCharacter.exists_tendsto_sum_primesLE_div χ hχ).choose.re
  have hrest : Filter.Tendsto (fun N : ℕ ↦
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        (∑ p ∈ Nat.primesLE N, χ p / (p : ℂ)).re)
      Filter.atTop (nhds (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), ℓ χ)) := by
    refine tendsto_finsetSum _ fun χ hχ ↦ ?_
    have hne1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
    have hcomp := Complex.continuous_re.continuousAt.tendsto.comp
      (DirichletCharacter.exists_tendsto_sum_primesLE_div χ hne1).choose_spec.1
    simpa only [Function.comp_def, ℓ, dite_eq_right hne1] using hcomp
  have htot_re : Filter.Tendsto (fun N : ℕ ↦ (q.totient : ℝ) *
      ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℝ) / (p : ℝ))
      Filter.atTop Filter.atTop := by
    refine (h1_atTop.atTop_add hrest).congr fun N ↦ ?_
    have hid_re := congrArg Complex.re (hid N)
    have hsum_cast : (∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
        (1 : ℂ) / (p : ℂ)) =
        ((∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
          (1 : ℝ) / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have hlhs_re : ((q.totient : ℂ) *
        ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℂ) / (p : ℂ)).re =
        (q.totient : ℝ) *
          ∑ p ∈ (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℝ) / (p : ℝ) := by
      rw [hsum_cast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs_re, Complex.re_sum, ← Finset.add_sum_erase _ _
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))] at hid_re
    exact hid_re.symm
  exact (Filter.Tendsto.const_mul_atTop (inv_pos.mpr htot_pos) htot_re).congr fun N ↦ by
    field_simp [htot_pos.ne']

private lemma tendsto_sum_primesInRange_zmod_one_div {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto
      (fun y : ℝ ↦
        ∑ p ∈ (Pretentious.primesInRange 0 y).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
          (1 : ℝ) / (p : ℝ))
      Filter.atTop Filter.atTop := by
  have hfl : Filter.Tendsto (fun y : ℝ ↦ ⌊y⌋₊) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N ↦
      (Filter.eventually_ge_atTop (N : ℝ)).mono fun _ hy ↦ Nat.le_floor hy
  refine ((tendsto_sum_primesLE_zmod_one_div hq).comp hfl).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with y hy
  simp only [Function.comp_apply, Pretentious.primesInRange_zero_eq_filter_Icc hy,
    Nat.primesLE_eq_filter_Icc_one]

private lemma distanceSq_one_archTwist_mul_le_sq_mul (k q : ℕ) (hq : 1 ≤ q) (t x : ℝ) :
    Pretentious.distanceSq (fun _ ↦ 1) (Pretentious.archTwist ((q : ℝ) * t)) x ≤
      (q : ℝ) ^ 2 * Pretentious.distanceSq (weylChar k q) (Pretentious.archTwist t) x := by
  let g : ℕ → ℂ := fun n ↦ weylChar k q n * starRingEnd ℂ (Pretentious.archTwist t n)
  have hg_norm : ∀ p ∈ Pretentious.primesInRange 0 x, ‖g p‖ ≤ 1 := fun p _ ↦ by
    dsimp only [g]; rw [norm_mul, Complex.norm_conj]
    exact (mul_le_mul (norm_weylChar_le_one k q p) (Pretentious.norm_archTwist_le_one t p)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hpow : Pretentious.distance (fun _ ↦ 1) (fun n ↦ g n ^ q) x =
      Pretentious.distance (fun _ ↦ 1) (Pretentious.archTwist ((q : ℝ) * t)) x := by
    rw [Pretentious.distance_def, Pretentious.distance_def, Pretentious.distanceOn_def,
      Pretentious.distanceOn_def]
    congr 1; rw [Pretentious.distanceSqOn_def, Pretentious.distanceSqOn_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp0 : p ≠ 0 := (Pretentious.mem_primesInRange.mp hp).1.ne_zero
    have hpow_g : g p ^ q = starRingEnd ℂ (Pretentious.archTwist ((q : ℝ) * t) p) := by
      dsimp only [g]
      rw [mul_pow, weylChar_pow_eq_one hq hp0, one_mul, Pretentious.star_archTwist,
        Pretentious.star_archTwist, Pretentious.archTwist_apply_of_ne_zero _ hp0,
        Pretentious.archTwist_apply_of_ne_zero _ hp0, ← Complex.cpow_nat_mul (p : ℂ) q]
      congr 1; push_cast; ring
    rw [hpow_g, Complex.conj_conj]; simp only [one_mul, Complex.conj_re]
  have hleft : Pretentious.distance (fun _ ↦ 1) g x =
      Pretentious.distance (weylChar k q) (Pretentious.archTwist t) x := by
    rw [Pretentious.distance_def, Pretentious.distance_def, Pretentious.distanceOn_def,
      Pretentious.distanceOn_def]
    congr 1; rw [Pretentious.distanceSqOn_def, Pretentious.distanceSqOn_def]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [g]; rw [one_mul, Complex.conj_re]
  have hdist := Pretentious.distance_one_pow_le hg_norm q
  rw [hpow, hleft] at hdist
  have hsq := pow_le_pow_left₀ (Pretentious.distance_nonneg _ _ _) hdist 2
  rwa [Pretentious.distance_def, Pretentious.sq_distanceOn (fun _ _ ↦ by simp)
      (fun p _ ↦ Pretentious.norm_archTwist_le_one _ p), ← Pretentious.distanceSq_def,
    mul_pow, Pretentious.distance_def, Pretentious.sq_distanceOn
      (fun p _ ↦ norm_weylChar_le_one k q p) (fun p _ ↦ Pretentious.norm_archTwist_le_one _ p),
    ← Pretentious.distanceSq_def] at hsq

private lemma weylChar_one_sub_re_ge_of_small_t {q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkq : k < q)
    {p : ℕ} (hp : p.Prime) (hpz : (p : ZMod q) = 1) {t : ℝ}
    (ht : |t * Real.log (p : ℝ)| ≤ (1 - Real.cos (2 * Real.pi / q)) / 2) :
    (1 - Real.cos (2 * Real.pi / q)) / 2 ≤
      1 - (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t p)).re := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p : ℤ) - 1) q).mp (by simp [hpz])
  have hkp : (p : ℂ) = 1 + (q : ℂ) * (m : ℂ) := by
    have : (p : ℤ) = 1 + (q : ℤ) * m := by linarith
    exact_mod_cast this
  have hweyl_eq : weylChar k q p =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [weylChar_apply hp.ne_zero, sumPrimeFactors_apply_prime hp, hkp]
    have hsplit : 2 * ↑Real.pi * Complex.I * (k : ℂ) * (1 + (q : ℂ) * (m : ℂ)) / (q : ℂ) =
        (((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) +
          (((k : ℤ) * m : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
      push_cast; field_simp [hqC]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have harch_eq : starRingEnd ℂ (Pretentious.archTwist t p) =
      Complex.exp (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    rw [Pretentious.star_archTwist, Pretentious.archTwist_apply_of_ne_zero _ hp.ne_zero,
      Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    congr 1; push_cast; ring
  have hprod_re : (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t p)).re =
      Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ) - t * Real.log (p : ℝ)) := by
    rw [hweyl_eq, harch_eq, ← Complex.exp_add,
      show (((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) +
        (((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (k : ℝ) / (q : ℝ) - t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hcos_le : Real.cos (2 * Real.pi * (k : ℝ) / (q : ℝ)) ≤
      Real.cos (2 * Real.pi / (q : ℝ)) := by
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk_le : (k : ℝ) ≤ (q : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hkq
      linarith
    have hlo : 2 * Real.pi / (q : ℝ) ≤ 2 * Real.pi * (k : ℝ) / (q : ℝ) := by
      rw [show 2 * Real.pi / (q : ℝ) = 2 * Real.pi * 1 / (q : ℝ) by ring]; gcongr
    have hhi : 2 * Real.pi * (k : ℝ) / (q : ℝ) ≤ 2 * Real.pi - 2 * Real.pi / (q : ℝ) := by
      rw [show 2 * Real.pi - 2 * Real.pi / (q : ℝ) = 2 * Real.pi * ((q : ℝ) - 1) / (q : ℝ) by
        field_simp [hq0]]; gcongr
    have h2pi_le : 2 * Real.pi / (q : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    rcases le_or_gt (2 * Real.pi * (k : ℝ) / (q : ℝ)) Real.pi with hle | hgt
    · exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h2pi_le⟩ ⟨by positivity, hle⟩ hlo
    · rw [← Real.cos_two_pi_sub (2 * Real.pi * (k : ℝ) / (q : ℝ))]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, h2pi_le⟩
        ⟨by linarith [hhi, show (0 : ℝ) ≤ 2 * Real.pi / (q : ℝ) by positivity], by linarith [hgt]⟩
        (by linarith [hhi])
  have hmvt := Real.abs_cos_sub_cos_le (2 * Real.pi * (k : ℝ) / (q : ℝ) - t * Real.log (p : ℝ))
    (2 * Real.pi * (k : ℝ) / (q : ℝ))
  rw [show 2 * Real.pi * (k : ℝ) / (q : ℝ) - t * Real.log (p : ℝ) -
    2 * Real.pi * (k : ℝ) / (q : ℝ) = -(t * Real.log (p : ℝ)) by ring, abs_neg] at hmvt
  rw [hprod_re]; linarith [(abs_le.mp hmvt).2]

private lemma tendsto_distanceSq_weylChar_atTop {q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k)
    (hkq : k < q) {T : ℝ} (hT : 0 ≤ T) :
    Filter.Tendsto
      (fun x : ℝ ↦ sInf ((fun t : ℝ ↦ Pretentious.distanceSq (weylChar k q)
        (Pretentious.archTwist t) x) '' Set.Icc (-T) T))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M₀
  obtain ⟨C₁, _, harch⟩ := Pretentious.exists_abs_distanceSq_one_archTwist_sub_log_le
    (T := (q : ℝ) * T) (mul_nonneg (Nat.cast_nonneg q) hT)
  have hlog_atTop : Filter.Tendsto (fun x : ℝ ↦
      (Real.log (1 + (q : ℝ) * (Real.log x) ^ (1 / 2 : ℝ)) - C₁) / (q : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add_atTop (((tendsto_rpow_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop).const_mul_atTop hq_pos)
    exact (((Real.tendsto_log_atTop.comp h1).atTop_add tendsto_const_nhds).atTop_div_const
      (sq_pos_of_pos hq_pos))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (hlog_atTop.eventually_ge_atTop M₀)
  have hcos_pos : 0 < 1 - Real.cos (2 * Real.pi / (q : ℝ)) := by
    have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpi_le : 2 * Real.pi / (q : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [Real.pi_pos]
    have hpi_pos : 0 < 2 * Real.pi / (q : ℝ) := by positivity
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpi_pos.le, hpi_le⟩ hpi_pos
    rw [Real.cos_zero] at hlt; linarith
  set delta_q : ℝ := (1 - Real.cos (2 * Real.pi / (q : ℝ))) / 2
  have hdelta_pos : 0 < delta_q := by positivity
  have hsmall_t_lim : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (-(1 / 4 : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp (hsmall_t_lim.eventually (ge_mem_nhds hdelta_pos))
  have hy_lim : Filter.Tendsto (fun x : ℝ ↦ Real.exp ((Real.log x) ^ (1 / 4 : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop)
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp
    (((tendsto_sum_primesInRange_zmod_one_div (by omega : 1 ≤ q)).comp
      hy_lim).const_mul_atTop hdelta_pos) M₀)
  refine Filter.eventually_atTop.2 ⟨max (max 3 X₁) (max X₂ X₃), fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx1 : X₁ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx3' : X₃ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨t₀, ht₀, hmin⟩ := Pretentious.exists_isMinOn_distanceSq_archTwist (weylChar k q) x hT
  rw [Pretentious.sInf_distanceSq_archTwist_eq_of_isMinOn ht₀ hmin]
  have hlogx_gt1 : 1 < Real.log x := by
    have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (this.trans_le hx3)
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  by_cases hbig : (Real.log x) ^ (-(1 / 2 : ℝ)) ≤ |t₀|
  · have htq : |(q : ℝ) * t₀| ≤ (q : ℝ) * T := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ht₀) (Nat.cast_nonneg q)
    have hrep := (abs_le.mp (harch htq hx3)).1
    have hlog_mul : Real.log (1 + (q : ℝ) * (Real.log x) ^ (1 / 2 : ℝ)) ≤
        Real.log (1 + |(q : ℝ) * t₀| * Real.log x) := by
      refine Real.log_le_log (by positivity) ?_
      have hrpow_eq : (Real.log x) ^ (-(1 / 2 : ℝ)) * Real.log x = (Real.log x) ^ (1 / 2 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hlogx_pos]; norm_num
      have hqt : (q : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) ≤ |(q : ℝ) * t₀| * Real.log x := by
        rw [← hrpow_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg q), mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hbig hlogx_pos.le) (Nat.cast_nonneg q)
      linarith
    have hdist_le := distanceSq_one_archTwist_mul_le_sq_mul k q (by omega) t₀ x
    have hq_sq_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    calc M₀ ≤ (Real.log (1 + (q : ℝ) * (Real.log x) ^ (1 / 2 : ℝ)) - C₁) / (q : ℝ) ^ 2 := hX₁ x hx1
      _ ≤ Pretentious.distanceSq (fun _ ↦ 1) (Pretentious.archTwist ((q : ℝ) * t₀)) x /
            (q : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) hq_sq_pos.le
      _ ≤ Pretentious.distanceSq (weylChar k q) (Pretentious.archTwist t₀) x :=
          (div_le_iff₀ hq_sq_pos).mpr (by linarith)
  · push Not at hbig
    set y : ℝ := Real.exp ((Real.log x) ^ (1 / 4 : ℝ))
    have hyx : y ≤ x := by
      have hrpow_le : (Real.log x) ^ (1 / 4 : ℝ) ≤ Real.log x := by
        conv_rhs => rw [← Real.rpow_one (Real.log x)]
        exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by norm_num)
      exact (Real.exp_le_exp.mpr hrpow_le).trans_eq (Real.exp_log (by linarith))
    have hsub : (Pretentious.primesInRange 0 y).filter (fun p : ℕ ↦ (p : ZMod q) = 1) ⊆
        Pretentious.primesInRange 0 x :=
      (Finset.filter_subset _ _).trans (Pretentious.primesInRange_subset_primesInRange le_rfl hyx)
    have hterm_nn : ∀ p ∈ Pretentious.primesInRange 0 x,
        0 ≤ (1 - (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t₀ p)).re) / (p : ℝ) := by
      intro p _
      have hre_le : (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t₀ p)).re ≤ 1 :=
        (Complex.re_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_mul (norm_weylChar_le_one k q p) (Pretentious.norm_archTwist_le_one t₀ p)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
      exact div_nonneg (sub_nonneg.mpr hre_le) (Nat.cast_nonneg p)
    have hterm_ge : ∀ p ∈ (Pretentious.primesInRange 0 y).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
        delta_q / (p : ℝ) ≤
          (1 - (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t₀ p)).re) / (p : ℝ) := by
      intro p hp; rw [Finset.mem_filter, Pretentious.mem_primesInRange] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.1.pos
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.1.1.one_lt.le)
      have hlogp_le : Real.log (p : ℝ) ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
        simpa [y] using Real.log_le_log hp_pos hp.1.2.2
      have hmul_le : |t₀ * Real.log (p : ℝ)| ≤ delta_q := by
        rw [abs_mul, abs_of_nonneg hlogp_nn]
        calc |t₀| * Real.log (p : ℝ)
            ≤ (Real.log x) ^ (-(1 / 2 : ℝ)) * (Real.log x) ^ (1 / 4 : ℝ) :=
              mul_le_mul hbig.le hlogp_le hlogp_nn (by positivity)
          _ = (Real.log x) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hlogx_pos]; norm_num
          _ ≤ delta_q := hX₂ x hx2
      exact div_le_div_of_nonneg_right
        (weylChar_one_sub_re_ge_of_small_t hq hk1 hkq hp.1.1 hp.2 hmul_le) hp_pos.le
    calc M₀ ≤ delta_q * ∑ p ∈ (Pretentious.primesInRange 0 y).filter
            (fun p : ℕ ↦ (p : ZMod q) = 1), (1 : ℝ) / (p : ℝ) := hX₃ x hx3'
      _ = ∑ p ∈ (Pretentious.primesInRange 0 y).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
            delta_q / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ ∑ p ∈ (Pretentious.primesInRange 0 y).filter (fun p : ℕ ↦ (p : ZMod q) = 1),
            (1 - (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t₀ p)).re) / (p : ℝ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ p ∈ Pretentious.primesInRange 0 x,
            (1 - (weylChar k q p * starRingEnd ℂ (Pretentious.archTwist t₀ p)).re) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ hterm_nn p hp
      _ = Pretentious.distanceSq (weylChar k q) (Pretentious.archTwist t₀) x := by
          rw [Pretentious.distanceSq_def, Pretentious.distanceSqOn_def]

private lemma tendsto_sum_weylChar_div {q k : ℕ} (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkq : k < q) :
    Filter.Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, weylChar k q n) / (x : ℂ))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC, hHMT⟩ := Pretentious.exists_halasz_montgomery_tenenbaum_sInf
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  set T : ℝ := max 1 (3 * C / ε)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  have hCT : C * (1 / T) ≤ ε / 3 := by
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hT_pos]
    linarith [(div_le_iff₀ hε).mp (le_max_right 1 (3 * C / ε))]
  have hexp_lim : Filter.Tendsto (fun u : ℝ ↦ (1 + u) * Real.exp (-u))
      Filter.atTop (nhds 0) := by
    have hpow' : Filter.Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by simp only [pow_one]
    have h1 : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-u)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa only [zero_add] using (h1.add hpow').congr fun u ↦ by ring
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    (hexp_lim.eventually (gt_mem_nhds (div_pos (div_pos hε three_pos) hC)))
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_distanceSq_weylChar_atTop hq hk1 hkq hT0).eventually_ge_atTop (max 0 M₀))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    (((isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop).eventually
      (gt_mem_nhds (div_pos (div_pos hε three_pos) hC)))
  refine ⟨max 3 (max X₁ X₂), fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  have hbound := hHMT (weylChar_isCompletelyMultiplicative k q) (norm_weylChar_le_one k q) hx3 hT1
  set M : ℝ := sInf ((fun t : ℝ ↦ Pretentious.distanceSq (weylChar k q)
    (Pretentious.archTwist t) x) '' Set.Icc (-T) T)
  have hM_val : C * ((1 + M) * Real.exp (-M)) < ε / 3 := by
    calc C * ((1 + M) * Real.exp (-M)) < C * (ε / 3 / C) :=
          mul_lt_mul_of_pos_left (hM₀ M ((le_max_right _ _).trans (hX₁ x hx1))) hC
      _ = ε / 3 := by field_simp [hC.ne']
  have hlog_val : C * (Real.log (Real.log x) / Real.log x) < ε / 3 := by
    calc C * (Real.log (Real.log x) / Real.log x) < C * (ε / 3 / C) :=
          mul_lt_mul_of_pos_left (hX₂ x hx2) hC
      _ = ε / 3 := by field_simp [hC.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div, Complex.norm_real,
    Real.norm_of_nonneg hx0.le]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, weylChar k q n‖ / x
      ≤ C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log x) / Real.log x) := hbound
    _ = C * ((1 + M) * Real.exp (-M)) + C * (1 / T) +
          C * (Real.log (Real.log x) / Real.log x) := by ring
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Unconditional modulo-`q` uniform distribution of the unshifted prime divisor sum `B(n)` for
every modulus `q ≥ 1` (`100%` under standard Lean axioms, via Weyl's criterion and Halász's
theorem). -/
theorem isUniformlyDistributedMod_sumPrimeFactors {q : ℕ} (hq : 1 ≤ q) :
    IsUniformlyDistributedMod (fun n ↦ (sumPrimeFactors n : ℤ)) q := by
  refine isUniformlyDistributedMod_of_weyl hq fun k hk1 hkq ↦ ?_
  refine (tendsto_sum_weylChar_div (by omega) hk1 hkq).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [weylChar_apply (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1)]; simp

/-- Unconditional modulo-`q` uniform distribution of the shifted prime divisor function `B_a(n)`
for every shift `a : ℤ` and every modulus `q ≥ 1` (`100%` under standard Lean axioms). -/
theorem isUniformlyDistributedMod_shiftedSumPrimeFactors (a : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    IsUniformlyDistributedMod (shiftedSumPrimeFactors a) q :=
  (isUniformlyDistributedMod_congr_prime (q := q)
    (fun _ hn ↦ (shiftedSumPrimeFactors_of_not_prime a hn).symm)).mp
    (isUniformlyDistributedMod_sumPrimeFactors hq)

/-- Goldfeld character reduction (`AlladiErdos.tex`, line 193): whenever `q ≠ 0` divides `h * a`,
the character `n ↦ exp (2 * π * i * h * B_a(n) / q)` equals
`n ↦ exp (2 * π * i * h * B(n) / q)`. -/
theorem exp_shiftedSumPrimeFactors_eq_of_dvd {q h a : ℤ} (hq : q ≠ 0) (hdvd : q ∣ h * a) (n : ℕ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (h : ℂ) * (shiftedSumPrimeFactors a n : ℂ) /
        (q : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (h : ℂ) * (sumPrimeFactors n : ℂ) / (q : ℂ)) := by
  by_cases hp : n.Prime
  · obtain ⟨k, hk⟩ := hdvd
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    rw [shiftedSumPrimeFactors_apply_prime a hp, sumPrimeFactors_apply_prime hp]
    have hsplit : 2 * ↑Real.pi * Complex.I * (h : ℂ) * (((n : ℤ) + a : ℤ) : ℂ) / (q : ℂ) =
        2 * ↑Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (q : ℂ) +
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have hha : (h : ℂ) * (a : ℂ) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
      push_cast
      calc 2 * ↑Real.pi * Complex.I * (h : ℂ) * ((n : ℂ) + (a : ℂ)) / (q : ℂ)
          = (2 * ↑Real.pi * Complex.I * (h : ℂ) * (n : ℂ) +
              2 * ↑Real.pi * Complex.I * ((h : ℂ) * (a : ℂ))) / (q : ℂ) := by ring
        _ = (2 * ↑Real.pi * Complex.I * (h : ℂ) * (n : ℂ) +
              2 * ↑Real.pi * Complex.I * ((q : ℂ) * (k : ℂ))) / (q : ℂ) := by rw [hha]
        _ = 2 * ↑Real.pi * Complex.I * (h : ℂ) * (n : ℂ) / (q : ℂ) +
              (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp [hqC]
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [shiftedSumPrimeFactors_of_not_prime a hp]; push_cast; rfl

/-- Under `q ∣ h * a` (`q ≠ 0`), the character `n ↦ exp (2 * π * i * h * B_a(n) / q)` is
completely multiplicative on positive integers `m, n ≠ 0` (`AlladiErdos.tex`, line 193). -/
theorem exp_shiftedSumPrimeFactors_mul_of_dvd {q h a : ℤ} (hq : q ≠ 0) (hdvd : q ∣ h * a)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (h : ℂ) *
        (shiftedSumPrimeFactors a (m * n) : ℂ) / (q : ℂ)) =
      Complex.exp (2 * ↑Real.pi * Complex.I * (h : ℂ) *
          (shiftedSumPrimeFactors a m : ℂ) / (q : ℂ)) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (h : ℂ) *
          (shiftedSumPrimeFactors a n : ℂ) / (q : ℂ)) := by
  rw [exp_shiftedSumPrimeFactors_eq_of_dvd hq hdvd (m * n),
    exp_shiftedSumPrimeFactors_eq_of_dvd hq hdvd m,
    exp_shiftedSumPrimeFactors_eq_of_dvd hq hdvd n,
    sumPrimeFactors_mul hm hn, Nat.cast_add, ← Complex.exp_add]
  congr 1; ring

end Theorem23b

/-! ### Corollary 2.4 (Eq. (2.11)): Ordered Harmonic Series $\sum_{n=1}^N (-1)^{B_a(n)} / n$ -/

section Corollary24

private lemma neg_one_zpow_shiftedSumPrimeFactors_of_even {a : ℤ} (ha : Even a) (n : ℕ) :
    (-1 : ℝ) ^ shiftedSumPrimeFactors a n = (-1 : ℝ) ^ sumPrimeFactors n := by
  rw [shiftedSumPrimeFactors_eq_add_ite, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
  have hev : Even (if n.Prime then a else 0) := by
    split_ifs
    · exact ha
    · exact Even.zero
  rw [hev.neg_one_zpow, mul_one]

/-- **Corollary 2.4** (`eq. (2.11)`): for every even integer `a : ℤ`, the ordered harmonic series
$\sum_{n=1}^N (-1)^{B_a(n)} / n$ converges to `0` (`100%` under standard Lean axioms). -/
theorem tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_even {a : ℤ} (ha : Even a) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ shiftedSumPrimeFactors a n / (n : ℝ))
      Filter.atTop (nhds 0) := by
  simpa only [neg_one_zpow_shiftedSumPrimeFactors_of_even ha] using
    ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_sumPrimeFactors_div

/-- Odd-shift complement to Corollary 2.4 (`eq. (2.11)`): for every odd integer `a : ℤ`, the
ordered harmonic series $\sum_{n=1}^N (-1)^{B_a(n)} / n$ diverges to `+∞` (`100%` under standard
Lean axioms). -/
theorem tendsto_sum_Icc_neg_one_pow_shiftedSumPrimeFactors_div_of_odd {a : ℤ} (ha : Odd a) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ shiftedSumPrimeFactors a n / (n : ℝ))
      Filter.atTop Filter.atTop := by
  simpa only [neg_one_zpow_shiftedSumPrimeFactors_of_odd ha] using
    ArithmeticFunction.tendsto_sum_Icc_neg_one_pow_add_one_prime_atTop

/-- The Dirichlet series `∑_{n ≥ 1} (-1)^{B_a(n)} / n` in Corollary 2.4 (`eq. (2.11)`) converges
only conditionally (as an ordered partial-sum limit), never unconditionally in `ℝ`. -/
theorem not_summable_neg_one_pow_shiftedSumPrimeFactors_div (a : ℤ) :
    ¬ Summable (fun n : ℕ ↦ (-1 : ℝ) ^ shiftedSumPrimeFactors a n / (n : ℝ)) := by
  intro hsum
  have hnorm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    refine hsum.norm.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [Real.norm_eq_abs, abs_div, abs_zpow, abs_neg, abs_one, one_zpow,
        abs_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  exact Real.not_summable_one_div_natCast hnorm

end Corollary24

end Papers.arxiv_1710_10875
