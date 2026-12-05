module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Savin, "Special numbers, special
   quaternions and special symbol elements", arXiv:1712.01941v1, https://arxiv.org/abs/1712.01941.
   Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.CyclicSymbolAlgebra
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.NumberTheory.SumTwoSquares

/-!
# Generalized Quaternion Algebras, Symbol Algebras, and Arithmetic Preliminaries

This module formalizes Sections 1 and 2 of Diana Savin, *Special numbers, special quaternions and
special symbol elements* (`arXiv:1712.01941v1`), under standard Lean axioms.

Section 1 recalls generalized quaternion algebras $\mathbb{H}_K(\alpha, \beta)$ over a field $K$
(including conjugation, reduced trace, reduced norm in coordinates, and the Hamilton quaternion
specialization $\mathbb{H}_{\mathbb{R}}(-1, -1)$) together with degree-$n$ cyclic symbol algebras
$\left(\frac{a, b}{K, \xi}\right)$ (`Algebra.CyclicSymbolAlgebra n a b ξ`), their generator
relations, dimension $n^2$, central simplicity, non-commutativity for $n \ge 2$, automatic
invertibility of $n$ (and in particular $3$) from a primitive $n$-th root of unity in $K$, and the
degree-$2$ isomorphism with $\mathbb{H}_K(a, b)$.

Section 2 establishes the Diophantine, Fibonacci, and quadratic-form preliminaries used to classify
split and division quaternion algebras in Section 3: infinitely many integer solutions to
$x^2 + m y^2 = z^2$, the prime-valuation characterization of integers representable as $x^2 + y^2$,
the representation $f_n = x^2 + 9 y^2$ for $n \equiv 7 \pmod{16}$, the norm anisotropy criterion for
division quaternion algebras, the split-versus-division dichotomy over fields of characteristic
different from $2$, the ternary conic splitting criterion $\alpha x_0^2 + \beta y_0^2 = z_0^2$, and
ordered-field and rational congruence criteria for division quaternion algebras.

## Main declarations

- `Papers.arxiv_1712_01941.star_eq_coords`,
  `Papers.arxiv_1712_01941.add_star_eq_two_mul_re`,
  `Papers.arxiv_1712_01941.mul_star_eq_normForm`,
  `Papers.arxiv_1712_01941.normSq_eq_coords`,
  `Papers.arxiv_1712_01941.hamilton_normForm_eq_sum_sq`: conjugation, trace, and coordinate norm
  identities on $\mathbb{H}_K(\alpha, \beta)$ and $\mathbb{H}_{\mathbb{R}}(-1, -1)$.
- `Papers.arxiv_1712_01941.quaternionAlgebra_finrank_eq`,
  `Papers.arxiv_1712_01941.quaternionAlgebra_not_comm`,
  `Papers.arxiv_1712_01941.quaternionAlgebra_isCentral_and_isSimpleRing`: dimension $4$,
  non-commutativity, and central simplicity of $\mathbb{H}_K(\alpha, \beta)$.
- `Papers.arxiv_1712_01941.isUnit_natCast_iff_not_ringChar_dvd`,
  `Papers.arxiv_1712_01941.isUnit_natCast_of_ringChar`,
  `Papers.arxiv_1712_01941.isUnit_natCast_of_isPrimitiveRoot`,
  `Papers.arxiv_1712_01941.isUnit_three_of_isPrimitiveRoot`: invertibility of $(n : K)$ from
  characteristic non-divisibility or existence of a primitive $n$-th root of unity in $K$.
- `Papers.arxiv_1712_01941.symbolAlgebra_gen_relations`,
  `Papers.arxiv_1712_01941.symbolAlgebra_finrank_eq`,
  `Papers.arxiv_1712_01941.symbolAlgebra_isCentral`,
  `Papers.arxiv_1712_01941.symbolAlgebra_isSimpleRing`,
  `Papers.arxiv_1712_01941.symbolAlgebra_not_comm`,
  `Papers.arxiv_1712_01941.symbolAlgebra_two_nonempty_algEquiv_quaternion`: Section 1 properties
  of degree-$n$ symbol algebras and their degree-$2$ specialization to quaternion algebras.
- `Papers.arxiv_1712_01941.prop_2_1_parametrization`,
  `Papers.arxiv_1712_01941.prop_2_1`,
  `Papers.arxiv_1712_01941.prop_2_1_printed_formula_counterexample`: parametrization and
  infinitude of integer solutions to $x^2 + m y^2 = z^2$.
- `Papers.arxiv_1712_01941.thm_2_2`: prime-factorization criterion for $n = x^2 + y^2$.
- `Papers.arxiv_1712_01941.prop_2_3`: representation $f_n = x^2 + 9 y^2$ when
  $n \equiv 7 \pmod{16}$.
- `Papers.arxiv_1712_01941.IsSplitQuaternion`,
  `Papers.arxiv_1712_01941.IsDivisionQuaternion`,
  `Papers.arxiv_1712_01941.isDivisionQuaternion_iff_normSq_eq_zero`,
  `Papers.arxiv_1712_01941.not_isSplitQuaternion_and_isDivisionQuaternion`,
  `Papers.arxiv_1712_01941.remark_2_4`,
  `Papers.arxiv_1712_01941.isDivisionQuaternion_iff_not_isSplitQuaternion`,
  `Papers.arxiv_1712_01941.prop_2_5`: splitting and division criteria for
  $\mathbb{H}_K(\alpha, \beta)$.
- `Papers.arxiv_1712_01941.isDivisionQuaternion_of_neg`,
  `Papers.arxiv_1712_01941.isDivisionQuaternion_real_hamilton`,
  `Papers.arxiv_1712_01941.not_isSplitQuaternion_rat_neg_one_of_mod_four_eq_three`,
  `Papers.arxiv_1712_01941.isDivisionQuaternion_rat_neg_one_of_mod_four_eq_three`: ordered-field
  and rational congruence corollaries used in Section 3.

## Source correspondence

- `main.tex` (`arXiv:1712.01941v1`), Section 1 (lines 80–110):
  `star_eq_coords`, `add_star_eq_two_mul_re`, `mul_star_eq_normForm`, `normSq_eq_coords`,
  `hamilton_normForm_eq_sum_sq`, `quaternionAlgebra_finrank_eq`, `quaternionAlgebra_not_comm`,
  `quaternionAlgebra_isCentral_and_isSimpleRing`, `isUnit_natCast_iff_not_ringChar_dvd`,
  `isUnit_natCast_of_ringChar`, `isUnit_natCast_of_isPrimitiveRoot`,
  `isUnit_three_of_isPrimitiveRoot`, `symbolAlgebra_gen_relations`, `symbolAlgebra_finrank_eq`,
  `symbolAlgebra_isCentral`, `symbolAlgebra_isSimpleRing`, `symbolAlgebra_not_comm`,
  `symbolAlgebra_two_nonempty_algEquiv_quaternion`.
- `main.tex` (`arXiv:1712.01941v1`), Section 2:
  - Proposition 2.1 (lines 132–136): `prop_2_1_parametrization`, `prop_2_1`,
    `prop_2_1_printed_formula_counterexample`.
  - Theorem 2.2 (lines 137–138): `thm_2_2`.
  - Proposition 2.3 (lines 139–140): `prop_2_3`.
  - Division and split quaternion definitions and norm criterion (lines 141–144):
    `IsSplitQuaternion`, `isSplitQuaternion_def`, `isSplitQuaternion_iff`,
    `IsDivisionQuaternion`, `isDivisionQuaternion_def`, `isDivisionQuaternion_iff`,
    `isDivisionQuaternion_iff_normSq_eq_zero`, `not_isSplitQuaternion_and_isDivisionQuaternion`.
  - Remark 2.4 (lines 145–146): `remark_2_4`, `isDivisionQuaternion_iff_not_isSplitQuaternion`.
  - Proposition 2.5 (lines 149–155): `prop_2_5`, together with consequences
    `isDivisionQuaternion_of_neg`, `isDivisionQuaternion_real_hamilton`,
    `not_isSplitQuaternion_rat_neg_one_of_mod_four_eq_three`,
    `isDivisionQuaternion_rat_neg_one_of_mod_four_eq_three`.

## Formalization notes

- In `arXiv:1712.01941v1`, Section 2, Proposition 2.1 (`main.tex`, line 135), the displayed
  parametrization for $x^2 + m y^2 = z^2$ prints $y = 2 m a b$ alongside $x = a^2 - m b^2$ and
  $z = a^2 + m b^2$. For $m = 2$ and $a = b = 1$, $(a^2 - m b^2)^2 + m (2 m a b)^2 = 33 \neq 9 =
  (a^2 + m b^2)^2$ (`prop_2_1_printed_formula_counterexample`). Replacing $y = 2 m a b$ by the
  standard parameter $y = 2 a b$ satisfies $(a^2 - m b^2)^2 + m (2 a b)^2 = (a^2 + m b^2)^2$
  identically (`prop_2_1_parametrization`), and the stated infinitude of integer solutions to
  $x^2 + m y^2 = z^2$ holds (`prop_2_1`).
-/

public section

open scoped Quaternion

namespace Papers.arxiv_1712_01941

/-! ### Section 1: Generalized quaternion algebras and cyclic symbol algebras -/

section QuaternionAlgebraIntro

private lemma two_ne_zero_of_ringChar_ne_two {K : Type*} [Field K] (hchar : ringChar K ≠ 2) :
    (2 : K) ≠ 0 := by
  intro h2
  have hdvd : ringChar K ∣ 2 := (ringChar.spec K 2).mp (by exact_mod_cast h2)
  let _ : CharP K (ringChar K) := ringChar.charP K
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · exact hchar (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one)
  · rw [h0] at hdvd
    exact absurd hdvd (by decide)

/-- In a generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$, the conjugate of
$x = x_1 + x_2 e_2 + x_3 e_3 + x_4 e_4$ is $x_1 - x_2 e_2 - x_3 e_3 - x_4 e_4$. -/
theorem star_eq_coords {K : Type*} [Field K] {α β : K} (x : ℍ[K,α,β]) :
    star x = ⟨x.re, -x.imI, -x.imJ, -x.imK⟩ := by
  ext <;> simp

/-- Reduced trace identity $x + \overline{x} = 2 x_1$ in $\mathbb{H}_K(\alpha, \beta)$. -/
theorem add_star_eq_two_mul_re {K : Type*} [Field K] {α β : K} (x : ℍ[K,α,β]) :
    x + star x = algebraMap K ℍ[K,α,β] (2 * x.re) := by
  ext <;> simp [QuaternionAlgebra.algebraMap_eq, two_mul]

/-- Reduced norm product relation $x \cdot \overline{x} = \boldsymbol{n}(x)$ in
$\mathbb{H}_K(\alpha, \beta)$. -/
theorem mul_star_eq_normForm {K : Type*} [Field K] {α β : K} (x : ℍ[K,α,β]) :
    x * star x = algebraMap K ℍ[K,α,β] (QuaternionAlgebra.normForm α 0 β x) := by
  rw [QuaternionAlgebra.self_mul_star, QuaternionAlgebra.coe_algebraMap]

/-- Explicit coordinate formula
$\boldsymbol{n}(x) = x_1^2 - \alpha x_2^2 - \beta x_3^2 + \alpha \beta x_4^2$ for the reduced norm
on $\mathbb{H}_K(\alpha, \beta)$. -/
theorem normSq_eq_coords {K : Type*} [Field K] {α β : K} (x : ℍ[K,α,β]) :
    QuaternionAlgebra.normForm α 0 β x =
      x.re ^ 2 - α * x.imI ^ 2 - β * x.imJ ^ 2 + α * β * x.imK ^ 2 := by
  rw [QuaternionAlgebra.normForm_apply_coordinates]
  ring

/-- For $K = \mathbb{R}$ and $\alpha = \beta = -1$, the generalized quaternion algebra
$\mathbb{H}_{\mathbb{R}}(-1, -1)$ is the Hamilton quaternion algebra with positive-definite norm
$x_1^2 + x_2^2 + x_3^2 + x_4^2$. -/
theorem hamilton_normForm_eq_sum_sq (x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) :
    QuaternionAlgebra.normForm (-1 : ℝ) 0 (-1 : ℝ) x =
      x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by
  rw [normSq_eq_coords]
  ring

/-- Every generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ over a field $K$ has
dimension $4 = 2^2$ over $K$. -/
theorem quaternionAlgebra_finrank_eq {K : Type*} [Field K] (α β : K) :
    Module.finrank K ℍ[K,α,β] = 4 :=
  QuaternionAlgebra.finrank_eq_four α 0 β

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, the generalized quaternion algebra
$\mathbb{H}_K(\alpha, \beta)$ is non-commutative. -/
theorem quaternionAlgebra_not_comm {K : Type*} [Field K] (hchar : ringChar K ≠ 2) (α β : K) :
    ∃ x y : ℍ[K,α,β], x * y ≠ y * x := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩
  have hK := congrArg QuaternionAlgebra.imK h
  simp only [QuaternionAlgebra.mk_mul_mk, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    sub_zero, zero_sub] at hK
  exact two_ne_zero_of_ringChar_ne_two hchar (by linear_combination hK)

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$ and $\alpha, \beta \in K \setminus \{0\}$, the
generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ is central and simple over $K$. -/
theorem quaternionAlgebra_isCentral_and_isSimpleRing {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Algebra.IsCentral K ℍ[K,α,β] ∧ IsSimpleRing ℍ[K,α,β] := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  exact ⟨TauCeti.QuaternionAlgebra.instIsCentral α (Units.mk0 β hβ),
    TauCeti.QuaternionAlgebra.instIsSimpleRing (Units.mk0 α hα) (Units.mk0 β hβ)⟩

end QuaternionAlgebraIntro

section SymbolAlgebraIntro

/-- Over a field $K$, a natural number $n$ casts to a unit in $K$ if and only if
$\mathrm{char}(K) \nmid n$. -/
theorem isUnit_natCast_iff_not_ringChar_dvd {K : Type*} [Field K] (n : ℕ) :
    IsUnit (n : K) ↔ ¬ ringChar K ∣ n := by
  rw [isUnit_iff_ne_zero, ne_eq, ringChar.spec]

/-- Over a field $K$, if $1 \le n$ and either $\mathrm{char}(K) = 0$ or
$\mathrm{char}(K) \nmid n$, then $(n : K)$ is invertible in $K$. -/
theorem isUnit_natCast_of_ringChar {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (hchar : ringChar K = 0 ∨ ¬ ringChar K ∣ n) : IsUnit (n : K) := by
  rw [isUnit_natCast_iff_not_ringChar_dvd]
  rcases hchar with h0 | hndvd
  · rw [h0]
    omega
  · exact hndvd

/-- If a field $K$ contains a primitive $n$-th root of unity $\xi$ for $1 \le n$, then $(n : K)$ is
automatically invertible in $K$ (so $\mathrm{char}(K) \nmid n$). -/
theorem isUnit_natCast_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {ξ : K}
    (hξ : IsPrimitiveRoot ξ n) : IsUnit (n : K) := by
  rw [isUnit_iff_ne_zero]
  intro hn0
  set p := ringChar K
  have hp_dvd : p ∣ n := (ringChar.spec K n).mp hn0
  let _ : CharP K p := ringChar.charP K
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · obtain ⟨m, rfl⟩ := hp_dvd
    have hm : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hn
      · omega
    let _ : Fact p.Prime := ⟨hp⟩
    have hpow : (ξ ^ m - 1) ^ p = 0 := by
      rw [sub_pow_char, one_pow, ← pow_mul, mul_comm m p, hξ.pow_eq_one, sub_self]
    have hξm : ξ ^ m = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    have hdvd : p * m ∣ m := hξ.dvd_of_pow_eq_one m hξm
    have hle : p * m ≤ 1 * m := by
      simpa only [one_mul] using Nat.le_of_dvd (by omega) hdvd
    have hp1 : p ≤ 1 := Nat.le_of_mul_le_mul_right hle (by omega)
    exact absurd hp1 (by have := hp.two_le; omega)
  · rw [hp0] at hp_dvd
    omega

/-- If a field $K$ contains a primitive $3$-rd root of unity $\xi$, then $(3 : K)$ is automatically
a unit in $K$. -/
theorem isUnit_three_of_isPrimitiveRoot {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) : IsUnit (3 : K) := by
  simpa using isUnit_natCast_of_isPrimitiveRoot (by decide : 1 ≤ 3) hξ

/-- Defining generator relations $x^n = a$, $y^n = b$, and $y x = \xi x y$ in the degree-$n$ symbol
algebra $\left(\frac{a, b}{K, \xi}\right)$. -/
theorem symbolAlgebra_gen_relations {K : Type*} [Field K] (n : ℕ) (a b : Kˣ) (ξ : K) :
    Algebra.CyclicSymbolAlgebra.genX n a b ξ ^ n = algebraMap K _ (a : K) ∧
      Algebra.CyclicSymbolAlgebra.genY n a b ξ ^ n = algebraMap K _ (b : K) ∧
      Algebra.CyclicSymbolAlgebra.genY n a b ξ * Algebra.CyclicSymbolAlgebra.genX n a b ξ =
        algebraMap K _ ξ *
          (Algebra.CyclicSymbolAlgebra.genX n a b ξ *
            Algebra.CyclicSymbolAlgebra.genY n a b ξ) :=
  ⟨Algebra.CyclicSymbolAlgebra.genX_pow, Algebra.CyclicSymbolAlgebra.genY_pow,
    Algebra.CyclicSymbolAlgebra.genY_mul_genX⟩

/-- Over a field $K$ with $\mathrm{char}(K) \nmid n$ containing a primitive $n$-th root of unity
$\xi$, the symbol algebra $\left(\frac{a, b}{K, \xi}\right)$ has dimension $n^2$ over $K$. -/
theorem symbolAlgebra_finrank_eq {K : Type*} [Field K] {n : ℕ} (hchar : ¬ ringChar K ∣ n)
    (a b : Kˣ) {ξ : K} (hξ : IsPrimitiveRoot ξ n) :
    Module.finrank K (Algebra.CyclicSymbolAlgebra n a b ξ) = n ^ 2 := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ hchar (hn0 ▸ dvd_zero _)
  exact Algebra.CyclicSymbolAlgebra.finrank_eq hn
    ((isUnit_natCast_iff_not_ringChar_dvd n).mpr hchar) a b hξ

/-- Over a field $K$ with $\mathrm{char}(K) \nmid n$ containing a primitive $n$-th root of unity
$\xi$, the symbol algebra $\left(\frac{a, b}{K, \xi}\right)$ is central over $K$. -/
theorem symbolAlgebra_isCentral {K : Type*} [Field K] {n : ℕ} (hchar : ¬ ringChar K ∣ n)
    (a b : Kˣ) {ξ : K} (hξ : IsPrimitiveRoot ξ n) :
    Algebra.IsCentral K (Algebra.CyclicSymbolAlgebra n a b ξ) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ hchar (hn0 ▸ dvd_zero _)
  exact Algebra.CyclicSymbolAlgebra.isCentral hn
    ((isUnit_natCast_iff_not_ringChar_dvd n).mpr hchar) a b hξ

/-- Over a field $K$ with $\mathrm{char}(K) \nmid n$ containing a primitive $n$-th root of unity
$\xi$, the symbol algebra $\left(\frac{a, b}{K, \xi}\right)$ is a simple ring. -/
theorem symbolAlgebra_isSimpleRing {K : Type*} [Field K] {n : ℕ} (hchar : ¬ ringChar K ∣ n)
    (a b : Kˣ) {ξ : K} (hξ : IsPrimitiveRoot ξ n) :
    IsSimpleRing (Algebra.CyclicSymbolAlgebra n a b ξ) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦ hchar (hn0 ▸ dvd_zero _)
  exact Algebra.CyclicSymbolAlgebra.isSimpleRing hn
    ((isUnit_natCast_iff_not_ringChar_dvd n).mpr hchar) a b hξ

/-- For $n \ge 2$, a field $K$ with $\mathrm{char}(K) \nmid n$, units $a, b \in K^\times$, and a
primitive $n$-th root of unity $\xi \in K$, the symbol algebra $\left(\frac{a, b}{K, \xi}\right)$ is
non-commutative. -/
theorem symbolAlgebra_not_comm {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (hchar : ¬ ringChar K ∣ n) (a b : Kˣ) {ξ : K} (hξ : IsPrimitiveRoot ξ n) :
    ∃ x y : Algebra.CyclicSymbolAlgebra n a b ξ, x * y ≠ y * x := by
  have hn1 : 1 ≤ n := by omega
  have hunit : IsUnit (n : K) := (isUnit_natCast_iff_not_ringChar_dvd n).mpr hchar
  let _ : Nontrivial (Algebra.CyclicSymbolAlgebra n a b ξ) :=
    Algebra.CyclicSymbolAlgebra.nontrivial_of_isPrimitiveRoot hn1 hunit a b hξ
  refine ⟨Algebra.CyclicSymbolAlgebra.genY n a b ξ, Algebra.CyclicSymbolAlgebra.genX n a b ξ,
    fun hcomm ↦ ?_⟩
  let uXY := Algebra.CyclicSymbolAlgebra.unitX hn1 a b ξ *
    Algebra.CyclicSymbolAlgebra.unitY hn1 a b ξ
  have hXY : (uXY : Algebra.CyclicSymbolAlgebra n a b ξ) =
      Algebra.CyclicSymbolAlgebra.genX n a b ξ * Algebra.CyclicSymbolAlgebra.genY n a b ξ := by
    simp [uXY]
  have heq : algebraMap K (Algebra.CyclicSymbolAlgebra n a b ξ) ξ * (uXY : _) =
      algebraMap K (Algebra.CyclicSymbolAlgebra n a b ξ) 1 * (uXY : _) := by
    rw [map_one, one_mul, hXY, ← Algebra.CyclicSymbolAlgebra.genY_mul_genX, hcomm]
  have hmap : algebraMap K (Algebra.CyclicSymbolAlgebra n a b ξ) ξ =
      algebraMap K (Algebra.CyclicSymbolAlgebra n a b ξ) 1 := by
    have hmul := congrArg (· * ((uXY⁻¹ : _) : Algebra.CyclicSymbolAlgebra n a b ξ)) heq
    simpa only [mul_assoc, Units.mul_inv, mul_one] using hmul
  exact hξ.ne_one (by omega) ((algebraMap K (Algebra.CyclicSymbolAlgebra n a b ξ)).injective hmap)

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$, $-1 \in K$ is a primitive $2$-nd root of unity
and the degree-$2$ symbol algebra $\left(\frac{a, b}{K, -1}\right)$ is isomorphic as a $K$-algebra
to the generalized quaternion algebra $\mathbb{H}_K(a, b)$. -/
theorem symbolAlgebra_two_nonempty_algEquiv_quaternion {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) (a b : Kˣ) :
    IsPrimitiveRoot (-1 : K) 2 ∧
      Nonempty (Algebra.CyclicSymbolAlgebra 2 a b (-1) ≃ₐ[K] ℍ[K,(a : K),(b : K)]) := by
  refine ⟨⟨by norm_num, fun l hl ↦ ?_⟩, ⟨Algebra.cyclicTwoAlgEquivQuaternion a b⟩⟩
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · exact dvd_mul_right 2 k
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at hl
    exact absurd (by linear_combination -hl : (2 : K) = 0) (two_ne_zero_of_ringChar_ne_two hchar)

end SymbolAlgebraIntro

/-! ### Section 2: Diophantine equations, Fibonacci sums of squares, and splitting criteria -/

section DiophantineAndFibonacci

/-- Polynomial identity $(a^2 - m b^2)^2 + m (2 a b)^2 = (a^2 + m b^2)^2$ parametrizing integer
solutions to $x^2 + m y^2 = z^2$. -/
theorem prop_2_1_parametrization (m : ℕ) (a b : ℤ) :
    (a ^ 2 - (m : ℤ) * b ^ 2) ^ 2 + (m : ℤ) * (2 * a * b) ^ 2 = (a ^ 2 + (m : ℤ) * b ^ 2) ^ 2 := by
  ring

/-- For every natural number $m$, the Diophantine equation $x^2 + m y^2 = z^2$ has infinitely many
integer solutions $(x, y, z) \in \mathbb{Z}^3$. -/
theorem prop_2_1 (m : ℕ) :
    {xyz : ℤ × ℤ × ℤ | xyz.1 ^ 2 + (m : ℤ) * xyz.2.1 ^ 2 = xyz.2.2 ^ 2}.Infinite := by
  let f : ℕ → ℤ × ℤ × ℤ := fun a ↦ ((a : ℤ) ^ 2 - (m : ℤ), 2 * (a : ℤ), (a : ℤ) ^ 2 + (m : ℤ))
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h
    have h2 : (2 * (a₁ : ℤ) : ℤ) = 2 * (a₂ : ℤ) := congrArg (fun t ↦ t.2.1) h
    omega
  have hf_mem : Set.range f ⊆
      {xyz : ℤ × ℤ × ℤ | xyz.1 ^ 2 + (m : ℤ) * xyz.2.1 ^ 2 = xyz.2.2 ^ 2} := by
    rintro _ ⟨a, rfl⟩
    simpa [f] using prop_2_1_parametrization m (a : ℤ) 1
  exact (Set.infinite_range_of_injective hf_inj).mono hf_mem

/-- Counterexample showing that the printed formula $y = 2 m a b$ does not satisfy
$(a^2 - m b^2)^2 + m y^2 = (a^2 + m b^2)^2$ in general (witnessed at $m = 2, a = 1, b = 1$). -/
theorem prop_2_1_printed_formula_counterexample :
    ∃ (m : ℕ) (a b : ℤ), 0 < m ∧
      ((a ^ 2 - (m : ℤ) * b ^ 2) ^ 2 + (m : ℤ) * (2 * (m : ℤ) * a * b) ^ 2 ≠
        (a ^ 2 + (m : ℤ) * b ^ 2) ^ 2) :=
  ⟨2, 1, 1, by decide, by decide⟩

/-- A natural number $n$ is a sum of two integer squares $n = x^2 + y^2$ if and only if for every
prime $p \equiv 3 \pmod{4}$ dividing $n$, the $p$-adic valuation of $n$ is even. -/
theorem thm_2_2 (n : ℕ) :
    (∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2) ↔
      ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∣ n → Even (padicValNat p n) := by
  have hint_iff_nat : (∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2) ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
    refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨x.natAbs, y.natAbs, ?_⟩,
      fun ⟨x, y, hxy⟩ ↦ ⟨(x : ℤ), (y : ℤ), by exact_mod_cast hxy⟩⟩
    have habs : (n : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) := by
      simpa [sq_abs] using hxy
    exact Int.ofNat.inj habs
  rw [hint_iff_nat, Nat.eq_sq_add_sq_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨fun _ p _ _ _ ↦ ?_, fun _ q hq _ ↦ ((Nat.mem_primeFactors.mp hq).2.2 rfl).elim⟩
    rw [Nat.padicValNat_def, multiplicity_zero_right]
    exact Even.zero
  · refine ⟨fun h p hp hp4 hdvd ↦ h p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩) hp4,
      fun h p hp hp4 ↦ ?_⟩
    obtain ⟨hpp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact h p hpp hp4 hdvd

/-- For every natural number $n \equiv 7 \pmod{16}$, the $n$-th Fibonacci number $f_n$ can be
written in the form $f_n = x^2 + 9 y^2$ for some integers $x, y \in \mathbb{Z}$. -/
theorem prop_2_3 {n : ℕ} (hn : n ≡ 7 [MOD 16]) :
    ∃ x y : ℤ, (Nat.fib n : ℤ) = x ^ 2 + 9 * y ^ 2 := by
  rw [Nat.ModEq] at hn
  set q := n / 16
  have hn_eq : n = 2 * (8 * q + 3) + 1 := by omega
  have hdvd : 3 ∣ Nat.fib (8 * q + 3 + 1) := by
    have hmul : 8 * q + 3 + 1 = 4 * (2 * q + 1) := by omega
    have hfib4 : Nat.fib 4 = 3 := by decide
    rw [hmul, ← hfib4]
    exact Nat.fib_dvd 4 (4 * (2 * q + 1)) (Nat.dvd_mul_right 4 (2 * q + 1))
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(Nat.fib (8 * q + 3) : ℤ), (k : ℤ), ?_⟩
  have hfib : Nat.fib n = Nat.fib (8 * q + 3) ^ 2 + 9 * k ^ 2 := by
    rw [hn_eq, Nat.fib_two_mul_add_one, hk]
    ring
  exact_mod_cast hfib

end DiophantineAndFibonacci

section SplittingAndDivisionCriteria

/-- A generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ over a field $K$ splits if it is
isomorphic as a $K$-algebra to the $2 \times 2$ matrix algebra $M_2(K)$. -/
def IsSplitQuaternion (K : Type*) [Field K] (α β : K) : Prop :=
  Nonempty (ℍ[K,α,β] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)

/-- Definitional unfolding of `IsSplitQuaternion`. -/
theorem isSplitQuaternion_def (K : Type*) [Field K] (α β : K) :
    IsSplitQuaternion K α β = Nonempty (ℍ[K,α,β] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :=
  (rfl)

@[simp, grind =]
theorem isSplitQuaternion_iff {K : Type*} [Field K] {α β : K} :
    IsSplitQuaternion K α β ↔ Nonempty (ℍ[K,α,β] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  rw [isSplitQuaternion_def]

/-- A generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ over a field $K$ is isomorphic to
some matrix algebra $M_n(K)$ over $K$ if and only if it splits ($n = 2$). -/
theorem isSplitQuaternion_iff_exists_matrix {K : Type*} [Field K] (α β : K) :
    IsSplitQuaternion K α β ↔ ∃ n : ℕ, Nonempty (ℍ[K,α,β] ≃ₐ[K] Matrix (Fin n) (Fin n) K) := by
  refine ⟨fun h ↦ ⟨2, h⟩, fun ⟨n, ⟨e⟩⟩ ↦ ?_⟩
  have hdim : 4 = n * n := by
    have hfr := LinearEquiv.finrank_eq e.toLinearEquiv
    rwa [QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one] at hfr
  obtain rfl : n = 2 := by nlinarith
  exact ⟨e⟩

/-- A generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ over a field $K$ is a division
algebra if every nonzero element is invertible. -/
def IsDivisionQuaternion (K : Type*) [Field K] (α β : K) : Prop :=
  ∀ x : ℍ[K,α,β], x ≠ 0 → IsUnit x

/-- Definitional unfolding of `IsDivisionQuaternion`. -/
theorem isDivisionQuaternion_def (K : Type*) [Field K] (α β : K) :
    IsDivisionQuaternion K α β = ∀ x : ℍ[K,α,β], x ≠ 0 → IsUnit x :=
  (rfl)

@[simp, grind =]
theorem isDivisionQuaternion_iff {K : Type*} [Field K] {α β : K} :
    IsDivisionQuaternion K α β ↔ ∀ x : ℍ[K,α,β], x ≠ 0 → IsUnit x := by
  rw [isDivisionQuaternion_def]

/-- Over a field $K$, the generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ is a division
algebra if and only if its reduced norm vanishes only at $0$. -/
theorem isDivisionQuaternion_iff_normSq_eq_zero {K : Type*} [Field K] {α β : K} :
    IsDivisionQuaternion K α β ↔
      ∀ x : ℍ[K,α,β], QuaternionAlgebra.normForm α 0 β x = 0 → x = 0 := by
  rw [isDivisionQuaternion_iff, ← QuaternionAlgebra.anisotropic_normForm_iff]
  rfl

/-- No generalized quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ over a field $K$ can be both
split and a division algebra. -/
theorem not_isSplitQuaternion_and_isDivisionQuaternion {K : Type*} [Field K] {α β : K} :
    ¬ (IsSplitQuaternion K α β ∧ IsDivisionQuaternion K α β) := by
  rintro ⟨⟨e⟩, hdiv⟩
  let E00 : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 0 1
  have hE00 : E00 ≠ 0 := fun h ↦ by simpa [E00] using congrFun₂ h 0 0
  have hunit : IsUnit E00 := by
    simpa only [AlgEquiv.apply_symm_apply] using
      (hdiv (e.symm E00) (fun h ↦ hE00 (by simpa using congrArg e h))).map e
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hunit
  simp [E00] at hunit

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$ and $\alpha, \beta \in K \setminus \{0\}$, the
quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ is either split or a division algebra. -/
theorem remark_2_4 {K : Type*} [Field K] (hchar : ringChar K ≠ 2) {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSplitQuaternion K α β ∨ IsDivisionQuaternion K α β := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isSplitQuaternion_iff, isDivisionQuaternion_iff]
  exact (TauCeti.QuaternionAlgebra.forall_isUnit_or_nonempty_algEquiv_matrix
    (Units.mk0 α hα) (Units.mk0 β hβ)).symm

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$ and $\alpha, \beta \in K \setminus \{0\}$, the
quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ is a division algebra if and only if it does not
split. -/
theorem isDivisionQuaternion_iff_not_isSplitQuaternion {K : Type*} [Field K]
    (hchar : ringChar K ≠ 2) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsDivisionQuaternion K α β ↔ ¬ IsSplitQuaternion K α β :=
  ⟨fun hdiv hsplit ↦ not_isSplitQuaternion_and_isDivisionQuaternion ⟨hsplit, hdiv⟩,
    fun hnsplit ↦ (remark_2_4 hchar hα hβ).resolve_left hnsplit⟩

/-- Over a field $K$ with $\mathrm{char}(K) \neq 2$ and $\alpha, \beta \in K \setminus \{0\}$, the
quaternion algebra $\mathbb{H}_K(\alpha, \beta)$ splits if and only if the conic
$\alpha x_0^2 + \beta y_0^2 = z_0^2$ has a nontrivial $K$-rational point $(x_0, y_0, z_0) \neq
(0, 0, 0)$. -/
theorem prop_2_5 {K : Type*} [Field K] (hchar : ringChar K ≠ 2) {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    IsSplitQuaternion K α β ↔
      ∃ x₀ y₀ z₀ : K, (x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0) ∧ α * x₀ ^ 2 + β * y₀ ^ 2 = z₀ ^ 2 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (two_ne_zero_of_ringChar_ne_two hchar)
  rw [isSplitQuaternion_iff]
  change Nonempty (ℍ[K,((Units.mk0 α hα : Kˣ) : K),((Units.mk0 β hβ : Kˣ) : K)] ≃ₐ[K]
      Matrix (Fin 2) (Fin 2) K) ↔ _
  rw [TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_weightedSumSquares]
  simp only [Units.val_mk0, QuadraticMap.Anisotropic, not_forall]
  refine ⟨fun ⟨v, hv, hv0⟩ ↦ ⟨v 1, v 2, v 0, ?_, ?_⟩,
    fun ⟨x₀, y₀, z₀, hne, heq⟩ ↦ ⟨![z₀, x₀, y₀], ?_, ?_⟩⟩
  · by_contra! hall
    exact hv0 (by ext i; fin_cases i <;> simp [hall.1, hall.2.1, hall.2.2])
  · simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, neg_mul, Matrix.cons_val] at hv
    linear_combination -hv
  · simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_three,
      Matrix.cons_val_zero, one_mul, Matrix.cons_val_one, neg_mul, Matrix.cons_val]
    linear_combination -heq
  · intro h0
    have hz : z₀ = 0 := congrFun h0 0
    have hx : x₀ = 0 := congrFun h0 1
    have hy : y₀ = 0 := congrFun h0 2
    rcases hne with hx0 | hy0 | hz0
    · exact hx0 hx
    · exact hy0 hy
    · exact hz0 hz

/-- Over a linearly ordered field $K$, if $\alpha < 0$ and $\beta < 0$, then
$\mathbb{H}_K(\alpha, \beta)$ is a division algebra. -/
theorem isDivisionQuaternion_of_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α β : K} (hα : α < 0) (hβ : β < 0) :
    IsDivisionQuaternion K α β := by
  rw [isDivisionQuaternion_iff_normSq_eq_zero]
  intro x hx
  rw [normSq_eq_coords] at hx
  have hre0 : 0 ≤ x.re ^ 2 := sq_nonneg x.re
  have himI0 : 0 ≤ -α * x.imI ^ 2 := mul_nonneg (neg_nonneg.mpr hα.le) (sq_nonneg x.imI)
  have himJ0 : 0 ≤ -β * x.imJ ^ 2 := mul_nonneg (neg_nonneg.mpr hβ.le) (sq_nonneg x.imJ)
  have himK0 : 0 ≤ α * β * x.imK ^ 2 :=
    mul_nonneg (mul_pos_of_neg_of_neg hα hβ).le (sq_nonneg x.imK)
  have h1 : x.re = 0 := by
    by_contra h
    have hp : 0 < x.re ^ 2 := sq_pos_of_ne_zero h
    linarith
  have h2 : x.imI = 0 := by
    by_contra h
    have hp : 0 < -α * x.imI ^ 2 := mul_pos (neg_pos.mpr hα) (sq_pos_of_ne_zero h)
    linarith
  have h3 : x.imJ = 0 := by
    by_contra h
    have hp : 0 < -β * x.imJ ^ 2 := mul_pos (neg_pos.mpr hβ) (sq_pos_of_ne_zero h)
    linarith
  have h4 : x.imK = 0 := by
    by_contra h
    have hp : 0 < α * β * x.imK ^ 2 :=
      mul_pos (mul_pos_of_neg_of_neg hα hβ) (sq_pos_of_ne_zero h)
    linarith
  exact QuaternionAlgebra.ext h1 h2 h3 h4

/-- The Hamilton quaternion algebra $\mathbb{H}_{\mathbb{R}}(-1, -1)$ over $\mathbb{R}$ is a
division algebra. -/
theorem isDivisionQuaternion_real_hamilton : IsDivisionQuaternion ℝ (-1) (-1) :=
  isDivisionQuaternion_of_neg (by norm_num) (by norm_num)

private lemma int_sq_emod_four (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  set k := a / 2
  rcases Int.emod_two_eq_zero_or_one a with h0 | h1
  · left
    have ha : a = 2 * k := by omega
    refine ⟨h0, ?_⟩
    have hsq : a ^ 2 = 4 * k ^ 2 := by rw [ha]; ring
    omega
  · right
    have ha : a = 2 * k + 1 := by omega
    refine ⟨h1, ?_⟩
    have hsq : a ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [ha]; ring
    omega

private lemma not_mul_sq_eq_sq_add_sq_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    ∀ c : ℕ, 0 < c → ∀ a b : ℤ, (m : ℤ) * (c : ℤ) ^ 2 ≠ a ^ 2 + b ^ 2 := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc a b heq
    have hm4 : (m : ℤ) % 4 = 3 := by omega
    have hlhs_mod : ((m : ℤ) * (c : ℤ) ^ 2) % 4 = (3 * ((c : ℤ) ^ 2 % 4)) % 4 := by
      rw [Int.mul_emod, hm4]
    have hrhs_mod : (a ^ 2 + b ^ 2) % 4 = (a ^ 2 % 4 + b ^ 2 % 4) % 4 := Int.add_emod _ _ 4
    rcases int_sq_emod_four (c : ℤ) with ⟨hc2, hc4⟩ | ⟨_, hc4⟩
    · rcases int_sq_emod_four a with ⟨ha2, ha4⟩ | ⟨_, ha4⟩ <;>
        rcases int_sq_emod_four b with ⟨hb2, hb4⟩ | ⟨_, hb4⟩
      · have hc_dvd : 2 ∣ c := by omega
        obtain ⟨c', rfl⟩ := hc_dvd
        have ha_eq : a = 2 * (a / 2) := by omega
        have hb_eq : b = 2 * (b / 2) := by omega
        have h4 : 4 * ((m : ℤ) * (c' : ℤ) ^ 2 - ((a / 2) ^ 2 + (b / 2) ^ 2)) = 0 := by
          push_cast at heq
          rw [ha_eq, hb_eq] at heq
          linear_combination heq
        exact ih c' (by omega) (by omega) (a / 2) (b / 2) (by omega)
      · omega
      · omega
      · omega
    · rcases int_sq_emod_four a with ⟨_, ha4⟩ | ⟨_, ha4⟩ <;>
        rcases int_sq_emod_four b with ⟨_, hb4⟩ | ⟨_, hb4⟩ <;>
        omega

/-- For any natural number $m \equiv 3 \pmod{4}$, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, m)$ does not split. -/
theorem not_isSplitQuaternion_rat_neg_one_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    ¬ IsSplitQuaternion ℚ (-1) (m : ℚ) := by
  intro hsplit
  have hm0 : (m : ℚ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  rw [isSplitQuaternion_iff] at hsplit
  change Nonempty (ℍ[ℚ,((-1 : ℚˣ) : ℚ),((Units.mk0 (m : ℚ) hm0 : ℚˣ) : ℚ)] ≃ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) ℚ) at hsplit
  obtain ⟨x, y, hxy⟩ :=
    (TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq
      (-1 : ℚˣ) (Units.mk0 (m : ℚ) hm0)).mp hsplit
  simp only [Units.val_neg, Units.val_one, Units.val_mk0, neg_mul, one_mul, sub_neg_eq_add] at hxy
  let c : ℕ := x.den * y.den
  have hc : 0 < c := Nat.mul_pos x.den_pos y.den_pos
  let a : ℤ := x.num * y.den
  let b : ℤ := y.num * x.den
  have hxc : x * (c : ℚ) = (a : ℚ) := by
    dsimp [c, a]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  have hyc : y * (c : ℚ) = (b : ℚ) := by
    dsimp [c, b]
    push_cast
    rw [mul_comm (x.den : ℚ), ← mul_assoc, Rat.mul_den_eq_num]
  have heq_rat : ((m : ℤ) * (c : ℤ) ^ 2 : ℚ) = ((a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
    push_cast
    calc (m : ℚ) * (c : ℚ) ^ 2 = (x ^ 2 + y ^ 2) * (c : ℚ) ^ 2 := by rw [hxy]
      _ = (x * (c : ℚ)) ^ 2 + (y * (c : ℚ)) ^ 2 := by ring
      _ = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by rw [hxc, hyc]
  exact not_mul_sq_eq_sq_add_sq_of_mod_four_eq_three hm c hc a b (by exact_mod_cast heq_rat)

/-- For any natural number $m \equiv 3 \pmod{4}$, the rational quaternion algebra
$\mathbb{H}_{\mathbb{Q}}(-1, m)$ is a division algebra. -/
theorem isDivisionQuaternion_rat_neg_one_of_mod_four_eq_three {m : ℕ} (hm : m % 4 = 3) :
    IsDivisionQuaternion ℚ (-1) (m : ℚ) := by
  have hm0 : (m : ℚ) ≠ 0 := by
    have : m ≠ 0 := by omega
    exact_mod_cast this
  exact (isDivisionQuaternion_iff_not_isSplitQuaternion (by simp) (by norm_num) hm0).mpr
    (not_isSplitQuaternion_rat_neg_one_of_mod_four_eq_three hm)

end SplittingAndDivisionCriteria

end Papers.arxiv_1712_01941
