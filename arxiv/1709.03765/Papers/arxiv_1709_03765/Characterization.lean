module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Carlet, Sihem Mesnager,
   "Characterizations of o-polynomials by the Walsh transform", arXiv:1709.03765 (v1),
   https://arxiv.org/abs/1709.03765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1709_03765.Hyperoval
public import Papers.arxiv_1709_03765.WalshTransform

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Walsh Transform Characterizations of o-Polynomials over $\mathbb{F}_{2^n}$

Formalization of the Walsh transform characterizations of o-polynomials over finite fields of
characteristic $2$ from Carlet and Mesnager, *Characterizations of o-polynomials by the Walsh
transform* (`arXiv:1709.03765v1`, Section 3).

## Main declarations

- `cubicZeroTwoPoly`, `cubicZeroTwoPoly_def`, `cubicZeroTwoPoly_nonneg`,
  `cubicZeroTwoPoly_eq_zero_iff`: the cubic polynomial $X(X - 2)^2 = X^3 - 4X^2 + 4X$ vanishing
  at $\{0, 2\}$ and nonnegative on $\mathbb{N}$.
- `sum_cubicLinearEqSolCount_nonneg`, `sum_cubicLinearEqSolCount_eq_zero_iff_isOPolynomial`,
  `two_pow_mul_sum_cubicLinearEqSolCount_eq`: nonnegativity, o-polynomial characterization, and
  Walsh transform expansion of $\sum_{b \ne 0} \sum_a P(|\{x \mid F(x) + bx + a = 0\}|)$.
- `walshCharacterizationLHS`, `walshCharacterizationLHS_def`, `walshCharacterizationLHS_nonneg`,
  `walshCharacterizationLHS_eq_zero_iff_isOPolynomial`,
  `walshCharacterizationLHS_eq_zero_iff_isOPolynomialPoly`: the main Walsh transform inequality
  and equality criterion for o-polynomials.
- `sum_all_triple_walshTransform_eq`, `zeroSumTripleLHS`, `zeroSumTripleLHS_def`,
  `zeroSumTripleLHS_nonneg`, `zeroSumTripleLHS_eq_zero_iff_isOPolynomial`,
  `zeroSumTripleLHS_eq_zero_iff_isOPolynomialPoly`: the zero-sum triple character formulation.
- `sum_walshTransform_diag_sq_eq_sum_diff_card`,
  `sum_walshTransform_diag_sq_eq_of_isOPolynomial`,
  `isOPolynomial_iff_walsh_second_and_third_moments`,
  `isOPolynomialPoly_iff_walsh_second_and_third_moments`: second- and third-moment Walsh
  identities for o-polynomials.
- `galoisField_two_two_sq_isOPolynomialPoly`,
  `galoisField_two_two_sq_walshCharacterizationLHS_eq_zero`,
  `galoisField_two_two_zero_walshCharacterizationLHS_pos`: concrete checks on $\mathbb{F}_{2^2}$.

## Source correspondence

- Section 3: cubic polynomial $X(X - 2)^2 = X^3 - 4X^2 + 4X$ and solution-count characterization.
- Theorem 3.1 (equation (1)): main Walsh transform inequality and o-polynomial equivalence.
- Corollary 3.2 (equation (2)): zero-sum triple identity and characterization.
- Remark 3.3: differential uniformity identity and second- and third-moment characterization.
-/

public section

namespace Papers.arxiv_1709_03765

open Polynomial
open scoped CharTwo

/-! ### 1. The Cubic Polynomial $X(X - 2)^2 = X^3 - 4X^2 + 4X$ -/

section CubicCharacterization

/-- The integer cubic polynomial $P(N) = N(N - 2)^2 = N^3 - 4N^2 + 4N$, which vanishes at
$N \in \{0, 2\}$ and is strictly positive on $\mathbb{N} \setminus \{0, 2\}$. -/
@[expose] def cubicZeroTwoPoly (N : ℤ) : ℤ :=
  N ^ 3 - 4 * N ^ 2 + 4 * N

/-- Definitional unfolding of `cubicZeroTwoPoly`. -/
theorem cubicZeroTwoPoly_def (N : ℤ) :
    cubicZeroTwoPoly N = N ^ 3 - 4 * N ^ 2 + 4 * N :=
  rfl

/-- For every natural number $N$, `cubicZeroTwoPoly N` is nonnegative. -/
theorem cubicZeroTwoPoly_nonneg (N : ℕ) : 0 ≤ cubicZeroTwoPoly N := by
  rw [cubicZeroTwoPoly_def]
  have hfac : (N : ℤ) ^ 3 - 4 * (N : ℤ) ^ 2 + 4 * (N : ℤ) = (N : ℤ) * ((N : ℤ) - 2) ^ 2 := by
    ring
  rw [hfac]
  exact mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _)

/-- For a natural number $N$, `cubicZeroTwoPoly N = 0` if and only if $N = 0$ or $N = 2$. -/
theorem cubicZeroTwoPoly_eq_zero_iff (N : ℕ) :
    cubicZeroTwoPoly N = 0 ↔ N = 0 ∨ N = 2 := by
  rw [cubicZeroTwoPoly_def]
  have hfac : (N : ℤ) ^ 3 - 4 * (N : ℤ) ^ 2 + 4 * (N : ℤ) = (N : ℤ) * ((N : ℤ) - 2) ^ 2 := by
    ring
  rw [hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  omega

/-- The sum of `cubicZeroTwoPoly (linearEqSolCount F a b)` over all $b \ne 0$ and $a \in E$ is
nonnegative. -/
theorem sum_cubicLinearEqSolCount_nonneg {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (F : E → E) :
    0 ≤ ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, cubicZeroTwoPoly (linearEqSolCount F a b) :=
  Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦
    cubicZeroTwoPoly_nonneg (linearEqSolCount F a b)

/-- Over a finite field $E$ of characteristic $2$ with $|E| = 2^n$, the sum of
`cubicZeroTwoPoly (linearEqSolCount F a b)` over all $b \ne 0$ and $a \in E$ vanishes if and
only if $F$ is an o-polynomial. -/
theorem sum_cubicLinearEqSolCount_eq_zero_iff_isOPolynomial {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, cubicZeroTwoPoly (linearEqSolCount F a b) = 0 ↔
      IsOPolynomial n F := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Finset.sum_nonneg fun a _ ↦ cubicZeroTwoPoly_nonneg _]
  simp only [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ cubicZeroTwoPoly_nonneg _,
    Finset.mem_erase, Finset.mem_univ, cubicZeroTwoPoly_eq_zero_iff,
    linearEqSolCount_eq_ncard, oPolynomial_iff_forall_two_or_zero_solutions hn]
  exact ⟨fun h a b hb ↦ h b ⟨hb, trivial⟩ a trivial, fun h b hb a _ ↦ h a b hb.1⟩

end CubicCharacterization

/-! ### 2. Main Walsh Transform Characterization -/

section MainCharacterization

/-- The left-hand side of the Walsh transform characterization inequality for o-polynomials:
$\sum_{b \in E^\times} \sum_{v_1, v_2 \in E} W_F(b v_1, v_1) W_F(b v_2, v_2)
W_F(b(v_1 + v_2), v_1 + v_2) + 2^{n + 2} \sum_{v \in E^\times} W_F(0, v)^2 - 2^{4n + 2} +
2^{3n + 2}$. -/
@[expose] noncomputable def walshCharacterizationLHS {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] (F : E → E) (n : ℕ) : ℤ :=
  ∑ b ∈ Finset.univ.erase (0 : E), ∑ v₁ : E, ∑ v₂ : E,
      walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
        walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) +
    2 ^ (n + 2) * ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 -
    2 ^ (4 * n + 2) + 2 ^ (3 * n + 2)

/-- Definitional unfolding of `walshCharacterizationLHS`. -/
theorem walshCharacterizationLHS_def {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (F : E → E) (n : ℕ) :
    walshCharacterizationLHS F n =
      ∑ b ∈ Finset.univ.erase (0 : E), ∑ v₁ : E, ∑ v₂ : E,
          walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
            walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) +
        2 ^ (n + 2) * ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 -
        2 ^ (4 * n + 2) + 2 ^ (3 * n + 2) :=
  rfl

/-- Multiplying the cubic solution-count sum by $2^{2n}$ yields `walshCharacterizationLHS F n`. -/
theorem two_pow_mul_sum_cubicLinearEqSolCount_eq {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) :
    (2 ^ (2 * n) : ℤ) *
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, cubicZeroTwoPoly (linearEqSolCount F a b) =
      walshCharacterizationLHS F n := by
  have hSplit :
      ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, cubicZeroTwoPoly (linearEqSolCount F a b) =
        (∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 3) -
          4 * (∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 2) +
          4 * (∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ)) := by
    simp only [cubicZeroTwoPoly_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
  have hPow2n : (2 ^ (2 * n) : ℤ) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
    rw [← pow_add, two_mul]
  have h1 := sum_linearEqSolCount_one hn F
  have h2 := two_pow_mul_sum_linearEqSolCount_sq hn F
  have h3 := two_pow_mul_sum_linearEqSolCount_cube hn F
  have hDiag := sum_units_sum_walshTransform_diag_sq hn F
  rw [hSplit, mul_add, mul_sub, h3]
  have hQuad :
      (2 ^ (2 * n) : ℤ) *
          (4 * ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 2) =
        2 ^ (n + 2) *
          (((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1) -
            ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2) := by
    calc (2 ^ (2 * n) : ℤ) *
            (4 * ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 2)
        = (2 ^ n : ℤ) * 4 *
            ((2 ^ n : ℤ) *
              ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ) ^ 2) := by
          rw [hPow2n]; ring
      _ = 2 ^ (n + 2) *
            (((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1) -
              ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2) := by
          rw [h2, hDiag, pow_add]; ring
  have hLin :
      (2 ^ (2 * n) : ℤ) *
          (4 * ∑ b ∈ Finset.univ.erase (0 : E), ∑ a : E, (linearEqSolCount F a b : ℤ)) =
        ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) := by
    rw [h1]
    have hexp : (2 ^ (2 * n) : ℤ) * (4 * (2 ^ n : ℤ)) = (2 ^ (3 * n + 2) : ℤ) := by
      have : 2 * n + (n + 2) = 3 * n + 2 := by omega
      rw [← this, pow_add, pow_add]; ring
    calc (2 ^ (2 * n) : ℤ) * (4 * (((2 ^ n : ℤ) - 1) * 2 ^ n))
        = ((2 ^ n : ℤ) - 1) * ((2 ^ (2 * n) : ℤ) * (4 * (2 ^ n : ℤ))) := by ring
      _ = ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) := by rw [hexp]
  have hConst :
      -(2 ^ (n + 2) * (((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1))) +
          ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) =
        -(2 ^ (4 * n + 2) : ℤ) + 2 ^ (3 * n + 2) := by
    have hpow1 : (2 ^ (n + 2) : ℤ) * 2 ^ (2 * n + 1) = 2 * (2 ^ (3 * n + 2) : ℤ) := by
      have : n + 2 + (2 * n + 1) = 3 * n + 2 + 1 := by omega
      rw [← pow_add, this, pow_succ]; ring
    have hpow2 : (2 ^ n : ℤ) * 2 ^ (3 * n + 2) = (2 ^ (4 * n + 2) : ℤ) := by
      have : n + (3 * n + 2) = 4 * n + 2 := by omega
      rw [← pow_add, this]
    calc -(2 ^ (n + 2) * (((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1))) +
            ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2)
        = -(((2 ^ n : ℤ) - 1) * ((2 ^ (n + 2) : ℤ) * 2 ^ (2 * n + 1))) +
            ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) := by ring
      _ = -(((2 ^ n : ℤ) - 1) * (2 * (2 ^ (3 * n + 2) : ℤ))) +
            ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) := by rw [hpow1]
      _ = -((2 ^ n : ℤ) * 2 ^ (3 * n + 2)) + 2 ^ (3 * n + 2) := by ring
      _ = -(2 ^ (4 * n + 2) : ℤ) + 2 ^ (3 * n + 2) := by rw [hpow2]
  rw [hQuad, hLin, walshCharacterizationLHS_def]
  linarith [hConst]

/-- For every map $F : E \to E$ on a finite field $E$ of characteristic $2$ with $|E| = 2^n$,
`walshCharacterizationLHS F n` is nonnegative. -/
theorem walshCharacterizationLHS_nonneg {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    0 ≤ walshCharacterizationLHS F n := by
  rw [← two_pow_mul_sum_cubicLinearEqSolCount_eq hn F]
  exact mul_nonneg (by positivity) (sum_cubicLinearEqSolCount_nonneg F)

/-- Over a finite field $E$ of characteristic $2$ with $|E| = 2^n$, a map $F : E \to E$ is an
o-polynomial if and only if `walshCharacterizationLHS F n = 0`. -/
theorem walshCharacterizationLHS_eq_zero_iff_isOPolynomial {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) :
    walshCharacterizationLHS F n = 0 ↔ IsOPolynomial n F := by
  rw [← two_pow_mul_sum_cubicLinearEqSolCount_eq hn F, mul_eq_zero,
    or_iff_right (pow_ne_zero _ two_ne_zero)]
  exact sum_cubicLinearEqSolCount_eq_zero_iff_isOPolynomial hn F

/-- Over a finite field $E$ of characteristic $2$ with $|E| = 2^n$, a polynomial $F \in E[X]$ is an
o-polynomial if and only if `walshCharacterizationLHS (fun x ↦ F.eval x) n = 0`. -/
theorem walshCharacterizationLHS_eq_zero_iff_isOPolynomialPoly {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E[X]) :
    walshCharacterizationLHS (fun x ↦ F.eval x) n = 0 ↔ IsOPolynomialPoly n F :=
  (walshCharacterizationLHS_eq_zero_iff_isOPolynomial hn (fun x ↦ F.eval x)).trans
    (isOPolynomialPoly_def n F).symm

end MainCharacterization

/-! ### 3. Zero-Sum Triple Formulation -/

section ZeroSumTriple

/-- Sum of triple diagonal Walsh products over all $b \in E$ expressed via zero-sum linear
combinations $v_1 x_1 + v_2 x_2 + (v_1 + v_2) x_3 = 0$. -/
theorem sum_all_triple_walshTransform_eq {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    ∑ b : E, ∑ v₁ : E, ∑ v₂ : E,
        walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
          walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) =
      (2 ^ n : ℤ) * ∑ v₁ : E, ∑ v₂ : E,
        ∑ t ∈ Finset.univ.filter
            (fun t : E × E × E ↦ v₁ * t.1 + v₂ * t.2.1 + (v₁ + v₂) * t.2.2 = 0),
          zmodTwoSign (Algebra.trace (ZMod 2) E
            (v₁ * F t.1 + v₂ * F t.2.1 + (v₁ + v₂) * F t.2.2)) := by
  have hExpand :
      ∑ b : E, ∑ v₁ : E, ∑ v₂ : E,
          walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
            walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) =
        ∑ v₁ : E, ∑ v₂ : E, ∑ t : E × E × E,
          zmodTwoSign (Algebra.trace (ZMod 2) E
            (v₁ * F t.1 + v₂ * F t.2.1 + (v₁ + v₂) * F t.2.2)) *
          ∑ b : E, zmodTwoSign (Algebra.trace (ZMod 2) E
            (b * (v₁ * t.1 + v₂ * t.2.1 + (v₁ + v₂) * t.2.2))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    have hProd : ∀ b : E,
        walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
            walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) =
          ∑ t : E × E × E,
            zmodTwoSign (Algebra.trace (ZMod 2) E
              (v₁ * F t.1 + v₂ * F t.2.1 + (v₁ + v₂) * F t.2.2)) *
            zmodTwoSign (Algebra.trace (ZMod 2) E
              (b * (v₁ * t.1 + v₂ * t.2.1 + (v₁ + v₂) * t.2.2))) := by
      intro b
      simp only [walshTransform_def, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₃ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [← zmodTwoSign_add, ← zmodTwoSign_add, ← zmodTwoSign_add]
      congr 1
      rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add]
      congr 1
      ring
    simp_rw [hProd]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hExpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sum_zmodTwoSign_trace_mul_eq_ite hn]
  split_ifs with ht <;> simp [mul_comm]

/-- The left-hand side of the zero-sum triple Walsh characterization inequality:
$2^n \sum_{v_1, v_2 \in E} \sum_{v_1 x_1 + v_2 x_2 + (v_1 + v_2) x_3 = 0}
(-1)^{\mathrm{tr}(v_1 F(x_1) + v_2 F(x_2) + (v_1 + v_2) F(x_3))}
- \sum_{v_1, v_2 \in E} W_F(0, v_1) W_F(0, v_2) W_F(0, v_1 + v_2)
+ 2^{n + 2} \sum_{v \in E^\times} W_F(0, v)^2 - 2^{4n + 2} + 2^{3n + 2}$. -/
@[expose] noncomputable def zeroSumTripleLHS {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (F : E → E) (n : ℕ) : ℤ :=
  (2 ^ n : ℤ) * ∑ v₁ : E, ∑ v₂ : E,
      ∑ t ∈ Finset.univ.filter
          (fun t : E × E × E ↦ v₁ * t.1 + v₂ * t.2.1 + (v₁ + v₂) * t.2.2 = 0),
        zmodTwoSign (Algebra.trace (ZMod 2) E
          (v₁ * F t.1 + v₂ * F t.2.1 + (v₁ + v₂) * F t.2.2)) -
    ∑ v₁ : E, ∑ v₂ : E,
      walshTransform F 0 v₁ * walshTransform F 0 v₂ * walshTransform F 0 (v₁ + v₂) +
    2 ^ (n + 2) * ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 -
    2 ^ (4 * n + 2) + 2 ^ (3 * n + 2)

/-- Definitional unfolding of `zeroSumTripleLHS`. -/
theorem zeroSumTripleLHS_def {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod 2) E] (F : E → E) (n : ℕ) :
    zeroSumTripleLHS F n =
      (2 ^ n : ℤ) * ∑ v₁ : E, ∑ v₂ : E,
          ∑ t ∈ Finset.univ.filter
              (fun t : E × E × E ↦ v₁ * t.1 + v₂ * t.2.1 + (v₁ + v₂) * t.2.2 = 0),
            zmodTwoSign (Algebra.trace (ZMod 2) E
              (v₁ * F t.1 + v₂ * F t.2.1 + (v₁ + v₂) * F t.2.2)) -
        ∑ v₁ : E, ∑ v₂ : E,
          walshTransform F 0 v₁ * walshTransform F 0 v₂ * walshTransform F 0 (v₁ + v₂) +
        2 ^ (n + 2) * ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 -
        2 ^ (4 * n + 2) + 2 ^ (3 * n + 2) :=
  rfl

private lemma zeroSumTripleLHS_eq_walshCharacterizationLHS {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) :
    zeroSumTripleLHS F n = walshCharacterizationLHS F n := by
  rw [zeroSumTripleLHS_def, ← sum_all_triple_walshTransform_eq hn F, walshCharacterizationLHS_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
  simp only [zero_mul]
  ring

/-- For every map $F : E \to E$ on a finite field $E$ of characteristic $2$ with $|E| = 2^n$,
`zeroSumTripleLHS F n` is nonnegative. -/
theorem zeroSumTripleLHS_nonneg {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n) (F : E → E) :
    0 ≤ zeroSumTripleLHS F n := by
  rw [zeroSumTripleLHS_eq_walshCharacterizationLHS hn F]
  exact walshCharacterizationLHS_nonneg hn F

/-- Over a finite field $E$ of characteristic $2$ with $|E| = 2^n$, a map $F : E \to E$ is an
o-polynomial if and only if `zeroSumTripleLHS F n = 0`. -/
theorem zeroSumTripleLHS_eq_zero_iff_isOPolynomial {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) :
    zeroSumTripleLHS F n = 0 ↔ IsOPolynomial n F := by
  rw [zeroSumTripleLHS_eq_walshCharacterizationLHS hn F]
  exact walshCharacterizationLHS_eq_zero_iff_isOPolynomial hn F

/-- Over a finite field $E$ of characteristic $2$ with $|E| = 2^n$, a polynomial $F \in E[X]$ is an
o-polynomial if and only if `zeroSumTripleLHS (fun x ↦ F.eval x) n = 0`. -/
theorem zeroSumTripleLHS_eq_zero_iff_isOPolynomialPoly {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E[X]) :
    zeroSumTripleLHS (fun x ↦ F.eval x) n = 0 ↔ IsOPolynomialPoly n F :=
  (zeroSumTripleLHS_eq_zero_iff_isOPolynomial hn (fun x ↦ F.eval x)).trans
    (isOPolynomialPoly_def n F).symm

end ZeroSumTriple

/-! ### 4. Second- and Third-Moment Identities for o-Polynomials -/

section MomentsCharacterization

/-- Diagonal squared Walsh sum expressed via derivative equation counts:
$\sum_{v \in E} W_F(bv, v)^2 = 2^n \sum_{\gamma \in E}
|\{z \in E \mid F(z + \gamma) + F(\gamma) + b z = 0\}|$. -/
theorem sum_walshTransform_diag_sq_eq_sum_diff_card {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) (b : E) :
    ∑ v : E, walshTransform F (b * v) v ^ 2 =
      (2 ^ n : ℤ) *
        ∑ γ : E, ((Finset.univ.filter (fun z : E ↦ F (z + γ) + F γ + b * z = 0)).card : ℤ) := by
  have hExpand :
      ∑ v : E, walshTransform F (b * v) v ^ 2 =
        ∑ γ : E, ∑ z : E,
          ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * (F (z + γ) + F γ + b * z))) := by
    simp only [walshTransform_def, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hSwapInner :
        (∑ x₁ : E, ∑ v : E, ∑ x₂ : E,
            zmodTwoSign (Algebra.trace (ZMod 2) E (v * F x₁) +
              Algebra.trace (ZMod 2) E (b * v * x₁)) *
            zmodTwoSign (Algebra.trace (ZMod 2) E (v * F x₂) +
              Algebra.trace (ZMod 2) E (b * v * x₂))) =
          ∑ x₁ : E, ∑ γ : E, ∑ v : E,
            zmodTwoSign (Algebra.trace (ZMod 2) E (v * F x₁) +
              Algebra.trace (ZMod 2) E (b * v * x₁)) *
            zmodTwoSign (Algebra.trace (ZMod 2) E (v * F γ) +
              Algebra.trace (ZMod 2) E (b * v * γ)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hSwapInner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [← Fintype.sum_equiv (Equiv.addRight γ) _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← zmodTwoSign_add]
    congr 1
    rw [← map_add, ← map_add, ← map_add]
    congr 1
    calc v * F (z + γ) + b * v * (z + γ) + (v * F γ + b * v * γ)
        = v * (F (z + γ) + F γ + b * z) + 2 * (b * v * γ) := by ring
      _ = v * (F (z + γ) + F γ + b * z) := by rw [CharTwo.two_eq_zero]; ring
  rw [hExpand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hInner :
      ∑ z : E, ∑ v : E, zmodTwoSign (Algebra.trace (ZMod 2) E (v * (F (z + γ) + F γ + b * z))) =
        ∑ z : E, if F (z + γ) + F γ + b * z = 0 then (2 ^ n : ℤ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ sum_zmodTwoSign_trace_mul_eq_ite hn _
  rw [hInner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For an o-polynomial $F : E \to E$ on a finite field $E$ of characteristic $2$ with
$|E| = 2^n$ and any $b \ne 0$, $\sum_{v \in E} W_F(bv, v)^2 = 2^{2n + 1}$. -/
theorem sum_walshTransform_diag_sq_eq_of_isOPolynomial {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    {F : E → E} (hF : IsOPolynomial n F) {b : E} (hb : b ≠ 0) :
    ∑ v : E, walshTransform F (b * v) v ^ 2 = 2 ^ (2 * n + 1) := by
  classical
  rw [sum_walshTransform_diag_sq_eq_sum_diff_card hn F b]
  have hEach : ∀ γ : E,
      ((Finset.univ.filter (fun z : E ↦ F (z + γ) + F γ + b * z = 0)).card : ℤ) = 2 := by
    intro γ
    have hBij :
        (Finset.univ.filter (fun z : E ↦ F (z + γ) + F γ + b * z = 0)).card =
          {x : E | F x + b * x = F γ + b * γ}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun z _ ↦ z + γ) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
        calc F (z + γ) + b * (z + γ)
            = (F (z + γ) + F γ + b * z) + (F γ + b * γ) - 2 * F γ := by ring
          _ = F γ + b * γ := by rw [hz, CharTwo.two_eq_zero]; ring
      · intro z₁ _ z₂ _ h; exact add_right_cancel h
      · intro x hx
        simp only [Set.mem_ofPred_eq] at hx
        refine ⟨x + γ, ?_, by simp⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        have hxs : x + γ + γ = x := by simp
        rw [hxs]
        calc F x + F γ + b * (x + γ)
            = (F x + b * x) - (F γ + b * γ) + 2 * F γ + 2 * b * γ := by ring
          _ = 0 := by rw [hx, sub_self, CharTwo.two_eq_zero]; ring
    have h2or0 := (oPolynomial_iff_forall_two_or_zero_solutions hn F).mp hF (F γ + b * γ) b hb
    have hne0 : {x : E | F x + b * x = F γ + b * γ}.ncard ≠ 0 :=
      ((Set.ncard_pos (hs := Set.toFinite _)).mpr ⟨γ, rfl⟩).ne'
    have h2 : {x : E | F x + b * x = F γ + b * γ}.ncard = 2 := h2or0.resolve_left hne0
    rw [hBij, h2, Nat.cast_ofNat]
  simp_rw [hEach]
  rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← pow_add, ← two_mul, ← pow_succ]

/-- Second- and third-moment Walsh transform characterization of o-polynomials on a finite field
$E$ of characteristic $2$ with $|E| = 2^n$. -/
theorem isOPolynomial_iff_walsh_second_and_third_moments {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E → E) :
    IsOPolynomial n F ↔
      (∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 =
        ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1)) ∧
      (∑ b ∈ Finset.univ.erase (0 : E), ∑ v₁ : E, ∑ v₂ : E,
        walshTransform F (b * v₁) v₁ * walshTransform F (b * v₂) v₂ *
          walshTransform F (b * (v₁ + v₂)) (v₁ + v₂) =
        ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2)) := by
  have hCard : ((Finset.univ.erase (0 : E)).card : ℤ) = (2 ^ n : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : E)), Finset.card_univ, hn,
      Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hDiag := sum_units_sum_walshTransform_diag_sq hn F
  have hId : ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) - 2 ^ (4 * n + 2) + 2 ^ (3 * n + 2) = 0 := by
    have hpow : (2 ^ n : ℤ) * 2 ^ (3 * n + 2) = (2 ^ (4 * n + 2) : ℤ) := by
      have : n + (3 * n + 2) = 4 * n + 2 := by omega
      rw [← pow_add, this]
    calc ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2) - 2 ^ (4 * n + 2) + 2 ^ (3 * n + 2)
        = (2 ^ n : ℤ) * 2 ^ (3 * n + 2) - 2 ^ (4 * n + 2) := by ring
      _ = 0 := by rw [hpow, sub_self]
  constructor
  · intro hF
    have h2 :
        ∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E, walshTransform F (b * v) v ^ 2 =
          ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1) := by
      have hEach : ∀ b ∈ Finset.univ.erase (0 : E),
          ∑ v : E, walshTransform F (b * v) v ^ 2 = 2 ^ (2 * n + 1) :=
        fun b hb ↦ sum_walshTransform_diag_sq_eq_of_isOPolynomial hn hF (Finset.mem_erase.mp hb).1
      rw [Finset.sum_congr rfl hEach, Finset.sum_const, nsmul_eq_mul, hCard]
    have hZero : ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 = 0 := by
      linarith [h2, hDiag]
    have hChar := (walshCharacterizationLHS_eq_zero_iff_isOPolynomial hn F).mpr hF
    rw [walshCharacterizationLHS_def, hZero, mul_zero, add_zero] at hChar
    refine ⟨h2, ?_⟩
    linarith [hChar, hId]
  · rintro ⟨h2, h3⟩
    have hZero : ∑ v ∈ Finset.univ.erase (0 : E), walshTransform F 0 v ^ 2 = 0 := by
      linarith [h2, hDiag]
    rw [← walshCharacterizationLHS_eq_zero_iff_isOPolynomial hn F, walshCharacterizationLHS_def,
      h3, hZero, mul_zero, add_zero]
    exact hId

/-- Polynomial version of the second- and third-moment Walsh transform characterization of
o-polynomials. -/
theorem isOPolynomialPoly_iff_walsh_second_and_third_moments {E : Type*} [Field E] [Fintype E]
    [DecidableEq E] [CharP E 2] [Algebra (ZMod 2) E] {n : ℕ} (hn : Fintype.card E = 2 ^ n)
    (F : E[X]) :
    IsOPolynomialPoly n F ↔
      (∑ b ∈ Finset.univ.erase (0 : E), ∑ v : E,
          walshTransform (fun x ↦ F.eval x) (b * v) v ^ 2 =
        ((2 ^ n : ℤ) - 1) * 2 ^ (2 * n + 1)) ∧
      (∑ b ∈ Finset.univ.erase (0 : E), ∑ v₁ : E, ∑ v₂ : E,
        walshTransform (fun x ↦ F.eval x) (b * v₁) v₁ *
          walshTransform (fun x ↦ F.eval x) (b * v₂) v₂ *
          walshTransform (fun x ↦ F.eval x) (b * (v₁ + v₂)) (v₁ + v₂) =
        ((2 ^ n : ℤ) - 1) * 2 ^ (3 * n + 2)) :=
  (isOPolynomialPoly_def n F).trans
    (isOPolynomial_iff_walsh_second_and_third_moments hn (fun x ↦ F.eval x))

end MomentsCharacterization

/-! ### 5. Concrete Sanity Checks on $\mathbb{F}_{2^2}$ -/

section ConcreteChecks

/-- Classical `Fintype` instance on $\mathbb{F}_{2^2}$ for concrete sanity checks. -/
noncomputable local instance instFintypeGaloisFieldTwoTwo : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

/-- Classical `DecidableEq` instance on $\mathbb{F}_{2^2}$ for concrete sanity checks. -/
noncomputable local instance instDecidableEqGaloisFieldTwoTwo : DecidableEq (GaloisField 2 2) :=
  Classical.decEq _

/-- The polynomial $X^2$ over $\mathbb{F}_{2^2}$ is an o-polynomial. -/
theorem galoisField_two_two_sq_isOPolynomialPoly :
    IsOPolynomialPoly (F := GaloisField 2 2) 2 (Polynomial.X ^ 2) := by
  rw [isOPolynomialPoly_def]
  have heval : (fun t : GaloisField 2 2 ↦ (Polynomial.X ^ 2 : (GaloisField 2 2)[X]).eval t) =
      fun t : GaloisField 2 2 ↦ t ^ 2 := by
    ext t; simp
  rw [heval]
  exact isOPolynomial_sq_galoisField 2 (by decide)

/-- For the Frobenius squaring map $x \mapsto x^2$ on $\mathbb{F}_{2^2}$,
`walshCharacterizationLHS` vanishes. -/
theorem galoisField_two_two_sq_walshCharacterizationLHS_eq_zero :
    walshCharacterizationLHS (fun x : GaloisField 2 2 ↦ x ^ 2) 2 = 0 := by
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  exact (walshCharacterizationLHS_eq_zero_iff_isOPolynomial hcard _).mpr
    (isOPolynomial_sq_galoisField 2 (by decide))

/-- For the constant zero map on $\mathbb{F}_{2^2}$, `walshCharacterizationLHS` is strictly
positive. -/
theorem galoisField_two_two_zero_walshCharacterizationLHS_pos :
    0 < walshCharacterizationLHS (fun _ : GaloisField 2 2 ↦ (0 : GaloisField 2 2)) 2 := by
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
  have hnonneg := walshCharacterizationLHS_nonneg hcard
    (fun _ : GaloisField 2 2 ↦ (0 : GaloisField 2 2))
  have hne : walshCharacterizationLHS (fun _ : GaloisField 2 2 ↦ (0 : GaloisField 2 2)) 2 ≠ 0 :=
    fun h0 ↦ not_isOPolynomial_zero (F := GaloisField 2 2) 2
      ((walshCharacterizationLHS_eq_zero_iff_isOPolynomial hcard _).mp h0)
  omega

end ConcreteChecks

end Papers.arxiv_1709_03765
