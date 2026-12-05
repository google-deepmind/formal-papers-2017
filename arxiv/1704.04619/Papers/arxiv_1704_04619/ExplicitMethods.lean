module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tuzov, "Two-step General Linear
   Methods for Retarded Functional Differential Equations", arXiv:1704.04619,
   https://arxiv.org/abs/1704.04619. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_04619.HigherOrderConditions
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Two-Step Runge–Kutta Methods of Uniform Stage Order Four and Five

Formalization of Section 4 of Anton Tuzov, *Two-step General Linear Methods for Retarded Functional
Differential Equations* (`arXiv:1704.04619v1`), constructing two families of two-stage explicit
two-step Runge–Kutta (TSRK) methods and establishing the uniform stage order barrier for explicit
one-step Runge–Kutta methods on RFDEs under standard Lean axioms.

## Main declarations

- `gammaStageVal`, `gammaVal`, `gammaStageVal_eq_gammaStagePoly_eval`,
  `gammaVal_eq_gammaPoly_eval`: order error functionals $\Gamma_{i,k}(\alpha)$ and
  $\Gamma_k(\alpha) = \Gamma_{s+1,k}(\alpha)$ together with their equivalence to
  `TSRKMethod.gammaStagePoly` and `TSRKMethod.gammaPoly` for $k \ge 1$.
- `twoStageOrder4Method`, `twoStageOrder4Method_isBasicValid`, `twoStageOrder4Method_isExplicit`,
  `twoStageOrder4Method_isZeroStable`, `twoStageOrder4Method_hasUniformStageOrderCond`,
  `twoStageOrder4Method_order_conditions`, `twoStageOrder4Method_gamma5_one`,
  `twoStageOrder4Method_uniformOrderFour`: two-parameter family of two-stage explicit TSRK methods
  of uniform order $4$ and uniform stage order $3$, together with zero-stability, order-$4$
  convergence via Theorem 3.11, and obstruction to discrete order $5$.
- `twoStageOrder5Method`, `optimalC2`, `twoStageOrder5Method_isBasicValid`,
  `twoStageOrder5Method_isExplicit`, `twoStageOrder5Method_isZeroStable_iff`,
  `twoStageOrder5Method_optimalC2_not_isZeroStable`,
  `twoStageOrder5Method_three_quarters_isZeroStable`, `twoStageOrder5Method_order_conditions`,
  `twoStageOrder5Method_hasUniformStageOrderCond`, `twoStageOrder5Method_uniformOrderFive`,
  `twoStageOrder5Method_three_quarters_uniformOrderFive`, `twoStageOrder5Method_gamma25_one`,
  `twoStageOrder5Method_gamma6_one`: two-stage explicit TSRK method family of uniform order $5$
  and uniform stage order $4$, including instability at $c_2 = (11 - \sqrt{41})/10$ and order-$5$
  convergence at stable parameters such as $c_2 = 3/4$.
- `explicit_oneStep_gammaStageVal_eq`, `not_exists_explicit_oneStep_stageOrder_two`: proof that no
  explicit one-step Runge–Kutta method for RFDEs can attain uniform stage order $2$.
-/

@[expose] public section

namespace Papers.arxiv_1704_04619

open Polynomial

section OrderErrorFunctional

variable {s : ℕ}

/-- Stage order error functional $\Gamma_{i,k}(\alpha)$ for $i \in \{1, \dots, s+1\}$ and
$k \ge 1$. -/
noncomputable def gammaStageVal (M : TSRKMethod s) (i : Fin (s + 1)) (k : ℕ) (α : ℝ) : ℝ :=
  (1 / ((k - 1).factorial : ℝ)) *
    (((1 - (M.uExt i).eval α) * (-1 : ℝ) ^ k) / k +
      ∑ j : Fin s, (M.aTildeExt i j).eval α * (-(1 - M.c j)) ^ (k - 1) +
      ∑ j : Fin s, (M.aExt i j).eval α * (M.c j) ^ (k - 1) -
      α ^ k / k)

/-- Output order error functional $\Gamma_k(\alpha) = \Gamma_{s+1,k}(\alpha)$ for $k \ge 1$. -/
noncomputable def gammaVal (M : TSRKMethod s) (k : ℕ) (α : ℝ) : ℝ :=
  gammaStageVal M (Fin.last s) k α

/-- Explicit formula for $\Gamma_k(\alpha)$ in terms of $v, \widetilde{b}_j, b_j$. -/
lemma gammaVal_eq (M : TSRKMethod s) (k : ℕ) (α : ℝ) :
    gammaVal M k α =
      (1 / ((k - 1).factorial : ℝ)) *
        (((1 - M.v.eval α) * (-1 : ℝ) ^ k) / k +
          ∑ j : Fin s, (M.bTilde j).eval α * (-(1 - M.c j)) ^ (k - 1) +
          ∑ j : Fin s, (M.b j).eval α * (M.c j) ^ (k - 1) -
          α ^ k / k) := by
  simp [gammaVal, gammaStageVal]

/-- Evaluation of $\Gamma_{i,k}(\alpha)$ on stage index $i \in \{1, \dots, s\}$. -/
lemma gammaStageVal_castSucc (M : TSRKMethod s) (i : Fin s) (k : ℕ) (α : ℝ) :
    gammaStageVal M i.castSucc k α =
      (1 / ((k - 1).factorial : ℝ)) *
        (((1 - (M.u i).eval α) * (-1 : ℝ) ^ k) / k +
          ∑ j : Fin s, (M.aTilde i j).eval α * (-(1 - M.c j)) ^ (k - 1) +
          ∑ j : Fin s, (M.a i j).eval α * (M.c j) ^ (k - 1) -
          α ^ k / k) := by
  simp [gammaStageVal]

/-- At $\alpha = 0$, a valid TSRK method satisfies $\Gamma_{i,k}(0) = 0$ for all $k \ge 1$. -/
theorem gammaStageVal_eval_zero_of_isBasicValid (M : TSRKMethod s) (hM : M.IsBasicValid)
    (i : Fin (s + 1)) {k : ℕ} (hk : 1 ≤ k) :
    gammaStageVal M i k 0 = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [gammaStageVal, M.uExt_eval_zero hM i, M.aTildeExt_eval_zero hM i,
    M.aExt_eval_zero hM i, zero_pow hk0]

private lemma gammaVal_two_eq (M : TSRKMethod 2) (k : ℕ) (α : ℝ) :
    gammaVal M k α =
      (1 / ((k - 1).factorial : ℝ)) *
        (((1 - M.v.eval α) * (-1 : ℝ) ^ k) / k +
          ((M.bTilde 0).eval α * (-(1 - M.c 0)) ^ (k - 1) +
            (M.bTilde 1).eval α * (-(1 - M.c 1)) ^ (k - 1)) +
          ((M.b 0).eval α * (M.c 0) ^ (k - 1) +
            (M.b 1).eval α * (M.c 1) ^ (k - 1)) -
          α ^ k / k) := by
  rw [gammaVal_eq, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma gammaStageVal_two_stage2_eq (M : TSRKMethod 2) (k : ℕ) (α : ℝ) :
    gammaStageVal M ⟨1, by omega⟩ k α =
      (1 / ((k - 1).factorial : ℝ)) *
        (((1 - (M.u 1).eval α) * (-1 : ℝ) ^ k) / k +
          ((M.aTilde 1 0).eval α * (-(1 - M.c 0)) ^ (k - 1) +
            (M.aTilde 1 1).eval α * (-(1 - M.c 1)) ^ (k - 1)) +
          ((M.a 1 0).eval α * (M.c 0) ^ (k - 1) +
            (M.a 1 1).eval α * (M.c 1) ^ (k - 1)) -
          α ^ k / k) := by
  have hi : (⟨1, by omega⟩ : Fin 3) = (1 : Fin 2).castSucc := rfl
  rw [hi, gammaStageVal_castSucc, Fin.sum_univ_two, Fin.sum_univ_two]

end OrderErrorFunctional

section FamilyOrderFour

/-- Two-stage explicit TSRK method of uniform order $4$ and uniform stage order $3$ with free
polynomial parameters $\widetilde{a}_{2,2}, \widetilde{b}_2 \in \mathbb{R}[\alpha]$. -/
noncomputable def twoStageOrder4Method (aTilde22 bTilde2 : Polynomial ℝ) : TSRKMethod 2 where
  c := ![0, 1]
  a := ![![0, 0], ![X * (X + 1) ^ 2 - aTilde22, 0]]
  aTilde := ![![0, 0], ![X ^ 2 * (X + 1), aTilde22]]
  u := ![1, -(2 * X - 1) * (X + 1) ^ 2]
  b := ![-C (1 / 3) * X * (2 * X - 3) * (X + 1) ^ 2 - bTilde2, C (1 / 12) * X ^ 2 * (X + 1) ^ 2]
  bTilde := ![-C (1 / 12) * X ^ 2 * (X + 1) * (5 * X - 7), bTilde2]
  v := (X - 1) ^ 2 * (X + 1) ^ 2

@[simp] lemma twoStageOrder4Method_c0 (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).c 0 = 0 := rfl

@[simp] lemma twoStageOrder4Method_c1 (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).c 1 = 1 := rfl

@[simp] lemma twoStageOrder4Method_u0 (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).u 0 = 1 := rfl

@[simp] lemma twoStageOrder4Method_u1_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).u 1).eval α =
      -(2 * α - 1) * (α + 1) ^ 2 := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_v_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).v.eval α =
      (α - 1) ^ 2 * (α + 1) ^ 2 := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_aTilde10_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).aTilde 1 0).eval α =
      α ^ 2 * (α + 1) := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_aTilde11_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).aTilde 1 1).eval α =
      aTilde22.eval α := rfl

@[simp] lemma twoStageOrder4Method_a10_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).a 1 0).eval α =
      α * (α + 1) ^ 2 - aTilde22.eval α := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_a11 (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).a 1 1 = 0 := rfl

@[simp] lemma twoStageOrder4Method_bTilde0_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).bTilde 0).eval α =
      -(1 / 12) * α ^ 2 * (α + 1) * (5 * α - 7) := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_bTilde1_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).bTilde 1).eval α =
      bTilde2.eval α := rfl

@[simp] lemma twoStageOrder4Method_b0_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).b 0).eval α =
      -(1 / 3) * α * (2 * α - 3) * (α + 1) ^ 2 - bTilde2.eval α := by
  simp [twoStageOrder4Method]

@[simp] lemma twoStageOrder4Method_b1_eval (aTilde22 bTilde2 : Polynomial ℝ) (α : ℝ) :
    ((twoStageOrder4Method aTilde22 bTilde2).b 1).eval α =
      (1 / 12) * α ^ 2 * (α + 1) ^ 2 := by
  simp [twoStageOrder4Method]

/-- Whenever $\widetilde{a}_{2,2}(0) = 0$ and $\widetilde{b}_2(0) = 0$, the method
`twoStageOrder4Method aTilde22 bTilde2` satisfies all basic standing coefficient assumptions. -/
theorem twoStageOrder4Method_isBasicValid (aTilde22 bTilde2 : Polynomial ℝ)
    (ha : aTilde22.eval 0 = 0) (hb : Polynomial.eval 0 bTilde2 = 0) :
    (twoStageOrder4Method aTilde22 bTilde2).IsBasicValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp [twoStageOrder4Method, ha]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [twoStageOrder4Method, ha]
  · intro i; fin_cases i <;> simp [twoStageOrder4Method]
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, twoStageOrder4Method_b0_eval, one_div, mul_zero,
        zero_sub, mul_neg, zero_mul, neg_zero, zero_add, one_pow, mul_one, neg_eq_zero]
      exact hb
    · simp only [Fin.mk_one, Fin.isValue, twoStageOrder4Method_b1_eval, one_div,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
  · intro j; fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, twoStageOrder4Method_bTilde0_eval, one_div,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
    · simp only [Fin.mk_one, Fin.isValue, twoStageOrder4Method_bTilde1_eval]
      exact hb
  · simp

/-- The method `twoStageOrder4Method aTilde22 bTilde2` is explicit. -/
theorem twoStageOrder4Method_isExplicit (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [twoStageOrder4Method]

/-- At $\alpha = 1$, $v(1) = 0$ for `twoStageOrder4Method aTilde22 bTilde2`. -/
lemma twoStageOrder4Method_v_eval_one (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).v.eval 1 = 0 := by
  simp

/-- Zero-stability condition $0 \le \overline{u}_3(0) < 2$ at $h = 0, \omega = 0$ for
`twoStageOrder4Method aTilde22 bTilde2`. -/
theorem twoStageOrder4Method_uShiftedExt_last_zero (aTilde22 bTilde2 : Polynomial ℝ) :
    0 ≤ (twoStageOrder4Method aTilde22 bTilde2).uShiftedExt 0 (Fin.last 2) 0 ∧
      (twoStageOrder4Method aTilde22 bTilde2).uShiftedExt 0 (Fin.last 2) 0 < 2 := by
  have hval : (twoStageOrder4Method aTilde22 bTilde2).uShiftedExt 0 (Fin.last 2) 0 = 0 := by
    rw [TSRKMethod.uShiftedExt_of_ge _ 0 (Fin.last 2) (by simp)]
    simp only [TSRKMethod.cExt_last, TSRKMethod.uExt_last, zero_div, zero_add,
      twoStageOrder4Method_v_eval_one]
  rw [hval]
  norm_num

/-- All seven polynomial order conditions for uniform order $4$ and uniform stage order $3$ hold
identically for all $\alpha \in \mathbb{R}$, implying $\Gamma_k(\alpha) = 0$ ($k = 1, 2, 3, 4$),
$\Gamma_{2,k}(\alpha) = 0$ ($k = 1, 2, 3$), and $\Gamma_{1,k}(0) = 0$ ($k \ge 1$). -/
theorem twoStageOrder4Method_order_conditions (aTilde22 bTilde2 : Polynomial ℝ)
    (ha : aTilde22.eval 0 = 0) (hb : Polynomial.eval 0 bTilde2 = 0) :
    let M := twoStageOrder4Method aTilde22 bTilde2
    (∀ α : ℝ,
      (-(1 - M.v.eval α) + (M.bTilde 0).eval α + (M.bTilde 1).eval α +
        (M.b 0).eval α + (M.b 1).eval α = α) ∧
      ((1 - M.v.eval α) / 2 - (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 2 / 2) ∧
      (-(1 - M.v.eval α) / 3 + (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 3 / 3) ∧
      ((1 - M.v.eval α) / 4 - (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 4 / 4) ∧
      (-(1 - (M.u 1).eval α) + (M.aTilde 1 0).eval α + (M.aTilde 1 1).eval α +
        (M.a 1 0).eval α = α) ∧
      ((1 - (M.u 1).eval α) / 2 - (M.aTilde 1 0).eval α = α ^ 2 / 2) ∧
      (-(1 - (M.u 1).eval α) / 3 + (M.aTilde 1 0).eval α = α ^ 3 / 3)) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hk4 : k ≤ 4) (α : ℝ), gammaVal M k α = 0) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hk3 : k ≤ 3) (α : ℝ),
      gammaStageVal M ⟨1, by omega⟩ k α = 0) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k), gammaStageVal M ⟨0, by omega⟩ k 0 = 0) := by
  dsimp only
  have hf3 : Nat.factorial 3 = 6 := by decide
  have hcond : ∀ α : ℝ,
      let M := twoStageOrder4Method aTilde22 bTilde2
      (-(1 - M.v.eval α) + (M.bTilde 0).eval α + (M.bTilde 1).eval α +
        (M.b 0).eval α + (M.b 1).eval α = α) ∧
      ((1 - M.v.eval α) / 2 - (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 2 / 2) ∧
      (-(1 - M.v.eval α) / 3 + (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 3 / 3) ∧
      ((1 - M.v.eval α) / 4 - (M.bTilde 0).eval α + (M.b 1).eval α = α ^ 4 / 4) ∧
      (-(1 - (M.u 1).eval α) + (M.aTilde 1 0).eval α + (M.aTilde 1 1).eval α +
        (M.a 1 0).eval α = α) ∧
      ((1 - (M.u 1).eval α) / 2 - (M.aTilde 1 0).eval α = α ^ 2 / 2) ∧
      (-(1 - (M.u 1).eval α) / 3 + (M.aTilde 1 0).eval α = α ^ 3 / 3) := by
    intro α
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  refine ⟨hcond, ?_, ?_, ?_⟩
  · intro k hk1 hk4 α
    interval_cases k
    · rw [gammaVal_two_eq]; simp; ring
    · rw [gammaVal_two_eq]; simp; ring
    · rw [gammaVal_two_eq]; simp; ring
    · rw [gammaVal_two_eq]; simp [hf3]; ring
  · intro k hk1 hk3 α
    interval_cases k
    · rw [gammaStageVal_two_stage2_eq]; simp; ring
    · rw [gammaStageVal_two_stage2_eq]; simp; ring
    · rw [gammaStageVal_two_stage2_eq]; simp; ring
  · intro k hk1
    exact gammaStageVal_eval_zero_of_isBasicValid _
      (twoStageOrder4Method_isBasicValid aTilde22 bTilde2 ha hb) ⟨0, by omega⟩ hk1

/-- At $\alpha = 1$, $\Gamma_5(1) = \frac{1}{90} \ne 0$ (with $4!\,\Gamma_5(1) = \frac{4}{15}$), so
`twoStageOrder4Method aTilde22 bTilde2` cannot attain discrete order $5$. -/
theorem twoStageOrder4Method_gamma5_one (aTilde22 bTilde2 : Polynomial ℝ) :
    gammaVal (twoStageOrder4Method aTilde22 bTilde2) 5 1 = 1 / 90 ∧
      gammaVal (twoStageOrder4Method aTilde22 bTilde2) 5 1 ≠ 0 := by
  have hf4 : Nat.factorial 4 = 24 := by decide
  have hval : gammaVal (twoStageOrder4Method aTilde22 bTilde2) 5 1 = 1 / 90 := by
    rw [gammaVal_two_eq]
    simp [hf4]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Unnormalized $4!\,\Gamma_5(1) = \frac{4}{15}$ for `twoStageOrder4Method aTilde22 bTilde2`. -/
lemma twoStageOrder4Method_factorial_gamma5_one (aTilde22 bTilde2 : Polynomial ℝ) :
    ((4 : ℕ).factorial : ℝ) * gammaVal (twoStageOrder4Method aTilde22 bTilde2) 5 1 = 4 / 15 := by
  have hf4 : Nat.factorial 4 = 24 := by decide
  rw [(twoStageOrder4Method_gamma5_one aTilde22 bTilde2).1, hf4]
  norm_num

end FamilyOrderFour

section FamilyOrderFive

/-- Two-stage explicit TSRK method of uniform order $5$ and uniform stage order $4$ parameterized
by the second abscissa $c_2 \in \mathbb{R}$. -/
noncomputable def twoStageOrder5Method (c2 : ℝ) : TSRKMethod 2 where
  c := ![0, c2]
  a := ![![0, 0],
    ![X * (X + 1) ^ 2 *
        (1 - C ((3 * c2 - 2) / (2 * (2 * c2 - 1) * (c2 - 1))) * X), 0]]
  aTilde := ![![0, 0],
    ![X ^ 2 * (X + 1) -
        C ((3 * c2 - 1) / (2 * c2 * (2 * c2 - 1))) * X ^ 2 * (X + 1) ^ 2,
      C (1 / (2 * c2 * (c2 - 1) * (2 * c2 - 1))) * X ^ 2 * (X + 1) ^ 2]]
  u := ![1, (X + 1) ^ 2 * (1 - 2 * X + C (3 / (2 * c2 - 1)) * X ^ 2)]
  b := ![C (1 / (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 - 1))) * (X * (X + 1) ^ 2 *
        (C (20 * c2 ^ 4) - (C 30 * X + C 20) * C (c2 ^ 3) +
          (C 12 * X ^ 2 + C 21 * X - C 4) * C (c2 ^ 2) +
          (-C 4 * X ^ 2 + C 3 * X + C 4) * C c2 - C 2 * X * (X + 1))),
      C (1 / (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 + 1))) * (-X ^ 2 * (X + 1) ^ 2 *
        (C (5 * c2 ^ 2) - (C 4 * X + C 7) * C c2 + C 2 * X + C 2))]
  bTilde := ![C (1 / (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 + 1))) * (X ^ 2 * (X + 1) *
        (C (20 * c2 ^ 4) - (C 30 * X + C 10) * C (c2 ^ 3) +
          (C 12 * X ^ 2 + C 3 * X - C 13) * C (c2 ^ 2) +
          (C 4 * X ^ 2 + C 11 * X + C 3) * C c2 - C 2 * X * (X + 1))),
      C (1 / (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 - 1))) * (X ^ 2 * (X + 1) ^ 2 *
        (C (5 * c2 ^ 2) - (C 4 * X - C 3) * C c2 - C 2 * X))]
  v := -C (1 / (5 * c2 ^ 2 - 1)) * ((X + 1) ^ 2 *
      ((C 10 * X - C 5) * C (c2 ^ 2) - C (15 * c2) * X ^ 2 +
        (X + 1) * (C 6 * X ^ 2 - C 3 * X + 1)))

@[simp] lemma twoStageOrder5Method_c0 (c2 : ℝ) : (twoStageOrder5Method c2).c 0 = 0 := rfl

@[simp] lemma twoStageOrder5Method_c1 (c2 : ℝ) : (twoStageOrder5Method c2).c 1 = c2 := rfl

@[simp] lemma twoStageOrder5Method_u0 (c2 : ℝ) : (twoStageOrder5Method c2).u 0 = 1 := rfl

@[simp] lemma twoStageOrder5Method_u1_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).u 1).eval α =
      (α + 1) ^ 2 * (1 - 2 * α + 3 * α ^ 2 / (2 * c2 - 1)) := by
  dsimp only [twoStageOrder5Method]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, eval_mul, eval_add, eval_sub,
    eval_pow, eval_C, eval_X, eval_one, eval_ofNat, div_eq_mul_inv]
  ring

@[simp] lemma twoStageOrder5Method_v_eval (c2 α : ℝ) :
    (twoStageOrder5Method c2).v.eval α =
      -((α + 1) ^ 2 *
        ((10 * α - 5) * c2 ^ 2 - 15 * c2 * α ^ 2 +
          (α + 1) * (6 * α ^ 2 - 3 * α + 1))) /
      (5 * c2 ^ 2 - 1) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_aTilde10_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).aTilde 1 0).eval α =
      α ^ 2 * (α + 1) -
        α ^ 2 * (α + 1) ^ 2 * (3 * c2 - 1) / (2 * c2 * (2 * c2 - 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_aTilde11_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).aTilde 1 1).eval α =
      α ^ 2 * (α + 1) ^ 2 / (2 * c2 * (c2 - 1) * (2 * c2 - 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_a10_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).a 1 0).eval α =
      α * (α + 1) ^ 2 * (1 - α * (3 * c2 - 2) / (2 * (2 * c2 - 1) * (c2 - 1))) := by
  dsimp only [twoStageOrder5Method]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, eval_mul, eval_sub, eval_add,
    eval_pow, eval_C, eval_X, eval_one, div_eq_mul_inv]
  ring

@[simp] lemma twoStageOrder5Method_a11 (c2 : ℝ) : (twoStageOrder5Method c2).a 1 1 = 0 := rfl

@[simp] lemma twoStageOrder5Method_bTilde0_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).bTilde 0).eval α =
      α ^ 2 * (α + 1) *
        (20 * c2 ^ 4 - (30 * α + 10) * c2 ^ 3 +
          (12 * α ^ 2 + 3 * α - 13) * c2 ^ 2 +
          (4 * α ^ 2 + 11 * α + 3) * c2 - 2 * α * (α + 1)) /
        (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 + 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_bTilde1_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).bTilde 1).eval α =
      α ^ 2 * (α + 1) ^ 2 *
        (5 * c2 ^ 2 - (4 * α - 3) * c2 - 2 * α) /
        (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 - 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_b0_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).b 0).eval α =
      α * (α + 1) ^ 2 *
        (20 * c2 ^ 4 - (30 * α + 20) * c2 ^ 3 +
          (12 * α ^ 2 + 21 * α - 4) * c2 ^ 2 +
          (-4 * α ^ 2 + 3 * α + 4) * c2 - 2 * α * (α + 1)) /
        (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 - 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

@[simp] lemma twoStageOrder5Method_b1_eval (c2 α : ℝ) :
    ((twoStageOrder5Method c2).b 1).eval α =
      -α ^ 2 * (α + 1) ^ 2 *
        (5 * c2 ^ 2 - (4 * α + 7) * c2 + 2 * α + 2) /
        (4 * c2 * (5 * c2 ^ 2 - 1) * (c2 + 1)) := by
  simp [twoStageOrder5Method, div_eq_mul_inv]; ring

/-- Optimal abscissa $c_2 = \frac{11 - \sqrt{41}}{10}$ attaining discrete stage order $5$. -/
noncomputable def optimalC2 : ℝ := (11 - Real.sqrt 41) / 10

private lemma sqrt41_gt_six : (6 : ℝ) < Real.sqrt 41 := by
  have h6 : (6 : ℝ) = Real.sqrt (6 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h6]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt41_lt_seven : Real.sqrt 41 < 7 := by
  have h7 : (7 : ℝ) = Real.sqrt (7 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h7]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Quadratic relation $10 c_2^2 - 22 c_2 + 8 = 0$ for $c_2 = \frac{11 - \sqrt{41}}{10}$. -/
lemma optimalC2_sq : 10 * optimalC2 ^ 2 - 22 * optimalC2 + 8 = 0 := by
  have hsq : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  dsimp only [optimalC2]
  linear_combination (1 / 10 : ℝ) * hsq

/-- Equivalent quadratic relation $5 c_2^2 = 11 c_2 - 4$ for `optimalC2`. -/
lemma five_mul_optimalC2_sq : 5 * optimalC2 ^ 2 = 11 * optimalC2 - 4 := by
  linarith [optimalC2_sq]

/-- Positivity $0 < c_2$ for `optimalC2`. -/
lemma optimalC2_pos : 0 < optimalC2 := by
  have hlt := sqrt41_lt_seven
  dsimp only [optimalC2]
  linarith

/-- Upper bound $c_2 < 1$ for `optimalC2`. -/
lemma optimalC2_lt_one : optimalC2 < 1 := by
  have hgt := sqrt41_gt_six
  dsimp only [optimalC2]
  linarith

/-- Non-vanishing $c_2 \ne 0$ for `optimalC2`. -/
lemma optimalC2_ne_zero : optimalC2 ≠ 0 := ne_of_gt optimalC2_pos

/-- Non-vanishing $c_2 - 1 \ne 0$ for `optimalC2`. -/
lemma optimalC2_sub_one_ne_zero : optimalC2 - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt optimalC2_lt_one)

/-- Non-vanishing $2 c_2 - 1 \ne 0$ for `optimalC2`. -/
lemma two_mul_optimalC2_sub_one_ne_zero : 2 * optimalC2 - 1 ≠ 0 := by
  intro h
  have hgt := sqrt41_gt_six
  dsimp only [optimalC2] at h
  linarith

/-- Non-vanishing $c_2 + 1 \ne 0$ for `optimalC2`. -/
lemma optimalC2_add_one_ne_zero : optimalC2 + 1 ≠ 0 := by
  linarith [optimalC2_pos]

/-- Non-vanishing $71 - 11\sqrt{41} \ne 0$. -/
lemma seventyOne_sub_eleven_sqrt_41_ne_zero : 71 - 11 * Real.sqrt 41 ≠ 0 := by
  intro h
  have heq : 11 * Real.sqrt 41 = 71 := by linarith
  have hsq : (11 * Real.sqrt 41) ^ 2 = 71 ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) heq
  have h41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Non-vanishing $5 c_2^2 - 1 \ne 0$ for `optimalC2`. -/
lemma five_mul_optimalC2_sq_sub_one_ne_zero : 5 * optimalC2 ^ 2 - 1 ≠ 0 := by
  intro h
  have h5 : 11 * optimalC2 - 5 = 0 := by linarith [five_mul_optimalC2_sq]
  dsimp only [optimalC2] at h5
  apply seventyOne_sub_eleven_sqrt_41_ne_zero
  linarith

/-- Non-vanishing $17 - 2\sqrt{41} \ne 0$. -/
lemma seventeen_sub_two_sqrt_41_ne_zero : 17 - 2 * Real.sqrt 41 ≠ 0 := by
  have hlt := sqrt41_lt_seven
  linarith

/-- Whenever $c_2 \ge 0$ and $5 c_2^2 - 1 \ne 0$, `twoStageOrder5Method c2` satisfies all basic
standing coefficient assumptions. -/
theorem twoStageOrder5Method_isBasicValid (c2 : ℝ) (hc2 : 0 ≤ c2) (hd : 5 * c2 ^ 2 - 1 ≠ 0) :
    (twoStageOrder5Method c2).IsBasicValid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [hc2]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [twoStageOrder5Method]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [twoStageOrder5Method]
  · intro i; fin_cases i <;> simp [twoStageOrder5Method]
  · intro j; fin_cases j <;> simp [twoStageOrder5Method]
  · intro j; fin_cases j <;> simp [twoStageOrder5Method]
  · simp only [twoStageOrder5Method_v_eval]
    field_simp [hd]
    ring

/-- The optimal method `twoStageOrder5Method optimalC2` satisfies `IsBasicValid`. -/
theorem twoStageOrder5Method_optimalC2_isBasicValid :
    (twoStageOrder5Method optimalC2).IsBasicValid :=
  twoStageOrder5Method_isBasicValid optimalC2 optimalC2_pos.le five_mul_optimalC2_sq_sub_one_ne_zero

/-- The method `twoStageOrder5Method c2` is explicit for every $c_2 \in \mathbb{R}$. -/
theorem twoStageOrder5Method_isExplicit (c2 : ℝ) :
    (twoStageOrder5Method c2).IsExplicit := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [twoStageOrder5Method]

/-- All nine polynomial order conditions for uniform order $5$ and uniform stage order $4$ hold
for every $c_2 \notin \{0, 1, 1/2, -1\}$ with $5 c_2^2 - 1 \ne 0$, implying $\Gamma_k(\alpha) = 0$
($k = 1, 2, 3, 4, 5$), $\Gamma_{2,k}(\alpha) = 0$ ($k = 1, 2, 3, 4$), and $\Gamma_{1,k}(0) = 0$
($k \ge 1$). -/
theorem twoStageOrder5Method_order_conditions (c2 : ℝ)
    (hc2_0 : c2 ≠ 0) (hc2_1 : c2 - 1 ≠ 0) (hc2_half : 2 * c2 - 1 ≠ 0)
    (hc2_sq : 5 * c2 ^ 2 - 1 ≠ 0) (hc2_neg1 : c2 + 1 ≠ 0) :
    let M := twoStageOrder5Method c2
    (∀ α : ℝ,
      (-(1 - M.v.eval α) + (M.bTilde 0).eval α + (M.bTilde 1).eval α +
        (M.b 0).eval α + (M.b 1).eval α = α) ∧
      ((1 - M.v.eval α) / 2 - (M.bTilde 0).eval α - (1 - c2) * (M.bTilde 1).eval α +
        c2 * (M.b 1).eval α = α ^ 2 / 2) ∧
      (-(1 - M.v.eval α) / 3 + (M.bTilde 0).eval α + (1 - c2) ^ 2 * (M.bTilde 1).eval α +
        c2 ^ 2 * (M.b 1).eval α = α ^ 3 / 3) ∧
      ((1 - M.v.eval α) / 4 - (M.bTilde 0).eval α - (1 - c2) ^ 3 * (M.bTilde 1).eval α +
        c2 ^ 3 * (M.b 1).eval α = α ^ 4 / 4) ∧
      (-(1 - M.v.eval α) / 5 + (M.bTilde 0).eval α + (1 - c2) ^ 4 * (M.bTilde 1).eval α +
        c2 ^ 4 * (M.b 1).eval α = α ^ 5 / 5) ∧
      (-(1 - (M.u 1).eval α) + (M.aTilde 1 0).eval α + (M.aTilde 1 1).eval α +
        (M.a 1 0).eval α = α) ∧
      ((1 - (M.u 1).eval α) / 2 - (M.aTilde 1 0).eval α -
        (1 - c2) * (M.aTilde 1 1).eval α = α ^ 2 / 2) ∧
      (-(1 - (M.u 1).eval α) / 3 + (M.aTilde 1 0).eval α +
        (1 - c2) ^ 2 * (M.aTilde 1 1).eval α = α ^ 3 / 3) ∧
      ((1 - (M.u 1).eval α) / 4 - (M.aTilde 1 0).eval α -
        (1 - c2) ^ 3 * (M.aTilde 1 1).eval α = α ^ 4 / 4)) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hk5 : k ≤ 5) (α : ℝ), gammaVal M k α = 0) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hk4 : k ≤ 4) (α : ℝ),
      gammaStageVal M ⟨1, by omega⟩ k α = 0) ∧
    (∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hc2_nonneg : 0 ≤ c2),
      gammaStageVal M ⟨0, by omega⟩ k 0 = 0) := by
  dsimp only
  have hf3 : Nat.factorial 3 = 6 := by decide
  have hf4 : Nat.factorial 4 = 24 := by decide
  have hcond : ∀ α : ℝ,
      let M := twoStageOrder5Method c2
      (-(1 - M.v.eval α) + (M.bTilde 0).eval α + (M.bTilde 1).eval α +
        (M.b 0).eval α + (M.b 1).eval α = α) ∧
      ((1 - M.v.eval α) / 2 - (M.bTilde 0).eval α - (1 - c2) * (M.bTilde 1).eval α +
        c2 * (M.b 1).eval α = α ^ 2 / 2) ∧
      (-(1 - M.v.eval α) / 3 + (M.bTilde 0).eval α + (1 - c2) ^ 2 * (M.bTilde 1).eval α +
        c2 ^ 2 * (M.b 1).eval α = α ^ 3 / 3) ∧
      ((1 - M.v.eval α) / 4 - (M.bTilde 0).eval α - (1 - c2) ^ 3 * (M.bTilde 1).eval α +
        c2 ^ 3 * (M.b 1).eval α = α ^ 4 / 4) ∧
      (-(1 - M.v.eval α) / 5 + (M.bTilde 0).eval α + (1 - c2) ^ 4 * (M.bTilde 1).eval α +
        c2 ^ 4 * (M.b 1).eval α = α ^ 5 / 5) ∧
      (-(1 - (M.u 1).eval α) + (M.aTilde 1 0).eval α + (M.aTilde 1 1).eval α +
        (M.a 1 0).eval α = α) ∧
      ((1 - (M.u 1).eval α) / 2 - (M.aTilde 1 0).eval α -
        (1 - c2) * (M.aTilde 1 1).eval α = α ^ 2 / 2) ∧
      (-(1 - (M.u 1).eval α) / 3 + (M.aTilde 1 0).eval α +
        (1 - c2) ^ 2 * (M.aTilde 1 1).eval α = α ^ 3 / 3) ∧
      ((1 - (M.u 1).eval α) / 4 - (M.aTilde 1 0).eval α -
        (1 - c2) ^ 3 * (M.aTilde 1 1).eval α = α ^ 4 / 4) := by
    intro α
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [twoStageOrder5Method_v_eval, twoStageOrder5Method_bTilde0_eval,
        twoStageOrder5Method_bTilde1_eval, twoStageOrder5Method_b0_eval,
        twoStageOrder5Method_b1_eval]
      field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]
      ring
    · simp only [twoStageOrder5Method_v_eval, twoStageOrder5Method_bTilde0_eval,
        twoStageOrder5Method_bTilde1_eval, twoStageOrder5Method_b1_eval]
      field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]
      ring
    · simp only [twoStageOrder5Method_v_eval, twoStageOrder5Method_bTilde0_eval,
        twoStageOrder5Method_bTilde1_eval, twoStageOrder5Method_b1_eval]
      field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]
      ring
    · simp only [twoStageOrder5Method_v_eval, twoStageOrder5Method_bTilde0_eval,
        twoStageOrder5Method_bTilde1_eval, twoStageOrder5Method_b1_eval]
      field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]
      ring
    · simp only [twoStageOrder5Method_v_eval, twoStageOrder5Method_bTilde0_eval,
        twoStageOrder5Method_bTilde1_eval, twoStageOrder5Method_b1_eval]
      field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]
      ring
    · simp only [twoStageOrder5Method_u1_eval, twoStageOrder5Method_aTilde10_eval,
        twoStageOrder5Method_aTilde11_eval, twoStageOrder5Method_a10_eval]
      field_simp [hc2_0, hc2_1, hc2_half]
      ring
    · simp only [twoStageOrder5Method_u1_eval, twoStageOrder5Method_aTilde10_eval,
        twoStageOrder5Method_aTilde11_eval]
      field_simp [hc2_0, hc2_1, hc2_half]
      ring
    · simp only [twoStageOrder5Method_u1_eval, twoStageOrder5Method_aTilde10_eval,
        twoStageOrder5Method_aTilde11_eval]
      field_simp [hc2_0, hc2_1, hc2_half]
      ring
    · simp only [twoStageOrder5Method_u1_eval, twoStageOrder5Method_aTilde10_eval,
        twoStageOrder5Method_aTilde11_eval]
      field_simp [hc2_0, hc2_1, hc2_half]
      ring
  refine ⟨hcond, ?_, ?_, ?_⟩
  · intro k hk1 hk5 α
    interval_cases k
    · rw [gammaVal_two_eq]; simp; field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]; ring
    · rw [gammaVal_two_eq]; simp; field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]; ring
    · rw [gammaVal_two_eq]; simp; field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]; ring
    · rw [gammaVal_two_eq]; simp [hf3]; field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]; ring
    · rw [gammaVal_two_eq]; simp [hf4]; field_simp [hc2_0, hc2_1, hc2_sq, hc2_neg1]; ring
  · intro k hk1 hk4 α
    interval_cases k
    · rw [gammaStageVal_two_stage2_eq]; simp; field_simp [hc2_0, hc2_1, hc2_half]; ring
    · rw [gammaStageVal_two_stage2_eq]; simp; field_simp [hc2_0, hc2_1, hc2_half]; ring
    · rw [gammaStageVal_two_stage2_eq]; simp; field_simp [hc2_0, hc2_1, hc2_half]; ring
    · rw [gammaStageVal_two_stage2_eq]; simp [hf3]; field_simp [hc2_0, hc2_1, hc2_half]; ring
  · intro k hk1 hc2_nonneg
    exact gammaStageVal_eval_zero_of_isBasicValid _
      (twoStageOrder5Method_isBasicValid c2 hc2_nonneg hc2_sq) ⟨0, by omega⟩ hk1

/-- At $c_2 = \frac{11 - \sqrt{41}}{10}$, $\Gamma_{2,5}(1) = 0$, so `twoStageOrder5Method optimalC2`
attains discrete stage order $5$. -/
theorem twoStageOrder5Method_gamma25_one :
    gammaStageVal (twoStageOrder5Method optimalC2) ⟨1, by omega⟩ 5 1 = 0 := by
  have hf4 : Nat.factorial 4 = 24 := by decide
  rw [gammaStageVal_two_stage2_eq]
  simp only [twoStageOrder5Method_c0, twoStageOrder5Method_c1, twoStageOrder5Method_u1_eval,
    twoStageOrder5Method_aTilde10_eval, twoStageOrder5Method_aTilde11_eval,
    twoStageOrder5Method_a10_eval, twoStageOrder5Method_a11, Polynomial.eval_zero,
    Nat.add_one_sub_one, hf4]
  have hc0 : optimalC2 ≠ 0 := optimalC2_ne_zero
  have hc1 : optimalC2 - 1 ≠ 0 := optimalC2_sub_one_ne_zero
  have hch : 2 * optimalC2 - 1 ≠ 0 := two_mul_optimalC2_sub_one_ne_zero
  field_simp [hc0, hc1, hch]
  have hquad : 10 * optimalC2 ^ 2 - 22 * optimalC2 + 8 = 0 := optimalC2_sq
  linear_combination (2 * optimalC2 ^ 2 - 2 * optimalC2) * hquad

/-- At $c_2 = \frac{11 - \sqrt{41}}{10}$,
$\Gamma_6(1) = -\frac{2(17 - 2\sqrt{41})}{1125(71 - 11\sqrt{41})} \ne 0$
(with $5!\,\Gamma_6(1) = -\frac{16(17 - 2\sqrt{41})}{75(71 - 11\sqrt{41})}$), so
`twoStageOrder5Method optimalC2` cannot attain discrete order $6$. -/
theorem twoStageOrder5Method_gamma6_one :
    gammaVal (twoStageOrder5Method optimalC2) 6 1 =
      -(2 * (17 - 2 * Real.sqrt 41)) / (1125 * (71 - 11 * Real.sqrt 41)) ∧
      gammaVal (twoStageOrder5Method optimalC2) 6 1 ≠ 0 := by
  have hf5 : Nat.factorial 5 = 120 := by decide
  have hsqrt : Real.sqrt 41 = 11 - 10 * optimalC2 := by
    dsimp only [optimalC2]; ring
  have hval :
      gammaVal (twoStageOrder5Method optimalC2) 6 1 =
        -(2 * (17 - 2 * Real.sqrt 41)) / (1125 * (71 - 11 * Real.sqrt 41)) := by
    rw [gammaVal_two_eq]
    simp only [twoStageOrder5Method_c0, twoStageOrder5Method_c1, twoStageOrder5Method_v_eval,
      twoStageOrder5Method_bTilde0_eval, twoStageOrder5Method_bTilde1_eval,
      twoStageOrder5Method_b0_eval, twoStageOrder5Method_b1_eval, hsqrt,
      Nat.add_one_sub_one, hf5]
    have hc0 : optimalC2 ≠ 0 := optimalC2_ne_zero
    have hc1 : optimalC2 - 1 ≠ 0 := optimalC2_sub_one_ne_zero
    have hcsq : 5 * optimalC2 ^ 2 - 1 ≠ 0 := five_mul_optimalC2_sq_sub_one_ne_zero
    have hcp1 : optimalC2 + 1 ≠ 0 := optimalC2_add_one_ne_zero
    have hden : 71 - 11 * (11 - 10 * optimalC2) ≠ 0 := by
      rw [← hsqrt]; exact seventyOne_sub_eleven_sqrt_41_ne_zero
    field_simp [hc0, hc1, hcsq, hcp1, hden]
    have hquad : 10 * optimalC2 ^ 2 - 22 * optimalC2 + 8 = 0 := optimalC2_sq
    linear_combination
      (-1485000 * optimalC2 ^ 6 + 972000 * optimalC2 ^ 5 + 1863000 * optimalC2 ^ 4 -
        1193400 * optimalC2 ^ 3 - 378000 * optimalC2 ^ 2 + 221400 * optimalC2) * hquad
  refine ⟨hval, ?_⟩
  rw [hval]
  exact div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (by norm_num) seventeen_sub_two_sqrt_41_ne_zero))
    (mul_ne_zero (by norm_num) seventyOne_sub_eleven_sqrt_41_ne_zero)

/-- Unnormalized $5!\,\Gamma_6(1) = -\frac{16(17 - 2\sqrt{41})}{75(71 - 11\sqrt{41})}$ for
`twoStageOrder5Method optimalC2`. -/
lemma twoStageOrder5Method_factorial_gamma6_one :
    ((5 : ℕ).factorial : ℝ) * gammaVal (twoStageOrder5Method optimalC2) 6 1 =
      -(16 * (17 - 2 * Real.sqrt 41)) / (75 * (71 - 11 * Real.sqrt 41)) := by
  have hf5 : Nat.factorial 5 = 120 := by decide
  rw [twoStageOrder5Method_gamma6_one.1, hf5]
  have hden : (71 - 11 * Real.sqrt 41) ≠ 0 := seventyOne_sub_eleven_sqrt_41_ne_zero
  field_simp [hden]
  ring

end FamilyOrderFive

section RemarkOneStepBarrier

/-- For any explicit one-step Runge–Kutta method ($s \ge 2$) with $c_1 = 0$, the second-stage
order error functional satisfies $\Gamma_{2,k}(\alpha) = -\frac{\alpha^k}{k!}$ for all $k \ge 2$
and $\alpha \in \mathbb{R}$, and is nonzero whenever $\alpha \ne 0$. -/
theorem explicit_oneStep_gammaStageVal_eq {s : ℕ} (hs : 2 ≤ s) (M : TSRKMethod s)
    (hExp : M.IsExplicit) (hOne : M.IsOneStep) (hc0 : M.c ⟨0, by omega⟩ = 0)
    {k : ℕ} (hk : 2 ≤ k) (α : ℝ) :
    gammaStageVal M ⟨1, by omega⟩ k α = -(α ^ k) / (k.factorial : ℝ) := by
  have hi : (⟨1, by omega⟩ : Fin (s + 1)) = (⟨1, by omega⟩ : Fin s).castSucc := rfl
  rw [hi, gammaStageVal_castSucc]
  have hu : (M.u ⟨1, by omega⟩).eval α = 1 := by simp [hOne.1 ⟨1, by omega⟩]
  have haTilde :
      ∑ j : Fin s, (M.aTilde ⟨1, by omega⟩ j).eval α * (-(1 - M.c j)) ^ (k - 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hOne.2.1 ⟨1, by omega⟩ j]
  have ha :
      ∑ j : Fin s, (M.a ⟨1, by omega⟩ j).eval α * (M.c j) ^ (k - 1) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj0 : j.val = 0
    · have hjEq : j = ⟨0, by omega⟩ := Fin.ext hj0
      have hk1 : k - 1 ≠ 0 := by omega
      rw [hjEq, hc0, zero_pow hk1, mul_zero]
    · have hle : (⟨1, by omega⟩ : Fin s) ≤ j := by
        change 1 ≤ j.val
        omega
      simp [hExp ⟨1, by omega⟩ j hle]
  rw [hu, haTilde, ha]
  have hfact : ((k.factorial : ℕ) : ℝ) = ((k - 1).factorial : ℝ) * (k : ℝ) := by
    have hk0 : k ≠ 0 := by omega
    have hnat : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred hk0).symm
    exact_mod_cast (hnat.trans (Nat.mul_comm k (k - 1).factorial))
  rw [hfact]
  have hkNe : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfNe : (((k - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hkNe, hfNe]
  ring

/-- Non-vanishing $\Gamma_{2,k}(\alpha) \ne 0$ for every $k \ge 2$ and $\alpha \in (0, c_2]$ in any
explicit one-step Runge–Kutta method ($s \ge 2$) with $c_1 = 0$. -/
theorem explicit_oneStep_gammaStageVal_ne_zero {s : ℕ} (hs : 2 ≤ s) (M : TSRKMethod s)
    (hExp : M.IsExplicit) (hOne : M.IsOneStep) (hc0 : M.c ⟨0, by omega⟩ = 0)
    {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα : α ∈ Set.Ioc 0 (M.c ⟨1, by omega⟩)) :
    gammaStageVal M ⟨1, by omega⟩ k α ≠ 0 := by
  rw [explicit_oneStep_gammaStageVal_eq hs M hExp hOne hc0 hk α]
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have hfact0 : ((k.factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero k hα0)) hfact0

/-- Remark 4.1: There is no method of uniform stage order $2$ in the class of explicit one-step
Runge–Kutta methods ($s \ge 2$, $c_1 = 0$, $c_2 > 0$) for RFDEs, since $\Gamma_{2,2}(\alpha) =
-\alpha^2 / 2 \ne 0$ on $(0, c_2] \subseteq [0, c_2]$. -/
theorem not_exists_explicit_oneStep_stageOrder_two {s : ℕ} (hs : 2 ≤ s) (M : TSRKMethod s)
    (hExp : M.IsExplicit) (hOne : M.IsOneStep) (hc0 : M.c ⟨0, by omega⟩ = 0)
    (hc1 : 0 < M.c ⟨1, by omega⟩) :
    ¬ ∀ α ∈ Set.Icc 0 (M.c ⟨1, by omega⟩), gammaStageVal M ⟨1, by omega⟩ 2 α = 0 := by
  intro hAll
  have hmem : M.c ⟨1, by omega⟩ ∈ Set.Icc 0 (M.c ⟨1, by omega⟩) := ⟨hc1.le, le_rfl⟩
  have hmemIoc : M.c ⟨1, by omega⟩ ∈ Set.Ioc 0 (M.c ⟨1, by omega⟩) := ⟨hc1, le_rfl⟩
  exact explicit_oneStep_gammaStageVal_ne_zero hs M hExp hOne hc0 (le_refl 2) hmemIoc
    (hAll (M.c ⟨1, by omega⟩) hmem)

end RemarkOneStepBarrier

section ConvergenceAndStabilityInstantiations

variable {s : ℕ}

/-- For all $k \ge 1$, the real functional `gammaStageVal M i k α` equals
`(M.gammaStagePoly i k).eval α`. -/
lemma gammaStageVal_eq_gammaStagePoly_eval (M : TSRKMethod s) (i : Fin (s + 1)) {k : ℕ}
    (hk : 1 ≤ k) (α : ℝ) :
    gammaStageVal M i k α = (M.gammaStagePoly i k).eval α := by
  rw [gammaStageVal, M.gammaStagePoly_eval i hk α, one_div]

/-- For all $k \ge 1$, the real functional `gammaVal M k α` equals `(M.gammaPoly k).eval α`. -/
lemma gammaVal_eq_gammaPoly_eval (M : TSRKMethod s) {k : ℕ} (hk : 1 ≤ k) (α : ℝ) :
    gammaVal M k α = (M.gammaPoly k).eval α :=
  gammaStageVal_eq_gammaStagePoly_eval M (Fin.last s) hk α

/-- Every member of the family `twoStageOrder4Method aTilde22 bTilde2` is zero-stable since
$v(1) = 0 \in [0, 2)$. -/
theorem twoStageOrder4Method_isZeroStable (aTilde22 bTilde2 : Polynomial ℝ) :
    (twoStageOrder4Method aTilde22 bTilde2).IsZeroStable :=
  (TSRKMethod.isZeroStable_iff _).mpr (twoStageOrder4Method_uShiftedExt_last_zero aTilde22 bTilde2)

/-- Whenever $\widetilde{a}_{2,2}(0) = 0$ and $\widetilde{b}_2(0) = 0$, the method
`twoStageOrder4Method aTilde22 bTilde2` satisfies uniform stage order $3$
(`HasUniformStageOrderCond 3`), and $\Gamma_4(\alpha) = 0$ on $[0, 1]$. -/
theorem twoStageOrder4Method_hasUniformStageOrderCond (aTilde22 bTilde2 : Polynomial ℝ)
    (ha : aTilde22.eval 0 = 0) (hb : Polynomial.eval 0 bTilde2 = 0) :
    (twoStageOrder4Method aTilde22 bTilde2).HasUniformStageOrderCond 3 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ((twoStageOrder4Method aTilde22 bTilde2).gammaPoly 4).eval α = 0 := by
  have hCond := twoStageOrder4Method_order_conditions aTilde22 bTilde2 ha hb
  refine ⟨fun k hk ↦ ?_, fun α _ ↦ ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk3 : k ≤ 3 := (Finset.mem_Icc.mp hk).2
    refine ⟨fun α _ ↦ ?_, fun i α hα ↦ ?_⟩
    · rw [← gammaVal_eq_gammaPoly_eval _ hk1 α]
      exact hCond.2.1 k hk1 (by omega) α
    · fin_cases i
      · have hα0 : α = 0 := le_antisymm
          (by simpa [twoStageOrder4Method_c0] using hα.2) hα.1
        subst hα0
        rw [← gammaStageVal_eq_gammaStagePoly_eval _ _ hk1 0]
        exact hCond.2.2.2 k hk1
      · rw [← gammaStageVal_eq_gammaStagePoly_eval _ _ hk1 α]
        exact hCond.2.2.1 k hk1 hk3 α
  · rw [← gammaVal_eq_gammaPoly_eval _ (by omega : 1 ≤ 4) α]
    exact hCond.2.1 4 (by omega) (le_refl 4) α

/-- By Theorem 3.11, `twoStageOrder4Method aTilde22 bTilde2` (with $\widetilde{a}_{2,2}(0) = 0$
and $\widetilde{b}_2(0) = 0$) attains uniform stage convergence and uniform output convergence of
order $4$ on every $C^5$ RFDE solution. -/
theorem twoStageOrder4Method_uniformOrderFour (aTilde22 bTilde2 : Polynomial ℝ)
    (ha : aTilde22.eval 0 = 0) (hb : Polynomial.eval 0 bTilde2 = 0)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 5 y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 5 y (Set.Icc a b) z‖ ≤ K)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧
        (twoStageOrder4Method aTilde22 bTilde2).maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + (twoStageOrder4Method aTilde22 bTilde2).maxAbsNode) * h ≤ b)
    (z : ℝ → ℕ → StageHistorySpace 2 r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      (twoStageOrder4Method aTilde22 bTilde2).IsTSRKStepMatrix
        (twoStageOrder4Method_isBasicValid aTilde22 bTilde2 ha hb)
        f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    (qErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h)
          (t0 + ((k : ℝ) + (twoStageOrder4Method aTilde22 bTilde2).maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq (twoStageOrder4Method aTilde22 bTilde2)
          (twoStageOrder4Method_isBasicValid aTilde22 bTilde2 ha hb) y t0 h hh.le k hyk)
          (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + ((k : ℝ) + (twoStageOrder4Method aTilde22 bTilde2).maxAbsNode) * h)))
        (hyCurr : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + (((k + 1 : ℕ) : ℝ) +
              (twoStageOrder4Method aTilde22 bTilde2).maxAbsNode) * h))),
        dErr h (k + 1) = localDefect (twoStageOrder4Method aTilde22 bTilde2)
          (twoStageOrder4Method_isBasicValid aTilde22 bTilde2 ha hb) f y t0 h hh.le k
          hyPrev hyCurr)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 4)) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) 4 ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 4 := by
  have hOrd := twoStageOrder4Method_hasUniformStageOrderCond aTilde22 bTilde2 ha hb
  have hySmooth' : ContDiffOn ℝ ((3 : ℕ) + 2 : WithTop ℕ∞) y (Set.Icc a b) := by
    simpa only [show ((3 : ℕ) + 2 : WithTop ℕ∞) = 5 from by norm_num] using hySmooth
  have hK' : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (3 + 2) y (Set.Icc a b) z‖ ≤ K := by
    intro z hz; simpa using hK z hz
  exact (twoStageOrder4Method aTilde22 bTilde2).uniformOrder_succ_of_gamma_zero
    (twoStageOrder4Method_isBasicValid aTilde22 bTilde2 ha hb)
    hOrd.1 (hOrd.2 1 ⟨zero_le_one, le_rfl⟩) hr hf
    (twoStageOrder4Method_isZeroStable aTilde22 bTilde2)
    ht0T hSol hab hySmooth' hK' hN hNh hMesh z hSteps qErr hqErr dErr hdErr hStart

/-- Characterization of zero-stability for `twoStageOrder5Method c2`:
$0 \le v(1) < 2$. -/
theorem twoStageOrder5Method_isZeroStable_iff (c2 : ℝ) :
    (twoStageOrder5Method c2).IsZeroStable ↔
      0 ≤ (twoStageOrder5Method c2).v.eval 1 ∧ (twoStageOrder5Method c2).v.eval 1 < 2 := by
  rw [TSRKMethod.isZeroStable_iff]
  have hv : (twoStageOrder5Method c2).uShiftedExt 0 (Fin.last 2) 0 =
      (twoStageOrder5Method c2).v.eval 1 := by
    rw [TSRKMethod.uShiftedExt_of_ge _ 0 (Fin.last 2) (by simp),
      TSRKMethod.uExt_last, TSRKMethod.cExt_last, zero_div, zero_add]
  rw [hv]

/-- At the discrete-stage-order-5 parameter $c_2 = \frac{11 - \sqrt{41}}{10}$,
$v(1) = \frac{16(c_2 - 1)}{11 c_2 - 5} < 0$. -/
lemma twoStageOrder5Method_optimalC2_v_eval_one_lt_zero :
    (twoStageOrder5Method optimalC2).v.eval 1 < 0 := by
  have hveq : (twoStageOrder5Method optimalC2).v.eval 1 =
      16 * (optimalC2 - 1) / (11 * optimalC2 - 5) := by
    rw [twoStageOrder5Method_v_eval]
    have h1 : 5 * optimalC2 ^ 2 - 1 = 11 * optimalC2 - 5 := by linarith [five_mul_optimalC2_sq]
    have h2 : 5 * optimalC2 ^ 2 - 15 * optimalC2 + 8 = 4 * (1 - optimalC2) := by
      linarith [five_mul_optimalC2_sq]
    have hnum : -((1 + 1 : ℝ) ^ 2 * ((10 * 1 - 5) * optimalC2 ^ 2 - 15 * optimalC2 * 1 ^ 2 +
        (1 + 1) * (6 * 1 ^ 2 - 3 * 1 + 1))) = 16 * (optimalC2 - 1) := by
      have hh : (10 * (1 : ℝ) - 5) * optimalC2 ^ 2 - 15 * optimalC2 * 1 ^ 2 +
          (1 + 1) * (6 * 1 ^ 2 - 3 * 1 + 1) = 4 * (1 - optimalC2) := by
        linarith [h2]
      linarith [hh]
    rw [hnum, h1]
  have hnum_neg : 16 * (optimalC2 - 1) < 0 := by linarith [optimalC2_lt_one]
  have hden_pos : 0 < 11 * optimalC2 - 5 := by
    have h71 : 11 * Real.sqrt 41 < 71 := by
      have hsq : (11 * Real.sqrt 41) ^ 2 < 71 ^ 2 := by
        have h41 : Real.sqrt 41 ^ 2 = 41 := Real.sq_sqrt (by norm_num)
        nlinarith
      exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)
    dsimp only [optimalC2]
    linarith
  rw [hveq]
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- At $c_2 = \frac{11 - \sqrt{41}}{10}$, `twoStageOrder5Method optimalC2` fails zero-stability
($v(1) < 0$). -/
theorem twoStageOrder5Method_optimalC2_not_isZeroStable :
    ¬ (twoStageOrder5Method optimalC2).IsZeroStable := by
  rw [twoStageOrder5Method_isZeroStable_iff]
  intro h
  linarith [h.1, twoStageOrder5Method_optimalC2_v_eval_one_lt_zero]

/-- At $c_2 = 3/4$, `twoStageOrder5Method (3 / 4)` satisfies `IsBasicValid` and `IsZeroStable`
with $v(1) = \frac{28}{29} \in [0, 2)$. -/
theorem twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable :
    (twoStageOrder5Method (3 / 4)).IsBasicValid ∧
      (twoStageOrder5Method (3 / 4)).IsZeroStable := by
  have hValid : (twoStageOrder5Method (3 / 4)).IsBasicValid :=
    twoStageOrder5Method_isBasicValid (3 / 4) (by norm_num) (by norm_num)
  have hv : (twoStageOrder5Method (3 / 4)).v.eval 1 = 28 / 29 := by
    rw [twoStageOrder5Method_v_eval]
    norm_num
  have hZero : (twoStageOrder5Method (3 / 4)).IsZeroStable := by
    rw [twoStageOrder5Method_isZeroStable_iff, hv]
    norm_num
  exact ⟨hValid, hZero⟩

/-- For any parameter $c_2 \ge 0$ avoiding $\{0, 1, 1/2, -1\}$ and $5 c_2^2 - 1 \ne 0$,
`twoStageOrder5Method c2` satisfies uniform stage order $4$ (`HasUniformStageOrderCond 4`) and
$\Gamma_5(\alpha) = 0$ on $[0, 1]$. -/
theorem twoStageOrder5Method_hasUniformStageOrderCond (c2 : ℝ) (hc2_nn : 0 ≤ c2)
    (hc2_0 : c2 ≠ 0) (hc2_1 : c2 - 1 ≠ 0) (hc2_half : 2 * c2 - 1 ≠ 0)
    (hc2_sq : 5 * c2 ^ 2 - 1 ≠ 0) (hc2_neg1 : c2 + 1 ≠ 0) :
    (twoStageOrder5Method c2).HasUniformStageOrderCond 4 ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ((twoStageOrder5Method c2).gammaPoly 5).eval α = 0 := by
  have hCond := twoStageOrder5Method_order_conditions c2 hc2_0 hc2_1 hc2_half hc2_sq hc2_neg1
  refine ⟨fun k hk ↦ ?_, fun α _ ↦ ?_⟩
  · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk4 : k ≤ 4 := (Finset.mem_Icc.mp hk).2
    refine ⟨fun α _ ↦ ?_, fun i α hα ↦ ?_⟩
    · rw [← gammaVal_eq_gammaPoly_eval _ hk1 α]
      exact hCond.2.1 k hk1 (by omega) α
    · fin_cases i
      · have hα0 : α = 0 := le_antisymm
          (by simpa [twoStageOrder5Method_c0] using hα.2) hα.1
        subst hα0
        rw [← gammaStageVal_eq_gammaStagePoly_eval _ _ hk1 0]
        exact hCond.2.2.2 k hk1 hc2_nn
      · rw [← gammaStageVal_eq_gammaStagePoly_eval _ _ hk1 α]
        exact hCond.2.2.1 k hk1 hk4 α
  · rw [← gammaVal_eq_gammaPoly_eval _ (by omega : 1 ≤ 5) α]
    exact hCond.2.1 5 (by omega) (le_refl 5) α

/-- By Theorem 3.11, for any valid, zero-stable parameter $c_2$ of `twoStageOrder5Method c2`
(in particular $c_2 = 3/4$), the method attains uniform stage convergence and uniform output
convergence of order $5$ on every $C^6$ RFDE solution. -/
theorem twoStageOrder5Method_uniformOrderFive (c2 : ℝ) (hc2_nn : 0 ≤ c2)
    (hc2_0 : c2 ≠ 0) (hc2_1 : c2 - 1 ≠ 0) (hc2_half : 2 * c2 - 1 ≠ 0)
    (hc2_sq : 5 * c2 ^ 2 - 1 ≠ 0) (hc2_neg1 : c2 + 1 ≠ 0)
    (hZero : (twoStageOrder5Method c2).IsZeroStable)
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 6 y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 6 y (Set.Icc a b) z‖ ≤ K)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧
        (twoStageOrder5Method c2).maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + (twoStageOrder5Method c2).maxAbsNode) * h ≤ b)
    (z : ℝ → ℕ → StageHistorySpace 2 r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      (twoStageOrder5Method c2).IsTSRKStepMatrix
        (twoStageOrder5Method_isBasicValid c2 hc2_nn hc2_sq)
        f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    (qErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h)
          (t0 + ((k : ℝ) + (twoStageOrder5Method c2).maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq (twoStageOrder5Method c2)
          (twoStageOrder5Method_isBasicValid c2 hc2_nn hc2_sq) y t0 h hh.le k hyk) (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + ((k : ℝ) + (twoStageOrder5Method c2).maxAbsNode) * h)))
        (hyCurr : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + (((k + 1 : ℕ) : ℝ) + (twoStageOrder5Method c2).maxAbsNode) * h))),
        dErr h (k + 1) = localDefect (twoStageOrder5Method c2)
          (twoStageOrder5Method_isBasicValid c2 hc2_nn hc2_sq) f y t0 h hh.le k
          hyPrev hyCurr)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 5)) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) 5 ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 5 := by
  have hOrd := twoStageOrder5Method_hasUniformStageOrderCond c2 hc2_nn hc2_0 hc2_1 hc2_half hc2_sq
    hc2_neg1
  have hySmooth' : ContDiffOn ℝ ((4 : ℕ) + 2 : WithTop ℕ∞) y (Set.Icc a b) := by
    simpa only [show ((4 : ℕ) + 2 : WithTop ℕ∞) = 6 from by norm_num] using hySmooth
  have hK' : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin (4 + 2) y (Set.Icc a b) z‖ ≤ K := by
    intro z hz; simpa using hK z hz
  exact (twoStageOrder5Method c2).uniformOrder_succ_of_gamma_zero
    (twoStageOrder5Method_isBasicValid c2 hc2_nn hc2_sq)
    hOrd.1 (hOrd.2 1 ⟨zero_le_one, le_rfl⟩) hr hf hZero
    ht0T hSol hab hySmooth' hK' hN hNh hMesh z hSteps qErr hqErr dErr hdErr hStart

/-- Concrete order-$5$ convergence instantiation of `twoStageOrder5Method (3 / 4)`. -/
theorem twoStageOrder5Method_three_quarters_uniformOrderFive
    {r : ℝ} (hr : 0 < r) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → HistorySpace r E → E} {L : ℝ} (hf : IsRFDELipschitz f L)
    {a b t0 T : ℝ} (ht0T : t0 ≤ T) {φInit : HistorySpace r E} {y : ℝ → E}
    (hSol : IsRFDESolution f a b φInit y) (hab : a < b)
    (hySmooth : ContDiffOn ℝ 6 y (Set.Icc a b))
    {K : ℝ} (hK : ∀ z ∈ Set.Icc a b, ‖iteratedDerivWithin 6 y (Set.Icc a b) z‖ ≤ K)
    {N : ℝ → ℕ} (hN : ∀ h, 2 ≤ N h)
    (hNh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), (N h : ℝ) * h ≤ T - t0)
    (hMesh : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
      a ≤ t0 - h ∧ t0 - r - h ∈ Set.Icc a b ∧
        (twoStageOrder5Method (3 / 4)).maxAbsNode * h ≤ r ∧
        t0 + ((N h : ℝ) + (twoStageOrder5Method (3 / 4)).maxAbsNode) * h ≤ b)
    (z : ℝ → ℕ → StageHistorySpace 2 r E)
    (hSteps : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      (twoStageOrder5Method (3 / 4)).IsTSRKStepMatrix
        twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable.1
        f (t0 + (k : ℝ) * h) h hh.le (z h k) (z h (k + 1)))
    (qErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hqErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k ≤ N h →
      ∃ hyk : ContinuousOn y (Set.Icc (t0 - r - h)
          (t0 + ((k : ℝ) + (twoStageOrder5Method (3 / 4)).maxAbsNode) * h)),
        qErr h k = globalError (exactStageSeq (twoStageOrder5Method (3 / 4))
          twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable.1 y t0 h hh.le k hyk)
          (z h k))
    (dErr : ℝ → ℕ → StageHistorySpace 2 r E)
    (hdErr : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), ∀ (hh : 0 < h) (k : ℕ), k < N h →
      ∃ (hyPrev : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + ((k : ℝ) + (twoStageOrder5Method (3 / 4)).maxAbsNode) * h)))
        (hyCurr : ContinuousOn y (Set.Icc (t0 - r - h)
            (t0 + (((k + 1 : ℕ) : ℝ) +
              (twoStageOrder5Method (3 / 4)).maxAbsNode) * h))),
        dErr h (k + 1) = localDefect (twoStageOrder5Method (3 / 4))
          twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable.1 f y t0 h hh.le k
          hyPrev hyCurr)
    (hStart : (fun h ↦ ‖qErr h 0‖) =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ 5)) :
    HasUniformStageConvergence qErr N (fun h ↦ by have := hN h; omega) 5 ∧
      HasUniformConvergence qErr N (fun h ↦ by have := hN h; omega) 5 :=
  twoStageOrder5Method_uniformOrderFive (3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    twoStageOrder5Method_three_quarters_isBasicValid_and_isZeroStable.2
    hr hf ht0T hSol hab hySmooth hK hN hNh hMesh z hSteps qErr hqErr dErr hdErr hStart

end ConvergenceAndStabilityInstantiations

end Papers.arxiv_1704_04619
