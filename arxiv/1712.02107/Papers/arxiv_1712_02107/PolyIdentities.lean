module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02107.Defs

/-!
# Polynomial Identities and Sign Certificates for $F''$ and $G''$

This module implements computable $\mathbb{Z}[X]$ polynomial arithmetic over `List Int`, rational
derivative formulas (`rderiv1`, `rderiv2`), the exact degree-18 and degree-22 numerator polynomials
`polyA` and `polyB` arising in the second derivatives of the interpolated forward differences
$F(x) = f(x + 1) - f(x)$ and $G(x) = g(x + 1) - g(x)$ from Xu You's *Approximation and bounds for
the Wallis ratio* (`arXiv:1712.02107v1`), rigorous coefficient-sign certificates, and exact
second-derivative algebraic and calculus identities.

## Main declarations

* Computable `List Int` polynomial algebra: `pTrim`, `pEval`, `pAdd`, `pSub`, `pScale`, `pMul`,
  `pPow`, `pDeriv`, `pShift`, `pEvalHomog`, `rderiv1`, `rderiv2`, evaluation `@[simp]` lemmas,
  `pEval_pos_of_all_pos`, `pEval_neg_of_all_neg`, `hasDerivAt_pEval`, `rderiv1_quot_eq`, and
  `rderiv2_quot_eq`.
* Exact Section 3 polynomials: `baseN`, `psi1TwoList`, `p2List`, `n1C2`, `n2C2Half`, `polyAList`,
  `polyA`, `psi1ThreeList`, `p3List`, `n1C3`, `n2C3Div30`, `polyBList`, `polyB`.
* Sign certificates: `polyA_neg_of_nonneg`, `polyA_sub_one_neg_of_one_le`, `polyB_pos_of_one_le`,
  and the counterexample witnesses `polyB_coeff_four_neg` and `polyB_one_fifth_neg`.
* First- and second-derivative rational formulas and identities: `baseSecondDeriv`,
  `cf2FirstDeriv`, `cf2SecondDeriv`, `cf3FirstDeriv`, `cf3SecondDeriv`, `baseSecondDeriv_eq_of_gt`,
  `baseSecondDeriv_sub_cf2SecondDeriv_eq`, `baseSecondDeriv_sub_cf3SecondDeriv_eq`,
  `hasDerivAt_cf2`, `hasDerivAt_cf2FirstDeriv`, `hasDerivAt_cf3`, `hasDerivAt_cf3FirstDeriv`.

## Source correspondence

* Section 3 (`main.tex`): `polyA`, `polyB`, `baseSecondDeriv`, `cf2SecondDeriv`, `cf3SecondDeriv`,
  `baseSecondDeriv_sub_cf2SecondDeriv_eq`, `baseSecondDeriv_sub_cf3SecondDeriv_eq`,
  `polyA_neg_of_nonneg`, `polyA_sub_one_neg_of_one_le`, `polyB_pos_of_one_le`.

## Formalization notes

* Section 3 (`main.tex`) asserts that the degree-22 numerator polynomial $B(x)$ has all positive
  coefficients and that $G(x)$ is strictly convex on $(0, \infty)$. In fact, the coefficients of
  $B(x)$ in degrees $4$ through $7$ are negative (`polyB_coeff_four_neg`), and $B(1 / 5) < 0$
  (`polyB_one_fifth_neg`), so the second-derivative numerator is negative at $x = 1 / 5$.
  Nevertheless, the shifted polynomial $B(y + 1)$ has strictly positive coefficients, giving
  $0 < B(x)$ for all $x \ge 1$ (`polyB_pos_of_one_le`), which suffices for the convexity argument
  on $[1, \infty)$.
-/

public section

namespace Papers.arxiv_1712_02107

/-! ### Computable integer polynomial algebra -/

/-- Remove trailing zero coefficients from an integer coefficient list. -/
def pTrim : List Int → List Int
  | [] => []
  | a :: p =>
    let p' := pTrim p
    if p'.isEmpty ∧ a = 0 then [] else a :: p'

/-- Evaluate an integer-coefficient polynomial `[a₀, a₁, ...]` at `x : ℝ`. -/
@[expose]
noncomputable def pEval (p : List Int) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | a :: rest => (a : ℝ) + x * pEval rest x

/-- Evaluation of the empty polynomial is `0`. -/
@[simp]
theorem pEval_nil (x : ℝ) : pEval [] x = 0 :=
  rfl

/-- Evaluation step along `a :: p`. -/
@[simp]
theorem pEval_cons (a : Int) (p : List Int) (x : ℝ) :
    pEval (a :: p) x = (a : ℝ) + x * pEval p x :=
  rfl

/-- Trimming trailing zeros does not alter polynomial evaluation. -/
@[simp]
theorem pEval_trim (p : List Int) (x : ℝ) : pEval (pTrim p) x = pEval p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [pTrim]
    split_ifs with h
    · obtain ⟨hp, rfl⟩ := h
      have hp0 : pTrim p = [] := List.isEmpty_iff.mp hp
      simp [← ih, hp0]
    · simp [ih]

private def pAddAux : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAddAux p q

private lemma pEval_pAddAux (p q : List Int) (x : ℝ) :
    pEval (pAddAux p q) x = pEval p x + pEval q x := by
  induction p generalizing q with
  | nil => simp [pAddAux]
  | cons a p ih =>
    cases q with
    | nil => simp [pAddAux]
    | cons b q =>
      simp only [pAddAux, pEval_cons, Int.cast_add, ih]
      ring

/-- Sum of two integer-coefficient polynomials, normalized with `pTrim`. -/
def pAdd (p q : List Int) : List Int :=
  pTrim (pAddAux p q)

/-- Evaluation of a polynomial sum. -/
@[simp]
theorem pEval_add (p q : List Int) (x : ℝ) :
    pEval (pAdd p q) x = pEval p x + pEval q x := by
  rw [pAdd, pEval_trim, pEval_pAddAux]

private def pScaleAux (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: pScaleAux c p

private lemma pEval_pScaleAux (c : Int) (p : List Int) (x : ℝ) :
    pEval (pScaleAux c p) x = (c : ℝ) * pEval p x := by
  induction p with
  | nil => simp [pScaleAux]
  | cons a p ih =>
    simp only [pScaleAux, pEval_cons, Int.cast_mul, ih]
    ring

/-- Scalar multiple of an integer-coefficient polynomial, normalized with `pTrim`. -/
def pScale (c : Int) (p : List Int) : List Int :=
  pTrim (pScaleAux c p)

/-- Evaluation of a scalar-multiplied polynomial. -/
@[simp]
theorem pEval_scale (c : Int) (p : List Int) (x : ℝ) :
    pEval (pScale c p) x = (c : ℝ) * pEval p x := by
  rw [pScale, pEval_trim, pEval_pScaleAux]

private def pSubAux : List Int → List Int → List Int
  | [], q => pScaleAux (-1) q
  | p, [] => p
  | a :: p, b :: q => (a - b) :: pSubAux p q

private lemma pEval_pSubAux (p q : List Int) (x : ℝ) :
    pEval (pSubAux p q) x = pEval p x - pEval q x := by
  induction p generalizing q with
  | nil =>
    simp [pSubAux, pEval_pScaleAux]
  | cons a p ih =>
    cases q with
    | nil => simp [pSubAux]
    | cons b q =>
      simp only [pSubAux, pEval_cons, Int.cast_sub, ih]
      ring

/-- Difference of two integer-coefficient polynomials, normalized with `pTrim`. -/
def pSub (p q : List Int) : List Int :=
  pTrim (pSubAux p q)

/-- Evaluation of a polynomial difference. -/
@[simp]
theorem pEval_sub (p q : List Int) (x : ℝ) :
    pEval (pSub p q) x = pEval p x - pEval q x := by
  rw [pSub, pEval_trim, pEval_pSubAux]

private def pMulAux : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => pAddAux (pScaleAux a q) (0 :: pMulAux p q)

private lemma pEval_pMulAux (p q : List Int) (x : ℝ) :
    pEval (pMulAux p q) x = pEval p x * pEval q x := by
  induction p with
  | nil => simp [pMulAux]
  | cons a p ih =>
    simp only [pMulAux, pEval_pAddAux, pEval_pScaleAux, pEval_cons, Int.cast_zero, zero_add, ih]
    ring

/-- Product of two integer-coefficient polynomials, normalized with `pTrim`. -/
def pMul (p q : List Int) : List Int :=
  pTrim (pMulAux p q)

/-- Evaluation of a polynomial product. -/
@[simp]
theorem pEval_mul (p q : List Int) (x : ℝ) :
    pEval (pMul p q) x = pEval p x * pEval q x := by
  rw [pMul, pEval_trim, pEval_pMulAux]

/-- Natural-number power of an integer-coefficient polynomial. -/
def pPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pMul p (pPow p n)

/-- Evaluation of a polynomial power. -/
@[simp]
theorem pEval_pow (p : List Int) (n : Nat) (x : ℝ) :
    pEval (pPow p n) x = pEval p x ^ n := by
  induction n with
  | zero => simp [pPow]
  | succ n ih => simp [pPow, ih, pow_succ']

private def pDerivAux : List Int → List Int
  | [] => []
  | _ :: p => pAddAux p (0 :: pDerivAux p)

/-- Formal derivative of an integer-coefficient polynomial, normalized with `pTrim`. -/
def pDeriv (p : List Int) : List Int :=
  pTrim (pDerivAux p)

private lemma hasDerivAt_pEvalAux (p : List Int) (x : ℝ) :
    HasDerivAt (fun t => pEval p t) (pEval (pDerivAux p) x) x := by
  induction p with
  | nil =>
    simpa [pDerivAux] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    have hmul : HasDerivAt (fun t => t * pEval p t)
        (1 * pEval p x + x * pEval (pDerivAux p) x) x :=
      (hasDerivAt_id x).mul ih
    have hadd : HasDerivAt (fun t => (a : ℝ) + t * pEval p t)
        (1 * pEval p x + x * pEval (pDerivAux p) x) x :=
      hmul.const_add (a : ℝ)
    convert hadd using 1
    · rfl
    · rw [show pDerivAux (a :: p) = pAddAux p (0 :: pDerivAux p) from rfl,
        pEval_pAddAux, pEval_cons, Int.cast_zero, zero_add]
      ring

/-- Derivative of polynomial evaluation equals evaluation of `pDeriv`. -/
theorem hasDerivAt_pEval (p : List Int) (x : ℝ) :
    HasDerivAt (fun t => pEval p t) (pEval (pDeriv p) x) x := by
  rw [pDeriv, pEval_trim]
  exact hasDerivAt_pEvalAux p x

private def pShiftAux (c : Int) : List Int → List Int
  | [] => []
  | a :: rest =>
    let r := pShiftAux c rest
    pAddAux (a :: r) (pScaleAux c r)

private lemma pEval_pShiftAux (c : Int) (p : List Int) (x : ℝ) :
    pEval (pShiftAux c p) x = pEval p (x + c) := by
  induction p with
  | nil => simp [pShiftAux]
  | cons a rest ih =>
    simp only [pShiftAux, pEval_pAddAux, pEval_pScaleAux, pEval_cons, ih]
    ring

/-- Polynomial shift $p(X + c)$ for an integer constant $c$, normalized with `pTrim`. -/
def pShift (c : Int) (p : List Int) : List Int :=
  pTrim (pShiftAux c p)

/-- Evaluation of a shifted polynomial satisfies `pEval (pShift c p) x = pEval p (x + c)`. -/
@[simp]
theorem pEval_shift (c : Int) (p : List Int) (x : ℝ) :
    pEval (pShift c p) x = pEval p (x + c) := by
  rw [pShift, pEval_trim, pEval_pShiftAux]

/-- Homogeneous integer evaluation helper satisfying
`(den : ℝ) ^ p.length * pEval p ((num : ℝ) / (den : ℝ)) = (den : ℝ) * (pEvalHomog num den p)`. -/
def pEvalHomog (num den : Int) : List Int → Int
  | [] => 0
  | a :: rest => a * den ^ rest.length + num * pEvalHomog num den rest

/-- Exact scaling relation between `pEvalHomog` and rational evaluation of `pEval`. -/
theorem pEvalHomog_spec (num den : Int) (hden : (den : ℝ) ≠ 0) (p : List Int) :
    (den : ℝ) ^ p.length * pEval p ((num : ℝ) / (den : ℝ)) =
      (den : ℝ) * (pEvalHomog num den p : ℝ) := by
  induction p with
  | nil => simp [pEvalHomog]
  | cons a rest ih =>
    have hterm :
        (den : ℝ) ^ (rest.length + 1) *
            (((num : ℝ) / (den : ℝ)) * pEval rest ((num : ℝ) / (den : ℝ))) =
          (num : ℝ) * ((den : ℝ) ^ rest.length * pEval rest ((num : ℝ) / (den : ℝ))) := by
      rw [pow_succ']
      field_simp [hden]
    simp only [List.length_cons, pEval_cons, mul_add, hterm, ih, pEvalHomog,
      Int.cast_add, Int.cast_mul, Int.cast_pow]
    rw [pow_succ']
    ring

/-- Strict positivity of `pEval p x` for `0 ≤ x` when `p` is nonempty with all positive
coefficients. -/
theorem pEval_pos_of_all_pos {p : List Int} (hp : p ≠ []) (hall : p.all (0 < ·) = true)
    {x : ℝ} (hx : 0 ≤ x) : 0 < pEval p x := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ha : (0 : ℝ) < a := Int.cast_pos.mpr hall.1
    cases rest with
    | nil => simpa [pEval] using ha
    | cons b rest' =>
      have hrest : 0 < pEval (b :: rest') x := ih (List.cons_ne_nil _ _) hall.2
      rw [pEval_cons]
      positivity

/-- Strict negativity of `pEval p x` for `0 ≤ x` when `p` is nonempty with all negative
coefficients. -/
theorem pEval_neg_of_all_neg {p : List Int} (hp : p ≠ []) (hall : p.all (· < 0) = true)
    {x : ℝ} (hx : 0 ≤ x) : pEval p x < 0 := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have ha : (a : ℝ) < 0 := Int.cast_lt_zero.mpr hall.1
    cases rest with
    | nil => simpa [pEval] using ha
    | cons b rest' =>
      have hrest : pEval (b :: rest') x < 0 := ih (List.cons_ne_nil _ _) hall.2
      have hmul : x * pEval (b :: rest') x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx hrest.le
      rw [pEval_cons]
      linarith

/-- First-derivative numerator $P'(x) x Q(x) - P(x) (2 Q(x) + x Q'(x))$ for
$P(x) / (x^2 Q(x))$. -/
def rderiv1 (p q : List Int) : List Int :=
  pSub (pMul (pMul (pDeriv p) [0, 1]) q)
    (pMul p (pAdd (pScale 2 q) (pMul [0, 1] (pDeriv q))))

/-- Second-derivative numerator $N_1'(x) x Q(x) - N_1(x) (3 Q(x) + 2 x Q'(x))$ for
$N_1(x) / (x^3 Q(x)^2)$. -/
def rderiv2 (p q : List Int) : List Int :=
  let n1 := rderiv1 p q
  pSub (pMul (pMul (pDeriv n1) [0, 1]) q)
    (pMul n1 (pAdd (pScale 3 q) (pMul [0, 2] (pDeriv q))))

/-- Evaluation identity for `rderiv1`. -/
theorem pEval_rderiv1 (p q : List Int) (x : ℝ) :
    pEval (rderiv1 p q) x =
      pEval (pDeriv p) x * x * pEval q x -
        pEval p x * (2 * pEval q x + x * pEval (pDeriv q) x) := by
  simp only [rderiv1, pEval_sub, pEval_mul, pEval_add, pEval_scale, pEval_cons, pEval_nil]
  ring

/-- Evaluation identity for `rderiv2`. -/
theorem pEval_rderiv2 (p q : List Int) (x : ℝ) :
    pEval (rderiv2 p q) x =
      pEval (pDeriv (rderiv1 p q)) x * x * pEval q x -
        pEval (rderiv1 p q) x * (3 * pEval q x + 2 * x * pEval (pDeriv q) x) := by
  simp only [rderiv2, pEval_sub, pEval_mul, pEval_add, pEval_scale, pEval_cons, pEval_nil]
  ring

/-- Algebraic quotient-rule simplification for the first derivative of
`(pEval p x / c) / (x ^ 2 * pEval q x)`. -/
theorem rderiv1_quot_eq (p q : List Int) (c : ℝ) {x : ℝ} (hx : x ≠ 0) (hq : pEval q x ≠ 0) :
    ((pEval (pDeriv p) x / c) * (x ^ 2 * pEval q x) -
        (pEval p x / c) * (2 * x * pEval q x + x ^ 2 * pEval (pDeriv q) x)) /
      (x ^ 2 * pEval q x) ^ 2 =
      (pEval (rderiv1 p q) x / c) / (x ^ 3 * pEval q x ^ 2) := by
  rw [pEval_rderiv1]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

/-- Algebraic quotient-rule simplification for the second derivative of
`(pEval p x / c) / (x ^ 2 * pEval q x)`. -/
theorem rderiv2_quot_eq (p q : List Int) (c : ℝ) {x : ℝ} (hx : x ≠ 0) (hq : pEval q x ≠ 0) :
    ((pEval (pDeriv (rderiv1 p q)) x / c) * (x ^ 3 * pEval q x ^ 2) -
        (pEval (rderiv1 p q) x / c) *
          (3 * x ^ 2 * pEval q x ^ 2 + x ^ 3 * (2 * pEval q x * pEval (pDeriv q) x))) /
      (x ^ 3 * pEval q x ^ 2) ^ 2 =
      (pEval (rderiv2 p q) x / c) / (x ^ 4 * pEval q x ^ 3) := by
  rw [pEval_rderiv2]
  by_cases hc : c = 0
  · simp [hc]
  · field_simp

/-- Differentiation rule for `(pEval p t / c) / (t ^ 2 * pEval q t)`. -/
theorem hasDerivAt_rat2 (p q : List Int) (c : ℝ) {x : ℝ}
    (hx : x ≠ 0) (hq : pEval q x ≠ 0) :
    HasDerivAt (fun t => (pEval p t / c) / (t ^ 2 * pEval q t))
      ((pEval (rderiv1 p q) x / c) / (x ^ 3 * pEval q x ^ 2)) x := by
  have hnum : HasDerivAt (fun t => pEval p t / c) (pEval (pDeriv p) x / c) x :=
    (hasDerivAt_pEval p x).div_const c
  have hden : HasDerivAt (fun t => t ^ 2 * pEval q t)
      (2 * x * pEval q x + x ^ 2 * pEval (pDeriv q) x) x := by
    have hp2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    convert hp2.mul (hasDerivAt_pEval q x) using 1
  have hden_ne : x ^ 2 * pEval q x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx) hq
  convert hnum.div hden hden_ne using 1
  exact (rderiv1_quot_eq p q c hx hq).symm

/-- Differentiation rule for `(pEval (rderiv1 p q) t / c) / (t ^ 3 * pEval q t ^ 2)`. -/
theorem hasDerivAt_rat3_rderiv1 (p q : List Int) (c : ℝ) {x : ℝ}
    (hx : x ≠ 0) (hq : pEval q x ≠ 0) :
    HasDerivAt (fun t => (pEval (rderiv1 p q) t / c) / (t ^ 3 * pEval q t ^ 2))
      ((pEval (rderiv2 p q) x / c) / (x ^ 4 * pEval q x ^ 3)) x := by
  have hnum : HasDerivAt (fun t => pEval (rderiv1 p q) t / c)
      (pEval (pDeriv (rderiv1 p q)) x / c) x :=
    (hasDerivAt_pEval (rderiv1 p q) x).div_const c
  have hden : HasDerivAt (fun t => t ^ 3 * pEval q t ^ 2)
      (3 * x ^ 2 * pEval q x ^ 2 + x ^ 3 * (2 * pEval q x * pEval (pDeriv q) x)) x := by
    have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hq2 : HasDerivAt (fun t => pEval q t ^ 2) (2 * pEval q x * pEval (pDeriv q) x) x := by
      have h := (hasDerivAt_pEval q x).mul (hasDerivAt_pEval q x)
      convert h using 1
      · ext t; simp [Pi.mul_apply, sq]
      · ring
    convert hp3.mul hq2 using 1
  have hden_ne : x ^ 3 * pEval q x ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 2 hq)
  convert hnum.div hden hden_ne using 1
  exact (rderiv2_quot_eq p q c hx hq).symm

/-! ### Exact Section 3 polynomial definitions -/

/-- Degree-6 numerator of the common rational base term in `F''` and `G''`. -/
def baseN : List Int :=
  [100, 15, -10767, -60156, -126036, -115344, -38880]

/-- Coefficient list of $\Psi_1(x; 2) = 10642 - 1119 x + 49203 x^2$. -/
def psi1TwoList : List Int :=
  [10642, -1119, 49203]

/-- Coefficient list of the scaled numerator $109340 x - 4309$ of $\mathrm{cf}_2(x)$. -/
def p2List : List Int :=
  [-4309, 109340]

/-- First-derivative numerator list for $\mathrm{cf}_2(x)$. -/
def n1C2 : List Int :=
  rderiv1 p2List psi1TwoList

/-- All coefficients of `rderiv2 p2List psi1TwoList` are even. -/
theorem rderiv2_p2_even :
    (rderiv2 p2List psi1TwoList).all (· % 2 == 0) = true := by
  decide

/-- Halved second-derivative numerator list for $\mathrm{cf}_2(x)$. -/
def n2C2Half : List Int :=
  (rderiv2 p2List psi1TwoList).map (· / 2)

/-- Coefficient list of $\Psi_1(x; 3)$. -/
def psi1ThreeList : List Int :=
  [113505180, 4083418255, 178132605, 5180725368]

/-- Coefficient list of the scaled numerator of $\mathrm{cf}_3(x)$. -/
def p3List : List Int :=
  [19719725879, 611914548, 34538169120]

/-- First-derivative numerator list for $\mathrm{cf}_3(x)$. -/
def n1C3 : List Int :=
  rderiv1 p3List psi1ThreeList

/-- All coefficients of `rderiv2 p3List psi1ThreeList` are divisible by `30`. -/
theorem rderiv2_p3_div30 :
    (rderiv2 p3List psi1ThreeList).all (· % 30 == 0) = true := by
  decide

/-- Second-derivative numerator list for $\mathrm{cf}_3(x)$, divided by `30`. -/
def n2C3Div30 : List Int :=
  (rderiv2 p3List psi1ThreeList).map (· / 30)

private def cfDenomFactorList : List Int :=
  pMul (pPow [1, 2] 2)
    (pMul [1, 3] (pMul [4, 3] (pMul (pPow [-1, 6] 2) (pPow [5, 6] 2))))

private def polyAListExpr : List Int :=
  let psi2TwoList := pShift 1 psi1TwoList
  let termBase := pScale 80 (pMul baseN (pMul (pPow [0, 1] 2) (pMul (pPow [1, 1] 2)
    (pMul (pPow psi1TwoList 3) (pPow psi2TwoList 3)))))
  let termSucc := pMul (pShift 1 n2C2Half)
    (pMul (pPow [0, 1] 4) (pMul cfDenomFactorList (pPow psi1TwoList 3)))
  let termCurr := pMul n2C2Half
    (pMul (pPow [1, 1] 4) (pMul cfDenomFactorList (pPow psi2TwoList 3)))
  pAdd (pSub termBase termSucc) termCurr

/-- Degree-18 coefficient list representing $A(x - 1)$. -/
def polyAList : List Int := [
  -29650738887693271853609692800,
  47998230970191933549583981280,
  4032340660710334313653805161968,
  19498215616427311319869205993960,
  -173856081027365465845542721549580,
  -2610998810685841988427520416918060,
  -17558461026453934081289267370137394,
  -84043904860055330004693837635051769,
  -317045333615522360699852552584259289,
  -964321586395343139067129871051513805,
  -2357722434996687584592880976582672157,
  -4566023764436908194156942098418474039,
  -6867743955074722263582447364828844595,
  -7850858623478632550684145424322330739,
  -6649965608335093179865190484625939029,
  -4029057212493835207299889346233208508,
  -1648436420504395006473329057403377460,
  -407845837623295931927904140913533232,
  -46100347448962296746422345868200512
]

private theorem polyAList_eq_expr : polyAList = polyAListExpr := by
  decide

private def cfDenomFactorVal : List Int :=
  [100, -185, -4451, -4392, 54972, 199152, 283824, 186624, 46656]

private theorem cfDenomFactorVal_eq : cfDenomFactorVal = cfDenomFactorList := by
  decide

private def psi1ThreeCubeVal : List Int := [
  1462335574301571191832000,
  157825249359692958856386000,
  5684744725051322055831394500,
  68783771602207713419699767975,
  23328776120797085153080416075,
  260172188488579875383380772925,
  31755505440714906710985123285,
  329288973055743223317385641960,
  14343192111753525284948698560,
  139050230269858007198557036032
]

private theorem psi1ThreeCubeVal_eq : psi1ThreeCubeVal = pPow psi1ThreeList 3 := by
  decide

private def psi2ThreeCubeVal : List Int := [
  872566669399639653053917069312,
  5473808129789415465413057154048,
  15752549285767573984523713111392,
  27407483027662775778829947241873,
  31849988818950288555807854037807,
  25689321427563783328289703653187,
  14418607038628088782590039203373,
  5449842799664659684745028527592,
  1265795264540475590071962022848,
  139050230269858007198557036032
]

private theorem psi2ThreeCubeVal_eq :
    psi2ThreeCubeVal = pPow (pShift 1 psi1ThreeList) 3 := by
  decide

private def psi12ThreeProdVal : List Int := [
  1275985281612931257885488724583558054236508392259584000,
  145717596536047110074625987616596443879429117599162368000,
  5847259417362848136127736700278119468350293819369216256000,
  93661857343957860570648781613595635119930632361774083467200,
  490786470347868342777729057030499915694402793542724445549200,
  1599103419997205789098444490977970610355704221144097233754900,
  3889653748830696173474296710786518359199221260962039912903395,
  7537991564556819494728175008112245877179784510941928712933600,
  12038732804370134186180188808843912206068173260841756713426395,
  16166050570523924614938977214597479096680135232873916303874164,
  18425564398168711115725806223251555996950246152526038134817281,
  17853449244476958415840860975830049037955590617812382484454664,
  14641919141874031923753426511489044212753864414459831014596081,
  10050734564989007779647789393458896221868194255203211258888144,
  5649861020663974264261264392480412980497609575062337697686464,
  2504306804249501254937246065266116210405331025218507162310656,
  821745148410076649844047528019546437611417330788926405996544,
  178003547174793101353481906742282871347136720506815369773056,
  19334966538100536009425367105912235798270313005812946305024
]

private theorem psi12ThreeProdVal_eq :
    psi12ThreeProdVal = pMul psi1ThreeCubeVal psi2ThreeCubeVal := by
  decide

private def baseMulFactorVal : List Int :=
  [0, 0, 1600, 3440, -170192, -1306800, -4113840, -6841152, -6329664, -3089664, -622080]

private theorem baseMulFactorVal_eq :
    baseMulFactorVal =
      pScale 16 (pMul baseN (pMul (pPow [0, 1] 2) (pPow [1, 1] 2))) := by
  decide

private def succFactorVal : List Int := [
  0,
  0,
  0,
  0,
  178473121775004599271400028998900,
  649264195183422389929061959108735,
  -7279434312836429494771714230720834,
  -52243057322915952915878656611828690,
  -58329508838626339327590007787682872,
  612769428312825812544213337363259711,
  3481049173412878341284295214464446590,
  9837055899299542478780085763722180372,
  18365277399106250094365578954060553976,
  24642848168399388419305072516079364528,
  24588114622117673872088422703305494432,
  18436690006062606620936464616757660096,
  10322496810641140930312590941448879744,
  4211271567398649838729542128150524416,
  1189138509053260168663728523571023872,
  208904846385019143212362030503002112,
  17300073449254653823615672194957312
]

private theorem succFactorVal_eq :
    succFactorVal =
      pMul (pShift 1 n2C3Div30) (pMul (pPow [0, 1] 4) cfDenomFactorVal) := by
  decide

private def currFactorVal : List Int := [
  5081152537414948072313592000,
  498437220281380088423567582800,
  13996980427642745042677487544280,
  7130387961722576307135560679330,
  -660145452402272027384032344249815,
  -2944762811582024685288437594901421,
  414248244090351152317031289007460,
  44784792303868285696476070580029876,
  206457376770808949743100910899114017,
  585671824615318184677017561608744291,
  1247228459908192353001921192755847858,
  2128906448008998484607556688611122004,
  3006032324600068133536993444085332872,
  3583743813947968857606687714144021744,
  3640274151845948265556588217136536160,
  3134141532477837845426070399015354816,
  2239120543899646435640505094979132544,
  1269989028371288316764244471253111296,
  527823822999693431379411087672102912,
  139704552588000527917899341723172864,
  17300073449254653823615672194957312
]

private theorem currFactorVal_eq :
    currFactorVal = pMul n2C3Div30 (pMul (pPow [1, 1] 4) cfDenomFactorVal) := by
  decide

/-- Degree-22 coefficient list representing $B(x)$. -/
def polyBList : List Int := [
  4433644346283689147433182313042117242583388728063688704000,
  462732959273740404060588579136107389526894786590652119449600,
  15023730984190742637906820482310148643235959652655186998773760,
  91066980156721759172866863674793109184363731566208021375800000,
  -293040214658230150397186120487425089530868314015604246508391280,
  -5527584879937313908361617958704650687721560745139979177320222072,
  -25586954734994271859762687094329666266746755697629699663626144518,
  -42499080240812506317473787938669449134021934695057009184684813465,
  111210567330303682936547847514696962180518288753801320509599833659,
  933837382552549380554888390999472826136833975635275853734561575203,
  3301977370123589515148740269248113509880978939860558448913791417659,
  8117360693955743895422342961199161486651316758821735993218009552809,
  15486595548509725049228715275056706379937562629574920821689402088189,
  23900946290985118404298995849251942999349872430516067906378689522609,
  30340958708644562695100229130674641957277450332909801603641374942855,
  31794104408754219360720005697829067121108639140093246803546765759620,
  27335569754666476231058113983812962152207712920928557652639977114684,
  18994288994474738018157324579432311938019653041629228297745605297616,
  10401831594893151194144507381634217383454292346520593855905994115008,
  4317736059963303131723944849997525918093064503829083711363198438400,
  1275585275071843940537407475605875523380553225621064927405616399360,
  238812814418341063154579968629049743396217088799461448367229878272,
  21287653644841202910330956790183318710807607563250169130323869696
]

private theorem polyBList_eq_factored :
    polyBList =
      pAdd (pSub (pMul baseMulFactorVal psi12ThreeProdVal)
        (pMul succFactorVal psi1ThreeCubeVal))
        (pMul currFactorVal psi2ThreeCubeVal) := by
  decide

/-- The degree-18 polynomial $A(x)$ whose shifted value $A(x - 1)$ appears in $F''(x)$. -/
@[expose]
noncomputable def polyA (x : ℝ) : ℝ :=
  pEval (pShift 1 polyAList) x

/-- Definitional expansion of `polyA`. -/
theorem polyA_def (x : ℝ) : polyA x = pEval (pShift 1 polyAList) x :=
  rfl

/-- Shift identity `polyA (x - 1) = pEval polyAList x`. -/
theorem polyA_sub_one_eq (x : ℝ) : polyA (x - 1) = pEval polyAList x := by
  rw [polyA_def, pEval_shift, Int.cast_one, sub_add_cancel]

/-- The degree-22 polynomial $B(x)$ appearing in the numerator of $G''(x)$. -/
@[expose]
noncomputable def polyB (x : ℝ) : ℝ :=
  pEval polyBList x

/-- Definitional expansion of `polyB`. -/
theorem polyB_def (x : ℝ) : polyB x = pEval polyBList x :=
  rfl

/-! ### Exact bridges with `Defs.lean` polynomials and corrections -/

private lemma pEval_map_div (d : Int) (p : List Int)
    (hdiv : p.all (· % d == 0) = true) (x : ℝ) :
    (d : ℝ) * pEval (p.map (· / d)) x = pEval p x := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hdiv
    have hmul : (d : ℝ) * ((a / d : Int) : ℝ) = (a : ℝ) := by
      have hint : d * (a / d) = a := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hdiv.1)
      exact_mod_cast hint
    simp only [List.map_cons, pEval_cons, mul_add, hmul, ← mul_assoc, mul_comm (d : ℝ) x,
      mul_assoc x (d : ℝ), ih hdiv.2]

/-- Evaluation bridge `2 * pEval n2C2Half x = pEval (rderiv2 p2List psi1TwoList) x`. -/
theorem pEval_n2C2Half (x : ℝ) :
    2 * pEval n2C2Half x = pEval (rderiv2 p2List psi1TwoList) x := by
  simpa [n2C2Half] using pEval_map_div 2 _ rderiv2_p2_even x

/-- Evaluation bridge `30 * pEval n2C3Div30 x = pEval (rderiv2 p3List psi1ThreeList) x`. -/
theorem pEval_n2C3Div30 (x : ℝ) :
    30 * pEval n2C3Div30 x = pEval (rderiv2 p3List psi1ThreeList) x := by
  simpa [n2C3Div30] using pEval_map_div 30 _ rderiv2_p3_div30 x

/-- Polynomial representation of `psi1Two`. -/
theorem psi1Two_eq_pEval (x : ℝ) : psi1Two x = pEval psi1TwoList x := by
  rw [psi1Two_def]
  simp only [psi1TwoList, pEval_cons, pEval_nil]
  ring

/-- Polynomial representation of `psi2Two`. -/
theorem psi2Two_eq_pEval (x : ℝ) : psi2Two x = pEval (pShift 1 psi1TwoList) x := by
  rw [psi2Two_eq, pEval_shift, Int.cast_one, ← psi1Two_eq_pEval]

/-- Polynomial representation of `psi1Three`. -/
theorem psi1Three_eq_pEval (x : ℝ) : psi1Three x = pEval psi1ThreeList x := by
  rw [psi1Three_def]
  simp only [psi1ThreeList, pEval_cons, pEval_nil]
  ring

/-- Polynomial representation of `psi2Three`. -/
theorem psi2Three_eq_pEval (x : ℝ) : psi2Three x = pEval (pShift 1 psi1ThreeList) x := by
  rw [psi2Three_eq, pEval_shift, Int.cast_one, ← psi1Three_eq_pEval]

/-- Polynomial numerator representation of `cf2 x` away from its poles. -/
theorem cf2_eq_pEval {x : ℝ} (hx : x ≠ 0) (hx2 : x + cfB2 ≠ 0) :
    cf2 x = (pEval p2List x / 320) / (x ^ 2 * psi1Two x) := by
  rw [cf2_eq_div_psi1Two hx hx2]
  congr 1
  simp only [p2List, pEval_cons, pEval_nil]
  ring

/-- Polynomial numerator representation of `cf2 x` for `x > 1 / 6`. -/
theorem cf2_eq_pEval_of_gt {x : ℝ} (hx : 1 / 6 < x) :
    cf2 x = (pEval p2List x / 320) / (x ^ 2 * psi1Two x) := by
  have hx0 : x ≠ 0 := by linarith
  have hx2 : x + cfB2 ≠ 0 := by
    rw [cfB2_def]
    linarith
  exact cf2_eq_pEval hx0 hx2

/-- Polynomial numerator representation of `cf3 x` away from its poles. -/
theorem cf3_eq_pEval {x : ℝ} (hx : x ≠ 0) (hx3 : x + cfB3 ≠ 0) :
    cf3 x = (pEval p3List x / 960) / (x ^ 2 * psi1Three x) := by
  rw [cf3_eq_div_psi1Three hx hx3]
  congr 1
  simp only [p3List, pEval_cons, pEval_nil]
  ring

/-- Polynomial numerator representation of `cf3 x` for `x > 1 / 6`. -/
theorem cf3_eq_pEval_of_gt {x : ℝ} (hx : 1 / 6 < x) :
    cf3 x = (pEval p3List x / 960) / (x ^ 2 * psi1Three x) := by
  have hx0 : x ≠ 0 := by linarith
  have hx3 : x + cfB3 ≠ 0 := by
    rw [cfB3_def]
    linarith
  exact cf3_eq_pEval hx0 hx3

/-! ### Sign certificates and Section 3 counterexample witness -/

private theorem polyA_shift_ne_nil : pShift 1 polyAList ≠ [] := by
  decide

private theorem polyA_shift_all_neg : (pShift 1 polyAList).all (· < 0) = true := by
  decide

private theorem polyB_shift_ne_nil : pShift 1 polyBList ≠ [] := by
  decide

private theorem polyB_shift_all_pos : (pShift 1 polyBList).all (0 < ·) = true := by
  decide

/-- Strict negativity $A(y) < 0$ for all $y \ge 0$. -/
theorem polyA_neg_of_nonneg {y : ℝ} (hy : 0 ≤ y) : polyA y < 0 := by
  rw [polyA_def]
  exact pEval_neg_of_all_neg polyA_shift_ne_nil polyA_shift_all_neg hy

/-- Strict negativity $A(x - 1) < 0$ for all $x \ge 1$. -/
theorem polyA_sub_one_neg_of_one_le {x : ℝ} (hx : 1 ≤ x) : polyA (x - 1) < 0 :=
  polyA_neg_of_nonneg (sub_nonneg.mpr hx)

/-- Strict positivity $B(x) > 0$ for all $x \ge 1$. -/
theorem polyB_pos_of_one_le {x : ℝ} (hx : 1 ≤ x) : 0 < polyB x := by
  have hy : 0 ≤ x - 1 := sub_nonneg.mpr hx
  have hshift : polyB x = pEval (pShift 1 polyBList) (x - 1) := by
    rw [polyB_def, pEval_shift, Int.cast_one, sub_add_cancel]
  rw [hshift]
  exact pEval_pos_of_all_pos polyB_shift_ne_nil polyB_shift_all_pos hy

/-- Counterexample witness showing the degree-4 coefficient of $B(x)$ is strictly negative. -/
theorem polyB_coeff_four_neg : polyBList.getD 4 0 < 0 := by
  decide

private theorem polyB_homog_one_fifth_neg : pEvalHomog 1 5 polyBList < 0 := by
  decide

/-- Counterexample witness showing $B(1 / 5) < 0$. -/
theorem polyB_one_fifth_neg : polyB (1 / 5 : ℝ) < 0 := by
  have hspec := pEvalHomog_spec 1 5 (by norm_num) polyBList
  have hhom : (pEvalHomog 1 5 polyBList : ℝ) < 0 := Int.cast_lt_zero.mpr polyB_homog_one_fifth_neg
  have hden : (0 : ℝ) < (5 : ℝ) ^ polyBList.length := by positivity
  have hmul : (5 : ℝ) ^ polyBList.length * polyB (1 / 5 : ℝ) < 0 := by
    rw [polyB_def]
    norm_num at hspec
    rw [hspec]
    nlinarith
  by_contra h
  push Not at h
  exact absurd (mul_nonneg hden.le h) hmul.not_ge

/-! ### Derivative rational formulas and algebraic identities -/

/-- Common logarithmic second-derivative part of $F''(x)$ and $G''(x)$. -/
@[expose]
noncomputable def baseSecondDeriv (x : ℝ) : ℝ :=
  -4 / (2 * x + 1) ^ 2 + 1 / (2 * (x + 1) ^ 2) + 1 / (2 * x ^ 2) +
    27 / ((3 * x + 4) * (6 * x + 5) ^ 2) - 27 / ((3 * x + 1) * (6 * x - 1) ^ 2)

/-- Definitional expansion of `baseSecondDeriv`. -/
theorem baseSecondDeriv_def (x : ℝ) :
    baseSecondDeriv x =
      -4 / (2 * x + 1) ^ 2 + 1 / (2 * (x + 1) ^ 2) + 1 / (2 * x ^ 2) +
        27 / ((3 * x + 4) * (6 * x + 5) ^ 2) - 27 / ((3 * x + 1) * (6 * x - 1) ^ 2) :=
  rfl

/-- First derivative of $\mathrm{cf}_2(x)$ in rational form. -/
@[expose]
noncomputable def cf2FirstDeriv (x : ℝ) : ℝ :=
  (pEval n1C2 x / 320) / (x ^ 3 * psi1Two x ^ 2)

/-- Definitional expansion of `cf2FirstDeriv`. -/
theorem cf2FirstDeriv_def (x : ℝ) :
    cf2FirstDeriv x = (pEval n1C2 x / 320) / (x ^ 3 * psi1Two x ^ 2) :=
  rfl

/-- Second derivative of $\mathrm{cf}_2(x)$ in rational form. -/
@[expose]
noncomputable def cf2SecondDeriv (x : ℝ) : ℝ :=
  (pEval n2C2Half x / 160) / (x ^ 4 * psi1Two x ^ 3)

/-- Definitional expansion of `cf2SecondDeriv`. -/
theorem cf2SecondDeriv_def (x : ℝ) :
    cf2SecondDeriv x = (pEval n2C2Half x / 160) / (x ^ 4 * psi1Two x ^ 3) :=
  rfl

/-- First derivative of $\mathrm{cf}_3(x)$ in rational form. -/
@[expose]
noncomputable def cf3FirstDeriv (x : ℝ) : ℝ :=
  (pEval n1C3 x / 960) / (x ^ 3 * psi1Three x ^ 2)

/-- Definitional expansion of `cf3FirstDeriv`. -/
theorem cf3FirstDeriv_def (x : ℝ) :
    cf3FirstDeriv x = (pEval n1C3 x / 960) / (x ^ 3 * psi1Three x ^ 2) :=
  rfl

/-- Second derivative of $\mathrm{cf}_3(x)$ in rational form. -/
@[expose]
noncomputable def cf3SecondDeriv (x : ℝ) : ℝ :=
  (pEval n2C3Div30 x / 32) / (x ^ 4 * psi1Three x ^ 3)

/-- Definitional expansion of `cf3SecondDeriv`. -/
theorem cf3SecondDeriv_def (x : ℝ) :
    cf3SecondDeriv x = (pEval n2C3Div30 x / 32) / (x ^ 4 * psi1Three x ^ 3) :=
  rfl

/-- Differentiation of `cf2` on $x > 1 / 6$. -/
theorem hasDerivAt_cf2 {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt cf2 (cf2FirstDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hpsi : pEval psi1TwoList x ≠ 0 := by
    rw [← psi1Two_eq_pEval]
    exact (psi1Two_pos x).ne'
  have hd := hasDerivAt_rat2 p2List psi1TwoList 320 hx0 hpsi
  have hcongr : (fun t => (pEval p2List t / 320) / (t ^ 2 * pEval psi1TwoList t)) =ᶠ[nhds x]
      cf2 := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [cf2_eq_pEval_of_gt ht, psi1Two_eq_pEval]
  have hd' := hd.congr_of_eventuallyEq hcongr.symm
  convert hd' using 1
  rw [cf2FirstDeriv_def, n1C2, psi1Two_eq_pEval]

/-- Differentiation of `cf2FirstDeriv` on $x > 1 / 6$. -/
theorem hasDerivAt_cf2FirstDeriv {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt cf2FirstDeriv (cf2SecondDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hpsi : pEval psi1TwoList x ≠ 0 := by
    rw [← psi1Two_eq_pEval]
    exact (psi1Two_pos x).ne'
  have hd := hasDerivAt_rat3_rderiv1 p2List psi1TwoList 320 hx0 hpsi
  have hfun : (fun t => (pEval (rderiv1 p2List psi1TwoList) t / 320) /
      (t ^ 3 * pEval psi1TwoList t ^ 2)) = cf2FirstDeriv := by
    ext t
    rw [cf2FirstDeriv_def, n1C2, psi1Two_eq_pEval]
  rw [hfun] at hd
  convert hd using 1
  rw [cf2SecondDeriv_def, ← pEval_n2C2Half, psi1Two_eq_pEval]
  ring

/-- Differentiation of `cf3` on $x > 1 / 6$. -/
theorem hasDerivAt_cf3 {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt cf3 (cf3FirstDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hpsi : pEval psi1ThreeList x ≠ 0 := by
    rw [← psi1Three_eq_pEval]
    exact (psi1Three_pos (by linarith)).ne'
  have hd := hasDerivAt_rat2 p3List psi1ThreeList 960 hx0 hpsi
  have hcongr : (fun t => (pEval p3List t / 960) / (t ^ 2 * pEval psi1ThreeList t)) =ᶠ[nhds x]
      cf3 := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [cf3_eq_pEval_of_gt ht, psi1Three_eq_pEval]
  have hd' := hd.congr_of_eventuallyEq hcongr.symm
  convert hd' using 1
  rw [cf3FirstDeriv_def, n1C3, psi1Three_eq_pEval]

/-- Differentiation of `cf3FirstDeriv` on $x > 1 / 6$. -/
theorem hasDerivAt_cf3FirstDeriv {x : ℝ} (hx : 1 / 6 < x) :
    HasDerivAt cf3FirstDeriv (cf3SecondDeriv x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hpsi : pEval psi1ThreeList x ≠ 0 := by
    rw [← psi1Three_eq_pEval]
    exact (psi1Three_pos (by linarith)).ne'
  have hd := hasDerivAt_rat3_rderiv1 p3List psi1ThreeList 960 hx0 hpsi
  have hfun : (fun t => (pEval (rderiv1 p3List psi1ThreeList) t / 960) /
      (t ^ 3 * pEval psi1ThreeList t ^ 2)) = cf3FirstDeriv := by
    ext t
    rw [cf3FirstDeriv_def, n1C3, psi1Three_eq_pEval]
  rw [hfun] at hd
  convert hd using 1
  rw [cf3SecondDeriv_def, ← pEval_n2C3Div30, psi1Three_eq_pEval]
  ring

private def baseNExpr : List Int :=
  let dX2 := pPow [0, 1] 2
  let dXp12 := pPow [1, 1] 2
  let d2Xp12 := pPow [1, 2] 2
  let d3Xp1 := [1, 3]
  let d3Xp4 := [4, 3]
  let d6Xm12 := pPow [-1, 6] 2
  let d6Xp52 := pPow [5, 6] 2
  let t1 := pScale (-8) (pMul dX2 (pMul dXp12 (pMul d3Xp1 (pMul d3Xp4 (pMul d6Xm12 d6Xp52)))))
  let t2 := pMul dX2 (pMul d2Xp12 (pMul d3Xp1 (pMul d3Xp4 (pMul d6Xm12 d6Xp52))))
  let t3 := pMul dXp12 (pMul d2Xp12 (pMul d3Xp1 (pMul d3Xp4 (pMul d6Xm12 d6Xp52))))
  let t4 := pScale 54 (pMul dX2 (pMul dXp12 (pMul d2Xp12 (pMul d3Xp1 d6Xm12))))
  let t5 := pScale (-54) (pMul dX2 (pMul dXp12 (pMul d2Xp12 (pMul d3Xp4 d6Xp52))))
  pAdd (pAdd t1 t2) (pAdd t3 (pAdd t4 t5))

private theorem baseN_eq_baseNExpr : baseN = baseNExpr := by
  decide

/-- Single-fraction form of `baseSecondDeriv x` for $x > 1 / 6$. -/
theorem baseSecondDeriv_eq_of_gt {x : ℝ} (hx : 1 / 6 < x) :
    baseSecondDeriv x =
      pEval baseN x /
        (2 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1) ^ 2 * (3 * x + 1) * (3 * x + 4) *
          (6 * x - 1) ^ 2 * (6 * x + 5) ^ 2) := by
  have hnum : pEval baseN x =
      (-8) * x ^ 2 * (x + 1) ^ 2 * (3 * x + 1) * (3 * x + 4) *
          (6 * x - 1) ^ 2 * (6 * x + 5) ^ 2 +
        x ^ 2 * (2 * x + 1) ^ 2 * (3 * x + 1) * (3 * x + 4) *
          (6 * x - 1) ^ 2 * (6 * x + 5) ^ 2 +
        (x + 1) ^ 2 * (2 * x + 1) ^ 2 * (3 * x + 1) * (3 * x + 4) *
          (6 * x - 1) ^ 2 * (6 * x + 5) ^ 2 +
        54 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1) ^ 2 * (3 * x + 1) * (6 * x - 1) ^ 2 -
        54 * x ^ 2 * (x + 1) ^ 2 * (2 * x + 1) ^ 2 * (3 * x + 4) * (6 * x + 5) ^ 2 := by
    rw [baseN_eq_baseNExpr]
    simp only [baseNExpr, pEval_add, pEval_scale, pEval_mul, pEval_pow, pEval_cons, pEval_nil]
    ring
  have hx0 : 0 < x := by linarith
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  rw [baseSecondDeriv_def, hnum]
  generalize 6 * x - 1 = u at h6xm1 ⊢
  field_simp [hx0.ne', h6xm1.ne']
  ring

/-- Exact second-derivative identity for $F''(x)$ on $x > 1 / 6$. -/
theorem baseSecondDeriv_sub_cf2SecondDeriv_eq {x : ℝ} (hx : 1 / 6 < x) :
    baseSecondDeriv x - cf2SecondDeriv (x + 1) + cf2SecondDeriv x =
      polyA (x - 1) /
        (160 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Two x ^ 3 * psi2Two x ^ 3) := by
  have hx0 : 0 < x := by linarith
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have hpsi1 : psi1Two x ≠ 0 := (psi1Two_pos x).ne'
  have hpsi2 : psi2Two x ≠ 0 := (psi2Two_pos x).ne'
  have hsh2 : pEval n2C2Half (x + 1) = pEval (pShift 1 n2C2Half) x := by
    rw [pEval_shift, Int.cast_one]
  have hA : polyA (x - 1) =
      80 * pEval baseN x * x ^ 2 * (1 + x) ^ 2 * psi1Two x ^ 3 * psi2Two x ^ 3 -
        pEval (pShift 1 n2C2Half) x * x ^ 4 *
          ((1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) * (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2) *
          psi1Two x ^ 3 +
        pEval n2C2Half x * (1 + x) ^ 4 *
          ((1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) * (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2) *
          psi2Two x ^ 3 := by
    rw [polyA_sub_one_eq, polyAList_eq_expr]
    dsimp only [polyAListExpr, cfDenomFactorList]
    simp only [pEval_add, pEval_sub, pEval_scale, pEval_mul, pEval_pow]
    rw [← psi1Two_eq_pEval, ← psi2Two_eq_pEval]
    simp only [pEval_cons, pEval_nil]
    ring
  rw [baseSecondDeriv_eq_of_gt hx, cf2SecondDeriv_def, cf2SecondDeriv_def,
    ← psi2Two_eq x, hsh2, hA]
  generalize 6 * x - 1 = u at h6xm1 ⊢
  field_simp [hx0.ne', h6xm1.ne', hpsi1, hpsi2]
  ring

/-- Exact second-derivative identity for $G''(x)$ on $x > 1 / 6$. -/
theorem baseSecondDeriv_sub_cf3SecondDeriv_eq {x : ℝ} (hx : 1 / 6 < x) :
    baseSecondDeriv x - cf3SecondDeriv (x + 1) + cf3SecondDeriv x =
      polyB x /
        (32 * x ^ 4 * (1 + x) ^ 4 * (1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) *
          (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2 * psi1Three x ^ 3 * psi2Three x ^ 3) := by
  have hx0 : 0 < x := by linarith
  have h6xm1 : 0 < 6 * x - 1 := by linarith
  have hpsi1 : psi1Three x ≠ 0 := (psi1Three_pos hx0.le).ne'
  have hpsi2 : psi2Three x ≠ 0 := (psi2Three_pos (by linarith)).ne'
  have hsh3 : pEval n2C3Div30 (x + 1) = pEval (pShift 1 n2C3Div30) x := by
    rw [pEval_shift, Int.cast_one]
  have hB : polyB x =
      16 * pEval baseN x * x ^ 2 * (1 + x) ^ 2 * psi1Three x ^ 3 * psi2Three x ^ 3 -
        pEval (pShift 1 n2C3Div30) x * x ^ 4 *
          ((1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) * (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2) *
          psi1Three x ^ 3 +
        pEval n2C3Div30 x * (1 + x) ^ 4 *
          ((1 + 2 * x) ^ 2 * (1 + 3 * x) * (4 + 3 * x) * (6 * x - 1) ^ 2 * (5 + 6 * x) ^ 2) *
          psi2Three x ^ 3 := by
    rw [polyB_def, polyBList_eq_factored]
    simp only [pEval_add, pEval_sub, pEval_mul]
    rw [baseMulFactorVal_eq, psi12ThreeProdVal_eq, succFactorVal_eq, currFactorVal_eq,
      psi1ThreeCubeVal_eq, psi2ThreeCubeVal_eq, cfDenomFactorVal_eq]
    dsimp only [cfDenomFactorList]
    simp only [pEval_scale, pEval_mul, pEval_pow]
    rw [← psi1Three_eq_pEval, ← psi2Three_eq_pEval]
    simp only [pEval_cons, pEval_nil]
    ring
  rw [baseSecondDeriv_eq_of_gt hx, cf3SecondDeriv_def, cf3SecondDeriv_def,
    ← psi2Three_eq x, hsh3, hB]
  generalize 6 * x - 1 = u at h6xm1 ⊢
  field_simp [hx0.ne', h6xm1.ne', hpsi1, hpsi2]
  ring

end Papers.arxiv_1712_02107
