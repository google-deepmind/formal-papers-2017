module

public import Papers.arxiv_1702_08500.QuarticCase

import Papers.arxiv_1702_08500.RankCertificates
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Subsection 3.1: Worked Quartic and Three-Cubes/Three-Fifths Examples

This module formalizes Subsection 3.1 (Worked Examples `8` and `9`, lines 417–570) of Farzali
Izadi and Mehdi Baghalaghdam, *On the Diophantine equations
$X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n a_i U_i^{t_i}$; $k = 3, 4$* (`arXiv:1702.08500v1`), in
standard Lean axioms.

## Main declarations

- **Example `8` ($X^3 + Y^3 + Z^3 = U^4 + a_0 U_0^{t_0} + a_1 U_1^{t_1}$, lines 419–493)**:
  - `Diophantine.example8CoeffA₁`, `Diophantine.example8CoeffA₁_def`,
    `Diophantine.quarticConst_example8`,
    `Diophantine.biquadLinearCoeff_example8`, `Diophantine.biquadSquareCurve_example8`,
    `Diophantine.isElliptic_biquadSquareCurve_example8`,
    `Diophantine.infinite_rat_example8_fixed_slice`,
    `Diophantine.infinite_ratPowerSumSolSet_example8`,
    `Diophantine.infinite_intPowerSumSolSet_example8`:
    parametric family choosing $a_1 = -Z^3 - 6 Z q^2 - a_0 U_0^{t_0}$ so that the quartic slice
    constant equals $q^2$ and the short cubic curve reduces to $Y'^2 = X'^3 + \frac{2 q^2}{3 Z} X'$.
  - Concrete unconditional subcases:
    1. `Diophantine.example8_sub1_coeff`, `Diophantine.example8_sub1_curve`,
       `Diophantine.isElliptic_example8_sub1`, `Diophantine.one_le_finrank_example8_sub1`,
       `Diophantine.example8_sub1_inv_coords`, `Diophantine.example8_sub1_int_sol`,
       `Diophantine.infinite_intPowerSumSolSet_example8_sub1`
       ($Z = -2, q = 7, a_0 = 1, U_0 = 2, t_0 = t_1 = 4, a_1 = 580$).
    2. `Diophantine.example8_sub2_coeff`, `Diophantine.example8_sub2_curve`,
       `Diophantine.isElliptic_example8_sub2`, `Diophantine.example8_sub2_two_nsmul`,
       `Diophantine.one_le_finrank_example8_sub2`, `Diophantine.example8_sub2_inv_coords`,
       `Diophantine.example8_sub2_int_sol`,
       `Diophantine.infinite_intPowerSumSolSet_example8_sub2`
       ($Z = -1, q = 12, a_0 = 1, U_0 = 3, t_0 = t_1 = 6, a_1 = 136$).
    3. `Diophantine.example8_sub3_coeff`, `Diophantine.example8_sub3_curve`,
       `Diophantine.isElliptic_example8_sub3`, `Diophantine.one_le_finrank_example8_sub3`,
       `Diophantine.example8_sub3_inv_coords`, `Diophantine.example8_sub3_int_sol`,
       `Diophantine.infinite_intPowerSumSolSet_example8_sub3`
       ($Z = -1, q = 9, a_0 = 1, U_0 = 2, t_0 = t_1 = 8, a_1 = 231$).
- **Example `9` ($Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$, lines 495–570)**:
  - `Diophantine.IsRatThreeCubesEqThreeFifths`, `Diophantine.IsIntThreeCubesEqThreeFifths`,
    `Diophantine.ratThreeCubesEqThreeFifthsSet`, `Diophantine.intThreeCubesEqThreeFifthsSet`:
    rational and integer solution predicates and sets for three cubes equal to three fifth powers.
  - `Diophantine.threeCubes_ansatz`, `Diophantine.threeFifths_ansatz`,
    `Diophantine.isRatThreeCubesEqThreeFifths_ansatz_iff_quarticEquation`,
    `Diophantine.not_isSquare_five_thirds`, `Diophantine.not_isSquare_five_thirds_mul_pow_four`:
    parametric reduction to
    $v^2 = \frac{2 + \alpha^5}{6} t^4 + \frac{20 x_1^2 - 2 - \beta^3}{6} t^2 + \frac{5}{3} x_1^4$
    and non-squareness of the constant term for $x_1 \neq 0$.
  - `Diophantine.ex9LongCurve`, `Diophantine.ex9ShortCurve`,
    `Diophantine.toCharNeTwoNF_smul_ex9LongCurve`,
    `Diophantine.isElliptic_ex9ShortCurve`, `Diophantine.linearIndependent_ex9ShortCurve_gens`,
    `Diophantine.two_le_finrank_ex9ShortCurve`,
    `Diophantine.isElliptic_ex9LongCurve`, `Diophantine.linearIndependent_ex9LongCurve_gens`,
    `Diophantine.two_le_finrank_ex9LongCurve`:
    shifted Weierstrass curve, square completion $M = Y + \frac{13}{3} X + 68$, and unconditional
    Mordell–Weil rank-$\ge 2$ certification over $\mathbb{Q}$.
  - `Diophantine.ex9ShortCurve_two_nsmul_gen2`, `Diophantine.ex9_gen1_quartic_coords`,
    `Diophantine.ex9_int_sol1`, `Diophantine.ex9_two_gen2_quartic_coords`,
    `Diophantine.ex9_int_sol2`, `Diophantine.infinite_ex9_projective_ratios`,
    `Diophantine.infinite_intThreeCubesEqThreeFifthsSet`,
    `Diophantine.infinite_ratThreeCubesEqThreeFifthsSet`:
    group-law verification of $2 G_2$, numerical integer identities, and unconditional infinitude of
    scaling-inequivalent integer solutions.

## Source correspondence

- `main.tex` (`arXiv:1702.08500v1`):
  - **Example `8`, Eqs. `(3.8)`–`(3.12)` (`\label{71}`–`\label{77}`, lines 419–455)**:
    `Diophantine.example8CoeffA₁`, `Diophantine.quarticConst_example8`,
    `Diophantine.biquadLinearCoeff_example8`, `Diophantine.biquadSquareCurve_example8`,
    `Diophantine.infinite_rat_example8_fixed_slice`,
    `Diophantine.infinite_intPowerSumSolSet_example8`.
  - **Example `8`, Subcase `1` (lines 456–467)**:
    `Diophantine.example8_sub1_coeff`, `Diophantine.example8_sub1_curve`,
    `Diophantine.one_le_finrank_example8_sub1`, `Diophantine.example8_sub1_inv_coords`,
    `Diophantine.example8_sub1_int_sol`, `Diophantine.infinite_intPowerSumSolSet_example8_sub1`.
  - **Example `8`, Subcase `2` (lines 469–480)**:
    `Diophantine.example8_sub2_coeff`, `Diophantine.example8_sub2_curve`,
    `Diophantine.example8_sub2_two_nsmul`, `Diophantine.one_le_finrank_example8_sub2`,
    `Diophantine.example8_sub2_inv_coords`, `Diophantine.example8_sub2_int_sol`,
    `Diophantine.infinite_intPowerSumSolSet_example8_sub2`.
  - **Example `8`, Subcase `3` (lines 483–493)**:
    `Diophantine.example8_sub3_coeff`, `Diophantine.example8_sub3_curve`,
    `Diophantine.one_le_finrank_example8_sub3`, `Diophantine.example8_sub3_inv_coords`,
    `Diophantine.example8_sub3_int_sol`, `Diophantine.infinite_intPowerSumSolSet_example8_sub3`.
  - **Example `9`, Eqs. `(3.13)`–`(3.19)` (`\label{25}`–`\label{31}`, lines 495–570)**:
    `Diophantine.IsRatThreeCubesEqThreeFifths`, `Diophantine.IsIntThreeCubesEqThreeFifths`,
    `Diophantine.intThreeCubesEqThreeFifthsSet`,
    `Diophantine.isRatThreeCubesEqThreeFifths_ansatz_iff_quarticEquation`,
    `Diophantine.not_isSquare_five_thirds`, `Diophantine.quarticEquation_ex9_shift_iff`,
    `Diophantine.ex9LongCurve`, `Diophantine.ex9ShortCurve`,
    `Diophantine.toCharNeTwoNF_smul_ex9LongCurve`,
    `Diophantine.two_le_finrank_ex9ShortCurve`, `Diophantine.two_le_finrank_ex9LongCurve`,
    `Diophantine.ex9ShortCurve_two_nsmul_gen2`, `Diophantine.ex9_int_sol1`,
    `Diophantine.ex9_int_sol2`, `Diophantine.infinite_intThreeCubesEqThreeFifthsSet`.

## Formalization Notes

None in Subsection 3.1 (`t_0, t_1 > 0` in all three concrete specializations of Example `8`, and all
reported curve coefficients, generator multiples, rational coordinates, and integer solutions in
Examples `8` and `9` verify unconditionally).
-/

@[expose] public section

namespace Papers.arxiv_1702_08500

namespace Diophantine

/-! ### 1. Example 8 parametric family ($X^3 + Y^3 + Z^3 = U^4 + a_0 U_0^{t_0} + a_1 U_1^{t_1}$) -/

/-- The coefficient $a_1 = -Z^3 - 6 Z q^2 - a_0 U_0^{t_0}$ chosen so that the depressed quartic
slice of $X^3 + Y^3 + Z^3 - U^4 = a_0 U_0^{t_0} + a_1 U_1^{t_1}$ at $U_1 = 1$ has square constant
term $q^2$. -/
def example8CoeffA₁ (Z q a₀ U₀ : ℚ) (t₀ : ℕ) : ℚ :=
  -Z ^ 3 - 6 * Z * q ^ 2 - a₀ * U₀ ^ t₀

/-- Definitional unfolding of `Diophantine.example8CoeffA₁`. -/
theorem example8CoeffA₁_def (Z q a₀ U₀ : ℚ) (t₀ : ℕ) :
    example8CoeffA₁ Z q a₀ U₀ t₀ = -Z ^ 3 - 6 * Z * q ^ 2 - a₀ * U₀ ^ t₀ :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.example8CoeffA₁`. -/
@[simp, grind =]
theorem example8CoeffA₁_apply (Z q a₀ U₀ : ℚ) (t₀ : ℕ) :
    example8CoeffA₁ Z q a₀ U₀ t₀ = -Z ^ 3 - 6 * Z * q ^ 2 - a₀ * U₀ ^ t₀ :=
  rfl

/-- For $Z \neq 0$ and $a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$, the quartic slice
constant at $P = [U_0, 1]$ equals $q^2$. -/
theorem quarticConst_example8 (a₀ U₀ : ℚ) (t₀ t₁ : ℕ) (q : ℚ) {Z : ℚ} (hZ : Z ≠ 0) :
    quarticConst ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1] Z = q ^ 2 := by
  rw [quarticConst_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    example8CoeffA₁_apply, one_pow, mul_one]
  field_simp
  ring

/-- For $Z \neq 0$ and $a = -1$, the linear Weierstrass coefficient for the parametric family with
$a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$ simplifies to $\frac{2 q^2}{3 Z}$. -/
theorem biquadLinearCoeff_example8 (a₀ U₀ : ℚ) (t₀ t₁ : ℕ) (q : ℚ) {Z : ℚ} (hZ : Z ≠ 0) :
    biquadLinearCoeff (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1] Z =
      2 * q ^ 2 / (3 * Z) := by
  rw [biquadLinearCoeff_eq_neg_two_mul_div_of_quarticConst_eq_sq (-1) hZ
    (quarticConst_example8 a₀ U₀ t₀ t₁ q hZ)]
  ring

/-- Explicit short Weierstrass curve $Y'^2 = X'^3 + \frac{2 q^2}{3 Z} X'$ for the parametric
family with $a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$ when $Z \neq 0$. -/
theorem biquadSquareCurve_example8 (a₀ U₀ : ℚ) (t₀ t₁ : ℕ) (q : ℚ) {Z : ℚ} (hZ : Z ≠ 0) :
    biquadSquareCurve (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1] Z =
      ⟨0, 0, 0, 2 * q ^ 2 / (3 * Z), 0⟩ := by
  rw [biquadSquareCurve_def, biquadLinearCoeff_example8 a₀ U₀ t₀ t₁ q hZ]

/-- When $Z \neq 0$ and $q \neq 0$, the cubic curve associated to
$a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$ is elliptic over $\mathbb{Q}$. -/
theorem isElliptic_biquadSquareCurve_example8 (a₀ U₀ : ℚ) (t₀ t₁ : ℕ) {Z q : ℚ}
    (hZ : Z ≠ 0) (hq : q ≠ 0) :
    (biquadSquareCurve (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1]
      Z).IsElliptic :=
  isElliptic_biquadSquareCurve (by norm_num) hZ hq (quarticConst_example8 a₀ U₀ t₀ t₁ q hZ)

/-- When $Z \neq 0$, $q \neq 0$, and the short cubic curve $Y'^2 = X'^3 + \frac{2 q^2}{3 Z} X'$ has
positive Mordell–Weil rank, there exist infinitely many rational triples
$(X, Y, U) \in \mathbb{Q}^3$ satisfying
$X^3 + Y^3 + Z^3 = U^4 + a_0 U_0^{t_0} + a_1$ with
$a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$. -/
theorem infinite_rat_example8_fixed_slice {a₀ U₀ Z q : ℚ} {t₀ t₁ : ℕ}
    (hZ : Z ≠ 0) (hq : q ≠ 0)
    (hrank : 0 < Module.finrank ℤ
      (biquadSquareCurve (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1]
        Z).toAffine.Point) :
    {sol : ℚ × ℚ × ℚ |
      sol.1 ^ 3 + sol.2.1 ^ 3 + Z ^ 3 =
        sol.2.2 ^ 4 + a₀ * U₀ ^ t₀ + example8CoeffA₁ Z q a₀ U₀ t₀}.Infinite := by
  have hslice := infinite_slice_four_of_finrank_biquadSquareCurve_pos
    (by norm_num) hZ hq (quarticConst_example8 a₀ U₀ t₀ t₁ q hZ) hrank
  let φ : ℚ × ℚ → ℚ × ℚ × ℚ := fun p ↦ (-Z + p.2, -Z - p.2, p.1)
  have hinj : Function.Injective φ := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.2.2 (add_left_cancel h.1)
  refine (hslice.image hinj.injOn).mono ?_
  rintro _ ⟨⟨U, t'⟩, hsol, rfl⟩
  rw [Set.mem_ofPred_eq] at hsol ⊢
  rw [isRatPowerSumSol_iff, Fin.sum_univ_two] at hsol
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow,
    mul_one] at hsol
  dsimp only [φ]
  linarith

/-- Positive Mordell–Weil rank for the parametric family with
$a_1 = \mathrm{example8CoeffA₁}(Z, q, a_0, U_0, t_0)$ yields infinitely many rational solutions in
`ratPowerSumSolSet`. -/
theorem infinite_ratPowerSumSolSet_example8 {a₀ U₀ Z q : ℚ} {t₀ t₁ : ℕ}
    (hZ : Z ≠ 0) (hq : q ≠ 0)
    (hrank : 0 < Module.finrank ℤ
      (biquadSquareCurve (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1]
        Z).toAffine.Point) :
    (ratPowerSumSolSet 4 (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁]).Infinite :=
  infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos
    (by norm_num) hZ hq (quarticConst_example8 a₀ U₀ t₀ t₁ q hZ) hrank

/-- When $Z \neq 0$, $q \neq 0$, $0 < t_0$, $0 < t_1$, and the curve
$Y'^2 = X'^3 + \frac{2 q^2}{3 Z} X'$ has positive Mordell–Weil rank, the integer solution set for
$X^3 + Y^3 + Z^3 - U^4 = a_0 U_0^{t_0} + a_1 U_1^{t_1}$ is infinite. -/
theorem infinite_intPowerSumSolSet_example8 {a₀ U₀ Z q : ℚ} {t₀ t₁ : ℕ}
    (hZ : Z ≠ 0) (hq : q ≠ 0) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hrank : 0 < Module.finrank ℤ
      (biquadSquareCurve (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁] ![U₀, 1]
        Z).toAffine.Point) :
    (intPowerSumSolSet 4 (-1) ![a₀, example8CoeffA₁ Z q a₀ U₀ t₀] ![t₀, t₁]).Infinite := by
  refine infinite_intPowerSumSolSet_four_of_pos_exp
    (by norm_num) hZ hq (quarticConst_example8 a₀ U₀ t₀ t₁ q hZ) ?_ hrank
  intro i
  fin_cases i
  · exact ht₀
  · exact ht₁

/-! ### 2. Concrete subcases of Example 8 -/

/-! #### Subcase 8.1 ($Z = -2, q = 7, a_0 = 1, U_0 = 2, t_0 = t_1 = 4, a_1 = 580$) -/

/-- Evaluation of $a_1 = 580$ for $Z = -2, q = 7, a_0 = 1, U_0 = 2, t_0 = 4$. -/
theorem example8_sub1_coeff : example8CoeffA₁ (-2) 7 1 2 4 = 580 := by
  norm_num [example8CoeffA₁_def]

/-- Associated short Weierstrass curve $Y'^2 = X'^3 - \frac{49}{3} X'$ for
$Z = -2, q = 7, a_0 = 1, U_0 = 2, t_0 = t_1 = 4, a_1 = 580$. -/
theorem example8_sub1_curve :
    biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2) = ⟨0, 0, 0, -49 / 3, 0⟩ := by
  have h := biquadSquareCurve_example8 1 2 4 4 7 (Z := -2) (by norm_num)
  rw [example8_sub1_coeff] at h
  rw [h]
  ext <;> norm_num

private lemma rank_cert_example8_sub1 :
    let W := biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)
    W.IsElliptic ∧ W.toAffine.Nonsingular (-300 / 361) (24730 / 6859) ∧
      (∀ hns : W.toAffine.Nonsingular (-300 / 361) (24730 / 6859),
        ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some (-300 / 361) (24730 / 6859) hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  have hlin : (biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)).a₄ = -49 / 3 := by
    rw [example8_sub1_curve]
  exact WeierstrassCurve.one_le_finrank_of_scale_shortInt_m1
    (W := biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2))
    (u := 3) (A₂ := 0) (A₄ := -1323) (A₆ := 0)
    (x := -300 / 361) (y := 24730 / 6859)
    rfl rfl (by norm_num) (by simp) (by rw [hlin]; norm_num) (by simp) (by norm_num)
    (by rw [biquadSquareCurve_a₂, biquadSquareCurve_a₆, hlin]; norm_num)
    (by norm_num)

/-- Ellipticity of `biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)`. -/
theorem isElliptic_example8_sub1 :
    (biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)).IsElliptic :=
  rank_cert_example8_sub1.1

/-- Mordell–Weil rank $\ge 1$ for `biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)`,
certified by the infinite-order generator $(-300 / 361, 24730 / 6859)$. -/
theorem one_le_finrank_example8_sub1 :
    1 ≤ Module.finrank ℤ
      (biquadSquareCurve (-1) ![1, 580] ![4, 4] ![2, 1] (-2)).toAffine.Point :=
  rank_cert_example8_sub1.2.2.2

/-- Inverse quartic coordinates $(U, t) = (-7980 / 2473, -46590103 / 6115729)$ produced by the
generator $(-300 / 361, 24730 / 6859)$ at $q = 7$. -/
theorem example8_sub1_inv_coords :
    WeierstrassCurve.weierstrassToQuartic 0 0 (7 : ℚ) (-300 / 361, 24730 / 6859) =
      (-7980 / 2473, -46590103 / 6115729) := by
  rw [WeierstrassCurve.weierstrassToQuartic_def, WeierstrassCurve.weierstrassToQuarticU_zero_zero,
    WeierstrassCurve.weierstrassToQuarticV_zero]
  ext <;> norm_num

/-- Verification of the concrete integer solution
$(-210128161627205)^3 + 359736726432969^3 + (-74804282402882)^3 =
48803517420^4 + 580 \cdot 15124197817^4 + 30248395634^4$. -/
theorem example8_sub1_int_sol :
    ((-210128161627205 : ℤ) ^ 3 + 359736726432969 ^ 3 + (-74804282402882) ^ 3 =
      48803517420 ^ 4 + 580 * 15124197817 ^ 4 + 30248395634 ^ 4) ∧
    IsIntPowerSumSol 4 (-1) ![1, 580] ![4, 4]
      (-210128161627205) 359736726432969 (-74804282402882) 48803517420
      ![30248395634, 15124197817] := by
  rw [isIntPowerSumSol_iff, Fin.sum_univ_two]
  norm_num

/-- Unconditional infinitude of integer solutions to
$X^3 + Y^3 + Z^3 - U^4 = U_0^4 + 580 U_1^4$. -/
theorem infinite_intPowerSumSolSet_example8_sub1 :
    (intPowerSumSolSet 4 (-1) ![1, 580] ![4, 4]).Infinite := by
  have h := infinite_intPowerSumSolSet_example8 (a₀ := 1) (U₀ := 2) (Z := -2) (q := 7)
    (t₀ := 4) (t₁ := 4) (by norm_num) (by norm_num) (by decide) (by decide)
  rw [example8_sub1_coeff] at h
  exact h (Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_finrank_example8_sub1)

/-! #### Subcase 8.2 ($Z = -1, q = 12, a_0 = 1, U_0 = 3, t_0 = t_1 = 6, a_1 = 136$) -/

/-- Evaluation of $a_1 = 136$ for $Z = -1, q = 12, a_0 = 1, U_0 = 3, t_0 = 6$. -/
theorem example8_sub2_coeff : example8CoeffA₁ (-1) 12 1 3 6 = 136 := by
  norm_num [example8CoeffA₁_def]

/-- Associated short Weierstrass curve $Y'^2 = X'^3 - 96 X'$ for
$Z = -1, q = 12, a_0 = 1, U_0 = 3, t_0 = t_1 = 6, a_1 = 136$. -/
theorem example8_sub2_curve :
    biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1) = ⟨0, 0, 0, -96, 0⟩ := by
  have h := biquadSquareCurve_example8 1 3 6 6 12 (Z := -1) (by norm_num)
  rw [example8_sub2_coeff] at h
  rw [h]
  ext <;> norm_num

private lemma rank_cert_example8_sub2 :
    let W := biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)
    W.IsElliptic ∧ W.toAffine.Nonsingular (-8) 16 ∧
      (∀ hns : W.toAffine.Nonsingular (-8) 16,
        ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some (-8) 16 hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  have hlin : (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).a₄ = -96 := by
    rw [example8_sub2_curve]
  exact WeierstrassCurve.one_le_finrank_of_scale_shortInt_m4
    (W := biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1))
    (u := 1) (A₂ := 0) (A₄ := -96) (A₆ := 0)
    (x := -8) (y := 16)
    rfl rfl (by norm_num) (by simp) (by rw [hlin]; norm_num) (by simp) (by norm_num)
    (by rw [biquadSquareCurve_a₂, biquadSquareCurve_a₆, hlin]; norm_num)
    (by norm_num)
    (by simp only [WeierstrassCurve.shortIntDoubleY_apply, WeierstrassCurve.shortIntDoubleX_apply,
          WeierstrassCurve.shortIntDoubleSlope_apply]; norm_num)
    (by simp only [WeierstrassCurve.shortIntDoubleY_apply, WeierstrassCurve.shortIntDoubleX_apply,
          WeierstrassCurve.shortIntDoubleSlope_apply]; norm_num)

/-- Ellipticity of `biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)`. -/
theorem isElliptic_example8_sub2 :
    (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).IsElliptic :=
  rank_cert_example8_sub2.1

/-- Nonsingularity of the generator $P = (-8, 16)$ on $Y'^2 = X'^3 - 96 X'$. -/
theorem nonsingular_example8_sub2_gen :
    (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).toAffine.Nonsingular (-8) 16 :=
  rank_cert_example8_sub2.2.1

/-- Nonsingularity of the doubled point $2 P = (25, -115)$ on $Y'^2 = X'^3 - 96 X'$. -/
theorem nonsingular_example8_sub2_two_gen :
    (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).toAffine.Nonsingular 25 (-115) := by
  have := isElliptic_example8_sub2
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff,
    example8_sub2_curve]
  norm_num

/-- Group-law doubling verification $2 \bullet (-8, 16) = (25, -115)$ on $Y'^2 = X'^3 - 96 X'$. -/
theorem example8_sub2_two_nsmul :
    (2 : ℕ) • WeierstrassCurve.Affine.Point.some (-8) 16 nonsingular_example8_sub2_gen =
      WeierstrassCurve.Affine.Point.some 25 (-115) nonsingular_example8_sub2_two_gen := by
  have hlin : (1 : ℚ) ^ 4 *
      (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).a₄ = (-96 : ℤ) := by
    rw [example8_sub2_curve]; norm_num
  let e := WeierstrassCurve.scaleShortIntPointEquiv
    (W := biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1))
    (u := 1) (A₂ := 0) (A₄ := -96) (A₆ := 0)
    rfl rfl (by norm_num) (by simp) hlin (by simp)
  apply e.injective
  have hnsW₀₁ : ((WeierstrassCurve.shortIntCurve 0 (-96) 0).baseChange ℚ).toAffine.Nonsingular
      ((1 : ℚ) ^ 2 * (-8)) ((1 : ℚ) ^ 3 * 16) := by
    have : ((WeierstrassCurve.shortIntCurve 0 (-96) 0).baseChange ℚ).IsElliptic :=
      WeierstrassCurve.isElliptic_baseChange_shortIntCurve_of_discr_ne_zero (by norm_num)
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [WeierstrassCurve.baseChange]
    norm_num
  have hnsW₀₂ : ((WeierstrassCurve.shortIntCurve 0 (-96) 0).baseChange ℚ).toAffine.Nonsingular
      ((1 : ℚ) ^ 2 * 25) ((1 : ℚ) ^ 3 * (-115)) := by
    have : ((WeierstrassCurve.shortIntCurve 0 (-96) 0).baseChange ℚ).IsElliptic :=
      WeierstrassCurve.isElliptic_baseChange_shortIntCurve_of_discr_ne_zero (by norm_num)
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [WeierstrassCurve.baseChange]
    norm_num
  rw [map_nsmul,
    WeierstrassCurve.scaleShortIntPointEquiv_some rfl rfl (by norm_num) (by simp) hlin (by simp)
      nonsingular_example8_sub2_gen hnsW₀₁,
    WeierstrassCurve.scaleShortIntPointEquiv_some rfl rfl (by norm_num) (by simp) hlin (by simp)
      nonsingular_example8_sub2_two_gen hnsW₀₂]
  obtain ⟨_, hdbl⟩ := WeierstrassCurve.two_nsmul_shortIntCurve_some hnsW₀₁ (by norm_num)
  rw [hdbl, WeierstrassCurve.Affine.Point.some.injEq]
  simp only [WeierstrassCurve.shortIntDoubleX_apply, WeierstrassCurve.shortIntDoubleY_apply,
    WeierstrassCurve.shortIntDoubleSlope_apply]
  norm_num

/-- Mordell–Weil rank $\ge 1$ for `biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)`,
certified by the infinite-order generator $(-8, 16)$. -/
theorem one_le_finrank_example8_sub2 :
    1 ≤ Module.finrank ℤ
      (biquadSquareCurve (-1) ![1, 136] ![6, 6] ![3, 1] (-1)).toAffine.Point :=
  rank_cert_example8_sub2.2.2.2

/-- Inverse quartic coordinates $(U, t) = (-120 / 23, 8652 / 529)$ produced by the doubled point
$2 P = (25, -115)$ at $q = 12$. -/
theorem example8_sub2_inv_coords :
    WeierstrassCurve.weierstrassToQuartic 0 0 (12 : ℚ) (25, -115) =
      (-120 / 23, 8652 / 529) := by
  rw [WeierstrassCurve.weierstrassToQuartic_def, WeierstrassCurve.weierstrassToQuarticU_zero_zero,
    WeierstrassCurve.weierstrassToQuarticV_zero]
  ext <;> norm_num

/-- Verification of the concrete integer solution
$4856749^3 + (-4297067)^3 + (-279841)^3 = 63480^4 + 1587^6 + 136 \cdot 529^6$. -/
theorem example8_sub2_int_sol :
    ((4856749 : ℤ) ^ 3 + (-4297067) ^ 3 + (-279841) ^ 3 =
      63480 ^ 4 + 1587 ^ 6 + 136 * 529 ^ 6) ∧
    IsIntPowerSumSol 4 (-1) ![1, 136] ![6, 6]
      4856749 (-4297067) (-279841) 63480 ![1587, 529] := by
  rw [isIntPowerSumSol_iff, Fin.sum_univ_two]
  norm_num

/-- Unconditional infinitude of integer solutions to
$X^3 + Y^3 + Z^3 - U^4 = U_0^6 + 136 U_1^6$. -/
theorem infinite_intPowerSumSolSet_example8_sub2 :
    (intPowerSumSolSet 4 (-1) ![1, 136] ![6, 6]).Infinite := by
  have h := infinite_intPowerSumSolSet_example8 (a₀ := 1) (U₀ := 3) (Z := -1) (q := 12)
    (t₀ := 6) (t₁ := 6) (by norm_num) (by norm_num) (by decide) (by decide)
  rw [example8_sub2_coeff] at h
  exact h (Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_finrank_example8_sub2)

/-! #### Subcase 8.3 ($Z = -1, q = 9, a_0 = 1, U_0 = 2, t_0 = t_1 = 8, a_1 = 231$) -/

/-- Evaluation of $a_1 = 231$ for $Z = -1, q = 9, a_0 = 1, U_0 = 2, t_0 = 8$. -/
theorem example8_sub3_coeff : example8CoeffA₁ (-1) 9 1 2 8 = 231 := by
  norm_num [example8CoeffA₁_def]

/-- Associated short Weierstrass curve $Y'^2 = X'^3 - 54 X'$ for
$Z = -1, q = 9, a_0 = 1, U_0 = 2, t_0 = t_1 = 8, a_1 = 231$. -/
theorem example8_sub3_curve :
    biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1) = ⟨0, 0, 0, -54, 0⟩ := by
  have h := biquadSquareCurve_example8 1 2 8 8 9 (Z := -1) (by norm_num)
  rw [example8_sub3_coeff] at h
  rw [h]
  ext <;> norm_num

private lemma rank_cert_example8_sub3 :
    let W := biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)
    W.IsElliptic ∧ W.toAffine.Nonsingular (-2) 10 ∧
      (∀ hns : W.toAffine.Nonsingular (-2) 10,
        ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some (-2) 10 hns)) ∧
      1 ≤ Module.finrank ℤ W.toAffine.Point := by
  have hlin : (biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)).a₄ = -54 := by
    rw [example8_sub3_curve]
  exact WeierstrassCurve.one_le_finrank_of_scale_shortInt_m2
    (W := biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1))
    (u := 1) (A₂ := 0) (A₄ := -54) (A₆ := 0)
    (x := -2) (y := 10)
    rfl rfl (by norm_num) (by simp) (by rw [hlin]; norm_num) (by simp) (by norm_num)
    (by rw [biquadSquareCurve_a₂, biquadSquareCurve_a₆, hlin]; norm_num)
    (by norm_num)
    (by simp only [WeierstrassCurve.shortIntDoubleX_apply,
          WeierstrassCurve.shortIntDoubleSlope_apply]; norm_num)

/-- Ellipticity of `biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)`. -/
theorem isElliptic_example8_sub3 :
    (biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)).IsElliptic :=
  rank_cert_example8_sub3.1

/-- Mordell–Weil rank $\ge 1$ for `biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)`,
certified by the infinite-order generator $(-2, 10)$. -/
theorem one_le_finrank_example8_sub3 :
    1 ≤ Module.finrank ℤ
      (biquadSquareCurve (-1) ![1, 231] ![8, 8] ![2, 1] (-1)).toAffine.Point :=
  rank_cert_example8_sub3.2.2.2

/-- Inverse quartic coordinates $(U, t) = (-18 / 5, -261 / 25)$ produced by the generator
$(-2, 10)$ at $q = 9$. -/
theorem example8_sub3_inv_coords :
    WeierstrassCurve.weierstrassToQuartic 0 0 (9 : ℚ) (-2, 10) =
      (-18 / 5, -261 / 25) := by
  rw [WeierstrassCurve.weierstrassToQuartic_def, WeierstrassCurve.weierstrassToQuarticU_zero_zero,
    WeierstrassCurve.weierstrassToQuarticV_zero]
  ext <;> norm_num

/-- Verification of the concrete integer solution
$(-3687500)^3 + 4468750^3 + (-390625)^3 = 56250^4 + 250^8 + 231 \cdot 125^8$. -/
theorem example8_sub3_int_sol :
    ((-3687500 : ℤ) ^ 3 + 4468750 ^ 3 + (-390625) ^ 3 =
      56250 ^ 4 + 250 ^ 8 + 231 * 125 ^ 8) ∧
    IsIntPowerSumSol 4 (-1) ![1, 231] ![8, 8]
      (-3687500) 4468750 (-390625) 56250 ![250, 125] := by
  rw [isIntPowerSumSol_iff, Fin.sum_univ_two]
  norm_num

/-- Unconditional infinitude of integer solutions to
$X^3 + Y^3 + Z^3 - U^4 = U_0^8 + 231 U_1^8$. -/
theorem infinite_intPowerSumSolSet_example8_sub3 :
    (intPowerSumSolSet 4 (-1) ![1, 231] ![8, 8]).Infinite := by
  have h := infinite_intPowerSumSolSet_example8 (a₀ := 1) (U₀ := 2) (Z := -1) (q := 9)
    (t₀ := 8) (t₁ := 8) (by norm_num) (by norm_num) (by decide) (by decide)
  rw [example8_sub3_coeff] at h
  exact h (Nat.lt_of_lt_of_le Nat.zero_lt_one one_le_finrank_example8_sub3)

/-! ### 3. Example 9 ($Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$) -/

/-- Rational solution predicate for the three-cubes-equal-three-fifths Diophantine equation
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
def IsRatThreeCubesEqThreeFifths (Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℚ) : Prop :=
  Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5

/-- Definitional unfolding of `Diophantine.IsRatThreeCubesEqThreeFifths`. -/
theorem isRatThreeCubesEqThreeFifths_def (Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℚ) :
    IsRatThreeCubesEqThreeFifths Y₁ Y₂ Y₃ X₁ X₂ X₃ =
      (Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5) :=
  rfl

/-- `@[simp]` characterization of `Diophantine.IsRatThreeCubesEqThreeFifths`. -/
@[simp, grind =]
theorem isRatThreeCubesEqThreeFifths_iff {Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℚ} :
    IsRatThreeCubesEqThreeFifths Y₁ Y₂ Y₃ X₁ X₂ X₃ ↔
      Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5 :=
  Iff.rfl

/-- Integer solution predicate for the three-cubes-equal-three-fifths Diophantine equation
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
def IsIntThreeCubesEqThreeFifths (Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℤ) : Prop :=
  Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5

/-- Definitional unfolding of `Diophantine.IsIntThreeCubesEqThreeFifths`. -/
theorem isIntThreeCubesEqThreeFifths_def (Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℤ) :
    IsIntThreeCubesEqThreeFifths Y₁ Y₂ Y₃ X₁ X₂ X₃ =
      (Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5) :=
  rfl

/-- `@[simp]` characterization of `Diophantine.IsIntThreeCubesEqThreeFifths`. -/
@[simp, grind =]
theorem isIntThreeCubesEqThreeFifths_iff {Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℤ} :
    IsIntThreeCubesEqThreeFifths Y₁ Y₂ Y₃ X₁ X₂ X₃ ↔
      Y₁ ^ 3 + Y₂ ^ 3 + Y₃ ^ 3 = X₁ ^ 5 + X₂ ^ 5 + X₃ ^ 5 :=
  Iff.rfl

/-- Equivalence between `IsIntThreeCubesEqThreeFifths` and `IsRatThreeCubesEqThreeFifths` on
rational casts. -/
theorem isIntThreeCubesEqThreeFifths_iff_isRat {Y₁ Y₂ Y₃ X₁ X₂ X₃ : ℤ} :
    IsIntThreeCubesEqThreeFifths Y₁ Y₂ Y₃ X₁ X₂ X₃ ↔
      IsRatThreeCubesEqThreeFifths (Y₁ : ℚ) (Y₂ : ℚ) (Y₃ : ℚ) (X₁ : ℚ) (X₂ : ℚ) (X₃ : ℚ) := by
  rw [isIntThreeCubesEqThreeFifths_iff, isRatThreeCubesEqThreeFifths_iff]
  exact_mod_cast Iff.rfl

/-- Set of rational solutions $(Y_1, Y_2, Y_3, X_1, X_2, X_3) \in \mathbb{Q}^6$ to
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
def ratThreeCubesEqThreeFifthsSet : Set (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
  {s | IsRatThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2}

/-- Definitional unfolding of `Diophantine.ratThreeCubesEqThreeFifthsSet`. -/
theorem ratThreeCubesEqThreeFifthsSet_def :
    ratThreeCubesEqThreeFifthsSet =
      {s | IsRatThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2} :=
  rfl

/-- `@[simp]` membership characterization for `Diophantine.ratThreeCubesEqThreeFifthsSet`. -/
@[simp, grind =]
theorem mem_ratThreeCubesEqThreeFifthsSet_iff {s : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ} :
    s ∈ ratThreeCubesEqThreeFifthsSet ↔
      IsRatThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 :=
  Iff.rfl

/-- Set of integer solutions $(Y_1, Y_2, Y_3, X_1, X_2, X_3) \in \mathbb{Z}^6$ to
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
def intThreeCubesEqThreeFifthsSet : Set (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  {s | IsIntThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2}

/-- Definitional unfolding of `Diophantine.intThreeCubesEqThreeFifthsSet`. -/
theorem intThreeCubesEqThreeFifthsSet_def :
    intThreeCubesEqThreeFifthsSet =
      {s | IsIntThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2} :=
  rfl

/-- `@[simp]` membership characterization for `Diophantine.intThreeCubesEqThreeFifthsSet`. -/
@[simp, grind =]
theorem mem_intThreeCubesEqThreeFifthsSet_iff {s : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ} :
    s ∈ intThreeCubesEqThreeFifthsSet ↔
      IsIntThreeCubesEqThreeFifths s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2 :=
  Iff.rfl

/-- Symmetric cubic expansion $(t + v)^3 + (t - v)^3 + (\beta t)^3 =
(2 t^3 + 6 t v^2) + \beta^3 t^3$ over any commutative ring. -/
theorem threeCubes_ansatz {R : Type*} [CommRing R] (t v β : R) :
    (t + v) ^ 3 + (t - v) ^ 3 + (β * t) ^ 3 = (2 * t ^ 3 + 6 * t * v ^ 2) + β ^ 3 * t ^ 3 := by
  ring

/-- Symmetric quintic expansion $(t + x_1)^5 + (t - x_1)^5 + (\alpha t)^5 =
(2 t^5 + 10 x_1^4 t + 20 x_1^2 t^3) + \alpha^5 t^5$ over any commutative ring. -/
theorem threeFifths_ansatz {R : Type*} [CommRing R] (t x₁ α : R) :
    (t + x₁) ^ 5 + (t - x₁) ^ 5 + (α * t) ^ 5 =
      (2 * t ^ 5 + 10 * x₁ ^ 4 * t + 20 * x₁ ^ 2 * t ^ 3) + α ^ 5 * t ^ 5 := by
  ring

/-- For $t \neq 0$, substituting $Y_1 = t + v$, $Y_2 = t - v$, $Y_3 = \beta t$, $X_1 = t + x_1$,
$X_2 = t - x_1$, $X_3 = \alpha t$ into $Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$ is
equivalent to the biquadratic equation
$v^2 = \frac{2 + \alpha^5}{6} t^4 + \frac{20 x_1^2 - 2 - \beta^3}{6} t^2 + \frac{5}{3} x_1^4$. -/
theorem isRatThreeCubesEqThreeFifths_ansatz_iff_quarticEquation {t v x₁ α β : ℚ} (ht : t ≠ 0) :
    IsRatThreeCubesEqThreeFifths (t + v) (t - v) (β * t) (t + x₁) (t - x₁) (α * t) ↔
      WeierstrassCurve.QuarticEquation ((2 + α ^ 5) / 6) 0 ((20 * x₁ ^ 2 - 2 - β ^ 3) / 6) 0
        ((5 / 3) * x₁ ^ 4) t v := by
  rw [isRatThreeCubesEqThreeFifths_iff, threeCubes_ansatz, threeFifths_ansatz,
    WeierstrassCurve.quarticEquation_iff]
  have h6t : (6 : ℚ) * t ≠ 0 := mul_ne_zero (by norm_num) ht
  constructor <;> intro h
  · apply mul_left_cancel₀ h6t
    linear_combination h
  · linear_combination (6 * t) * h

/-- The rational number $5 / 3$ is not a square in $\mathbb{Q}$. -/
theorem not_isSquare_five_thirds : ¬ IsSquare (5 / 3 : ℚ) := by
  rintro ⟨r, hr⟩
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hint : 3 * r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by
    have hq : (3 * r.num ^ 2 : ℚ) = (5 * (r.den : ℤ) ^ 2 : ℚ) := by
      have hsub := hr.symm
      rw [← Rat.num_div_den r] at hsub
      field_simp at hsub
      push_cast
      linear_combination hsub
    exact_mod_cast hq
  have hzmod5 : ∀ z : ZMod 5, 3 * z ^ 2 = 0 → z = 0 := by decide
  have hnum_mod : (r.num : ZMod 5) = 0 := by
    apply hzmod5
    have hc := congrArg (Int.cast : ℤ → ZMod 5) hint
    have h5 : (5 : ZMod 5) = 0 := by decide
    push_cast at hc
    rw [h5, zero_mul] at hc
    exact hc
  have h5_num : (5 : ℤ) ∣ r.num := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num 5).mp hnum_mod
  obtain ⟨k, hk⟩ := h5_num
  have hden_sq : (r.den : ℤ) ^ 2 = 15 * k ^ 2 := by
    have hsub : 5 * ((r.den : ℤ) ^ 2 - 15 * k ^ 2) = 0 := by
      rw [hk] at hint
      linear_combination -hint
    omega
  have hzmod5_sq : ∀ z : ZMod 5, z ^ 2 = 0 → z = 0 := by decide
  have hden_mod : (r.den : ZMod 5) = 0 := by
    apply hzmod5_sq
    have hc := congrArg (Int.cast : ℤ → ZMod 5) hden_sq
    have h15 : (15 : ZMod 5) = 0 := by decide
    push_cast at hc
    rw [h15, zero_mul] at hc
    exact hc
  have h5_den : 5 ∣ r.den := (ZMod.natCast_eq_zero_iff r.den 5).mp hden_mod
  have h5_abs : 5 ∣ r.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
  exact absurd (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd h5_abs h5_den) (by decide)

/-- For any nonzero $x_1 \in \mathbb{Q}$, the quartic constant term $\frac{5}{3} x_1^4$ is not a
rational square. -/
theorem not_isSquare_five_thirds_mul_pow_four {x₁ : ℚ} (hx₁ : x₁ ≠ 0) :
    ¬ IsSquare ((5 / 3 : ℚ) * x₁ ^ 4) := by
  rintro ⟨s, hs⟩
  apply not_isSquare_five_thirds
  refine ⟨s / x₁ ^ 2, ?_⟩
  have hx2 : x₁ ^ 2 ≠ 0 := pow_ne_zero 2 hx₁
  have hmul : (s / x₁ ^ 2) * (s / x₁ ^ 2) = (s * s) / x₁ ^ 4 := by ring
  rw [hmul, ← hs]
  field_simp

/-- Specialization of the three-cubes/three-fifths ansatz at $x_1 = 1$, $\alpha = 2$, $\beta = 2$
for $t \neq 0$: solutions correspond to $v^2 = \frac{17}{3} t^4 + \frac{5}{3} t^2 + \frac{5}{3}$. -/
theorem isRatThreeCubesEqThreeFifths_ansatz_one_two_iff {t v : ℚ} (ht : t ≠ 0) :
    IsRatThreeCubesEqThreeFifths (t + v) (t - v) (2 * t) (t + 1) (t - 1) (2 * t) ↔
      WeierstrassCurve.QuarticEquation (17 / 3) 0 (5 / 3) 0 (5 / 3) t v := by
  have h := isRatThreeCubesEqThreeFifths_ansatz_iff_quarticEquation (x₁ := 1) (α := 2) (β := 2)
    (v := v) ht
  convert h using 2 <;> norm_num

/-- Verification that $(t, v) = (1, 3)$ lies on
$v^2 = \frac{17}{3} t^4 + \frac{5}{3} t^2 + \frac{5}{3}$. -/
theorem quarticEquation_ex9_one_three :
    WeierstrassCurve.QuarticEquation (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) 1 3 := by
  rw [WeierstrassCurve.quarticEquation_iff]
  norm_num

/-- Verification that $(t, v) = (7, 117)$ lies on
$v^2 = \frac{17}{3} t^4 + \frac{5}{3} t^2 + \frac{5}{3}$. -/
theorem quarticEquation_ex9_seven_oneOneSeven :
    WeierstrassCurve.QuarticEquation (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) 7 117 := by
  rw [WeierstrassCurve.quarticEquation_iff]
  norm_num

/-- Translating $t = T + 1$ around the rational point $(1, 3)$ transforms
$v^2 = \frac{17}{3} t^4 + \frac{5}{3} t^2 + \frac{5}{3}$ into
$v^2 = \frac{17}{3} T^4 + \frac{68}{3} T^3 + \frac{107}{3} T^2 + 26 T + 9$. -/
theorem quarticEquation_ex9_shift_iff (T v : ℚ) :
    WeierstrassCurve.QuarticEquation (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) (T + 1) v ↔
      WeierstrassCurve.QuarticEquation (17 / 3) (68 / 3) (107 / 3) 26 9 T v := by
  have h := WeierstrassCurve.quarticEquation_add_iff quarticEquation_ex9_one_three T v
  rw [WeierstrassCurve.quarticShiftB_def, WeierstrassCurve.quarticShiftC_def,
    WeierstrassCurve.quarticShiftD_def] at h
  convert h using 2 <;> norm_num

/-- The long Weierstrass curve
$Y^2 + \frac{26}{3} X Y + 136 Y = X^3 + \frac{152}{9} X^2 - 204 X - \frac{10336}{3}$ associated to
the shifted quartic $v^2 = \frac{17}{3} T^4 + \frac{68}{3} T^3 + \frac{107}{3} T^2 + 26 T + 3^2$. -/
def ex9LongCurve : WeierstrassCurve ℚ :=
  WeierstrassCurve.quarticWeierstrass (17 / 3) (68 / 3) (107 / 3) 26 3

/-- Definitional unfolding of `Diophantine.ex9LongCurve`. -/
theorem ex9LongCurve_def :
    ex9LongCurve = WeierstrassCurve.quarticWeierstrass (17 / 3) (68 / 3) (107 / 3) 26 3 :=
  rfl

/-- Explicit Weierstrass coefficients of `Diophantine.ex9LongCurve`. -/
theorem ex9LongCurve_eq :
    ex9LongCurve = ⟨26 / 3, 152 / 9, 136, -204, -10336 / 3⟩ := by
  rw [ex9LongCurve_def, WeierstrassCurve.quarticWeierstrass_def]
  ext <;> norm_num

/-- `@[simp]` evaluation of `Diophantine.ex9LongCurve.a₁`. -/
@[simp, grind =]
theorem ex9LongCurve_a₁ : ex9LongCurve.a₁ = 26 / 3 := by
  rw [ex9LongCurve_eq]

/-- `@[simp]` evaluation of `Diophantine.ex9LongCurve.a₂`. -/
@[simp, grind =]
theorem ex9LongCurve_a₂ : ex9LongCurve.a₂ = 152 / 9 := by
  rw [ex9LongCurve_eq]

/-- `@[simp]` evaluation of `Diophantine.ex9LongCurve.a₃`. -/
@[simp, grind =]
theorem ex9LongCurve_a₃ : ex9LongCurve.a₃ = 136 := by
  rw [ex9LongCurve_eq]

/-- `@[simp]` evaluation of `Diophantine.ex9LongCurve.a₄`. -/
@[simp, grind =]
theorem ex9LongCurve_a₄ : ex9LongCurve.a₄ = -204 := by
  rw [ex9LongCurve_eq]

/-- `@[simp]` evaluation of `Diophantine.ex9LongCurve.a₆`. -/
@[simp, grind =]
theorem ex9LongCurve_a₆ : ex9LongCurve.a₆ = -10336 / 3 := by
  rw [ex9LongCurve_eq]

/-- Verification that $P_1 = (-152 / 9, 280 / 27)$ satisfies the affine equation of
`ex9LongCurve`. -/
theorem equation_ex9LongCurve_gen1 :
    ex9LongCurve.toAffine.Equation (-152 / 9) (280 / 27) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [ex9LongCurve_a₁, ex9LongCurve_a₂, ex9LongCurve_a₃, ex9LongCurve_a₄, ex9LongCurve_a₆]
  norm_num

/-- Verification that $P_2 = (-44 / 3, 20 / 9)$ satisfies the affine equation of `ex9LongCurve`. -/
theorem equation_ex9LongCurve_gen2 :
    ex9LongCurve.toAffine.Equation (-44 / 3) (20 / 9) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [ex9LongCurve_a₁, ex9LongCurve_a₂, ex9LongCurve_a₃, ex9LongCurve_a₄, ex9LongCurve_a₆]
  norm_num

/-- The square-completed Weierstrass curve
$M^2 = X^3 + \frac{107}{3} X^2 + \frac{1156}{3} X + \frac{3536}{3}$ obtained from `ex9LongCurve`
via $M = Y + \frac{13}{3} X + 68$. -/
def ex9ShortCurve : WeierstrassCurve ℚ :=
  ⟨0, 107 / 3, 0, 1156 / 3, 3536 / 3⟩

/-- Definitional unfolding of `Diophantine.ex9ShortCurve`. -/
theorem ex9ShortCurve_def :
    ex9ShortCurve = ⟨0, 107 / 3, 0, 1156 / 3, 3536 / 3⟩ :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.ex9ShortCurve.a₁`. -/
@[simp, grind =]
theorem ex9ShortCurve_a₁ : ex9ShortCurve.a₁ = 0 :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.ex9ShortCurve.a₂`. -/
@[simp, grind =]
theorem ex9ShortCurve_a₂ : ex9ShortCurve.a₂ = 107 / 3 :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.ex9ShortCurve.a₃`. -/
@[simp, grind =]
theorem ex9ShortCurve_a₃ : ex9ShortCurve.a₃ = 0 :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.ex9ShortCurve.a₄`. -/
@[simp, grind =]
theorem ex9ShortCurve_a₄ : ex9ShortCurve.a₄ = 1156 / 3 :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.ex9ShortCurve.a₆`. -/
@[simp, grind =]
theorem ex9ShortCurve_a₆ : ex9ShortCurve.a₆ = 3536 / 3 :=
  rfl

/-- Applying `ex9LongCurve.toCharNeTwoNF` ($M = Y + \frac{13}{3} X + 68$) transforms `ex9LongCurve`
into `ex9ShortCurve`. -/
theorem toCharNeTwoNF_smul_ex9LongCurve :
    ex9LongCurve.toCharNeTwoNF • ex9LongCurve = ex9ShortCurve := by
  ext
  · exact WeierstrassCurve.a₁_of_isCharNeTwoNF _
  · rw [TauCeti.toCharNeTwoNF_a₂, ex9LongCurve_a₁, ex9LongCurve_a₂, ex9ShortCurve_a₂]
    norm_num
  · exact WeierstrassCurve.a₃_of_isCharNeTwoNF _
  · rw [TauCeti.toCharNeTwoNF_a₄, ex9LongCurve_a₁, ex9LongCurve_a₃, ex9LongCurve_a₄,
      ex9ShortCurve_a₄]
    norm_num
  · rw [TauCeti.toCharNeTwoNF_a₆, ex9LongCurve_a₃, ex9LongCurve_a₆, ex9ShortCurve_a₆]
    norm_num

/-! ### 4. Mordell–Weil rank-$\ge 2$ certification for `ex9ShortCurve` and `ex9LongCurve` -/

private lemma modPNoHalving_of_inv (A₂ A₄ A₆ : ℤ) (p : ℕ) (x_num : ℤ) (x_den : ℕ)
    (inv_d : ZMod p) (hinv : (x_den : ZMod p) * inv_d = 1)
    (hcheck : ∀ ξ : ZMod p,
      let xbar : ZMod p := (x_num : ZMod p) * inv_d
      let L2 : ZMod p := (A₂ : ZMod p) + xbar + 2 * ξ
      let M2 : ZMod p := (A₆ : ZMod p) + ξ ^ 2 * xbar
      ¬ (4 * L2 * M2 = ((A₄ : ZMod p) - ξ ^ 2 - 2 * ξ * xbar) ^ 2 ∧
        (L2 = 0 ∨ L2 ^ ((p - 1) / 2) = 1) ∧
        (M2 = 0 ∨ M2 ^ ((p - 1) / 2) = 1))) :
    WeierstrassCurve.modPNoHalving A₂ A₄ A₆ p x_num x_den := by
  rw [WeierstrassCurve.modPNoHalving_def]
  have hinv_eq : ((x_den : ZMod p))⁻¹ = inv_d := by
    have hu : IsUnit (x_den : ZMod p) :=
      ⟨⟨(x_den : ZMod p), inv_d, hinv, mul_comm (inv_d : ZMod p) _ ▸ hinv⟩, rfl⟩
    calc ((x_den : ZMod p))⁻¹
        = ((x_den : ZMod p))⁻¹ * ((x_den : ZMod p) * inv_d) := by rw [hinv, mul_one]
      _ = (((x_den : ZMod p))⁻¹ * (x_den : ZMod p)) * inv_d := by ring
      _ = 1 * inv_d := by rw [ZMod.inv_mul_of_unit _ hu]
      _ = inv_d := one_mul _
  simpa only [hinv_eq] using hcheck

private lemma rank_two_cert_ex9ShortCurve :
    ex9ShortCurve.IsElliptic ∧
      ex9ShortCurve.toAffine.Nonsingular (-44 / 3) (20 / 3) ∧
      ex9ShortCurve.toAffine.Nonsingular (-152 / 9) (140 / 27) ∧
      (∀ (hns₁ : ex9ShortCurve.toAffine.Nonsingular (-44 / 3) (20 / 3))
         (hns₂ : ex9ShortCurve.toAffine.Nonsingular (-152 / 9) (140 / 27)),
        LinearIndependent ℤ
          ![WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 3) hns₁,
            WeierstrassCurve.Affine.Point.some (-152 / 9) (140 / 27) hns₂]) ∧
      2 ≤ Module.finrank ℤ ex9ShortCurve.toAffine.Point :=
  WeierstrassCurve.two_le_finrank_of_scale_shortInt_one_two_torsion
    (W := ex9ShortCurve)
    (u := 3) (A₂ := 321) (A₄ := 31212) (A₆ := 859248) (r₀ := -117)
    rfl rfl (by norm_num)
    (by simp [ex9ShortCurve_a₂]; norm_num)
    (by simp [ex9ShortCurve_a₄]; norm_num)
    (by simp [ex9ShortCurve_a₆]; norm_num)
    (by norm_num)
    (by norm_num)
    11 (by decide)
    (x₁ := -44 / 3) (y₁ := 20 / 3) (x₂ := -152 / 9) (y₂ := 140 / 27)
    (by simp [ex9ShortCurve_a₂, ex9ShortCurve_a₄, ex9ShortCurve_a₆]; norm_num)
    (by simp [ex9ShortCurve_a₂, ex9ShortCurve_a₄, ex9ShortCurve_a₆]; norm_num)
    (by norm_num)
    (by norm_num) (by norm_num)
    (by simp only [WeierstrassCurve.shortIntAddX_apply]; norm_num)
    (pT := 7) (by decide) (by decide)
      (modPNoHalving_of_inv _ _ _ 7 (-117) 1 1 (by decide) (by decide))
    (p₁ := 11) (n₁ := -132) (d₁ := 1) (by decide) (by decide) (by norm_num) (by decide)
      (modPNoHalving_of_inv _ _ _ 11 (-132) 1 1 (by decide) (by decide))
    (p₂ := 7) (n₂ := -152) (d₂ := 1) (by decide) (by decide) (by norm_num) (by decide)
      (modPNoHalving_of_inv _ _ _ 7 (-152) 1 1 (by decide) (by decide))
    (p₁₂ := 7) (n₁₂ := -33) (d₁₂ := 1) (by decide) (by decide)
      (by simp only [WeierstrassCurve.shortIntAddX_apply]; norm_num) (by decide)
      (modPNoHalving_of_inv _ _ _ 7 (-33) 1 1 (by decide) (by decide))
    (p₁T := 7) (n₁T := 72) (d₁T := 1) (by decide) (by decide)
      (by simp only [WeierstrassCurve.shortIntAddX_apply]; norm_num) (by decide)
      (modPNoHalving_of_inv _ _ _ 7 72 1 1 (by decide) (by decide))
    (p₂T := 19) (n₂T := -36) (d₂T := 1) (by decide) (by decide)
      (by simp only [WeierstrassCurve.shortIntAddX_apply]; norm_num) (by decide)
      (modPNoHalving_of_inv _ _ _ 19 (-36) 1 1 (by decide) (by decide))
    (p₁₂T := 11) (n₁₂T := -603) (d₁₂T := 4) (by decide) (by decide)
      (by simp only [WeierstrassCurve.shortIntAddX_apply,
            WeierstrassCurve.shortIntAddY_apply]; norm_num)
      (by decide) (modPNoHalving_of_inv _ _ _ 11 (-603) 4 3 (by decide) (by decide))

/-- Ellipticity of `ex9ShortCurve` over $\mathbb{Q}$. -/
theorem isElliptic_ex9ShortCurve : ex9ShortCurve.IsElliptic :=
  rank_two_cert_ex9ShortCurve.1

/-- Nonsingularity of $G_1 = (-44 / 3, 20 / 3)$ on `ex9ShortCurve`. -/
theorem nonsingular_ex9ShortCurve_gen1 :
    ex9ShortCurve.toAffine.Nonsingular (-44 / 3) (20 / 3) :=
  rank_two_cert_ex9ShortCurve.2.1

/-- Nonsingularity of $G_2 = (-152 / 9, 140 / 27)$ on `ex9ShortCurve`. -/
theorem nonsingular_ex9ShortCurve_gen2 :
    ex9ShortCurve.toAffine.Nonsingular (-152 / 9) (140 / 27) :=
  rank_two_cert_ex9ShortCurve.2.2.1

/-- $\mathbb{Z}$-linear independence of $G_1 = (-44 / 3, 20 / 3)$ and
$G_2 = (-152 / 9, 140 / 27)$ in `ex9ShortCurve.toAffine.Point`. -/
theorem linearIndependent_ex9ShortCurve_gens :
    LinearIndependent ℤ
      ![WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 3) nonsingular_ex9ShortCurve_gen1,
        WeierstrassCurve.Affine.Point.some (-152 / 9) (140 / 27) nonsingular_ex9ShortCurve_gen2] :=
  rank_two_cert_ex9ShortCurve.2.2.2.1 nonsingular_ex9ShortCurve_gen1 nonsingular_ex9ShortCurve_gen2

/-- Unconditional Mordell–Weil rank bound `2 ≤ Module.finrank ℤ ex9ShortCurve.toAffine.Point`. -/
theorem two_le_finrank_ex9ShortCurve :
    2 ≤ Module.finrank ℤ ex9ShortCurve.toAffine.Point :=
  rank_two_cert_ex9ShortCurve.2.2.2.2

/-- Ellipticity of `ex9LongCurve` over $\mathbb{Q}$. -/
theorem isElliptic_ex9LongCurve : ex9LongCurve.IsElliptic := by
  have : (ex9LongCurve.toCharNeTwoNF • ex9LongCurve).IsElliptic :=
    toCharNeTwoNF_smul_ex9LongCurve.symm ▸ isElliptic_ex9ShortCurve
  have hinv : ex9LongCurve.toCharNeTwoNF⁻¹ •
      (ex9LongCurve.toCharNeTwoNF • ex9LongCurve) = ex9LongCurve :=
    inv_smul_smul _ _
  exact hinv ▸ inferInstance

/-- Nonsingularity of $P_1 = (-152 / 9, 280 / 27)$ on `ex9LongCurve`. -/
theorem nonsingular_ex9LongCurve_gen1 :
    ex9LongCurve.toAffine.Nonsingular (-152 / 9) (280 / 27) := by
  have := isElliptic_ex9LongCurve
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp equation_ex9LongCurve_gen1

/-- Nonsingularity of $P_2 = (-44 / 3, 20 / 9)$ on `ex9LongCurve`. -/
theorem nonsingular_ex9LongCurve_gen2 :
    ex9LongCurve.toAffine.Nonsingular (-44 / 3) (20 / 9) := by
  have := isElliptic_ex9LongCurve
  exact WeierstrassCurve.Affine.equation_iff_nonsingular.mp equation_ex9LongCurve_gen2

/-- $\mathbb{Z}$-linear independence of $P_1 = (-152 / 9, 280 / 27)$ and
$P_2 = (-44 / 3, 20 / 9)$ in `ex9LongCurve.toAffine.Point`. -/
theorem linearIndependent_ex9LongCurve_gens :
    LinearIndependent ℤ
      ![WeierstrassCurve.Affine.Point.some (-152 / 9) (280 / 27) nonsingular_ex9LongCurve_gen1,
        WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 9) nonsingular_ex9LongCurve_gen2] := by
  let e : ex9ShortCurve.toAffine.Point ≃+ ex9LongCurve.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
      toCharNeTwoNF_smul_ex9LongCurve.symm).trans
        (WeierstrassCurve.Affine.Point.addEquivVariableChange ex9LongCurve
          ex9LongCurve.toCharNeTwoNF)
  have he₁ : e (WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 3)
      nonsingular_ex9ShortCurve_gen1) =
      WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 9) nonsingular_ex9LongCurve_gen2 := by
    simp only [e, AddEquiv.trans_apply, AddEquiv.cast_apply,
      WeierstrassCurve.Affine.Point.cast_some toCharNeTwoNF_smul_ex9LongCurve.symm,
      WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.toCharNeTwoNF_u, WeierstrassCurve.toCharNeTwoNF_r,
      WeierstrassCurve.toCharNeTwoNF_s, WeierstrassCurve.toCharNeTwoNF_t,
      invOf_eq_inv, ex9LongCurve_a₁, ex9LongCurve_a₃, Units.val_one]
    norm_num
  have he₂ : e (WeierstrassCurve.Affine.Point.some (-152 / 9) (140 / 27)
      nonsingular_ex9ShortCurve_gen2) =
      WeierstrassCurve.Affine.Point.some (-152 / 9) (280 / 27) nonsingular_ex9LongCurve_gen1 := by
    simp only [e, AddEquiv.trans_apply, AddEquiv.cast_apply,
      WeierstrassCurve.Affine.Point.cast_some toCharNeTwoNF_smul_ex9LongCurve.symm,
      WeierstrassCurve.Affine.Point.coe_addEquivVariableChange,
      WeierstrassCurve.Affine.Point.equivVariableChange_some,
      WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.toCharNeTwoNF_u, WeierstrassCurve.toCharNeTwoNF_r,
      WeierstrassCurve.toCharNeTwoNF_s, WeierstrassCurve.toCharNeTwoNF_t,
      invOf_eq_inv, ex9LongCurve_a₁, ex9LongCurve_a₃, Units.val_one]
    norm_num
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
  have hshort : g 1 • WeierstrassCurve.Affine.Point.some (-44 / 3) (20 / 3)
      nonsingular_ex9ShortCurve_gen1 +
      g 0 • WeierstrassCurve.Affine.Point.some (-152 / 9) (140 / 27)
        nonsingular_ex9ShortCurve_gen2 = 0 := by
    apply e.injective
    rw [map_zero, map_add, map_zsmul, map_zsmul, he₁, he₂, add_comm]
    exact hg
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_ex9ShortCurve_gens ![g 1, g 0]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using hshort)
  intro i
  fin_cases i
  · exact hli 1
  · exact hli 0

/-- Unconditional Mordell–Weil rank bound `2 ≤ Module.finrank ℤ ex9LongCurve.toAffine.Point`. -/
theorem two_le_finrank_ex9LongCurve :
    2 ≤ Module.finrank ℤ ex9LongCurve.toAffine.Point := by
  let e : ex9ShortCurve.toAffine.Point ≃+ ex9LongCurve.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve ℚ ↦ V.toAffine.Point)
      toCharNeTwoNF_smul_ex9LongCurve.symm).trans
        (WeierstrassCurve.Affine.Point.addEquivVariableChange ex9LongCurve
          ex9LongCurve.toCharNeTwoNF)
  rw [← e.toIntLinearEquiv.finrank_eq]
  exact two_le_finrank_ex9ShortCurve

/-! ### 5. Group-law doubling, numerical solutions, and infinitude for Example 9 -/

/-- Nonsingularity of $2 G_2 = (373 / 36, -21721 / 216)$ on `ex9ShortCurve`. -/
theorem nonsingular_ex9ShortCurve_two_gen2 :
    ex9ShortCurve.toAffine.Nonsingular (373 / 36) (-21721 / 216) := by
  have := isElliptic_ex9ShortCurve
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
  simp only [ex9ShortCurve_a₁, ex9ShortCurve_a₂, ex9ShortCurve_a₃, ex9ShortCurve_a₄,
    ex9ShortCurve_a₆]
  norm_num

/-- Group-law verification $2 \bullet G_2 = (373 / 36, -21721 / 216)$ on `ex9ShortCurve`. -/
theorem ex9ShortCurve_two_nsmul_gen2 :
    (2 : ℕ) • WeierstrassCurve.Affine.Point.some (-152 / 9) (140 / 27)
      nonsingular_ex9ShortCurve_gen2 =
      WeierstrassCurve.Affine.Point.some (373 / 36) (-21721 / 216)
        nonsingular_ex9ShortCurve_two_gen2 := by
  have ha₂ : (3 : ℚ) ^ 2 * ex9ShortCurve.a₂ = (321 : ℤ) := by
    simp [ex9ShortCurve_a₂]; norm_num
  have ha₄ : (3 : ℚ) ^ 4 * ex9ShortCurve.a₄ = (31212 : ℤ) := by
    simp [ex9ShortCurve_a₄]; norm_num
  have ha₆ : (3 : ℚ) ^ 6 * ex9ShortCurve.a₆ = (859248 : ℤ) := by
    simp [ex9ShortCurve_a₆]; norm_num
  let e := WeierstrassCurve.scaleShortIntPointEquiv (W := ex9ShortCurve)
    (u := 3) (A₂ := 321) (A₄ := 31212) (A₆ := 859248)
    rfl rfl (by norm_num) ha₂ ha₄ ha₆
  apply e.injective
  have : ((WeierstrassCurve.shortIntCurve 321 31212 859248).baseChange ℚ).IsElliptic :=
    WeierstrassCurve.isElliptic_baseChange_shortIntCurve_of_discr_ne_zero (by norm_num)
  have hnsW₀₁ :
      ((WeierstrassCurve.shortIntCurve 321 31212 859248).baseChange ℚ).toAffine.Nonsingular
        ((3 : ℚ) ^ 2 * (-152 / 9)) ((3 : ℚ) ^ 3 * (140 / 27)) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [WeierstrassCurve.baseChange]; norm_num
  have hnsW₀₂ :
      ((WeierstrassCurve.shortIntCurve 321 31212 859248).baseChange ℚ).toAffine.Nonsingular
        ((3 : ℚ) ^ 2 * (373 / 36)) ((3 : ℚ) ^ 3 * (-21721 / 216)) := by
    rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    simp [WeierstrassCurve.baseChange]; norm_num
  rw [map_nsmul,
    WeierstrassCurve.scaleShortIntPointEquiv_some rfl rfl (by norm_num) ha₂ ha₄ ha₆
      nonsingular_ex9ShortCurve_gen2 hnsW₀₁,
    WeierstrassCurve.scaleShortIntPointEquiv_some rfl rfl (by norm_num) ha₂ ha₄ ha₆
      nonsingular_ex9ShortCurve_two_gen2 hnsW₀₂]
  obtain ⟨_, hdbl⟩ := WeierstrassCurve.two_nsmul_shortIntCurve_some hnsW₀₁ (by norm_num)
  rw [hdbl, WeierstrassCurve.Affine.Point.some.injEq]
  simp only [WeierstrassCurve.shortIntDoubleX_apply, WeierstrassCurve.shortIntDoubleY_apply,
    WeierstrassCurve.shortIntDoubleSlope_apply]
  norm_num

/-- Mapping $G_1 = (-44 / 3, 20 / 3)$ from `ex9ShortCurve` back through
$Y = M - \frac{13}{3} X - 68$, Washington's inverse map, and $t = T + 1$ yields
$(t, v) = (7, -117)$. -/
theorem ex9_gen1_quartic_coords :
    let p := WeierstrassCurve.weierstrassToQuartic (107 / 3 : ℚ) 26 3
      (-44 / 3, 20 / 3 - (13 / 3) * (-44 / 3) - 68)
    (p.1 + 1, p.2) = (7, -117) := by
  simp only [WeierstrassCurve.weierstrassToQuartic_def, WeierstrassCurve.weierstrassToQuarticU_def,
    WeierstrassCurve.weierstrassToQuarticV_def]
  ext <;> norm_num

/-- First concrete integer solution $(-110)^3 + 124^3 + 14^3 = 8^5 + 6^5 + 14^5$, together with the
simultaneous linear identity $(-110) + 124 + 14 = 8 + 6 + 14$. -/
theorem ex9_int_sol1 :
    IsIntThreeCubesEqThreeFifths (-110) 124 14 8 6 14 ∧
      ((-110 : ℤ) + 124 + 14 = 8 + 6 + 14) := by
  rw [isIntThreeCubesEqThreeFifths_iff]
  norm_num

/-- Mapping $2 G_2 = (373 / 36, -21721 / 216)$ from `ex9ShortCurve` back through
$Y = M - \frac{13}{3} X - 68$, Washington's inverse map, and $t = T + 1$ yields
$(t, v) = (11 / 47, 2943 / 2209)$. -/
theorem ex9_two_gen2_quartic_coords :
    let p := WeierstrassCurve.weierstrassToQuartic (107 / 3 : ℚ) 26 3
      (373 / 36, -21721 / 216 - (13 / 3) * (373 / 36) - 68)
    (p.1 + 1, p.2) = (11 / 47, 2943 / 2209) := by
  simp only [WeierstrassCurve.weierstrassToQuartic_def, WeierstrassCurve.weierstrassToQuarticU_def,
    WeierstrassCurve.weierstrassToQuarticV_def]
  ext <;> norm_num

/-- Second concrete integer solution
$359227580^3 + (-251874598)^3 + 107352982^3 = 128122^5 + (-79524)^5 + 48598^5$ obtained from
$2 G_2$. -/
theorem ex9_int_sol2 :
    IsIntThreeCubesEqThreeFifths 359227580 (-251874598) 107352982 128122 (-79524) 48598 := by
  rw [isIntThreeCubesEqThreeFifths_iff]
  norm_num

/-- Quasi-homogeneous denominator clearing for $Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$:
scaling $(y_1, y_2, y_3)$ by $D^5$ and $(x_1, x_2, x_3)$ by $D^3$ produces an integer solution
preserving $X_1 / X_3 = x_1 / x_3$ when $x_3 \neq 0$. -/
private lemma exists_intThreeCubesEqThreeFifths_of_rat {y₁ y₂ y₃ x₁ x₂ x₃ : ℚ}
    (hx₃ : x₃ ≠ 0) (hsol : IsRatThreeCubesEqThreeFifths y₁ y₂ y₃ x₁ x₂ x₃) :
    ∃ sol ∈ intThreeCubesEqThreeFifthsSet,
      sol.2.2.2.2.2 ≠ 0 ∧ (sol.2.2.2.1 : ℚ) / (sol.2.2.2.2.2 : ℚ) = x₁ / x₃ := by
  set D : ℕ := y₁.den * (y₂.den * (y₃.den * (x₁.den * (x₂.den * x₃.den))))
  have hD_pos : 0 < D :=
    Nat.mul_pos y₁.pos (Nat.mul_pos y₂.pos (Nat.mul_pos y₃.pos
      (Nat.mul_pos x₁.pos (Nat.mul_pos x₂.pos x₃.pos))))
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hdvd_pow : ∀ {d e : ℕ}, d ∣ D → 0 < e → d ∣ D ^ e := fun hd he ↦
    dvd_trans hd (dvd_pow_self D he.ne')
  have hy₁_dvd : y₁.den ∣ D ^ 5 := hdvd_pow ⟨_, rfl⟩ (by decide)
  have hy₂_dvd : y₂.den ∣ D ^ 5 := hdvd_pow (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) (by decide)
  have hy₃_dvd : y₃.den ∣ D ^ 5 :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) _) (by decide)
  have hx₁_dvd : x₁.den ∣ D ^ 3 :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) _) _)
      (by decide)
  have hx₂_dvd : x₂.den ∣ D ^ 3 :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right ⟨_, rfl⟩ _) _) _) _) (by decide)
  have hx₃_dvd : x₃.den ∣ D ^ 3 :=
    hdvd_pow (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dvd_rfl _) _) _) _) _) (by decide)
  set Y₁ : ℤ := (D ^ 5 / y₁.den : ℕ) * y₁.num
  set Y₂ : ℤ := (D ^ 5 / y₂.den : ℕ) * y₂.num
  set Y₃ : ℤ := (D ^ 5 / y₃.den : ℕ) * y₃.num
  set X₁ : ℤ := (D ^ 3 / x₁.den : ℕ) * x₁.num
  set X₂ : ℤ := (D ^ 3 / x₂.den : ℕ) * x₂.num
  set X₃ : ℤ := (D ^ 3 / x₃.den : ℕ) * x₃.num
  have hY₁ : (Y₁ : ℚ) = (D : ℚ) ^ 5 * y₁ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hy₁_dvd
  have hY₂ : (Y₂ : ℚ) = (D : ℚ) ^ 5 * y₂ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hy₂_dvd
  have hY₃ : (Y₃ : ℚ) = (D : ℚ) ^ 5 * y₃ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hy₃_dvd
  have hX₁ : (X₁ : ℚ) = (D : ℚ) ^ 3 * x₁ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hx₁_dvd
  have hX₂ : (X₂ : ℚ) = (D : ℚ) ^ 3 * x₂ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hx₂_dvd
  have hX₃ : (X₃ : ℚ) = (D : ℚ) ^ 3 * x₃ := by
    simpa only [Nat.cast_pow] using intCast_div_mul_num_eq hx₃_dvd
  have hX₃_ne : X₃ ≠ 0 := Int.cast_ne_zero.mp (hX₃ ▸ mul_ne_zero (pow_ne_zero 3 hD_ne) hx₃)
  refine ⟨(Y₁, Y₂, Y₃, X₁, X₂, X₃), ?_, hX₃_ne, ?_⟩
  · rw [mem_intThreeCubesEqThreeFifthsSet_iff, isIntThreeCubesEqThreeFifths_iff_isRat,
      isRatThreeCubesEqThreeFifths_iff, hY₁, hY₂, hY₃, hX₁, hX₂, hX₃]
    linear_combination (D : ℚ) ^ 15 * isRatThreeCubesEqThreeFifths_iff.mp hsol
  · rw [hX₁, hX₃, mul_div_mul_left _ _ (pow_ne_zero 3 hD_ne)]

/-- Unconditional infinitude of distinct projective ratios $X_1 / X_3$ ($X_3 \neq 0$) realized by
integer solutions in `intThreeCubesEqThreeFifthsSet`. -/
theorem infinite_ex9_projective_ratios :
    {r : ℚ | ∃ sol ∈ intThreeCubesEqThreeFifthsSet,
      sol.2.2.2.2.2 ≠ 0 ∧ (sol.2.2.2.1 : ℚ) / (sol.2.2.2.2.2 : ℚ) = r}.Infinite := by
  have hΔ : Polynomial.quarticDisc (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) ≠ 0 := by
    rw [Polynomial.quarticDisc_def]
    norm_num
  have hcurve_eq :
      WeierstrassCurve.quarticWeierstrass (17 / 3 : ℚ)
        (WeierstrassCurve.quarticShiftB (17 / 3) 0 1)
        (WeierstrassCurve.quarticShiftC (17 / 3) 0 (5 / 3) 1)
        (WeierstrassCurve.quarticShiftD (17 / 3) 0 (5 / 3) 0 1) 3 = ex9LongCurve := by
    rw [ex9LongCurve_def, WeierstrassCurve.quarticShiftB_def, WeierstrassCurve.quarticShiftC_def,
      WeierstrassCurve.quarticShiftD_def]
    congr 1 <;> norm_num
  have hrank : 0 < Module.finrank ℤ ex9LongCurve.toAffine.Point :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) two_le_finrank_ex9LongCurve
  have hS_inf :
      {p : ℚ × ℚ |
        WeierstrassCurve.QuarticEquation (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) p.1 p.2}.Infinite := by
    refine (WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos_shift
      quarticEquation_ex9_one_three (by norm_num) hΔ).mpr ?_
    rwa [hcurve_eq]
  set S : Set (ℚ × ℚ) :=
    {p | WeierstrassCurve.QuarticEquation (17 / 3 : ℚ) 0 (5 / 3) 0 (5 / 3) p.1 p.2}
  have ht_ne : ∀ p ∈ S, p.1 ≠ 0 := by
    rintro ⟨t, v⟩ hp rfl
    rw [Set.mem_ofPred_eq, WeierstrassCurve.quarticEquation_iff] at hp
    exact not_isSquare_five_thirds ⟨v, by linear_combination -hp⟩
  have hT_inf : (Prod.fst '' S).Infinite := by
    intro hfin
    have hfib : ∀ t ∈ Prod.fst '' S, (S ∩ Prod.fst ⁻¹' {t}).Finite := by
      rintro _ ⟨⟨t₀, v₀⟩, hp₀, rfl⟩
      refine ({(t₀, v₀), (t₀, -v₀)} : Set (ℚ × ℚ)).toFinite.subset ?_
      rintro ⟨t, v⟩ ⟨hp, hteq⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hteq
      subst hteq
      rw [Set.mem_ofPred_eq, WeierstrassCurve.quarticEquation_iff] at hp hp₀
      have hv : v = v₀ ∨ v = -v₀ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hp - hp₀)
      rcases hv with rfl | rfl <;> simp
    have hsub : S ⊆ ⋃ t ∈ Prod.fst '' S, (S ∩ Prod.fst ⁻¹' {t}) := fun p hp ↦
      Set.mem_biUnion (Set.mem_image_of_mem Prod.fst hp) ⟨hp, rfl⟩
    exact hS_inf ((hfin.biUnion hfib).subset hsub)
  let ρ : ℚ → ℚ := fun t ↦ (t + 1) / (2 * t)
  have hρ_inj : Set.InjOn ρ (Prod.fst '' S) := by
    rintro t₁ ⟨p₁, hp₁, rfl⟩ t₂ ⟨p₂, hp₂, rfl⟩ heq
    have ht₁ : p₁.1 ≠ 0 := ht_ne p₁ hp₁
    have ht₂ : p₂.1 ≠ 0 := ht_ne p₂ hp₂
    have h2t₁ : 2 * p₁.1 ≠ 0 := mul_ne_zero two_ne_zero ht₁
    have h2t₂ : 2 * p₂.1 ≠ 0 := mul_ne_zero two_ne_zero ht₂
    have hmul := (div_eq_div_iff h2t₁ h2t₂).mp heq
    linarith
  refine (hT_inf.image hρ_inj).mono ?_
  rintro _ ⟨_, ⟨⟨t, v⟩, hp, rfl⟩, rfl⟩
  have ht : t ≠ 0 := ht_ne (t, v) hp
  have hrat : IsRatThreeCubesEqThreeFifths (t + v) (t - v) (2 * t) (t + 1) (t - 1) (2 * t) :=
    (isRatThreeCubesEqThreeFifths_ansatz_one_two_iff ht).mpr hp
  exact exists_intThreeCubesEqThreeFifths_of_rat (mul_ne_zero two_ne_zero ht) hrat

/-- Unconditional infinitude of integer solutions to
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
theorem infinite_intThreeCubesEqThreeFifthsSet :
    intThreeCubesEqThreeFifthsSet.Infinite := by
  let ψ : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℚ := fun sol ↦ (sol.2.2.2.1 : ℚ) / (sol.2.2.2.2.2 : ℚ)
  have hsub : {r : ℚ | ∃ sol ∈ intThreeCubesEqThreeFifthsSet,
      sol.2.2.2.2.2 ≠ 0 ∧ ψ sol = r} ⊆ ψ '' intThreeCubesEqThreeFifthsSet := by
    rintro r ⟨sol, hmem, -, rfl⟩
    exact ⟨sol, hmem, rfl⟩
  exact (infinite_ex9_projective_ratios.mono hsub).of_image ψ

/-- Unconditional infinitude of rational solutions to
$Y_1^3 + Y_2^3 + Y_3^3 = X_1^5 + X_2^5 + X_3^5$. -/
theorem infinite_ratThreeCubesEqThreeFifthsSet :
    ratThreeCubesEqThreeFifthsSet.Infinite := by
  let ι : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → ℚ × ℚ × ℚ × ℚ × ℚ × ℚ :=
    fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
  have hinj : Function.Injective ι := by
    rintro ⟨a₁, a₂, a₃, b₁, b₂, b₃⟩ ⟨c₁, c₂, c₃, d₁, d₂, d₃⟩ h
    simp only [ι, Prod.mk.injEq, Int.cast_inj] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  refine (infinite_intThreeCubesEqThreeFifthsSet.image hinj.injOn).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact isIntThreeCubesEqThreeFifths_iff_isRat.mp hs

end Diophantine

end Papers.arxiv_1702_08500

end
