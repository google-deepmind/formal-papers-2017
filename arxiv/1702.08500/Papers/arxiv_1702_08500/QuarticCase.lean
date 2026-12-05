module

public import PaperLib.AlgebraicGeometry.EllipticCurve.QuarticModel
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Papers.arxiv_1702_08500.Defs

import Papers.arxiv_1702_08500.RankCertificates
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# Section 3: Quartic Power-Sum Diophantine Equations ($k = 4$)

This module formalizes Section 3 (`k = 4`, lines 352–416) of Farzali Izadi and Mehdi Baghalaghdam,
*On the Diophantine equations $X^3 + Y^3 + Z^3 + a U^k = \sum_{i=0}^n a_i U_i^{t_i}$; $k = 3, 4$*
(`arXiv:1702.08500v1`), together with the paper specialization correspondence for Lemma `1.1`
(lines 138–160) and the zero-exponent counterexample for $k = 4$, under standard Lean axioms.

## Main declarations

- `Diophantine.quarticConst`, `Diophantine.isRatPowerSumSol_four_iff_quarticEquation`:
  the depressed quartic constant term
  $Q = -s^2 / 6 - \left(\sum_{i=0}^n c_i P_i^{t_i}\right) / (6 s)$ and equivalence between the
  symmetric cubic slice $X = -s + t_0$, $Y = -s - t_0$, $Z = s$ and the depressed quartic equation
  $t_0^2 = \frac{a}{6 s} U^4 + Q$.
- `Diophantine.biquadLinearCoeff`, `Diophantine.biquadSquareCurve`,
  `Diophantine.biquadLinearCoeff_eq_of_quarticConst_eq_sq`,
  `Diophantine.biquadSquareCurve_eq_quarticWeierstrass`,
  `Diophantine.isElliptic_biquadSquareCurve`,
  `Diophantine.isRatPowerSumSol_four_of_equation_biquadSquareCurve`:
  the square-constant short Weierstrass curve
  $Y'^2 = X'^3 + \left(\frac{a s}{9} + \frac{a \sum_{i=0}^n c_i P_i^{t_i}}{9 s^2}\right) X'$, its
  identification with `WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 q` when $Q = q^2$,
  automatic ellipticity, and explicit inverse rational map.
- `Diophantine.infinite_slice_four_of_finrank_biquadSquareCurve_pos`,
  `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
  `Diophantine.infinite_weightedRatios_four_of_finrank_biquadSquareCurve_pos`,
  `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
  `Diophantine.infinite_intPowerSumSolSet_four_of_pos_exp`:
  rational and sharp integer infinitude criteria in the square-constant case $Q = q^2$.
- `Diophantine.biquadShiftedCurve`, `Diophantine.biquadShiftedShortCurve`,
  `Diophantine.isElliptic_biquadShiftedCurve`,
  `Diophantine.isElliptic_biquadShiftedShortCurve`,
  `Diophantine.infinite_slice_four_of_finrank_biquadShiftedCurve_pos`,
  `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`,
  `Diophantine.infinite_weightedRatios_four_of_finrank_biquadShiftedCurve_pos`,
  `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`,
  `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos`,
  `Diophantine.infinite_weightedRatios_four_of_finrank_biquadShiftedShortCurve_pos`,
  `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos`:
  general basepoint-shifted Weierstrass and square-completed short-left-hand-side models and
  infinitude criteria without assuming $Q$ is a rational square.
- `Diophantine.quarticConst_zero_exp_counterexample`,
  `Diophantine.biquadLinearCoeff_zero_exp_counterexample`,
  `Diophantine.isElliptic_biquadSquareCurve_zero_exp_counterexample`,
  `Diophantine.finrank_pos_biquadSquareCurve_zero_exp_counterexample`,
  `Diophantine.infinite_ratPowerSumSolSet_four_zero_exp_counterexample`,
  `Diophantine.intPowerSumSolSet_four_zero_exp_counterexample_eq_empty`,
  `Diophantine.biquad_zero_exp_counterexample`:
  concrete $k = 4$ counterexample ($a = 9$, $c = [4]$, $t = [0]$, $P = [1]$, $s = -6/7$,
  $q = 17/21$) with positive Mordell–Weil rank and infinitely many rational solutions but empty
  integer solution set.

## Source correspondence

- `main.tex` (`arXiv:1702.08500v1`):
  - **Lemma `1.1`** (lines 138–160, citing Washington's quartic-to-Weierstrass birational map over
    a field $K$ of characteristic $\neq 2$) is formalized in full generality in
    `PaperLib.AlgebraicGeometry.EllipticCurve.QuarticModel` and used directly throughout
    Section 3:
    - Quartic equation $v^2 = a u^4 + b u^3 + c u^2 + d u + q^2$:
      `WeierstrassCurve.QuarticEquation`.
    - Associated Weierstrass curve $y^2 + a_1 x y + a_3 y = x^3 + a_2 x^2 + a_4 x + a_6$ with
      $a_1 = d / q$, $a_2 = c - d^2 / (4 q^2)$, $a_3 = 2 q b$, $a_4 = -4 q^2 a$,
      $a_6 = a_2 a_4$: `WeierstrassCurve.quarticWeierstrass`.
    - Forward coordinate map $(u, v) \mapsto (x, y)$ and curve soundness:
      `WeierstrassCurve.quarticToWeierstrass` (`WeierstrassCurve.quarticToWeierstrassX`,
      `WeierstrassCurve.quarticToWeierstrassY`),
      `WeierstrassCurve.equation_quarticWeierstrass_of_quarticEquation`.
    - Inverse coordinate map $(x, y) \mapsto (u, v)$ and curve soundness:
      `WeierstrassCurve.weierstrassToQuartic` (`WeierstrassCurve.weierstrassToQuarticU`,
      `WeierstrassCurve.weierstrassToQuarticV`),
      `WeierstrassCurve.quarticEquation_of_equation_quarticWeierstrass`.
    - Special points $(0, q) \leftrightarrow \infty$ and
      $(0, -q) \leftrightarrow (-a_2, a_1 a_2 - a_3)$:
      `WeierstrassCurve.quarticEquation_zero_pos`, `WeierstrassCurve.quarticEquation_zero_neg`,
      `WeierstrassCurve.equation_quarticWeierstrass_neg_a₂`,
      `WeierstrassCurve.weierstrassToQuartic_neg_a₂`.
    - Regular-locus bijections:
      `WeierstrassCurve.bijOn_quarticToWeierstrass`,
      `WeierstrassCurve.bijOn_weierstrassToQuartic`.
  - **Eq. `(3.1)` and Eq. `(3.2)`** (lines 365–379):
    `Diophantine.quarticConst`, `Diophantine.isRatPowerSumSol_four_iff_quarticEquation`.
  - **Eqs. `(3.3)`–`(3.7)` (`\label{201}`, lines 386–415)**:
    `Diophantine.biquadLinearCoeff`, `Diophantine.biquadSquareCurve`,
    `Diophantine.biquadLinearCoeff_eq_of_quarticConst_eq_sq`,
    `Diophantine.biquadLinearCoeff_eq_neg_two_mul_div_of_quarticConst_eq_sq`,
    `Diophantine.biquadSquareCurve_eq_quarticWeierstrass`,
    `Diophantine.isElliptic_biquadSquareCurve`,
    `Diophantine.isRatPowerSumSol_four_of_equation_biquadSquareCurve`.
  - **Main Theorem `3.1` and Remark `3.2`** (lines 353–415, both square-constant and general
    shifted basepoint forms):
    `Diophantine.infinite_slice_four_of_finrank_biquadSquareCurve_pos`,
    `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
    `Diophantine.infinite_weightedRatios_four_of_finrank_biquadSquareCurve_pos`,
    `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos`,
    `Diophantine.infinite_intPowerSumSolSet_four_of_pos_exp`,
    `Diophantine.biquadShiftedCurve`, `Diophantine.biquadShiftedShortCurve`,
    `Diophantine.isElliptic_biquadShiftedCurve`,
    `Diophantine.isElliptic_biquadShiftedShortCurve`,
    `Diophantine.infinite_slice_four_of_finrank_biquadShiftedCurve_pos`,
    `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`,
    `Diophantine.infinite_weightedRatios_four_of_finrank_biquadShiftedCurve_pos`,
    `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos`,
    `Diophantine.infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos`,
    `Diophantine.infinite_weightedRatios_four_of_finrank_biquadShiftedShortCurve_pos`,
    `Diophantine.infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos`.

## Formalization Notes

In `arXiv:1702.08500v1`, Main Theorem `3.1` permits $t_i \in \mathbb{N} \cup \{0\}$ while claiming
infinitely many integer solutions whenever the associated elliptic curve has positive Mordell–Weil
rank. While rational infinitude holds for arbitrary $t_i \in \mathbb{N}$, clearing denominators to
obtain integer solutions requires $t_i > 0$ for every index $i$ with $a_i \neq 0$:
`Diophantine.biquad_zero_exp_counterexample` exhibits $X^3 + Y^3 + Z^3 + 9 U^4 = 4 U_0^0$
($s = -6/7$, $q = 17/21$), whose cubic curve $Y'^2 = X'^3 + \frac{289}{63} X'$ is elliptic of
positive Mordell–Weil rank and yields infinitely many rational solutions, whereas no integer
solutions exist modulo $9$.
-/

@[expose] public section

namespace Papers.arxiv_1702_08500

namespace Diophantine

/-! ### 1. Depressed quartic slice -/

/-- The constant term $-s^2 / 6 - \left(\sum_{i=0}^n c_i P_i^{t_i}\right) / (6 s)$ of the depressed
quartic slice obtained from $X^3 + Y^3 + Z^3 + a U^4 = \sum_{i=0}^n c_i U_i^{t_i}$ along
$X = -s + t_0$, $Y = -s - t_0$, $Z = s$, and $U_{\mathrm{vec}} = P$. -/
def quarticConst {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) : ℚ :=
  -s ^ 2 / 6 - rhsPowerSum c t P / (6 * s)

/-- Definitional unfolding of `Diophantine.quarticConst`. -/
theorem quarticConst_def {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    quarticConst c t P s = -s ^ 2 / 6 - rhsPowerSum c t P / (6 * s) :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.quarticConst`. -/
@[simp, grind =]
theorem quarticConst_apply {n : ℕ} (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    quarticConst c t P s = -(s ^ 2 / 6) - (∑ i, c i * P i ^ t i) / (6 * s) := by
  rw [quarticConst_def, rhsPowerSum_apply, neg_div]

/-- For any nonzero $s \in \mathbb{Q}$, substituting $X = -s + t_0$, $Y = -s - t_0$, $Z = s$, and
$U_{\mathrm{vec}} = P$ into $X^3 + Y^3 + Z^3 + a U^4 = \sum_{i=0}^n c_i U_i^{t_i}$ is equivalent to
the depressed quartic equation $t_0^2 = \frac{a}{6 s} U^4 + Q(c, t, P, s)$. -/
theorem isRatPowerSumSol_four_iff_quarticEquation {n : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {s t₀ U : ℚ} (hs : s ≠ 0) (P : Fin (n + 1) → ℚ) :
    IsRatPowerSumSol 4 a c t (-s + t₀) (-s - t₀) s U P ↔
      WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) U t₀ := by
  rw [isRatPowerSumSol_neg_add_neg_sub_iff hs P, WeierstrassCurve.quarticEquation_iff,
    quarticConst_def, rhsPowerSum_def]
  constructor <;> intro h <;> linear_combination h

/-! ### 2. Square-constant cubic Weierstrass curve -/

/-- The linear Weierstrass coefficient
$\frac{a s}{9} + \frac{a \sum_{i=0}^n c_i P_i^{t_i}}{9 s^2}$ of the short cubic curve associated to
the $k = 4$ Diophantine slice when the quartic constant term is a rational square. -/
def biquadLinearCoeff {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) : ℚ :=
  a * s / 9 + a * rhsPowerSum c t P / (9 * s ^ 2)

/-- Definitional unfolding of `Diophantine.biquadLinearCoeff`. -/
theorem biquadLinearCoeff_def {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    biquadLinearCoeff a c t P s = a * s / 9 + a * rhsPowerSum c t P / (9 * s ^ 2) :=
  rfl

/-- `@[simp]` evaluation of `Diophantine.biquadLinearCoeff`. -/
@[simp, grind =]
theorem biquadLinearCoeff_apply {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    biquadLinearCoeff a c t P s = a * s / 9 + a * (∑ i, c i * P i ^ t i) / (9 * s ^ 2) :=
  rfl

/-- The short Weierstrass curve
$Y'^2 = X'^3 + \left(\frac{a s}{9} + \frac{a \sum_{i=0}^n c_i P_i^{t_i}}{9 s^2}\right) X'$ over
$\mathbb{Q}$ associated to the square-constant $k = 4$ slice. -/
def biquadSquareCurve {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, biquadLinearCoeff a c t P s, 0⟩

/-- Definitional unfolding of `Diophantine.biquadSquareCurve`. -/
theorem biquadSquareCurve_def {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    biquadSquareCurve a c t P s = ⟨0, 0, 0, biquadLinearCoeff a c t P s, 0⟩ :=
  rfl

/-- `@[simp]` evaluation of `(biquadSquareCurve a c t P s).a₁`. -/
@[simp, grind =]
theorem biquadSquareCurve_a₁ {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₁ = 0 :=
  rfl

/-- `@[simp]` evaluation of `(biquadSquareCurve a c t P s).a₂`. -/
@[simp, grind =]
theorem biquadSquareCurve_a₂ {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₂ = 0 :=
  rfl

/-- `@[simp]` evaluation of `(biquadSquareCurve a c t P s).a₃`. -/
@[simp, grind =]
theorem biquadSquareCurve_a₃ {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₃ = 0 :=
  rfl

/-- The $a_4$-coefficient of `Diophantine.biquadSquareCurve` is `Diophantine.biquadLinearCoeff`. -/
theorem biquadSquareCurve_a₄_eq_biquadLinearCoeff {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ)
    (t : Fin (n + 1) → ℕ) (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₄ = biquadLinearCoeff a c t P s :=
  rfl

/-- `@[simp]` evaluation of `(biquadSquareCurve a c t P s).a₄`. -/
@[simp, grind =]
theorem biquadSquareCurve_a₄ {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₄ =
      a * s / 9 + a * (∑ i, c i * P i ^ t i) / (9 * s ^ 2) :=
  rfl

/-- `@[simp]` evaluation of `(biquadSquareCurve a c t P s).a₆`. -/
@[simp, grind =]
theorem biquadSquareCurve_a₆ {n : ℕ} (a : ℚ) (c : Fin (n + 1) → ℚ) (t : Fin (n + 1) → ℕ)
    (P : Fin (n + 1) → ℚ) (s : ℚ) :
    (biquadSquareCurve a c t P s).a₆ = 0 :=
  rfl

/-- When $s \neq 0$ and `quarticConst c t P s = q ^ 2`, the linear coefficient
`biquadLinearCoeff a c t P s` equals $-4 q^2 \cdot \frac{a}{6 s}$. -/
theorem biquadLinearCoeff_eq_of_quarticConst_eq_sq {n : ℕ} (a : ℚ) {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (hs : s ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2) :
    biquadLinearCoeff a c t P s = -4 * q ^ 2 * (a / (6 * s)) := by
  rw [biquadLinearCoeff_def, ← hq_sq, quarticConst_def]
  field_simp
  ring

/-- When $s \neq 0$ and `quarticConst c t P s = q ^ 2`, the linear coefficient
`biquadLinearCoeff a c t P s` simplifies to $-\frac{2 a q^2}{3 s}$. -/
theorem biquadLinearCoeff_eq_neg_two_mul_div_of_quarticConst_eq_sq {n : ℕ} (a : ℚ)
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (hs : s ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2) :
    biquadLinearCoeff a c t P s = -(2 * a * q ^ 2) / (3 * s) := by
  rw [biquadLinearCoeff_eq_of_quarticConst_eq_sq a hs hq_sq]
  field_simp
  ring

/-- When $s \neq 0$ and `quarticConst c t P s = q ^ 2`, `biquadSquareCurve a c t P s` coincides
with Washington's depressed Weierstrass model
`WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 q`. -/
theorem biquadSquareCurve_eq_quarticWeierstrass {n : ℕ} (a : ℚ) {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (hs : s ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2) :
    biquadSquareCurve a c t P s = WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 q := by
  rw [WeierstrassCurve.quarticWeierstrass_depressed, biquadSquareCurve_def,
    biquadLinearCoeff_eq_of_quarticConst_eq_sq a hs hq_sq]

/-- When $a \neq 0$, $s \neq 0$, $q \neq 0$, and `quarticConst c t P s = q ^ 2`, the short cubic
curve `biquadSquareCurve a c t P s` is elliptic over $\mathbb{Q}$. -/
theorem isElliptic_biquadSquareCurve {n : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2) :
    (biquadSquareCurve a c t P s).IsElliptic := by
  rw [biquadSquareCurve_eq_quarticWeierstrass a hs hq_sq]
  exact WeierstrassCurve.isElliptic_quarticWeierstrass_depressed two_ne_zero
    (div_ne_zero ha (mul_ne_zero (by norm_num) hs)) hq

/-- Inverse rational transformation for the square-constant cubic model: when $s \neq 0$,
$q \neq 0$, `quarticConst c t P s = q ^ 2`, and $(X', Y')$ lies on `biquadSquareCurve a c t P s`
with $Y' \neq 0$, setting $U = 2 q X' / Y'$ and $t_0 = -q + U^2 X' / (2 q)$ yields a rational
solution $(-s + t_0, -s - t_0, s, U, P)$ of $X^3 + Y^3 + Z^3 + a U^4 = \sum_{i=0}^n c_i U_i^{t_i}$.
-/
theorem isRatPowerSumSol_four_of_equation_biquadSquareCurve {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q X' Y' : ℚ}
    (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2) (hY' : Y' ≠ 0)
    (heq : (biquadSquareCurve a c t P s).toAffine.Equation X' Y') :
    let U := 2 * q * X' / Y'
    let t₀ := -q + U ^ 2 * X' / (2 * q)
    IsRatPowerSumSol 4 a c t (-s + t₀) (-s - t₀) s U P := by
  rw [biquadSquareCurve_eq_quarticWeierstrass a hs hq_sq] at heq
  have hquart :=
    WeierstrassCurve.quarticEquation_of_equation_quarticWeierstrass two_ne_zero hq hY' heq
  rw [WeierstrassCurve.weierstrassToQuarticU_zero_zero,
    WeierstrassCurve.weierstrassToQuarticV_zero, ← hq_sq] at hquart
  exact (isRatPowerSumSol_four_iff_quarticEquation hs P).mpr hquart

/-! ### 3. Square-constant positive-rank infinitude theorems -/

/-- Positive Mordell–Weil rank of `biquadSquareCurve a c t P s` (when $a \neq 0$, $s \neq 0$,
$q \neq 0$, and `quarticConst c t P s = q ^ 2`) yields infinitely many rational slice pairs
$(U, t_0)$ solving $X^3 + Y^3 + Z^3 + a U^4 = \sum_{i=0}^n c_i P_i^{t_i}$ along $X = -s + t_0$,
$Y = -s - t_0$, $Z = s$. -/
theorem infinite_slice_four_of_finrank_biquadSquareCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2)
    (hrank : 0 < Module.finrank ℤ (biquadSquareCurve a c t P s).toAffine.Point) :
    {p : ℚ × ℚ | IsRatPowerSumSol 4 a c t (-s + p.2) (-s - p.2) s p.1 P}.Infinite := by
  have ha6s : a / (6 * s) ≠ 0 := div_ne_zero ha (mul_ne_zero (by norm_num) hs)
  have : (WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 q).IsElliptic :=
    WeierstrassCurve.isElliptic_quarticWeierstrass_depressed two_ne_zero ha6s hq
  have hrank' : 0 < Module.finrank ℤ
      (WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 q).toAffine.Point := by
    rwa [← biquadSquareCurve_eq_quarticWeierstrass a hs hq_sq]
  have hquart_inf :
      {p : ℚ × ℚ |
        WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (q ^ 2) p.1 p.2}.Infinite :=
    (WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos hq).mpr hrank'
  refine hquart_inf.mono ?_
  rintro ⟨U, t₀⟩ hmem
  rw [Set.mem_ofPred_eq] at hmem ⊢
  rw [isRatPowerSumSol_four_iff_quarticEquation hs P, hq_sq]
  exact hmem

/-- Rational infinitude in the square-constant case: for arbitrary exponents
$t : \mathrm{Fin}(n + 1) \to \mathbb{N}$, if $a \neq 0$, $s \neq 0$, $q \neq 0$,
`quarticConst c t P s = q ^ 2`, and `biquadSquareCurve a c t P s` has positive Mordell–Weil rank,
then `ratPowerSumSolSet 4 a c t` is infinite. -/
theorem infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2)
    (hrank : 0 < Module.finrank ℤ (biquadSquareCurve a c t P s).toAffine.Point) :
    (ratPowerSumSolSet 4 a c t).Infinite :=
  infinite_ratPowerSumSolSet_of_infinite_slice
    (infinite_slice_four_of_finrank_biquadSquareCurve_pos ha hs hq hq_sq hrank)

/-- Weighted projective integer infinitude in the square-constant case: when $a \neq 0$,
$s \neq 0$, $q \neq 0$, `quarticConst c t P s = q ^ 2`, $t_i > 0$ whenever $c_i \neq 0$, and
`biquadSquareCurve a c t P s` has positive Mordell–Weil rank, `intPowerSumSolSet 4 a c t` realizes
infinitely many distinct weighted projective ratio triples $(X / Z, Y / Z, U^4 / Z^3)$ with
$Z \neq 0$. -/
theorem infinite_weightedRatios_four_of_finrank_biquadSquareCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadSquareCurve a c t P s).toAffine.Point) :
    {r : ℚ × ℚ × ℚ | ∃ sol ∈ intPowerSumSolSet 4 a c t, sol.2.2.1 ≠ 0 ∧
      ((sol.1 : ℚ) / sol.2.2.1, (sol.2.1 : ℚ) / sol.2.2.1,
        (sol.2.2.2.1 : ℚ) ^ 4 / (sol.2.2.1 : ℚ) ^ 3) = r}.Infinite :=
  infinite_weightedRatios_of_infinite_slice (by decide) ht hs
    (infinite_slice_four_of_finrank_biquadSquareCurve_pos ha hs hq hq_sq hrank)

/-- Sharp integer infinitude in the square-constant case: when $a \neq 0$, $s \neq 0$, $q \neq 0$,
`quarticConst c t P s = q ^ 2`, $t_i > 0$ whenever $c_i \neq 0$, and `biquadSquareCurve a c t P s`
has positive Mordell–Weil rank, the integer solution set `intPowerSumSolSet 4 a c t` is infinite.
-/
theorem infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadSquareCurve a c t P s).toAffine.Point) :
    (intPowerSumSolSet 4 a c t).Infinite :=
  infinite_intPowerSumSolSet_of_infinite_slice (by decide) ht hs
    (infinite_slice_four_of_finrank_biquadSquareCurve_pos ha hs hq hq_sq hrank)

/-- Convenience corollary for strictly positive exponents: if $\forall i, 0 < t_i$, $a \neq 0$,
$s \neq 0$, $q \neq 0$, `quarticConst c t P s = q ^ 2`, and `biquadSquareCurve a c t P s` has
positive Mordell–Weil rank, then `intPowerSumSolSet 4 a c t` is infinite. -/
theorem infinite_intPowerSumSolSet_four_of_pos_exp {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s q : ℚ}
    (ha : a ≠ 0) (hs : s ≠ 0) (hq : q ≠ 0) (hq_sq : quarticConst c t P s = q ^ 2)
    (ht : ∀ i, 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadSquareCurve a c t P s).toAffine.Point) :
    (intPowerSumSolSet 4 a c t).Infinite :=
  infinite_intPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos ha hs hq hq_sq
    (fun i _ ↦ ht i) hrank

/-! ### 4. General shifted basepoint cubic curves without assuming $Q = q^2$ -/

/-- Washington's cubic Weierstrass curve associated to translating a rational basepoint $(u_0, v_0)$
of the depressed quartic $t_0^2 = \frac{a}{6 s} U^4 + Q$ to $(0, v_0)$ via $U = T + u_0$. -/
def biquadShiftedCurve (a s u₀ v₀ : ℚ) : WeierstrassCurve ℚ :=
  WeierstrassCurve.quarticWeierstrass (a / (6 * s))
    (WeierstrassCurve.quarticShiftB (a / (6 * s)) 0 u₀)
    (WeierstrassCurve.quarticShiftC (a / (6 * s)) 0 0 u₀)
    (WeierstrassCurve.quarticShiftD (a / (6 * s)) 0 0 0 u₀) v₀

/-- Definitional unfolding of `Diophantine.biquadShiftedCurve`. -/
theorem biquadShiftedCurve_def (a s u₀ v₀ : ℚ) :
    biquadShiftedCurve a s u₀ v₀ =
      WeierstrassCurve.quarticWeierstrass (a / (6 * s))
        (WeierstrassCurve.quarticShiftB (a / (6 * s)) 0 u₀)
        (WeierstrassCurve.quarticShiftC (a / (6 * s)) 0 0 u₀)
        (WeierstrassCurve.quarticShiftD (a / (6 * s)) 0 0 0 u₀) v₀ :=
  rfl

/-- At $u_0 = 0$, `biquadShiftedCurve a s 0 v₀` specializes to the depressed Weierstrass curve
`WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 v₀`. -/
@[simp, grind =]
theorem biquadShiftedCurve_zero (a s v₀ : ℚ) :
    biquadShiftedCurve a s 0 v₀ =
      WeierstrassCurve.quarticWeierstrass (a / (6 * s)) 0 0 0 v₀ := by
  simp [biquadShiftedCurve_def]

/-- The square-completed Weierstrass curve $Y^2 = X^3 + F X^2 + G X + H$ (`a₁ = 0`, `a₃ = 0`)
obtained by applying `WeierstrassCurve.toCharNeTwoNF` to `biquadShiftedCurve a s u₀ v₀`. -/
def biquadShiftedShortCurve (a s u₀ v₀ : ℚ) : WeierstrassCurve ℚ :=
  (biquadShiftedCurve a s u₀ v₀).toCharNeTwoNF • biquadShiftedCurve a s u₀ v₀

/-- Definitional unfolding of `Diophantine.biquadShiftedShortCurve`. -/
theorem biquadShiftedShortCurve_def (a s u₀ v₀ : ℚ) :
    biquadShiftedShortCurve a s u₀ v₀ =
      (biquadShiftedCurve a s u₀ v₀).toCharNeTwoNF • biquadShiftedCurve a s u₀ v₀ :=
  rfl

/-- `biquadShiftedShortCurve a s u₀ v₀` is in characteristic-not-$2$ normal form
($Y^2 = X^3 + F X^2 + G X + H$). -/
instance instIsCharNeTwoNFBiquadShiftedShortCurve (a s u₀ v₀ : ℚ) :
    (biquadShiftedShortCurve a s u₀ v₀).IsCharNeTwoNF :=
  (biquadShiftedCurve a s u₀ v₀).toCharNeTwoNF_spec

/-- The `a₁` coefficient of `biquadShiftedShortCurve` vanishes. -/
@[grind =]
theorem biquadShiftedShortCurve_a₁ (a s u₀ v₀ : ℚ) :
    (biquadShiftedShortCurve a s u₀ v₀).a₁ = 0 :=
  WeierstrassCurve.a₁_of_isCharNeTwoNF _

/-- The `a₃` coefficient of `biquadShiftedShortCurve` vanishes. -/
@[grind =]
theorem biquadShiftedShortCurve_a₃ (a s u₀ v₀ : ℚ) :
    (biquadShiftedShortCurve a s u₀ v₀).a₃ = 0 :=
  WeierstrassCurve.a₃_of_isCharNeTwoNF _

/-- Square completion preserves the Mordell–Weil rank between `biquadShiftedShortCurve` and
`biquadShiftedCurve`. -/
theorem finrank_biquadShiftedShortCurve_eq (a s u₀ v₀ : ℚ) :
    Module.finrank ℤ (biquadShiftedShortCurve a s u₀ v₀).toAffine.Point =
      Module.finrank ℤ (biquadShiftedCurve a s u₀ v₀).toAffine.Point := by
  rw [biquadShiftedShortCurve_def]
  exact (WeierstrassCurve.Affine.Point.addEquivVariableChange (biquadShiftedCurve a s u₀ v₀)
    (biquadShiftedCurve a s u₀ v₀).toCharNeTwoNF).toIntLinearEquiv.finrank_eq

/-- Nonvanishing of the depressed quartic discriminant when $a \neq 0$, $s \neq 0$, and $Q \neq 0$.
-/
private lemma quarticDisc_biquad_ne_zero {a s Q : ℚ} (ha : a ≠ 0) (hs : s ≠ 0) (hQ : Q ≠ 0) :
    Polynomial.quarticDisc (a / (6 * s)) 0 0 0 Q ≠ 0 := by
  rw [WeierstrassCurve.quarticDisc_depressed_const]
  have ha6s : a / (6 * s) ≠ 0 := div_ne_zero ha (mul_ne_zero (by norm_num) hs)
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha6s)) (pow_ne_zero 3 hQ)

/-- For any rational basepoint $(u_0, v_0)$ solving
$v_0^2 = \frac{a}{6 s} u_0^4 + \mathrm{quarticConst}(c, t, P, s)$ with $a \neq 0$, $s \neq 0$,
$v_0 \neq 0$, and `quarticConst c t P s ≠ 0`, `biquadShiftedCurve a s u₀ v₀` is elliptic over
$\mathbb{Q}$. -/
theorem isElliptic_biquadShiftedCurve {n : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0) :
    (biquadShiftedCurve a s u₀ v₀).IsElliptic := by
  rw [biquadShiftedCurve_def, WeierstrassCurve.isElliptic_quarticWeierstrass_shift_iff h₀
    two_ne_zero hv₀]
  exact quarticDisc_biquad_ne_zero ha hs hQ

/-- Under the same hypotheses as `isElliptic_biquadShiftedCurve`, the square-completed normal-form
curve `biquadShiftedShortCurve a s u₀ v₀` is elliptic over $\mathbb{Q}$. -/
theorem isElliptic_biquadShiftedShortCurve {n : ℕ} {a : ℚ} {c : Fin (n + 1) → ℚ}
    {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0) :
    (biquadShiftedShortCurve a s u₀ v₀).IsElliptic := by
  have := isElliptic_biquadShiftedCurve h₀ ha hs hv₀ hQ
  rw [biquadShiftedShortCurve_def]
  infer_instance

/-- General basepoint-shifted slice infinitude: for any rational solution $(u_0, v_0)$ of
$v_0^2 = \frac{a}{6 s} u_0^4 + \mathrm{quarticConst}(c, t, P, s)$ with $a \neq 0$, $s \neq 0$,
$v_0 \neq 0$, and `quarticConst c t P s ≠ 0`, positive Mordell–Weil rank of
`biquadShiftedCurve a s u₀ v₀` yields infinitely many rational pairs $(U, t_0)$ solving the slice
equation. -/
theorem infinite_slice_four_of_finrank_biquadShiftedCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedCurve a s u₀ v₀).toAffine.Point) :
    {p : ℚ × ℚ | IsRatPowerSumSol 4 a c t (-s + p.2) (-s - p.2) s p.1 P}.Infinite := by
  have hΔ := quarticDisc_biquad_ne_zero ha hs hQ
  rw [biquadShiftedCurve_def] at hrank
  have hquart_inf :=
    (WeierstrassCurve.infinite_quarticEquation_iff_finrank_pos_shift h₀ hv₀ hΔ).mpr hrank
  refine hquart_inf.mono ?_
  rintro ⟨U, t₀⟩ hmem
  exact (isRatPowerSumSol_four_iff_quarticEquation hs P).mpr hmem

/-- General basepoint-shifted rational infinitude for `ratPowerSumSolSet 4 a c t` without assuming
`quarticConst c t P s` is a rational square. -/
theorem infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedCurve a s u₀ v₀).toAffine.Point) :
    (ratPowerSumSolSet 4 a c t).Infinite :=
  infinite_ratPowerSumSolSet_of_infinite_slice
    (infinite_slice_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ hrank)

/-- General basepoint-shifted weighted projective integer infinitude when $t_i > 0$ for every
$c_i \neq 0$. -/
theorem infinite_weightedRatios_four_of_finrank_biquadShiftedCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedCurve a s u₀ v₀).toAffine.Point) :
    {r : ℚ × ℚ × ℚ | ∃ sol ∈ intPowerSumSolSet 4 a c t, sol.2.2.1 ≠ 0 ∧
      ((sol.1 : ℚ) / sol.2.2.1, (sol.2.1 : ℚ) / sol.2.2.1,
        (sol.2.2.2.1 : ℚ) ^ 4 / (sol.2.2.1 : ℚ) ^ 3) = r}.Infinite :=
  infinite_weightedRatios_of_infinite_slice (by decide) ht hs
    (infinite_slice_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ hrank)

/-- General basepoint-shifted integer infinitude for `intPowerSumSolSet 4 a c t` when $t_i > 0$ for
every $c_i \neq 0$, without assuming `quarticConst c t P s` is a square. -/
theorem infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedCurve a s u₀ v₀).toAffine.Point) :
    (intPowerSumSolSet 4 a c t).Infinite :=
  infinite_intPowerSumSolSet_of_infinite_slice (by decide) ht hs
    (infinite_slice_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ hrank)

/-- Short-left-hand-side (`Y^2 = X^3 + F X^2 + G X + H`) rational infinitude criterion via
`biquadShiftedShortCurve a s u₀ v₀`. -/
theorem infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedShortCurve a s u₀ v₀).toAffine.Point) :
    (ratPowerSumSolSet 4 a c t).Infinite := by
  rw [finrank_biquadShiftedShortCurve_eq] at hrank
  exact infinite_ratPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ hrank

/-- Short-left-hand-side (`Y^2 = X^3 + F X^2 + G X + H`) weighted projective integer infinitude
criterion via `biquadShiftedShortCurve a s u₀ v₀`. -/
theorem infinite_weightedRatios_four_of_finrank_biquadShiftedShortCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedShortCurve a s u₀ v₀).toAffine.Point) :
    {r : ℚ × ℚ × ℚ | ∃ sol ∈ intPowerSumSolSet 4 a c t, sol.2.2.1 ≠ 0 ∧
      ((sol.1 : ℚ) / sol.2.2.1, (sol.2.1 : ℚ) / sol.2.2.1,
        (sol.2.2.2.1 : ℚ) ^ 4 / (sol.2.2.1 : ℚ) ^ 3) = r}.Infinite := by
  rw [finrank_biquadShiftedShortCurve_eq] at hrank
  exact infinite_weightedRatios_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ ht hrank

/-- Short-left-hand-side (`Y^2 = X^3 + F X^2 + G X + H`) integer infinitude criterion via
`biquadShiftedShortCurve a s u₀ v₀` when $t_i > 0$ for every $c_i \neq 0$. -/
theorem infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedShortCurve_pos {n : ℕ} {a : ℚ}
    {c : Fin (n + 1) → ℚ} {t : Fin (n + 1) → ℕ} {P : Fin (n + 1) → ℚ} {s u₀ v₀ : ℚ}
    (h₀ : WeierstrassCurve.QuarticEquation (a / (6 * s)) 0 0 0 (quarticConst c t P s) u₀ v₀)
    (ha : a ≠ 0) (hs : s ≠ 0) (hv₀ : v₀ ≠ 0) (hQ : quarticConst c t P s ≠ 0)
    (ht : ∀ i, c i ≠ 0 → 0 < t i)
    (hrank : 0 < Module.finrank ℤ (biquadShiftedShortCurve a s u₀ v₀).toAffine.Point) :
    (intPowerSumSolSet 4 a c t).Infinite := by
  rw [finrank_biquadShiftedShortCurve_eq] at hrank
  exact infinite_intPowerSumSolSet_four_of_finrank_biquadShiftedCurve_pos h₀ ha hs hv₀ hQ ht hrank

/-! ### 5. Zero-exponent counterexample for $k = 4$ -/

/-- For $c = [4]$, $t = [0]$, $P = [1]$, and $s = -6/7$, the quartic slice constant equals the
rational square $(17/21)^2$. -/
theorem quarticConst_zero_exp_counterexample :
    quarticConst ![4] ![0] ![1] (-6 / 7) = (17 / 21 : ℚ) ^ 2 := by
  rw [quarticConst_apply, Fin.sum_univ_one]
  norm_num

/-- For $a = 9$, $c = [4]$, $t = [0]$, $P = [1]$, and $s = -6/7$, the short cubic linear
coefficient equals $289 / 63$. -/
theorem biquadLinearCoeff_zero_exp_counterexample :
    biquadLinearCoeff 9 ![4] ![0] ![1] (-6 / 7) = 289 / 63 := by
  rw [biquadLinearCoeff_apply, Fin.sum_univ_one]
  norm_num

private lemma rank_cert_biquadSquareCurve_zero_exp_counterexample :
    (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).IsElliptic ∧
      1 ≤ Module.finrank ℤ (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).toAffine.Point := by
  have hcert := WeierstrassCurve.one_le_finrank_of_scale_shortInt_m2
    (W := biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7))
    (u := 21) (A₂ := 0) (A₄ := 892143) (A₆ := 0)
    (x := 9 / 49) (y := 316 / 343)
    rfl rfl (by norm_num)
    (by simp)
    (by rw [biquadSquareCurve_a₄_eq_biquadLinearCoeff,
          biquadLinearCoeff_zero_exp_counterexample]; norm_num)
    (by simp)
    (by norm_num)
    (by rw [biquadSquareCurve_a₂, biquadSquareCurve_a₆,
          biquadSquareCurve_a₄_eq_biquadLinearCoeff,
          biquadLinearCoeff_zero_exp_counterexample]; norm_num)
    (by norm_num)
    (by simp only [WeierstrassCurve.shortIntDoubleX_apply,
          WeierstrassCurve.shortIntDoubleSlope_apply]; norm_num)
  exact ⟨hcert.1, hcert.2.2.2⟩

/-- Ellipticity of the $k = 4$ zero-exponent counterexample curve
`biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)`. -/
theorem isElliptic_biquadSquareCurve_zero_exp_counterexample :
    (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).IsElliptic :=
  rank_cert_biquadSquareCurve_zero_exp_counterexample.1

/-- Positive Mordell–Weil rank (`0 < finrank`) of `biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)`,
certified by the infinite-order rational point $(9/49, 316/343)$. -/
theorem finrank_pos_biquadSquareCurve_zero_exp_counterexample :
    0 < Module.finrank ℤ (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).toAffine.Point :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one rank_cert_biquadSquareCurve_zero_exp_counterexample.2

/-- The $k = 4$ zero-exponent equation $X^3 + Y^3 + Z^3 + 9 U^4 = 4 U_0^0$ admits infinitely many
rational solutions. -/
theorem infinite_ratPowerSumSolSet_four_zero_exp_counterexample :
    (ratPowerSumSolSet 4 9 ![4] ![0]).Infinite :=
  infinite_ratPowerSumSolSet_four_of_finrank_biquadSquareCurve_pos
    (by norm_num) (by norm_num) (by norm_num)
    quarticConst_zero_exp_counterexample
    finrank_pos_biquadSquareCurve_zero_exp_counterexample

/-- Despite having positive elliptic rank and infinitely many rational solutions, the $k = 4$
zero-exponent equation $X^3 + Y^3 + Z^3 + 9 U^4 = 4 U_0^0$ has no integer solutions. -/
theorem intPowerSumSolSet_four_zero_exp_counterexample_eq_empty :
    intPowerSumSolSet 4 9 ![4] ![0] = ∅ :=
  intPowerSumSolSet_nine_four_zero_eq_empty 4

/-- Combined zero-exponent counterexample for $k = 4$: for $a = 9$, $c = [4]$, $t = [0]$,
$P = [1]$, $s = -6/7$, and $q = 17/21$, the quartic constant is $q^2$, the cubic curve
$Y'^2 = X'^3 + \frac{289}{63} X'$ is elliptic of positive Mordell–Weil rank over $\mathbb{Q}$, and
`ratPowerSumSolSet 4 9 ![4] ![0]` is infinite, whereas `intPowerSumSolSet 4 9 ![4] ![0] = ∅`. -/
theorem biquad_zero_exp_counterexample :
    quarticConst ![4] ![0] ![1] (-6 / 7) = (17 / 21 : ℚ) ^ 2 ∧
      biquadLinearCoeff 9 ![4] ![0] ![1] (-6 / 7) = 289 / 63 ∧
      (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).IsElliptic ∧
      0 < Module.finrank ℤ (biquadSquareCurve 9 ![4] ![0] ![1] (-6 / 7)).toAffine.Point ∧
      (ratPowerSumSolSet 4 9 ![4] ![0]).Infinite ∧
      intPowerSumSolSet 4 9 ![4] ![0] = ∅ :=
  ⟨quarticConst_zero_exp_counterexample,
   biquadLinearCoeff_zero_exp_counterexample,
   isElliptic_biquadSquareCurve_zero_exp_counterexample,
   finrank_pos_biquadSquareCurve_zero_exp_counterexample,
   infinite_ratPowerSumSolSet_four_zero_exp_counterexample,
   intPowerSumSolSet_four_zero_exp_counterexample_eq_empty⟩

end Diophantine

end Papers.arxiv_1702_08500

end
