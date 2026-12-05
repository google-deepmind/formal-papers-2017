module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu You, "Approximation and bounds for the
   Wallis ratio", arXiv:1712.02107v1, https://arxiv.org/abs/1712.02107. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Core Definitions and Algebraic Identities for the Wallis Ratio

This module provides the core definitions, continued-fraction constants, approximation functions,
remainder sequences, and exact algebraic/logarithmic identities used in the formalization of Xu
You's *Approximation and bounds for the Wallis ratio* (`arXiv:1712.02107v1`).

## Main declarations

* `wallisRatio` and exact bridges: `wallisRatio_succ`, `wallisRatio_eq_centralBinomHalf`,
  `wallisRatio_eq_factorial_ratio`, `wallisRatio_eq_gamma_ratio`.
* Continued-fraction constants `cfA1`, `cfB1`, `cfA2`, `cfB2`, `cfA3`, `cfB3`, parameterized
  continued-fraction corrections `cf1Param`, `cf2Param`, `cf3Param`, and concrete corrections
  `cf1`, `cf2`, `cf3`.
* Approximation formulas `gammaApprox`, `sigmaApprox`, `alphaApprox`, `betaApprox`, and positivity
  results `gammaApprox_pos`, `sigmaApprox_pos`.
* Remainder sequences `u0`, `u1Param`, `u1`, `u2Param`, `u2`, `u3Param`, `u3`, multiplicative
  representations, and forward-difference equations.
* Section 3 denominator polynomials `psi1Two`, `psi2Two`, `psi1Three`, `psi2Three`, their positivity
  and rational representations `cf2_eq_div_psi1Two`, `cf3_eq_div_psi1Three`, and continuous
  interpolation functions `fCont`, `gCont`, `diffF`, `diffG`.

## Source correspondence

* Section 1 (`main.tex`): `wallisRatio`, `wallisRatio_eq_gamma_ratio`, `cfA1`–`cfB3`.
* Section 2 (`main.tex`): `u0`, `u1Param`, `u1`, `u2Param`, `u2`, `u3Param`, `u3`,
  `u0_sub_u0_succ`, `u1Param_sub_u1Param_succ`.
* Section 3 (`main.tex`): `psi1Two`, `psi2Two`, `psi1Three`, `psi2Three`, `fCont`, `gCont`,
  `diffF`, `diffG`.
* Section 4 (`main.tex`): `alphaApprox`, `betaApprox`, `gammaApprox`, `sigmaApprox`.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_1712_02107

/-! ### Wallis ratio and exact bridges -/

/-- The Wallis ratio $W(n) = (2n - 1)!! / (2n)!!$ for $n \in \mathbb{N}$ (with $W(0) = 1$). -/
noncomputable def wallisRatio (n : ℕ) : ℝ :=
  ((2 * n - 1)‼ : ℝ) / ((2 * n)‼ : ℝ)

/-- Definitional expansion of `wallisRatio`. -/
theorem wallisRatio_def (n : ℕ) :
    wallisRatio n = ((2 * n - 1)‼ : ℝ) / ((2 * n)‼ : ℝ) :=
  rfl

/-- Origin value $W(0) = 1$. -/
@[simp]
theorem wallisRatio_zero : wallisRatio 0 = 1 := by
  simp [wallisRatio]

/-- First value $W(1) = 1 / 2$. -/
@[simp]
theorem wallisRatio_one : wallisRatio 1 = 1 / 2 := by
  norm_num [wallisRatio]

/-- Second value $W(2) = 3 / 8$. -/
theorem wallisRatio_two : wallisRatio 2 = 3 / 8 := by
  have h3 : (3 : ℕ)‼ = 3 := rfl
  have h4 : (4 : ℕ)‼ = 8 := rfl
  rw [wallisRatio_def]
  norm_num [h3, h4]

/-- Strict positivity $0 < W(n)$ for every $n \in \mathbb{N}$. -/
theorem wallisRatio_pos (n : ℕ) : 0 < wallisRatio n := by
  rw [wallisRatio_def]
  have hnum : (0 : ℝ) < ((2 * n - 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hden : (0 : ℝ) < ((2 * n)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  exact div_pos hnum hden

/-- Ratio recurrence $W(n + 1) = \frac{2n + 1}{2n + 2} W(n)$ for every $n \in \mathbb{N}$. -/
theorem wallisRatio_succ (n : ℕ) :
    wallisRatio (n + 1) = ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * wallisRatio n := by
  cases n with
  | zero => simp [wallisRatio_one, wallisRatio_zero]
  | succ k =>
    rw [wallisRatio_def, wallisRatio_def]
    have hnum_nat : (2 * (k + 1 + 1) - 1)‼ = (2 * (k + 1) + 1) * (2 * (k + 1) - 1)‼ := by
      have h1 : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
      have h2 : 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 := by omega
      rw [h1, h2, Nat.doubleFactorial_add_two]
    have hden_nat : (2 * (k + 1 + 1))‼ = (2 * (k + 1) + 2) * (2 * (k + 1))‼ := by
      have h1 : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 := by omega
      rw [h1, Nat.doubleFactorial_add_two]
    have hden2_ne : (((2 * (k + 1))‼ : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
    have hmul_ne : (2 * ((k : ℝ) + 1) + 2) ≠ 0 := by positivity
    rw [hnum_nat, hden_nat]
    push_cast
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hmul_ne hden2_ne)
      (mul_ne_zero hmul_ne hden2_ne)]

/-- Identification of `wallisRatio` with `Real.centralBinomHalf`. -/
theorem wallisRatio_eq_centralBinomHalf (n : ℕ) :
    wallisRatio n = Real.centralBinomHalf n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [wallisRatio_succ, Real.centralBinomHalf_succ, ih]
    ring

/-- Factorial formula $W(n) = (2n)! / (2^{2n} (n!)^2)$ for every $n \in \mathbb{N}$. -/
theorem wallisRatio_eq_factorial_ratio (n : ℕ) :
    wallisRatio n = ((2 * n)! : ℝ) / (2 ^ (2 * n) * (n ! : ℝ) ^ 2) := by
  rw [wallisRatio_eq_centralBinomHalf, Real.centralBinomHalf_def,
    Nat.centralBinom_eq_two_mul_choose]
  have hch : (((2 * n).choose n : ℕ) : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
    have hnat : (2 * n).choose n * (n !) ^ 2 = (2 * n)! := by
      simpa [two_mul, sq, mul_assoc] using Nat.add_choose_mul_factorial_mul_factorial n n
    exact_mod_cast hnat
  have hpow : (4 : ℝ) ^ n = 2 ^ (2 * n) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hfac_ne : (n ! : ℝ) ^ 2 ≠ 0 := by positivity
  rw [hpow, ← hch]
  field_simp

/-- Gamma-function representation
$W(n) = \frac{1}{\sqrt{\pi}} \frac{\Gamma(n + 1/2)}{\Gamma(n + 1)}$. -/
theorem wallisRatio_eq_gamma_ratio (n : ℕ) :
    wallisRatio n =
      (1 / Real.sqrt Real.pi) * (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) := by
  induction n with
  | zero =>
    simp only [wallisRatio_zero, Nat.cast_zero, zero_add, Real.Gamma_one, div_one,
      Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp
  | succ k ih =>
    have hk1 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [wallisRatio_succ, ih]
    push_cast
    have hG1 : Real.Gamma ((k : ℝ) + 1 + 1 / 2) =
        ((k : ℝ) + 1 / 2) * Real.Gamma ((k : ℝ) + 1 / 2) := by
      rw [show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring, Real.Gamma_add_one hk1]
    have hG2 : Real.Gamma ((k : ℝ) + 1 + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
      Real.Gamma_add_one hk2
    rw [hG1, hG2]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hG2_ne : Real.Gamma ((k : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp

/-! ### Continued-fraction constants and corrections -/

/-- First numerator constant $a_1 = 1 / 144$. -/
noncomputable def cfA1 : ℝ := 1 / 144

/-- Definitional expansion of `cfA1`. -/
theorem cfA1_def : cfA1 = 1 / 144 := rfl

/-- First denominator shift $b_1 = 1 / 60$. -/
noncomputable def cfB1 : ℝ := 1 / 60

/-- Definitional expansion of `cfB1`. -/
theorem cfB1_def : cfB1 = 1 / 60 := rfl

/-- Second numerator constant $a_2 = 781 / 3600$. -/
noncomputable def cfA2 : ℝ := 781 / 3600

/-- Definitional expansion of `cfA2`. -/
theorem cfA2_def : cfA2 = 781 / 3600 := rfl

/-- Second denominator shift $b_2 = -4309 / 109340$. -/
noncomputable def cfB2 : ℝ := -4309 / 109340

/-- Definitional expansion of `cfB2`. -/
theorem cfB2_def : cfB2 = -4309 / 109340 := rfl

/-- Third numerator constant $a_3 = 51396085 / 89664267$. -/
noncomputable def cfA3 : ℝ := 51396085 / 89664267

/-- Definitional expansion of `cfA3`. -/
theorem cfA3_def : cfA3 = 51396085 / 89664267 := rfl

/-- Third denominator shift $b_3 = 25682346121 / 449571834712$. -/
noncomputable def cfB3 : ℝ := 25682346121 / 449571834712

/-- Definitional expansion of `cfB3`. -/
theorem cfB3_def : cfB3 = 25682346121 / 449571834712 := rfl

/-- Parameterized one-level continued-fraction correction
$\frac{1}{x^2} \frac{a_1}{x + b_1}$. -/
noncomputable def cf1Param (a₁ b₁ x : ℝ) : ℝ :=
  (1 / x ^ 2) * (a₁ / (x + b₁))

/-- Definitional expansion of `cf1Param`. -/
theorem cf1Param_def (a₁ b₁ x : ℝ) :
    cf1Param a₁ b₁ x = (1 / x ^ 2) * (a₁ / (x + b₁)) :=
  rfl

/-- Parameterized two-level continued-fraction correction
$\frac{1}{x^2} \frac{a_1}{x + b_1 + a_2 / (x + b_2)}$. -/
noncomputable def cf2Param (a₂ b₂ x : ℝ) : ℝ :=
  (1 / x ^ 2) * (cfA1 / (x + cfB1 + a₂ / (x + b₂)))

/-- Definitional expansion of `cf2Param`. -/
theorem cf2Param_def (a₂ b₂ x : ℝ) :
    cf2Param a₂ b₂ x = (1 / x ^ 2) * (cfA1 / (x + cfB1 + a₂ / (x + b₂))) :=
  rfl

/-- Parameterized three-level continued-fraction correction
$\frac{1}{x^2} \frac{a_1}{x + b_1 + a_2 / (x + b_2 + a_3 / (x + b_3))}$. -/
noncomputable def cf3Param (a₃ b₃ x : ℝ) : ℝ :=
  (1 / x ^ 2) * (cfA1 / (x + cfB1 + cfA2 / (x + cfB2 + a₃ / (x + b₃))))

/-- Definitional expansion of `cf3Param`. -/
theorem cf3Param_def (a₃ b₃ x : ℝ) :
    cf3Param a₃ b₃ x = (1 / x ^ 2) * (cfA1 / (x + cfB1 + cfA2 / (x + cfB2 + a₃ / (x + b₃)))) :=
  rfl

/-- Concrete one-level continued-fraction correction `cf1Param cfA1 cfB1`. -/
noncomputable def cf1 (x : ℝ) : ℝ :=
  cf1Param cfA1 cfB1 x

/-- Definitional expansion of `cf1`. -/
theorem cf1_def (x : ℝ) : cf1 x = cf1Param cfA1 cfB1 x :=
  rfl

/-- Concrete two-level continued-fraction correction `cf2Param cfA2 cfB2`. -/
noncomputable def cf2 (x : ℝ) : ℝ :=
  cf2Param cfA2 cfB2 x

/-- Definitional expansion of `cf2`. -/
theorem cf2_def (x : ℝ) : cf2 x = cf2Param cfA2 cfB2 x :=
  rfl

/-- Concrete three-level continued-fraction correction `cf3Param cfA3 cfB3`. -/
noncomputable def cf3 (x : ℝ) : ℝ :=
  cf3Param cfA3 cfB3 x

/-- Definitional expansion of `cf3`. -/
theorem cf3_def (x : ℝ) : cf3 x = cf3Param cfA3 cfB3 x :=
  rfl

/-! ### Approximation formulas -/

/-- The Qi–Mortici approximation
$\gamma(x) = \sqrt{\frac{e}{\pi}} \left(1 - \frac{1}{2(x + 1/3)}\right)^{x + 1/3}
\frac{1}{\sqrt{x}}$. -/
noncomputable def gammaApprox (x : ℝ) : ℝ :=
  Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (x + 1 / 3))) ^ (x + 1 / 3) *
    (1 / Real.sqrt x)

/-- Definitional expansion of `gammaApprox`. -/
theorem gammaApprox_def (x : ℝ) :
    gammaApprox x =
      Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (x + 1 / 3))) ^ (x + 1 / 3) *
        (1 / Real.sqrt x) :=
  rfl

/-- The continued-fraction approximation $\sigma(x) = \gamma(x) \exp(\mathrm{cf}_3(x))$. -/
noncomputable def sigmaApprox (x : ℝ) : ℝ :=
  gammaApprox x * Real.exp (cf3 x)

/-- Definitional expansion of `sigmaApprox`. -/
theorem sigmaApprox_def (x : ℝ) : sigmaApprox x = gammaApprox x * Real.exp (cf3 x) :=
  rfl

/-- The Chen–Qi approximation $\alpha(x) = \frac{1}{\sqrt{\pi (x + 1/4)}}$. -/
noncomputable def alphaApprox (x : ℝ) : ℝ :=
  1 / Real.sqrt (Real.pi * (x + 1 / 4))

/-- Definitional expansion of `alphaApprox`. -/
theorem alphaApprox_def (x : ℝ) :
    alphaApprox x = 1 / Real.sqrt (Real.pi * (x + 1 / 4)) :=
  rfl

/-- The five-term Qi–Mortici exponential-power approximation $\beta(n)$ for $W(n)$. -/
noncomputable def betaApprox (n : ℕ) : ℝ :=
  Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n * Real.sqrt (1 / (n : ℝ)) *
    Real.exp (1 / (24 * (n : ℝ) ^ 2) + 1 / (48 * (n : ℝ) ^ 3) + 1 / (160 * (n : ℝ) ^ 4) +
      1 / (960 * (n : ℝ) ^ 5))

/-- Definitional expansion of `betaApprox`. -/
theorem betaApprox_def (n : ℕ) :
    betaApprox n =
      Real.sqrt (Real.exp 1 / Real.pi) * (1 - 1 / (2 * (n : ℝ))) ^ n * Real.sqrt (1 / (n : ℝ)) *
        Real.exp (1 / (24 * (n : ℝ) ^ 2) + 1 / (48 * (n : ℝ) ^ 3) + 1 / (160 * (n : ℝ) ^ 4) +
          1 / (960 * (n : ℝ) ^ 5)) :=
  rfl

private lemma one_sub_inv_two_mul_add_one_third_pos {x : ℝ} (hx : 1 / 6 < x) :
    0 < 1 - 1 / (2 * (x + 1 / 3)) := by
  have hden : 1 < 2 * (x + 1 / 3) := by linarith
  have hlt : 1 / (2 * (x + 1 / 3)) < 1 := (div_lt_one (by positivity)).mpr hden
  linarith

/-- Strict positivity $0 < \gamma(x)$ for $x > 1 / 6$. -/
theorem gammaApprox_pos {x : ℝ} (hx : 1 / 6 < x) : 0 < gammaApprox x := by
  rw [gammaApprox_def]
  have h1 : 0 < Real.sqrt (Real.exp 1 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
  have h2 : 0 < (1 - 1 / (2 * (x + 1 / 3))) ^ (x + 1 / 3) :=
    Real.rpow_pos_of_pos (one_sub_inv_two_mul_add_one_third_pos hx) _
  have h3 : 0 < 1 / Real.sqrt x := div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith))
  positivity

/-- Strict positivity $0 < \sigma(x)$ for $x > 1 / 6$. -/
theorem sigmaApprox_pos {x : ℝ} (hx : 1 / 6 < x) : 0 < sigmaApprox x :=
  mul_pos (gammaApprox_pos hx) (Real.exp_pos _)

/-! ### Remainder sequences and algebraic/difference identities -/

/-- Initial logarithmic remainder sequence $u_0(n) = \ln(W(n) / \gamma(n))$. -/
noncomputable def u0 (n : ℕ) : ℝ :=
  Real.log (wallisRatio n) - Real.log (Real.sqrt (Real.exp 1 / Real.pi)) -
    ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) -
    (1 / 2 : ℝ) * Real.log (1 / (n : ℝ))

/-- Definitional expansion of `u0`. -/
theorem u0_def (n : ℕ) :
    u0 n =
      Real.log (wallisRatio n) - Real.log (Real.sqrt (Real.exp 1 / Real.pi)) -
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) -
        (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) :=
  rfl

/-- Parameterized first-correction remainder sequence $u_1(n; a_1, b_1)$. -/
noncomputable def u1Param (a₁ b₁ : ℝ) (n : ℕ) : ℝ :=
  u0 n - cf1Param a₁ b₁ n

/-- Definitional expansion of `u1Param`. -/
theorem u1Param_def (a₁ b₁ : ℝ) (n : ℕ) :
    u1Param a₁ b₁ n = u0 n - cf1Param a₁ b₁ n :=
  rfl

/-- Concrete first-correction remainder sequence $u_1(n)$. -/
noncomputable def u1 (n : ℕ) : ℝ :=
  u1Param cfA1 cfB1 n

/-- Definitional expansion of `u1`. -/
theorem u1_def (n : ℕ) : u1 n = u1Param cfA1 cfB1 n :=
  rfl

/-- Parameterized second-correction remainder sequence $u_2(n; a_2, b_2)$. -/
noncomputable def u2Param (a₂ b₂ : ℝ) (n : ℕ) : ℝ :=
  u0 n - cf2Param a₂ b₂ n

/-- Definitional expansion of `u2Param`. -/
theorem u2Param_def (a₂ b₂ : ℝ) (n : ℕ) :
    u2Param a₂ b₂ n = u0 n - cf2Param a₂ b₂ n :=
  rfl

/-- Concrete second-correction remainder sequence $u_2(n)$. -/
noncomputable def u2 (n : ℕ) : ℝ :=
  u2Param cfA2 cfB2 n

/-- Definitional expansion of `u2`. -/
theorem u2_def (n : ℕ) : u2 n = u2Param cfA2 cfB2 n :=
  rfl

/-- Parameterized third-correction remainder sequence $u_3(n; a_3, b_3)$. -/
noncomputable def u3Param (a₃ b₃ : ℝ) (n : ℕ) : ℝ :=
  u0 n - cf3Param a₃ b₃ n

/-- Definitional expansion of `u3Param`. -/
theorem u3Param_def (a₃ b₃ : ℝ) (n : ℕ) :
    u3Param a₃ b₃ n = u0 n - cf3Param a₃ b₃ n :=
  rfl

/-- Concrete third-correction remainder sequence $u_3(n)$. -/
noncomputable def u3 (n : ℕ) : ℝ :=
  u3Param cfA3 cfB3 n

/-- Definitional expansion of `u3`. -/
theorem u3_def (n : ℕ) : u3 n = u3Param cfA3 cfB3 n :=
  rfl

private lemma exp_log_gammaApprox_factors {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (Real.log (Real.sqrt (Real.exp 1 / Real.pi)) +
      ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) +
      (1 / 2 : ℝ) * Real.log (1 / (n : ℝ))) = gammaApprox n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgt : (1 / 6 : ℝ) < n := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hbase : 0 < 1 - 1 / (2 * ((n : ℝ) + 1 / 3)) :=
    one_sub_inv_two_mul_add_one_third_pos hgt
  have hc : 0 < Real.sqrt (Real.exp 1 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos (Real.exp_pos 1) Real.pi_pos)
  rw [Real.exp_add, Real.exp_add, Real.exp_log hc, mul_comm ((n : ℝ) + 1 / 3),
    ← Real.rpow_def_of_pos hbase, mul_comm (1 / 2 : ℝ),
    ← Real.rpow_def_of_pos (div_pos zero_lt_one hn_pos), ← Real.sqrt_eq_rpow,
    Real.sqrt_div zero_le_one, Real.sqrt_one, gammaApprox_def]

/-- Multiplicative representation $W(n) = \gamma(n) \exp(u_0(n))$ for $n \ge 1$. -/
theorem wallisRatio_eq_gammaApprox_mul_exp_u0 {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = gammaApprox n * Real.exp (u0 n) := by
  have hW : 0 < wallisRatio n := wallisRatio_pos n
  have hu : u0 n = Real.log (wallisRatio n) -
      (Real.log (Real.sqrt (Real.exp 1 / Real.pi)) +
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) +
        (1 / 2 : ℝ) * Real.log (1 / (n : ℝ))) := by
    rw [u0_def]; ring
  rw [hu, Real.exp_sub, Real.exp_log hW, exp_log_gammaApprox_factors hn]
  have hgt : (1 / 6 : ℝ) < n := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have hg_ne : gammaApprox n ≠ 0 := (gammaApprox_pos hgt).ne'
  field_simp

/-- Multiplicative representation $W(n) = \gamma(n) \exp(\mathrm{cf}_1(n)) \exp(u_1(n))$ for
$n \ge 1$. -/
theorem wallisRatio_eq_gammaApprox_mul_exp_cf1_mul_exp_u1 {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = gammaApprox n * Real.exp (cf1 n) * Real.exp (u1 n) := by
  rw [wallisRatio_eq_gammaApprox_mul_exp_u0 hn, mul_assoc, ← Real.exp_add, u1_def, u1Param_def,
    cf1_def]
  ring_nf

/-- Multiplicative representation $W(n) = \gamma(n) \exp(\mathrm{cf}_2(n)) \exp(u_2(n))$ for
$n \ge 1$. -/
theorem wallisRatio_eq_gammaApprox_mul_exp_cf2_mul_exp_u2 {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = gammaApprox n * Real.exp (cf2 n) * Real.exp (u2 n) := by
  rw [wallisRatio_eq_gammaApprox_mul_exp_u0 hn, mul_assoc, ← Real.exp_add, u2_def, u2Param_def,
    cf2_def]
  ring_nf

/-- Multiplicative representation $W(n) = \gamma(n) \exp(\mathrm{cf}_3(n)) \exp(u_3(n))$ for
$n \ge 1$. -/
theorem wallisRatio_eq_gammaApprox_mul_exp_cf3_mul_exp_u3 {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = gammaApprox n * Real.exp (cf3 n) * Real.exp (u3 n) := by
  rw [wallisRatio_eq_gammaApprox_mul_exp_u0 hn, mul_assoc, ← Real.exp_add, u3_def, u3Param_def,
    cf3_def]
  ring_nf

/-- Multiplicative representation $W(n) = \sigma(n) \exp(u_3(n))$ for $n \ge 1$. -/
theorem wallisRatio_eq_sigmaApprox_mul_exp_u3 {n : ℕ} (hn : 1 ≤ n) :
    wallisRatio n = sigmaApprox n * Real.exp (u3 n) := by
  rw [sigmaApprox_def, wallisRatio_eq_gammaApprox_mul_exp_cf3_mul_exp_u3 hn]

/-- Exact forward-difference identity for $u_0(n) - u_0(n + 1)$ ($n \ge 1$). -/
theorem u0_sub_u0_succ {n : ℕ} (hn : 1 ≤ n) :
    u0 n - u0 (n + 1) =
      Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) -
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) -
        (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) +
        ((n : ℝ) + 4 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 4 / 3))) +
        (1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) + 1)) := by
  have hW_pos : 0 < wallisRatio n := wallisRatio_pos n
  have hr_pos : 0 < (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by positivity
  have hlog : Real.log (wallisRatio n) - Real.log (wallisRatio (n + 1)) =
      Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) := by
    rw [wallisRatio_succ, Real.log_mul hr_pos.ne' hW_pos.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [u0_def, u0_def]
  push_cast
  have h13 : (n : ℝ) + 1 + 1 / 3 = (n : ℝ) + 4 / 3 := by ring
  rw [h13]
  linarith [hlog]

/-- Exact forward-difference identity for $u_1(n; a_1, b_1) - u_1(n + 1; a_1, b_1)$ ($n \ge 1$). -/
theorem u1Param_sub_u1Param_succ {a₁ b₁ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    u1Param a₁ b₁ n - u1Param a₁ b₁ (n + 1) =
      Real.log ((2 * (n : ℝ) + 2) / (2 * (n : ℝ) + 1)) -
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) -
        (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) +
        (1 / 2 : ℝ) * Real.log (1 / ((n : ℝ) + 1)) +
        ((n : ℝ) + 4 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 4 / 3))) -
        (1 / (n : ℝ) ^ 2) * (a₁ / ((n : ℝ) + b₁)) +
        (1 / ((n : ℝ) + 1) ^ 2) * (a₁ / ((n : ℝ) + 1 + b₁)) := by
  rw [u1Param_def, u1Param_def, cf1Param_def, cf1Param_def]
  push_cast
  linarith [u0_sub_u0_succ hn]

/-! ### Section 3 auxiliary polynomials and continuous functions -/

/-- Quadratic denominator factor $\Psi_1(x; 2) = 10642 - 1119 x + 49203 x^2$. -/
noncomputable def psi1Two (x : ℝ) : ℝ :=
  10642 - 1119 * x + 49203 * x ^ 2

/-- Definitional expansion of `psi1Two`. -/
theorem psi1Two_def (x : ℝ) : psi1Two x = 10642 - 1119 * x + 49203 * x ^ 2 :=
  rfl

/-- Shifted quadratic denominator factor $\Psi_2(x; 2) = 58726 + 97287 x + 49203 x^2$. -/
noncomputable def psi2Two (x : ℝ) : ℝ :=
  58726 + 97287 * x + 49203 * x ^ 2

/-- Definitional expansion of `psi2Two`. -/
theorem psi2Two_def (x : ℝ) : psi2Two x = 58726 + 97287 * x + 49203 * x ^ 2 :=
  rfl

/-- Cubic denominator factor $\Psi_1(x; 3)$. -/
noncomputable def psi1Three (x : ℝ) : ℝ :=
  113505180 + 4083418255 * x + 178132605 * x ^ 2 + 5180725368 * x ^ 3

/-- Definitional expansion of `psi1Three`. -/
theorem psi1Three_def (x : ℝ) :
    psi1Three x = 113505180 + 4083418255 * x + 178132605 * x ^ 2 + 5180725368 * x ^ 3 :=
  rfl

/-- Shifted cubic denominator factor $\Psi_2(x; 3)$. -/
noncomputable def psi2Three (x : ℝ) : ℝ :=
  9555781408 + 19981859569 * x + 15720308709 * x ^ 2 + 5180725368 * x ^ 3

/-- Definitional expansion of `psi2Three`. -/
theorem psi2Three_def (x : ℝ) :
    psi2Three x = 9555781408 + 19981859569 * x + 15720308709 * x ^ 2 + 5180725368 * x ^ 3 :=
  rfl

/-- Shift identity $\Psi_2(x; 2) = \Psi_1(x + 1; 2)$. -/
theorem psi2Two_eq (x : ℝ) : psi2Two x = psi1Two (x + 1) := by
  rw [psi2Two_def, psi1Two_def]
  ring

/-- Shift identity $\Psi_2(x; 3) = \Psi_1(x + 1; 3)$. -/
theorem psi2Three_eq (x : ℝ) : psi2Three x = psi1Three (x + 1) := by
  rw [psi2Three_def, psi1Three_def]
  ring

/-- Strict positivity $0 < \Psi_1(x; 2)$ for all $x \in \mathbb{R}$. -/
theorem psi1Two_pos (x : ℝ) : 0 < psi1Two x := by
  rw [psi1Two_def]
  have hsq : 0 ≤ (49203 * x - 1119 / 2) ^ 2 := sq_nonneg _
  nlinarith

/-- Strict positivity $0 < \Psi_2(x; 2)$ for all $x \in \mathbb{R}$. -/
theorem psi2Two_pos (x : ℝ) : 0 < psi2Two x := by
  rw [psi2Two_eq]
  exact psi1Two_pos (x + 1)

/-- Strict positivity $0 < \Psi_1(x; 3)$ for $x \ge 0$. -/
theorem psi1Three_pos {x : ℝ} (hx : 0 ≤ x) : 0 < psi1Three x := by
  rw [psi1Three_def]
  positivity

/-- Strict positivity $0 < \Psi_2(x; 3)$ for $x \ge 0$. -/
theorem psi2Three_pos {x : ℝ} (hx : 0 ≤ x) : 0 < psi2Three x := by
  rw [psi2Three_def]
  positivity

/-- Rational representation of `cf2 x` in terms of `psi1Two x`, valid for $x \ne 0$ and
$x + b_2 \ne 0$. -/
theorem cf2_eq_div_psi1Two {x : ℝ} (hx : x ≠ 0) (hx2 : x + cfB2 ≠ 0) :
    cf2 x = ((5467 / 16 : ℝ) * x - 4309 / 320) / (x ^ 2 * psi1Two x) := by
  rw [cf2_def, cf2Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def, psi1Two_def]
  have hx2' : x + -4309 / 109340 ≠ 0 := by
    simpa [cfB2_def] using hx2
  have hpsi_ne : (10642 : ℝ) - 1119 * x + 49203 * x ^ 2 ≠ 0 := by
    have hp := psi1Two_pos x
    rw [psi1Two_def] at hp
    exact hp.ne'
  have hden1 : x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340) =
      (10642 - 1119 * x + 49203 * x ^ 2) / (49203 * (x + -4309 / 109340)) := by
    calc
      x + 1 / 60 + 781 / 3600 / (x + -4309 / 109340)
          = ((x + 1 / 60) * (x + -4309 / 109340) + 781 / 3600) / (x + -4309 / 109340) := by
            rw [add_div, mul_div_cancel_right₀ _ hx2']
      _ = (10642 - 1119 * x + 49203 * x ^ 2) / (49203 * (x + -4309 / 109340)) := by
            rw [div_eq_div_iff hx2' (mul_ne_zero (by norm_num) hx2')]
            ring
  rw [hden1, div_div_eq_mul_div, div_mul_div_comm, one_mul,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx) hpsi_ne)
      (mul_ne_zero (pow_ne_zero 2 hx) hpsi_ne)]
  ring

/-- Rational representation of `cf3 x` in terms of `psi1Three x`, valid for $x \ne 0$ and
$x + b_3 \ne 0$. -/
theorem cf3_eq_div_psi1Three {x : ℝ} (hx : x ≠ 0) (hx3 : x + cfB3 ≠ 0) :
    cf3 x =
      ((71954519 / 2 : ℝ) * x ^ 2 + (50992879 / 80 : ℝ) * x + 19719725879 / 960) /
        (x ^ 2 * psi1Three x) := by
  rw [cf3_def, cf3Param_def, cfA1_def, cfB1_def, cfA2_def, cfB2_def, cfA3_def, cfB3_def,
    psi1Three_def]
  have hx3' : x + 25682346121 / 449571834712 ≠ 0 := by
    simpa [cfB3_def] using hx3
  set u : ℝ := x + 25682346121 / 449571834712
  set q : ℝ := (x + -4309 / 109340) * u + 51396085 / 89664267
  have hq_pos : 0 < q := by
    dsimp [q, u]
    have hsq : 0 ≤ (x + (-4309 / 109340 + 25682346121 / 449571834712) / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hden2 : x + -4309 / 109340 + 51396085 / 89664267 / u = q / u := by
    dsimp [q]
    rw [add_div, mul_div_cancel_right₀ _ hx3']
  rw [hden2]
  have hden1 : x + 1 / 60 + 781 / 3600 / (q / u) =
      (113505180 + 4083418255 * x + 178132605 * x ^ 2 + 5180725368 * x ^ 3) /
        (5180725368 * q) := by
    calc
      x + 1 / 60 + 781 / 3600 / (q / u)
          = x + 1 / 60 + (781 / 3600 * u) / q := by rw [div_div_eq_mul_div]
      _ = ((x + 1 / 60) * q + 781 / 3600 * u) / q := by
            rw [add_div, mul_div_cancel_right₀ _ hq_pos.ne']
      _ = (113505180 + 4083418255 * x + 178132605 * x ^ 2 + 5180725368 * x ^ 3) /
            (5180725368 * q) := by
            rw [div_eq_div_iff hq_pos.ne' (mul_ne_zero (by norm_num) hq_pos.ne')]
            dsimp [q, u]
            ring
  rw [hden1]
  by_cases hpsi : (113505180 : ℝ) + 4083418255 * x + 178132605 * x ^ 2 +
      5180725368 * x ^ 3 = 0
  · simp [hpsi]
  · rw [div_div_eq_mul_div, div_mul_div_comm, one_mul,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hx) hpsi)
        (mul_ne_zero (pow_ne_zero 2 hx) hpsi)]
    dsimp [q, u]
    ring

/-- Continuous extension $f(x)$ of the second-correction remainder sequence $u_2(n)$. -/
noncomputable def fCont (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1))) -
    1 / 2 + 1 / 2 * Real.log Real.pi -
    (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) -
    1 / 2 * Real.log (1 / x) - cf2 x

/-- Definitional expansion of `fCont`. -/
theorem fCont_def (x : ℝ) :
    fCont x =
      Real.log (Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1))) -
        1 / 2 + 1 / 2 * Real.log Real.pi -
        (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) -
        1 / 2 * Real.log (1 / x) - cf2 x :=
  rfl

/-- Continuous extension $g(x)$ of the third-correction remainder sequence $u_3(n)$. -/
noncomputable def gCont (x : ℝ) : ℝ :=
  Real.log (Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1))) -
    1 / 2 + 1 / 2 * Real.log Real.pi -
    (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) -
    1 / 2 * Real.log (1 / x) - cf3 x

/-- Definitional expansion of `gCont`. -/
theorem gCont_def (x : ℝ) :
    gCont x =
      Real.log (Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1))) -
        1 / 2 + 1 / 2 * Real.log Real.pi -
        (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) -
        1 / 2 * Real.log (1 / x) - cf3 x :=
  rfl

/-- Forward difference $F(x) = f(x + 1) - f(x)$. -/
noncomputable def diffF (x : ℝ) : ℝ :=
  fCont (x + 1) - fCont x

/-- Definitional expansion of `diffF`. -/
theorem diffF_def (x : ℝ) : diffF x = fCont (x + 1) - fCont x :=
  rfl

/-- Forward difference $G(x) = g(x + 1) - g(x)$. -/
noncomputable def diffG (x : ℝ) : ℝ :=
  gCont (x + 1) - gCont x

/-- Definitional expansion of `diffG`. -/
theorem diffG_def (x : ℝ) : diffG x = gCont (x + 1) - gCont x :=
  rfl

private lemma log_sqrt_exp_one_div_pi :
    Real.log (Real.sqrt (Real.exp 1 / Real.pi)) = 1 / 2 - 1 / 2 * Real.log Real.pi := by
  rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos (Real.exp_pos 1) Real.pi_pos),
    Real.log_div (Real.exp_pos 1).ne' Real.pi_pos.ne', Real.log_exp]
  ring

private lemma log_gammaApprox_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (gammaApprox n) =
      1 / 2 - 1 / 2 * Real.log Real.pi +
        ((n : ℝ) + 1 / 3) * Real.log (1 - 1 / (2 * ((n : ℝ) + 1 / 3))) +
        (1 / 2 : ℝ) * Real.log (1 / (n : ℝ)) := by
  rw [← exp_log_gammaApprox_factors hn, Real.log_exp, log_sqrt_exp_one_div_pi]

/-- Coincidence `fCont n = u2 n` at integers $n \ge 1$. -/
theorem fCont_natCast {n : ℕ} (hn : 1 ≤ n) : fCont n = u2 n := by
  have h1 : Real.log (wallisRatio n) = Real.log (gammaApprox n) + cf2 n + u2 n := by
    have hgt : (1 / 6 : ℝ) < n := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    have hg_ne : gammaApprox n ≠ 0 := (gammaApprox_pos hgt).ne'
    have hw := congr_arg Real.log (wallisRatio_eq_gammaApprox_mul_exp_cf2_mul_exp_u2 hn)
    rw [Real.log_mul (mul_ne_zero hg_ne (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
      Real.log_mul hg_ne (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hw
    exact hw
  have hgam : Real.Gamma ((n : ℝ) + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) + 1)) =
      wallisRatio n := by
    rw [wallisRatio_eq_gamma_ratio]
    ring
  rw [fCont_def, hgam, h1, log_gammaApprox_eq hn]
  ring

/-- Coincidence `gCont n = u3 n` at integers $n \ge 1$. -/
theorem gCont_natCast {n : ℕ} (hn : 1 ≤ n) : gCont n = u3 n := by
  have h1 : Real.log (wallisRatio n) = Real.log (gammaApprox n) + cf3 n + u3 n := by
    have hgt : (1 / 6 : ℝ) < n := by linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    have hg_ne : gammaApprox n ≠ 0 := (gammaApprox_pos hgt).ne'
    have hw := congr_arg Real.log (wallisRatio_eq_gammaApprox_mul_exp_cf3_mul_exp_u3 hn)
    rw [Real.log_mul (mul_ne_zero hg_ne (Real.exp_ne_zero _)) (Real.exp_ne_zero _),
      Real.log_mul hg_ne (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hw
    exact hw
  have hgam : Real.Gamma ((n : ℝ) + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) + 1)) =
      wallisRatio n := by
    rw [wallisRatio_eq_gamma_ratio]
    ring
  rw [gCont_def, hgam, h1, log_gammaApprox_eq hn]
  ring

private lemma log_gamma_ratio_diff {x : ℝ} (hx : 0 < x) :
    Real.log (Real.Gamma (x + 1 + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1 + 1))) -
      Real.log (Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1))) =
      Real.log ((2 * x + 1) / (2 * x + 2)) := by
  have h1 : x + 1 / 2 ≠ 0 := by positivity
  have h2 : x + 1 ≠ 0 := by positivity
  have hG1 : Real.Gamma (x + 1 + 1 / 2) = (x + 1 / 2) * Real.Gamma (x + 1 / 2) := by
    rw [show x + 1 + 1 / 2 = (x + 1 / 2) + 1 by ring, Real.Gamma_add_one h1]
  have hG2 : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) :=
    Real.Gamma_add_one h2
  have hG1_pos : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hG2_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have ha_pos : 0 < Real.Gamma (x + 1 + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1 + 1)) := by
    rw [hG1, hG2]; positivity
  have hb_pos : 0 < Real.Gamma (x + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma (x + 1)) := by
    positivity
  rw [← Real.log_div ha_pos.ne' hb_pos.ne', hG1, hG2]
  congr 1
  field_simp [hG1_pos.ne', hG2_pos.ne', hpi_pos.ne']

/-- Simplified formula for `diffF x` on $x > 1 / 6$. -/
theorem diffF_eq_of_gt {x : ℝ} (hx : 1 / 6 < x) :
    diffF x =
      Real.log ((2 * x + 1) / (2 * x + 2)) -
        (x + 4 / 3) * Real.log (1 - 1 / (2 * (x + 4 / 3))) +
        (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) +
        1 / 2 * Real.log ((x + 1) / x) - cf2 (x + 1) + cf2 x := by
  have hx0 : 0 < x := by linarith
  have hlog_inv : Real.log (1 / x) - Real.log (1 / (x + 1)) = Real.log ((x + 1) / x) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [diffF_def, fCont_def, fCont_def]
  have hG := log_gamma_ratio_diff hx0
  have h13 : x + 1 + 1 / 3 = x + 4 / 3 := by ring
  rw [h13]
  linarith [hG, hlog_inv]

/-- Simplified formula for `diffG x` on $x > 1 / 6$. -/
theorem diffG_eq_of_gt {x : ℝ} (hx : 1 / 6 < x) :
    diffG x =
      Real.log ((2 * x + 1) / (2 * x + 2)) -
        (x + 4 / 3) * Real.log (1 - 1 / (2 * (x + 4 / 3))) +
        (x + 1 / 3) * Real.log (1 - 1 / (2 * (x + 1 / 3))) +
        1 / 2 * Real.log ((x + 1) / x) - cf3 (x + 1) + cf3 x := by
  have hx0 : 0 < x := by linarith
  have hlog_inv : Real.log (1 / x) - Real.log (1 / (x + 1)) = Real.log ((x + 1) / x) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [diffG_def, gCont_def, gCont_def]
  have hG := log_gamma_ratio_diff hx0
  have h13 : x + 1 + 1 / 3 = x + 4 / 3 := by ring
  rw [h13]
  linarith [hG, hlog_inv]

end Papers.arxiv_1712_02107
