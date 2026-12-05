module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef El Haoui, Said Fahlaoui, "Miyachi's
   Theorem for the Quaternion Fourier Transform", arXiv:1711.07519 (v2),
   https://arxiv.org/abs/1711.07519, DOI: https://doi.org/10.1007/s00034-019-01243-6. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_1711_07519.QuaternionQFT

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Hermite–Gaussian Schwartz Functions and Subcritical QFT Families

This module formalizes the one-dimensional and two-dimensional Hermite–Gaussian functions
`\varphi_k` and `\varphi_{k,l}` and constructs the unified linearly independent infinite family
of quaternion-valued signals in the subcritical regime `α * β < π²` of Miyachi's, Hardy's, and
Cowling–Price's uncertainty principles for the two-sided Quaternion Fourier Transform (QFT), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1711_07519.hermitePhi1D`, `Papers.arxiv_1711_07519.hermitePhi2D`: 1D and 2D
  Hermite–Gaussian functions via Rodrigues differentiation of `exp (-2π t²)`.
* `Papers.arxiv_1711_07519.exists_poly_hermitePhi1D`: exact polynomial-times-Gaussian formula
  `hermitePhi1D k x = P.eval x * exp (-π x²)` with `P.natDegree = k` and
  `P.leadingCoeff = (4π)^k / k!`.
* `Papers.arxiv_1711_07519.hermitePhi1DSchwartz`,
  `Papers.arxiv_1711_07519.hermitePhi2DSchwartz`: packaging of the 1D and 2D Hermite–Gaussian
  functions in Schwartz space `𝓢(ℝ, ℝ)` and `𝓢(ℝ², ℍ)`.
* `Papers.arxiv_1711_07519.linearIndependent_hermitePhi2D`,
  `Papers.arxiv_1711_07519.linearIndependent_hermitePhi2DSchwartz`: `ℝ`-linear independence of
  the full 2D Hermite–Gaussian family over `ℕ × ℕ`.
* `Papers.arxiv_1711_07519.subcriticalSignal`,
  `Papers.arxiv_1711_07519.linearIndependent_subcriticalSignal`,
  `Papers.arxiv_1711_07519.infinite_range_subcriticalSignal`: polynomial–Gaussian witnesses
  `x ↦ x₀^n exp (-π γ ‖x‖²)` forming a linearly independent infinite family.
* `Papers.arxiv_1711_07519.memLp_evalQuatPoly_mul_exp`,
  `Papers.arxiv_1711_07519.bdd_evalQuatPoly_mul_exp`,
  `Papers.arxiv_1711_07519.integrable_posLog_evalQuatPoly_mul_exp`: boundedness, `L^p` (`1 ≤ p`),
  `L¹ + L^∞`, and `log⁺` integrability for quaternion polynomials times Gaussians.
* `Papers.arxiv_1711_07519.exists_subcritical_qft_family`: unified subcritical theorem for
  `α * β < π²` yielding an infinite linearly independent family satisfying the Miyachi, Hardy, and
  Cowling–Price conditions on both signal and QFT sides.

## Source correspondence

* `main.tex` (`arXiv:1711.07519v2`):
  * Section 4, lines 420–427: `hermitePhi1D`, `hermitePhi2D`, `exists_poly_hermitePhi1D`,
    `hermitePhi1DSchwartz`, `hermitePhi2DSchwartz`, `linearIndependent_hermitePhi2D`,
    `linearIndependent_hermitePhi2DSchwartz`.
  * Section 4, subcritical case `α β < π²` (lines 415–441, 468, 489): `subcriticalSignal`,
    `linearIndependent_subcriticalSignal`, `infinite_range_subcriticalSignal`,
    `exists_quatPoly_twoSidedQFT_subcriticalSignal`, `exists_subcritical_qft_family`.
-/

public section

open MeasureTheory Filter
open scoped Quaternion FourierTransform RealInnerProductSpace SchwartzMap ENNReal ContDiff

namespace Papers.arxiv_1711_07519

/-! ### 1. One-dimensional and two-dimensional Hermite–Gaussian functions -/

/-- One-dimensional Hermite–Gaussian function
`φ_k(x) = ((-1)^k / k!) exp (π x²) (d^k / dx^k) (exp (-2π x²))`. -/
noncomputable def hermitePhi1D (k : ℕ) (x : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * Real.exp (Real.pi * x ^ 2) *
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2)) x

theorem hermitePhi1D_def (k : ℕ) (x : ℝ) :
    hermitePhi1D k x =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * Real.exp (Real.pi * x ^ 2) *
        iteratedDeriv k (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2)) x :=
  (rfl)

@[simp, grind =]
theorem hermitePhi1D_zero (x : ℝ) :
    hermitePhi1D 0 x = Real.exp (-Real.pi * x ^ 2) := by
  rw [hermitePhi1D_def, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero, ← Real.exp_add]
  congr 1
  ring

/-- Two-dimensional quaternion-valued Hermite–Gaussian function
`φ_{k,l}(x₀, x₁) = φ_k(x₀) φ_l(x₁)` embedded in `ℍ`. -/
noncomputable def hermitePhi2D (k l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ((hermitePhi1D k (x 0) * hermitePhi1D l (x 1) : ℝ) : ℍ)

theorem hermitePhi2D_def (k l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hermitePhi2D k l x = ((hermitePhi1D k (x 0) * hermitePhi1D l (x 1) : ℝ) : ℍ) :=
  (rfl)

private lemma euclideanSpace_fin2_norm_sq' (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem hermitePhi2D_zero_zero (x : EuclideanSpace ℝ (Fin 2)) :
    hermitePhi2D 0 0 x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  rw [hermitePhi2D_def, hermitePhi1D_zero, hermitePhi1D_zero, ← Real.exp_add,
    euclideanSpace_fin2_norm_sq']
  refine congrArg Quaternion.coe (congrArg Real.exp ?_)
  ring

private noncomputable def gaussDerivPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | k + 1 => Polynomial.derivative (gaussDerivPoly k) +
      Polynomial.C (-4 * Real.pi) * (Polynomial.X * gaussDerivPoly k)

private lemma gaussDerivPoly_zero : gaussDerivPoly 0 = 1 := rfl

private lemma gaussDerivPoly_succ (k : ℕ) :
    gaussDerivPoly (k + 1) = Polynomial.derivative (gaussDerivPoly k) +
      Polynomial.C (-4 * Real.pi) * (Polynomial.X * gaussDerivPoly k) :=
  rfl

private lemma iteratedDeriv_exp_neg_two_pi_sq (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2)) x =
      (gaussDerivPoly k).eval x * Real.exp (-2 * Real.pi * x ^ 2) := by
  induction k generalizing x with
  | zero =>
    rw [iteratedDeriv_zero, gaussDerivPoly_zero, Polynomial.eval_one, one_mul]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2)) =
      fun t : ℝ ↦ (gaussDerivPoly k).eval t * Real.exp (-2 * Real.pi * t ^ 2) from funext ih]
    have hp : HasDerivAt (fun t : ℝ ↦ (gaussDerivPoly k).eval t)
        ((Polynomial.derivative (gaussDerivPoly k)).eval x) x :=
      (gaussDerivPoly k).hasDerivAt x
    have hq_arg : HasDerivAt (fun t : ℝ ↦ -2 * Real.pi * t ^ 2) (-4 * Real.pi * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (-2 * Real.pi) using 1
      ring
    have hq : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t ^ 2))
        (Real.exp (-2 * Real.pi * x ^ 2) * (-4 * Real.pi * x)) x :=
      hq_arg.exp
    have hmul : HasDerivAt (fun t : ℝ ↦ (gaussDerivPoly k).eval t * Real.exp (-2 * Real.pi * t ^ 2))
        ((Polynomial.derivative (gaussDerivPoly k)).eval x * Real.exp (-2 * Real.pi * x ^ 2) +
          (gaussDerivPoly k).eval x * (Real.exp (-2 * Real.pi * x ^ 2) * (-4 * Real.pi * x))) x :=
      hp.mul hq
    rw [hmul.deriv, gaussDerivPoly_succ, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring

private lemma gaussDerivPoly_natDegree_and_coeff (k : ℕ) :
    (gaussDerivPoly k).natDegree = k ∧ (gaussDerivPoly k).coeff k = (-4 * Real.pi) ^ k := by
  induction k with
  | zero =>
    rw [gaussDerivPoly_zero]
    simp
  | succ k ih =>
    rcases ih with ⟨hdeg, hcoeff⟩
    rw [gaussDerivPoly_succ]
    let D : Polynomial ℝ := Polynomial.derivative (gaussDerivPoly k)
    let B : Polynomial ℝ := Polynomial.C (-4 * Real.pi) * (Polynomial.X * gaussDerivPoly k)
    have hD_deg : D.natDegree ≤ k :=
      (Polynomial.natDegree_derivative_le _).trans (by omega)
    have hD_coeff : D.coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hB_deg : B.natDegree ≤ k + 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := gaussDerivPoly k)).trans ?_
      rw [Polynomial.natDegree_X, hdeg]
      omega
    have hB_coeff : B.coeff (k + 1) = (-4 * Real.pi) ^ (k + 1) := by
      rw [show B = Polynomial.C (-4 * Real.pi) * (Polynomial.X * gaussDerivPoly k) from rfl,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hcoeff, pow_succ']
    have hsum_coeff : (D + B).coeff (k + 1) = (-4 * Real.pi) ^ (k + 1) := by
      rw [Polynomial.coeff_add, hD_coeff, zero_add, hB_coeff]
    have hne : (-4 * Real.pi) ^ (k + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    have hdeg_le : (D + B).natDegree ≤ k + 1 :=
      (Polynomial.natDegree_add_le D B).trans (max_le (by omega) hB_deg)
    have hdeg_ge : k + 1 ≤ (D + B).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (hsum_coeff ▸ hne)
    exact ⟨le_antisymm hdeg_le hdeg_ge, hsum_coeff⟩

private noncomputable def hermitePoly1D (k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * gaussDerivPoly k

private lemma hermitePoly1D_spec (k : ℕ) :
    (hermitePoly1D k).natDegree = k ∧
      (hermitePoly1D k).leadingCoeff = (4 * Real.pi) ^ k / (k.factorial : ℝ) ∧
      ∀ x : ℝ, hermitePhi1D k x = (hermitePoly1D k).eval x * Real.exp (-Real.pi * x ^ 2) := by
  have hc_ne : (-1 : ℝ) ^ k / (k.factorial : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rcases gaussDerivPoly_natDegree_and_coeff k with ⟨hdeg_g, hcoeff_g⟩
  have hdeg : (hermitePoly1D k).natDegree = k := by
    rw [hermitePoly1D, Polynomial.natDegree_C_mul hc_ne, hdeg_g]
  have hlead : (hermitePoly1D k).leadingCoeff = (4 * Real.pi) ^ k / (k.factorial : ℝ) := by
    rw [Polynomial.leadingCoeff, hdeg, hermitePoly1D, Polynomial.coeff_C_mul, hcoeff_g]
    have hpow : (-1 : ℝ) ^ k * (-4 * Real.pi) ^ k = (4 * Real.pi) ^ k := by
      rw [← mul_pow]
      congr 1
      ring
    rw [div_mul_eq_mul_div, hpow]
  refine ⟨hdeg, hlead, fun x ↦ ?_⟩
  rw [hermitePhi1D_def, iteratedDeriv_exp_neg_two_pi_sq, hermitePoly1D, Polynomial.eval_mul,
    Polynomial.eval_C]
  calc
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * Real.exp (Real.pi * x ^ 2) *
        ((gaussDerivPoly k).eval x * Real.exp (-2 * Real.pi * x ^ 2))
      = ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (gaussDerivPoly k).eval x) *
          (Real.exp (Real.pi * x ^ 2) * Real.exp (-2 * Real.pi * x ^ 2)) := by ring
    _ = ((-1 : ℝ) ^ k / (k.factorial : ℝ) * (gaussDerivPoly k).eval x) *
          Real.exp (-Real.pi * x ^ 2) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- Every 1D Hermite–Gaussian function `hermitePhi1D k` equals a real polynomial of exact degree
`k` and leading coefficient `(4π)^k / k!` multiplied by `exp (-π x²)`. -/
theorem exists_poly_hermitePhi1D (k : ℕ) :
    ∃ P : Polynomial ℝ,
      P.natDegree = k ∧
      P.leadingCoeff = (4 * Real.pi) ^ k / (k.factorial : ℝ) ∧
      ∀ x : ℝ, hermitePhi1D k x = P.eval x * Real.exp (-Real.pi * x ^ 2) :=
  ⟨hermitePoly1D k, hermitePoly1D_spec k⟩

private lemma polynomial_eval_hasTemperateGrowth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (P : Polynomial ℝ) :
    Function.HasTemperateGrowth (fun x : E ↦ P.eval (L x)) := by
  have h1d : Function.HasTemperateGrowth (fun t : ℝ ↦ P.eval t) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      convert hp.add hq using 1
      ext t
      simp only [Pi.add_apply, Polynomial.eval_add]
    | monomial n c =>
      have hmon : Function.HasTemperateGrowth ((fun _ : ℝ ↦ c) * (fun t : ℝ ↦ t) ^ n) :=
        (Function.HasTemperateGrowth.const c).mul (Function.HasTemperateGrowth.id'.pow n)
      convert hmon using 1
      ext t
      simp only [Pi.mul_apply, Pi.pow_apply, Polynomial.eval_monomial]
  simpa only [Function.comp_def] using h1d.comp L.hasTemperateGrowth

private lemma poly_coord_hasTemperateGrowth (i : Fin 2) (P : Polynomial ℝ) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 2) ↦ P.eval (x i)) :=
  polynomial_eval_hasTemperateGrowth (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i) P

private noncomputable def realToQuatCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by
    simp [Algebra.linearMap_apply]

private lemma realToQuatCLM_apply (r : ℝ) : realToQuatCLM r = (r : ℍ) := rfl

private noncomputable def realGaussian1DSchwartz : 𝓢(ℝ, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

private lemma realGaussian1DSchwartz_apply (x : ℝ) :
    realGaussian1DSchwartz x = Real.exp (-Real.pi * x ^ 2) := by
  rw [realGaussian1DSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  simp only [Complex.reCLM_apply, Real.norm_eq_abs]
  rw [show -(Real.pi : ℂ) * ((|x| : ℝ) : ℂ) ^ 2 = ((-Real.pi * x ^ 2 : ℝ) : ℂ) by
    rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Packaging of the 1D Hermite–Gaussian function `hermitePhi1D k` as an element of the real
Schwartz space `𝓢(ℝ, ℝ)`. -/
noncomputable def hermitePhi1DSchwartz (k : ℕ) : 𝓢(ℝ, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ (hermitePoly1D k).eval x) realGaussian1DSchwartz

/-- Pointwise evaluation of `hermitePhi1DSchwartz k` recovers `hermitePhi1D k`. -/
@[simp]
theorem hermitePhi1DSchwartz_apply (k : ℕ) (x : ℝ) :
    hermitePhi1DSchwartz k x = hermitePhi1D k x := by
  have htg : Function.HasTemperateGrowth (fun t : ℝ ↦ (hermitePoly1D k).eval t) :=
    polynomial_eval_hasTemperateGrowth (ContinuousLinearMap.id ℝ ℝ) (hermitePoly1D k)
  rw [hermitePhi1DSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg, realGaussian1DSchwartz_apply,
    smul_eq_mul, (hermitePoly1D_spec k).2.2 x]

/-- Coercion of `hermitePhi1DSchwartz k` to `ℝ → ℝ` equals `hermitePhi1D k`. -/
theorem coe_hermitePhi1DSchwartz (k : ℕ) :
    ⇑(hermitePhi1DSchwartz k) = hermitePhi1D k :=
  funext (hermitePhi1DSchwartz_apply k)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the 1D Hermite–Gaussian function `hermitePhi1D k`. -/
theorem contDiff_hermitePhi1D (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hermitePhi1D k) := by
  rw [← coe_hermitePhi1DSchwartz]
  exact (hermitePhi1DSchwartz k).smooth (⊤ : ℕ∞)

private noncomputable def quatGaussian2DSchwartz : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  SchwartzMap.postcompCLM (realToQuatCLM.comp Complex.reCLM)
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos))

private lemma quatGaussian2DSchwartz_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quatGaussian2DSchwartz x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  rw [quatGaussian2DSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply]
  simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, realToQuatCLM_apply]
  refine congrArg Quaternion.coe ?_
  rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Packaging of the 2D Hermite–Gaussian function `hermitePhi2D k l` as an element of the
quaternionic Schwartz space `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`. -/
noncomputable def hermitePhi2DSchwartz (k l : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  SchwartzMap.smulLeftCLM ℍ
    (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (hermitePoly1D k).eval (x 0) * (hermitePoly1D l).eval (x 1))
    quatGaussian2DSchwartz

/-- Pointwise evaluation of `hermitePhi2DSchwartz k l` recovers `hermitePhi2D k l`. -/
@[simp]
theorem hermitePhi2DSchwartz_apply (k l : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    hermitePhi2DSchwartz k l x = hermitePhi2D k l x := by
  have htg : Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (hermitePoly1D k).eval (y 0) * (hermitePoly1D l).eval (y 1)) :=
    (poly_coord_hasTemperateGrowth 0 (hermitePoly1D k)).mul
      (poly_coord_hasTemperateGrowth 1 (hermitePoly1D l))
  rw [hermitePhi2DSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg,
    quatGaussian2DSchwartz_apply, hermitePhi2D_def, (hermitePoly1D_spec k).2.2 (x 0),
    (hermitePoly1D_spec l).2.2 (x 1), ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
  refine congrArg Quaternion.coe ?_
  rw [euclideanSpace_fin2_norm_sq']
  have hexp : Real.exp (-Real.pi * (x 0 ^ 2 + x 1 ^ 2)) =
      Real.exp (-Real.pi * x 0 ^ 2) * Real.exp (-Real.pi * x 1 ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Coercion of `hermitePhi2DSchwartz k l` to `ℝ² → ℍ` equals `hermitePhi2D k l`. -/
theorem coe_hermitePhi2DSchwartz (k l : ℕ) :
    ⇑(hermitePhi2DSchwartz k l) = hermitePhi2D k l :=
  funext (hermitePhi2DSchwartz_apply k l)

/-- Smoothness (`ContDiff ℝ (⊤ : ℕ∞)`) of the 2D Hermite–Gaussian function `hermitePhi2D k l`. -/
theorem contDiff_hermitePhi2D (k l : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (hermitePhi2D k l) := by
  rw [← coe_hermitePhi2DSchwartz]
  exact (hermitePhi2DSchwartz k l).smooth (⊤ : ℕ∞)

/-- Lebesgue integrability of `hermitePhi2D k l` on `ℝ²`. -/
theorem integrable_hermitePhi2D (k l : ℕ) : Integrable (hermitePhi2D k l) volume := by
  rw [← coe_hermitePhi2DSchwartz]
  exact (hermitePhi2DSchwartz k l).integrable

/-- `L^p` membership of `hermitePhi2D k l` on `ℝ²` for all `p : ℝ≥0∞`. -/
theorem memLp_hermitePhi2D (k l : ℕ) (p : ℝ≥0∞) : MemLp (hermitePhi2D k l) p volume := by
  rw [← coe_hermitePhi2DSchwartz]
  exact (hermitePhi2DSchwartz k l).memLp p volume

private lemma linearIndependent_polynomial_of_natDegree_eq (F : ℕ → Polynomial ℝ)
    (hdeg : ∀ k : ℕ, (F k).natDegree = k) (hne : ∀ k : ℕ, F k ≠ 0) :
    LinearIndependent ℝ F := by
  rw [linearIndependent_iff']
  intro s c hc k hk
  by_contra hck
  let s' : Finset ℕ := s.filter fun j ↦ c j ≠ 0
  have hs'_ne : s'.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hck⟩⟩
  let m : ℕ := s'.max' hs'_ne
  have hm_mem : m ∈ s' := Finset.max'_mem s' hs'_ne
  have hm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hsum : (∑ j ∈ s', c j • F j).coeff m = 0 := by
    have hsplit : ∑ j ∈ s', c j • F j = ∑ j ∈ s, c j • F j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj' ↦ ?_
      have hcj : c j = 0 := by
        by_contra hne_j
        exact hj' (Finset.mem_filter.mpr ⟨‹_›, hne_j⟩)
      simp [hcj]
    rw [hsplit, hc, Polynomial.coeff_zero]
  have hcoeff_m : (∑ j ∈ s', c j • F j).coeff m = c m * (F m).leadingCoeff := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.leadingCoeff, hdeg m]
    · intro j hj hjm
      have hj_le : j ≤ m := Finset.le_max' s' j hj
      have hj_lt : (F j).natDegree < m := by
        rw [hdeg j]
        exact lt_of_le_of_ne hj_le hjm
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hj_lt, mul_zero]
    · intro hnot
      exact absurd hm_mem hnot
  rw [hcoeff_m] at hsum
  exact (mul_ne_zero hm_ne (Polynomial.leadingCoeff_ne_zero.mpr (hne m))) hsum

/-- The 2D Hermite–Gaussian family `{(k, l) ↦ hermitePhi2D k l}` is linearly independent over
`ℝ`. -/
theorem linearIndependent_hermitePhi2D :
    LinearIndependent ℝ (fun p : ℕ × ℕ ↦ hermitePhi2D p.1 p.2) := by
  have hP_ne : ∀ k : ℕ, hermitePoly1D k ≠ 0 := fun k ↦ by
    have hlead : (hermitePoly1D k).leadingCoeff = (4 * Real.pi) ^ k / (k.factorial : ℝ) :=
      (hermitePoly1D_spec k).2.1
    rw [← Polynomial.leadingCoeff_ne_zero, hlead]
    positivity
  have hli1 : LinearIndependent ℝ hermitePoly1D :=
    linearIndependent_polynomial_of_natDegree_eq hermitePoly1D
      (fun k ↦ (hermitePoly1D_spec k).1) hP_ne
  rw [linearIndependent_iff']
  intro s c hc p hp
  have hre : ∀ x₀ x₁ : ℝ,
      ∑ q ∈ s, c q * ((hermitePoly1D q.1).eval x₀ * (hermitePoly1D q.2).eval x₁) = 0 := by
    intro x₀ x₁
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
    have hx := congrArg QuaternionAlgebra.re (congrFun hc x)
    have hcoe_sum : ∀ (t : Finset (ℕ × ℕ)) (g : ℕ × ℕ → ℝ),
        (∑ q ∈ t, (g q : ℍ)).re = ∑ q ∈ t, g q := by
      intro t g
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp [ih]
    have hx_sum : ∑ q ∈ s, c q * (hermitePhi1D q.1 x₀ * hermitePhi1D q.2 x₁) = 0 := by
      rw [Finset.sum_apply] at hx
      dsimp only [Pi.smul_apply, Pi.zero_apply] at hx
      have hterm : ∀ q : ℕ × ℕ, c q • hermitePhi2D q.1 q.2 x =
          ((c q * (hermitePhi1D q.1 x₀ * hermitePhi1D q.2 x₁) : ℝ) : ℍ) := by
        intro q
        rw [hermitePhi2D_def, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
        rfl
      simp_rw [hterm, hcoe_sum] at hx
      simpa using hx
    have hfactor : ∑ q ∈ s, c q * (hermitePhi1D q.1 x₀ * hermitePhi1D q.2 x₁) =
        (∑ q ∈ s, c q * ((hermitePoly1D q.1).eval x₀ * (hermitePoly1D q.2).eval x₁)) *
          (Real.exp (-Real.pi * x₀ ^ 2) * Real.exp (-Real.pi * x₁ ^ 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [(hermitePoly1D_spec q.1).2.2 x₀, (hermitePoly1D_spec q.2).2.2 x₁]
      ring
    rw [hfactor] at hx_sum
    exact (mul_eq_zero.mp hx_sum).resolve_right
      (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
  have hfiber : ∀ x₁ : ℝ,
      ∑ k ∈ s.image Prod.fst,
        (∑ q ∈ s with q.1 = k, c q * (hermitePoly1D q.2).eval x₁) • hermitePoly1D k = 0 := by
    intro x₁
    apply Polynomial.funext
    intro x₀
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul, Finset.sum_mul]
    have hinner : ∑ k ∈ s.image Prod.fst,
        ∑ q ∈ s with q.1 = k, c q * (hermitePoly1D q.2).eval x₁ * (hermitePoly1D k).eval x₀ =
        ∑ k ∈ s.image Prod.fst,
        ∑ q ∈ s with q.1 = k,
          c q * ((hermitePoly1D q.1).eval x₀ * (hermitePoly1D q.2).eval x₁) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hqk : q.1 = k := (Finset.mem_filter.mp hq).2
      rw [hqk]
      ring
    rw [hinner, Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image Prod.fst) (g := Prod.fst)
      (fun q hq ↦ Finset.mem_image_of_mem _ hq)
      (fun q ↦ c q * ((hermitePoly1D q.1).eval x₀ * (hermitePoly1D q.2).eval x₁))]
    exact hre x₀ x₁
  have hk_zero : ∀ k ∈ s.image Prod.fst, ∀ x₁ : ℝ,
      ∑ q ∈ s with q.1 = k, c q * (hermitePoly1D q.2).eval x₁ = 0 := fun k hk x₁ ↦
    (linearIndependent_iff'.mp hli1) (s.image Prod.fst)
      (fun k' ↦ ∑ q ∈ s with q.1 = k', c q * (hermitePoly1D q.2).eval x₁) (hfiber x₁) k hk
  let sp : Finset (ℕ × ℕ) := s.filter fun q ↦ q.1 = p.1
  have hp_sp : p ∈ sp := Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hpoly_p : ∑ q ∈ sp, c q • hermitePoly1D q.2 = 0 := by
    apply Polynomial.funext
    intro x₁
    rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, smul_eq_mul]
    exact hk_zero p.1 (Finset.mem_image_of_mem _ hp) x₁
  let d : ℕ → ℝ := fun l ↦ if (p.1, l) ∈ sp then c (p.1, l) else 0
  have hsum_img : ∑ l ∈ sp.image Prod.snd, d l • hermitePoly1D l = 0 := by
    rw [← hpoly_p]
    have himg : ∑ l ∈ sp.image Prod.snd, d l • hermitePoly1D l =
        ∑ q ∈ sp, d q.2 • hermitePoly1D q.2 := by
      refine Finset.sum_image fun a ha b hb hab ↦ ?_
      have ha1 : a.1 = p.1 := (Finset.mem_filter.mp ha).2
      have hb1 : b.1 = p.1 := (Finset.mem_filter.mp hb).2
      exact Prod.ext (ha1.trans hb1.symm) hab
    rw [himg]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq1 : q.1 = p.1 := (Finset.mem_filter.mp hq).2
    have hpair : (p.1, q.2) = q := Prod.ext hq1.symm rfl
    dsimp only [d]
    simp [hpair, hq]
  have hp2_mem : p.2 ∈ sp.image Prod.snd := Finset.mem_image_of_mem _ hp_sp
  have hcoeff_p := (linearIndependent_iff'.mp hli1) (sp.image Prod.snd) d hsum_img p.2 hp2_mem
  have hd_p : d p.2 = c p := by
    dsimp only [d]
    simp [hp_sp]
  rwa [hd_p] at hcoeff_p

/-- The 2D Hermite–Gaussian Schwartz functions `{(k, l) ↦ hermitePhi2DSchwartz k l}` are
linearly independent over `ℝ`. -/
theorem linearIndependent_hermitePhi2DSchwartz :
    LinearIndependent ℝ (fun p : ℕ × ℕ ↦ hermitePhi2DSchwartz p.1 p.2) := by
  let coeLM : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → ℍ) :=
    { toFun := DFunLike.coe
      map_add' := fun f g ↦ rfl
      map_smul' := fun r f ↦ rfl }
  have hcomp : coeLM ∘ (fun p : ℕ × ℕ ↦ hermitePhi2DSchwartz p.1 p.2) =
      fun p : ℕ × ℕ ↦ hermitePhi2D p.1 p.2 :=
    funext fun p ↦ coe_hermitePhi2DSchwartz p.1 p.2
  refine LinearIndependent.of_comp coeLM ?_
  rw [hcomp]
  exact linearIndependent_hermitePhi2D

/-! ### 2. Subcritical polynomial–Gaussian signals and `L^p` / decay bounds -/

/-- Scaled polynomial–Gaussian signal `x ↦ (x₀^n * exp (-π γ ‖x‖²)) : ℍ`. -/
noncomputable def subcriticalSignal (γ : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  (((x 0) ^ n * Real.exp (-Real.pi * γ * ‖x‖ ^ 2) : ℝ) : ℍ)

theorem subcriticalSignal_def (γ : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    subcriticalSignal γ n x = (((x 0) ^ n * Real.exp (-Real.pi * γ * ‖x‖ ^ 2) : ℝ) : ℍ) :=
  (rfl)

@[simp, grind =]
theorem subcriticalSignal_zero (γ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    subcriticalSignal γ 0 x = (Real.exp (-Real.pi * γ * ‖x‖ ^ 2) : ℍ) := by
  rw [subcriticalSignal_def, pow_zero, one_mul]

/-- The family `n ↦ subcriticalSignal γ n` is `ℝ`-linearly independent for every `γ : ℝ`. -/
theorem linearIndependent_subcriticalSignal (γ : ℝ) :
    LinearIndependent ℝ (subcriticalSignal γ) := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  let P : Polynomial ℝ := ∑ m ∈ s, Polynomial.monomial m (c m)
  have hP_roots : ∀ t : ℝ, P.eval t = 0 := by
    intro t
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
    have hx := congrArg QuaternionAlgebra.re (congrFun hc x)
    have hcoe_sum : ∀ (u : Finset ℕ) (g : ℕ → ℝ), (∑ m ∈ u, (g m : ℍ)).re = ∑ m ∈ u, g m := by
      intro u g
      classical
      induction u using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        simp [ih]
    have hx_sum : (∑ m ∈ s, c m * t ^ m) * Real.exp (-Real.pi * γ * ‖x‖ ^ 2) = 0 := by
      rw [Finset.sum_apply] at hx
      dsimp only [Pi.smul_apply, Pi.zero_apply] at hx
      have hx0 : x 0 = t := rfl
      have hterm : ∀ m : ℕ, c m • subcriticalSignal γ m x =
          ((c m * (t ^ m * Real.exp (-Real.pi * γ * ‖x‖ ^ 2)) : ℝ) : ℍ) := by
        intro m
        rw [subcriticalSignal_def, hx0, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
      simp_rw [hterm, hcoe_sum] at hx
      rw [Finset.sum_mul]
      simpa [mul_assoc] using hx
    have hsum_zero : ∑ m ∈ s, c m * t ^ m = 0 :=
      (mul_eq_zero.mp hx_sum).resolve_right (Real.exp_ne_zero _)
    rw [← hsum_zero, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
  have hP_zero : P = 0 := Polynomial.funext fun t ↦ by rw [hP_roots t, Polynomial.eval_zero]
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hP_zero
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
  rw [Finset.sum_eq_single n] at hcoeff
  · simpa [Polynomial.coeff_monomial] using hcoeff
  · intro m _ hmn
    simp [Polynomial.coeff_monomial, hmn]
  · intro hnot
    exact absurd hn hnot

/-- The range of `subcriticalSignal γ` is infinite for every `γ : ℝ`. -/
theorem infinite_range_subcriticalSignal (γ : ℝ) :
    (Set.range (subcriticalSignal γ)).Infinite :=
  Set.infinite_range_of_injective (linearIndependent_subcriticalSignal γ).injective

/-- Continuity of `evalQuatPoly Q : EuclideanSpace ℝ (Fin 2) → ℍ` for any quaternion polynomial
`Q`. -/
theorem continuous_evalQuatPoly (Q : QuatPoly2) : Continuous (evalQuatPoly Q) := by
  have hfun : evalQuatPoly Q =
      fun ξ ↦ ∑ m ∈ Q.coeff.support, (∏ i : Fin 2, ξ i ^ m i) • Q.coeff m := by
    funext ξ
    rw [evalQuatPoly_def, Finsupp.sum]
  rw [hfun]
  fun_prop

private lemma norm_pow_mul_exp_neg_le {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (k : ℕ) :
    t ^ k * Real.exp (-(δ / 2) * t ^ 2) ≤ 1 + (k.factorial : ℝ) / (δ / 2) ^ k := by
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hu : 0 ≤ (δ / 2) * t ^ 2 := by positivity
  have hexp_pow : (δ / 2 * t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (δ / 2 * t ^ 2) :=
    Real.pow_div_factorial_le_exp (δ / 2 * t ^ 2) hu k
  have hpow2 : t ^ (2 * k) ≤ ((k.factorial : ℝ) / (δ / 2) ^ k) * Real.exp (δ / 2 * t ^ 2) := by
    rw [mul_pow, ← pow_mul] at hexp_pow
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc
      t ^ (2 * k) = ((k.factorial : ℝ) / (δ / 2) ^ k) *
          (((δ / 2) ^ k * t ^ (2 * k)) / (k.factorial : ℝ)) := by
        field_simp [hhalf.ne', hfac_pos.ne']
      _ ≤ ((k.factorial : ℝ) / (δ / 2) ^ k) * Real.exp (δ / 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_pow (by positivity)
  have hpowk : t ^ k ≤ 1 + t ^ (2 * k) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : t ^ k ≤ 1 := pow_le_one₀ ht ht1
      linarith [pow_nonneg ht (2 * k)]
    · have h1 : t ^ k ≤ t ^ (2 * k) :=
        pow_le_pow_right₀ ht1.le (by omega)
      linarith
  have h1_exp : (1 : ℝ) ≤ Real.exp (δ / 2 * t ^ 2) := Real.one_le_exp hu
  have hcomb : t ^ k ≤ (1 + (k.factorial : ℝ) / (δ / 2) ^ k) * Real.exp (δ / 2 * t ^ 2) := by
    linarith [hpowk, hpow2, h1_exp]
  calc
    t ^ k * Real.exp (-(δ / 2) * t ^ 2)
      ≤ ((1 + (k.factorial : ℝ) / (δ / 2) ^ k) * Real.exp (δ / 2 * t ^ 2)) *
          Real.exp (-(δ / 2) * t ^ 2) :=
        mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
    _ = (1 + (k.factorial : ℝ) / (δ / 2) ^ k) *
          (Real.exp (δ / 2 * t ^ 2) * Real.exp (-(δ / 2) * t ^ 2)) := by ring
    _ = 1 + (k.factorial : ℝ) / (δ / 2) ^ k := by
        rw [← Real.exp_add, show δ / 2 * t ^ 2 + -(δ / 2) * t ^ 2 = 0 by ring, Real.exp_zero,
          mul_one]

/-- Pointwise sub-Gaussian envelope for `‖evalQuatPoly Q y‖ * exp (-δ ‖y‖²)` (`δ > 0`):
there exists `M > 0` such that `‖evalQuatPoly Q y‖ * exp (-δ ‖y‖²) < M * exp (-(δ / 2) ‖y‖²)`
for every `y ∈ ℝ²`. -/
theorem exists_norm_evalQuatPoly_mul_exp_lt (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖evalQuatPoly Q y‖ * Real.exp (-δ * ‖y‖ ^ 2) < M * Real.exp (-(δ / 2) * ‖y‖ ^ 2) := by
  let M : ℝ := (∑ m ∈ Q.coeff.support,
    (1 + ((m 0 + m 1).factorial : ℝ) / (δ / 2) ^ (m 0 + m 1)) * ‖Q.coeff m‖) + 1
  have hM_sum_nonneg : 0 ≤ ∑ m ∈ Q.coeff.support,
      (1 + ((m 0 + m 1).factorial : ℝ) / (δ / 2) ^ (m 0 + m 1)) * ‖Q.coeff m‖ :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hM_pos : 0 < M := by linarith
  refine ⟨M, hM_pos, fun y ↦ ?_⟩
  have hhalf_le : ‖evalQuatPoly Q y‖ * Real.exp (-(δ / 2) * ‖y‖ ^ 2) ≤ M - 1 := by
    rw [evalQuatPoly_def, Finsupp.sum]
    calc
      ‖∑ m ∈ Q.coeff.support, (∏ i : Fin 2, y i ^ m i) • Q.coeff m‖ *
          Real.exp (-(δ / 2) * ‖y‖ ^ 2)
        ≤ (∑ m ∈ Q.coeff.support, ‖(∏ i : Fin 2, y i ^ m i) • Q.coeff m‖) *
            Real.exp (-(δ / 2) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le
      _ = ∑ m ∈ Q.coeff.support,
            (‖(∏ i : Fin 2, y i ^ m i) • Q.coeff m‖ * Real.exp (-(δ / 2) * ‖y‖ ^ 2)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ m ∈ Q.coeff.support,
            (1 + ((m 0 + m 1).factorial : ℝ) / (δ / 2) ^ (m 0 + m 1)) * ‖Q.coeff m‖ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, Fin.prod_univ_two, abs_mul, abs_pow, abs_pow]
          have h0 : |y 0| ≤ ‖y‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
          have h1 : |y 1| ≤ ‖y‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
          have hpow : |y 0| ^ m 0 * |y 1| ^ m 1 ≤ ‖y‖ ^ (m 0 + m 1) := by
            rw [pow_add]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 _)
              (pow_le_pow_left₀ (abs_nonneg _) h1 _) (pow_nonneg (abs_nonneg _) _)
              (pow_nonneg (norm_nonneg _) _)
          calc
            |y 0| ^ m 0 * |y 1| ^ m 1 * ‖Q.coeff m‖ * Real.exp (-(δ / 2) * ‖y‖ ^ 2)
              = (|y 0| ^ m 0 * |y 1| ^ m 1 * Real.exp (-(δ / 2) * ‖y‖ ^ 2)) * ‖Q.coeff m‖ := by
                ring
            _ ≤ (‖y‖ ^ (m 0 + m 1) * Real.exp (-(δ / 2) * ‖y‖ ^ 2)) * ‖Q.coeff m‖ := by
                gcongr
            _ ≤ (1 + ((m 0 + m 1).factorial : ℝ) / (δ / 2) ^ (m 0 + m 1)) * ‖Q.coeff m‖ :=
                mul_le_mul_of_nonneg_right
                  (norm_pow_mul_exp_neg_le (norm_nonneg y) hδ (m 0 + m 1)) (norm_nonneg _)
      _ = M - 1 := by dsimp only [M]; ring
  have hlt : ‖evalQuatPoly Q y‖ * Real.exp (-(δ / 2) * ‖y‖ ^ 2) < M := by linarith
  have hexp_split : Real.exp (-δ * ‖y‖ ^ 2) =
      Real.exp (-(δ / 2) * ‖y‖ ^ 2) * Real.exp (-(δ / 2) * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hlt (Real.exp_pos _)

/-- Uniform pointwise boundedness of `‖evalQuatPoly Q y * (exp (-δ ‖y‖²) : ℍ)‖` for `δ > 0`. -/
theorem bdd_evalQuatPoly_mul_exp (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
      ‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ < M := by
  obtain ⟨M, hM, hlt⟩ := exists_norm_evalQuatPoly_mul_exp_lt Q hδ
  refine ⟨M, hM, fun y ↦ ?_⟩
  have hnorm : ‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ =
      ‖evalQuatPoly Q y‖ * Real.exp (-δ * ‖y‖ ^ 2) := by
    rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp_le : Real.exp (-(δ / 2) * ‖y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  rw [hnorm]
  exact (hlt y).trans_le (mul_le_of_le_one_right hM.le hexp_le)

private lemma integrable_exp_neg_mul_norm_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-c * ‖z‖ ^ 2)) volume := by
  refine (Complex.reCLM.integrable_comp (by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := (c : ℂ)) (by simpa using hc) 0 (0 : EuclideanSpace ℝ (Fin 2)))).congr
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.reCLM_apply, show -((c : ℂ) * ↑‖z‖ ^ 2) = ((-c * ‖z‖ ^ 2 : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- For every `Q : QuatPoly2`, `δ > 0`, and `1 ≤ p ≤ ∞`, the function
`y ↦ evalQuatPoly Q y * (exp (-δ ‖y‖²) : ℍ)` belongs to `L^p(ℝ², ℍ)`. -/
theorem memLp_evalQuatPoly_mul_exp (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp (fun y : EuclideanSpace ℝ (Fin 2) ↦
      evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)) p volume := by
  let f : EuclideanSpace ℝ (Fin 2) → ℍ := fun y ↦
    evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)
  have hf_cont : Continuous f :=
    (continuous_evalQuatPoly Q).mul
      (Quaternion.continuous_coe.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))))
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨M, _, hM⟩ := bdd_evalQuatPoly_mul_exp Q hδ
    exact memLp_top_of_bound hf_cont.aestronglyMeasurable M (Eventually.of_forall fun y ↦ (hM y).le)
  · obtain ⟨M, hM_pos, hlt⟩ := exists_norm_evalQuatPoly_mul_exp_lt Q hδ
    have hp_ne0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne0 hp_top
    have hc_pos : 0 < p.toReal * (δ / 2) := mul_pos hp_real_pos (half_pos hδ)
    have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        M ^ p.toReal * Real.exp (-(p.toReal * (δ / 2)) * ‖y‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sq hc_pos).const_mul (M ^ p.toReal)
    have hrpow_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖f y‖ ^ p.toReal) volume :=
      (hf_cont.norm.rpow_const fun _ ↦ Or.inr hp_real_pos.le).aestronglyMeasurable
    have hrpow_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖f y‖ ^ p.toReal) volume := by
      refine hdom_int.mono' hrpow_meas (Eventually.of_forall fun y ↦ ?_)
      have hfy_le : ‖f y‖ ≤ M * Real.exp (-(δ / 2) * ‖y‖ ^ 2) := by
        simpa only [f, norm_mul, Quaternion.norm_coe,
          Real.norm_of_nonneg (Real.exp_pos _).le] using (hlt y).le
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc
        ‖f y‖ ^ p.toReal ≤ (M * Real.exp (-(δ / 2) * ‖y‖ ^ 2)) ^ p.toReal :=
          Real.rpow_le_rpow (norm_nonneg _) hfy_le hp_real_pos.le
        _ = M ^ p.toReal * Real.exp (-(δ / 2) * ‖y‖ ^ 2) ^ p.toReal :=
          Real.mul_rpow hM_pos.le (Real.exp_pos _).le
        _ = M ^ p.toReal * Real.exp (-(p.toReal * (δ / 2)) * ‖y‖ ^ 2) := by
          rw [← Real.exp_mul]
          congr 2
          ring
    exact (integrable_norm_rpow_iff hf_cont.aestronglyMeasurable hp_ne0 hp_top).mp hrpow_int

/-- Lebesgue integrability of `y ↦ evalQuatPoly Q y * (exp (-δ ‖y‖²) : ℍ)` on `ℝ²` for `δ > 0`. -/
theorem integrable_evalQuatPoly_mul_exp (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)) volume :=
  memLp_one_iff_integrable.mp (memLp_evalQuatPoly_mul_exp Q hδ le_rfl)

/-- Membership of `y ↦ evalQuatPoly Q y * (exp (-δ ‖y‖²) : ℍ)` in `L¹(ℝ², ℍ) + L^∞(ℝ², ℍ)`
for `δ > 0`. -/
theorem memL1AddLInfty_evalQuatPoly_mul_exp (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ) :
    MemL1AddLInfty (fun y : EuclideanSpace ℝ (Fin 2) ↦
      evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)) :=
  MemL1AddLInfty.of_memLp_top (memLp_evalQuatPoly_mul_exp Q hδ le_top)

/-- Integrability of `y ↦ log⁺ (‖evalQuatPoly Q y * (exp (-δ ‖y‖²) : ℍ)‖ / ρ)` on `ℝ²` for all
`δ > 0` and `ρ > 0`. -/
theorem integrable_posLog_evalQuatPoly_mul_exp (Q : QuatPoly2) {δ : ℝ} (hδ : 0 < δ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.posLog (‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ / ρ)) volume := by
  have hint_norm : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ / ρ) volume :=
    (integrable_evalQuatPoly_mul_exp Q hδ).norm.div_const ρ
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.posLog (‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ / ρ)) := by
    have hcont_f : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)) :=
      (continuous_evalQuatPoly Q).mul
        (Quaternion.continuous_coe.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2))))
    exact Real.continuous_posLog.comp (hcont_f.norm.div_const ρ)
  refine hint_norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg Real.posLog_nonneg]
  have hnonneg : 0 ≤ ‖evalQuatPoly Q y * (Real.exp (-δ * ‖y‖ ^ 2) : ℍ)‖ / ρ := by positivity
  exact (Real.posLog_le_abs _).trans_eq (abs_of_nonneg hnonneg)

/-! ### 3. Unified subcritical family for `α * β < π²` -/

/-- Exact QFT formula for `subcriticalSignal γ n` (`γ > 0`): there exists a nonzero quaternion
polynomial `Q` of total degree `n` such that
`twoSidedQFT (subcriticalSignal γ n) y = evalQuatPoly Q y * exp (-(π / γ) ‖y‖²)`. -/
theorem exists_quatPoly_twoSidedQFT_subcriticalSignal {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ Q : QuatPoly2,
      Q ≠ 0 ∧
      quatPolyTotalDegree Q = n ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        Quaternion.twoSidedQFT (subcriticalSignal γ n) y =
          evalQuatPoly Q y * (Real.exp (-(Real.pi / γ) * ‖y‖ ^ 2) : ℍ) := by
  let P : MvPolynomial (Fin 2) ℝ := MvPolynomial.X (0 : Fin 2) ^ n
  obtain ⟨Q, hQ_zero, hQ_deg, hQ_eval⟩ := twoSidedQFT_mvPolynomial_mul_gaussian hγ P
  have hP_ne : P ≠ 0 := pow_ne_zero n (MvPolynomial.X_ne_zero 0)
  have hP_deg : P.totalDegree = n := by
    simp [P]
  have hsig_eq : subcriticalSignal γ n = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((MvPolynomial.eval (fun i ↦ x i) P * Real.exp (-Real.pi * γ * ‖x‖ ^ 2) : ℝ) : ℍ) := by
    funext x
    rw [subcriticalSignal_def, map_pow, MvPolynomial.eval_X]
  refine ⟨Q, mt hQ_zero.mp hP_ne, hQ_deg.trans hP_deg, fun y ↦ ?_⟩
  rw [hsig_eq]
  exact hQ_eval y

/-- **Unified subcritical QFT existence theorem** (`α * β < π²`): there exists a linearly
independent infinite family `φ : ℕ → ℝ² → ℍ` satisfying `L¹`, `L²`, the Miyachi `L¹ + L^∞` and
`log⁺` integrability conditions, the pointwise strict Hardy Gaussian bounds, and the Cowling–Price
weighted `L^p`/`L^q` bounds for all `1 ≤ p, q ≤ ∞`. -/
theorem exists_subcritical_qft_family {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < Real.pi ^ 2) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
      LinearIndependent ℝ φ ∧
      (Set.range φ).Infinite ∧
      ∀ n : ℕ,
        MeasureTheory.Integrable (φ n) MeasureTheory.volume ∧
        MeasureTheory.MemLp (φ n) 2 MeasureTheory.volume ∧
        MemL1AddLInfty (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • φ n x) ∧
        (∀ ρ : ℝ, 0 < ρ →
          MeasureTheory.Integrable
            (fun y ↦ Real.posLog
              (‖Quaternion.twoSidedQFT (φ n) y *
                (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ))
            MeasureTheory.volume) ∧
        (∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin 2),
          ‖φ n x‖ < C * Real.exp (-α * ‖x‖ ^ 2)) ∧
        (∃ C' > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
          ‖Quaternion.twoSidedQFT (φ n) y‖ < C' * Real.exp (-β * ‖y‖ ^ 2)) ∧
        (∀ p : ENNReal, 1 ≤ p →
          MeasureTheory.MemLp
            (fun x ↦ Real.exp (α * ‖x‖ ^ 2) • φ n x) p MeasureTheory.volume) ∧
        (∀ q : ENNReal, 1 ≤ q →
          MeasureTheory.MemLp
            (fun y ↦ Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT (φ n) y)
            q MeasureTheory.volume) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h_lt : α / Real.pi < Real.pi / β := by
    rw [div_lt_div_iff₀ hpi hβ]
    simpa [sq] using hαβ
  let γ : ℝ := (α / Real.pi + Real.pi / β) / 2
  have hγ_lower : α / Real.pi < γ := by dsimp only [γ]; linarith
  have hγ_upper : γ < Real.pi / β := by dsimp only [γ]; linarith
  have hγ_pos : 0 < γ := (div_pos hα hpi).trans hγ_lower
  have hδx_pos : 0 < Real.pi * γ - α := by
    have hmul : α < Real.pi * γ := (div_lt_iff₀' hpi).mp hγ_lower
    linarith
  have hδy_pos : 0 < Real.pi / γ - β := by
    have hmul : γ * β < Real.pi := (lt_div_iff₀ hβ).mp hγ_upper
    have hlt : β < Real.pi / γ := (lt_div_iff₀' hγ_pos).mpr hmul
    linarith
  have hpiγ_pos : 0 < Real.pi * γ := mul_pos hpi hγ_pos
  refine ⟨subcriticalSignal γ, linearIndependent_subcriticalSignal γ,
    infinite_range_subcriticalSignal γ, fun n ↦ ?_⟩
  let Qx : QuatPoly2 := AddMonoidAlgebra.single (Finsupp.single 0 n) (1 : ℍ)
  have hQx_eval : ∀ x : EuclideanSpace ℝ (Fin 2), evalQuatPoly Qx x = (((x 0) ^ n : ℝ) : ℍ) := by
    intro x
    dsimp only [Qx]
    rw [evalQuatPoly_single, Fin.prod_univ_two, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero, mul_one,
      ← Quaternion.coe_mul_eq_smul, mul_one]
  have hφ_eq : subcriticalSignal γ n = fun x : EuclideanSpace ℝ (Fin 2) ↦
      evalQuatPoly Qx x * (Real.exp (-(Real.pi * γ) * ‖x‖ ^ 2) : ℍ) := by
    funext x
    rw [subcriticalSignal_def, hQx_eval x, ← Quaternion.coe_mul]
    refine congrArg Quaternion.coe ?_
    ring_nf
  have hwx_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (α * ‖x‖ ^ 2) • subcriticalSignal γ n x) =
      fun x ↦ evalQuatPoly Qx x * (Real.exp (-(Real.pi * γ - α) * ‖x‖ ^ 2) : ℍ) := by
    funext x
    rw [subcriticalSignal_def, hQx_eval x, ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul,
      ← Quaternion.coe_mul]
    refine congrArg Quaternion.coe ?_
    have hexp : Real.exp (α * ‖x‖ ^ 2) * Real.exp (-Real.pi * γ * ‖x‖ ^ 2) =
        Real.exp (-(Real.pi * γ - α) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (α * ‖x‖ ^ 2) * ((x 0) ^ n * Real.exp (-Real.pi * γ * ‖x‖ ^ 2))
        = (x 0) ^ n * (Real.exp (α * ‖x‖ ^ 2) * Real.exp (-Real.pi * γ * ‖x‖ ^ 2)) := by ring
      _ = (x 0) ^ n * Real.exp (-(Real.pi * γ - α) * ‖x‖ ^ 2) := by rw [hexp]
  obtain ⟨Qy, _, _, hQy_eq⟩ := exists_quatPoly_twoSidedQFT_subcriticalSignal hγ_pos n
  have hwy_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Quaternion.twoSidedQFT (subcriticalSignal γ n) y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)) =
      fun y ↦ evalQuatPoly Qy y * (Real.exp (-(Real.pi / γ - β) * ‖y‖ ^ 2) : ℍ) := by
    funext y
    rw [hQy_eq y, mul_assoc, ← Quaternion.coe_mul, ← Real.exp_add]
    congr 3
    ring
  have hwy_smul_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (β * ‖y‖ ^ 2) • Quaternion.twoSidedQFT (subcriticalSignal γ n) y) =
      fun y ↦ evalQuatPoly Qy y * (Real.exp (-(Real.pi / γ - β) * ‖y‖ ^ 2) : ℍ) := by
    rw [← hwy_eq]
    funext y
    rw [← Quaternion.coe_mul_eq_smul]
    exact Algebra.commutes (Real.exp (β * ‖y‖ ^ 2)) _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hφ_eq]
    exact integrable_evalQuatPoly_mul_exp Qx hpiγ_pos
  · rw [hφ_eq]
    exact memLp_evalQuatPoly_mul_exp Qx hpiγ_pos (by norm_num)
  · rw [hwx_eq]
    exact memL1AddLInfty_evalQuatPoly_mul_exp Qx hδx_pos
  · intro ρ hρ
    have hlog_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.posLog (‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y *
          (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ / ρ)) =
        fun y ↦ Real.posLog (‖evalQuatPoly Qy y *
          (Real.exp (-(Real.pi / γ - β) * ‖y‖ ^ 2) : ℍ)‖ / ρ) := by
      funext y
      rw [congrFun hwy_eq y]
    rw [hlog_eq]
    exact integrable_posLog_evalQuatPoly_mul_exp Qy hδy_pos hρ
  · obtain ⟨Cx, hCx, hCx_bdd⟩ := bdd_evalQuatPoly_mul_exp Qx hδx_pos
    refine ⟨Cx, hCx, fun x ↦ ?_⟩
    have hx_lt : ‖Real.exp (α * ‖x‖ ^ 2) • subcriticalSignal γ n x‖ < Cx := by
      rw [congrFun hwx_eq x]
      exact hCx_bdd x
    have hx_norm : ‖Real.exp (α * ‖x‖ ^ 2) • subcriticalSignal γ n x‖ =
        Real.exp (α * ‖x‖ ^ 2) * ‖subcriticalSignal γ n x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hx_norm] at hx_lt
    calc
      ‖subcriticalSignal γ n x‖
        = Real.exp (-α * ‖x‖ ^ 2) * (Real.exp (α * ‖x‖ ^ 2) * ‖subcriticalSignal γ n x‖) := by
          rw [← mul_assoc, ← Real.exp_add, show -α * ‖x‖ ^ 2 + α * ‖x‖ ^ 2 = 0 by ring,
            Real.exp_zero, one_mul]
      _ < Real.exp (-α * ‖x‖ ^ 2) * Cx := mul_lt_mul_of_pos_left hx_lt (Real.exp_pos _)
      _ = Cx * Real.exp (-α * ‖x‖ ^ 2) := mul_comm _ _
  · obtain ⟨Cy, hCy, hCy_bdd⟩ := bdd_evalQuatPoly_mul_exp Qy hδy_pos
    refine ⟨Cy, hCy, fun y ↦ ?_⟩
    have hy_lt :
        ‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ <
          Cy := by
      rw [congrFun hwy_eq y]
      exact hCy_bdd y
    have hy_norm :
        ‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y * (Real.exp (β * ‖y‖ ^ 2) : ℍ)‖ =
          ‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y‖ * Real.exp (β * ‖y‖ ^ 2) := by
      rw [norm_mul, Quaternion.norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hy_norm] at hy_lt
    calc
      ‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y‖
        = (‖Quaternion.twoSidedQFT (subcriticalSignal γ n) y‖ * Real.exp (β * ‖y‖ ^ 2)) *
            Real.exp (-β * ‖y‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, show β * ‖y‖ ^ 2 + -β * ‖y‖ ^ 2 = 0 by ring,
            Real.exp_zero, mul_one]
      _ < Cy * Real.exp (-β * ‖y‖ ^ 2) := mul_lt_mul_of_pos_right hy_lt (Real.exp_pos _)
  · intro p hp
    rw [hwx_eq]
    exact memLp_evalQuatPoly_mul_exp Qx hδx_pos hp
  · intro q hq
    rw [hwy_smul_eq]
    exact memLp_evalQuatPoly_mul_exp Qy hδy_pos hq

/-- Non-vacuity witness at `α = 1`, `β = 1`: since `1 * 1 < π²`, `exists_subcritical_qft_family`
produces an infinite linearly independent family of signals with exponential-quadratic decay. -/
theorem subcritical_qft_family_witness_one_one :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) → ℍ,
      LinearIndependent ℝ φ ∧
      (Set.range φ).Infinite ∧
      ∀ n : ℕ, MemL1AddLInfty (fun x ↦ Real.exp (‖x‖ ^ 2) • φ n x) := by
  have h11 : (1 : ℝ) * 1 < Real.pi ^ 2 := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  obtain ⟨φ, hli, hinf, hprops⟩ := exists_subcritical_qft_family zero_lt_one zero_lt_one h11
  refine ⟨φ, hli, hinf, fun n ↦ ?_⟩
  simpa only [one_mul] using (hprops n).2.2.1

end Papers.arxiv_1711_07519
