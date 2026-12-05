module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Alp Ilhan, Hasan Bulut, Tukur A.
   Sulaiman, Haci Mehmet Baskonus, "On the new wave behavior to the longitudinal wave quation in
   a magneto-electro-elastic circular rod", arXiv:1707.05686 (v1),
   https://arxiv.org/abs/1707.05686. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_05686.Equations
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Sine-Gordon Expansion Method (SGEM) and Degree-2 Balance System

This module formalizes Section 2 and the first half of Section 3 of `arXiv:1707.05686v1`:
1. The sine-Gordon equation `u_{xx} - u_{tt} = n² sin(u)`, its travelling-wave reduction
   `U'' = (n² / (α² (1 - k²))) sin(U)`, its first integral, and the reduced first-order
   equation `(ω')² = sin²(ω)`.
2. The hyperbolic secant and tangent parameterization `sin(ω) = sech(ζ)`, `cos(ω) = tanh(ζ)`
   and its first- through fourth-order differential calculus.
3. The general SGEM finite expansion ansatz, its degree-`m = 2` specialization, its exact
   second derivative, and the equivalence between solving the MEE travelling-wave NODE and
   vanishing of the five polynomial coefficient balance equations.

## Main declarations

- `sineGordonResidual`, `sineGordonNodeResidual`, `sineGordon_wave_reduction`,
  `sineGordon_first_integral`, `sineGordon_zero_energy_ode`: Section 2 sine-Gordon reduction.
- `sech`, `csech`, `ctanh`, `sgemPhase`: hyperbolic basis functions and `2 arctan(exp(-ζ))`.
- `sgemAnsatz`, `sgemTrigAnsatz`, `sgemAnsatz_eq_trigAnsatz`, `sgemDegreeTwo`: SGEM expansions.
- `sgemBalanceHold`, `isMeeNodeSolution_sgemReducedProfile_iff`: exact equivalence between the
  degree-2 SGEM ansatz solving the NODE and the five polynomial balance equations.

## Source correspondence

- `MEEequation.tex` (`arXiv:1707.05686v1`), Section 2,
  Eqs. (`sng:1`)–(`sng:10`), and Section 3, Eqs. (`mee:3`)–(`mee:4`).
-/

namespace Papers.arxiv_1707_05686

public section

/-- Sine-Gordon equation residual `u_{xx} - u_{tt} - n² sin(u)`. -/
noncomputable def sineGordonResidual (n : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialXX u x t - partialTT u x t - n ^ 2 * Real.sin (u x t)

/-- Travelling-wave NODE residual for the sine-Gordon equation:
`U''(ζ) - (n² / (α² (1 - k²))) sin(U(ζ))`. -/
noncomputable def sineGordonNodeResidual (n α k : ℝ) (U : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  deriv (deriv U) ζ - (n ^ 2 / (α ^ 2 * (1 - k ^ 2))) * Real.sin (U ζ)

private lemma hasDerivAt_real_linear_x (α k t : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (fun s ↦ f (α * (s - k * t))) (α * deriv f (α * (x - k * t))) x := by
  have h1 : HasDerivAt (fun s ↦ α * (s - k * t)) (α * 1) x :=
    ((hasDerivAt_id' x).sub_const (k * t)).const_mul α
  have h2 : HasDerivAt (fun s ↦ f (α * (s - k * t)))
      (deriv f (α * (x - k * t)) * (α * 1)) x :=
    (hf (α * (x - k * t))).hasDerivAt.comp x h1
  convert h2 using 1
  ring

private lemma hasDerivAt_real_linear_t (α k x : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun s ↦ f (α * (x - k * s))) (-(α * k) * deriv f (α * (x - k * t))) t := by
  have h1 : HasDerivAt (fun s ↦ α * (x - k * s)) (α * (0 - k * 1)) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul k)).const_mul α
  have h2 : HasDerivAt (fun s ↦ f (α * (x - k * s)))
      (deriv f (α * (x - k * t)) * (α * (0 - k * 1))) t :=
    (hf (α * (x - k * t))).hasDerivAt.comp t h1
  convert h2 using 1
  ring

private lemma partialXX_real_tw (α k : ℝ) {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) :
    partialXX (travellingWave α k f) =
      travellingWave α k (fun ζ ↦ α ^ 2 * deriv (deriv f) ζ) := by
  have hX1 : partialX (travellingWave α k f) = travellingWave α k (fun ζ ↦ α * deriv f ζ) := by
    ext x t
    exact (hasDerivAt_real_linear_x α k t hf1 x).deriv
  ext x t
  rw [partialXX_def, hX1]
  have hd : Differentiable ℝ (fun ζ ↦ α * deriv f ζ) := hf2.const_mul α
  have hX2 := (hasDerivAt_real_linear_x α k t hd x).deriv
  rw [partialX_def]
  simp only [travellingWave_def] at hX2 ⊢
  rw [hX2, deriv_const_mul _ (hf2 _)]
  ring

private lemma partialTT_real_tw (α k : ℝ) {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) :
    partialTT (travellingWave α k f) =
      travellingWave α k (fun ζ ↦ α ^ 2 * k ^ 2 * deriv (deriv f) ζ) := by
  have hT1 : partialT (travellingWave α k f) =
      travellingWave α k (fun ζ ↦ -(α * k) * deriv f ζ) := by
    ext x t
    exact (hasDerivAt_real_linear_t α k x hf1 t).deriv
  ext x t
  rw [partialTT_def, hT1]
  have hd : Differentiable ℝ (fun ζ ↦ -(α * k) * deriv f ζ) := hf2.const_mul _
  have hT2 := (hasDerivAt_real_linear_t α k x hd t).deriv
  rw [partialT_def]
  simp only [travellingWave_def] at hT2 ⊢
  rw [hT2, deriv_const_mul _ (hf2 _)]
  ring

/-- Travelling-wave reduction of the sine-Gordon PDE (`sng:1`) to the NODE (`sng:2`). -/
theorem sineGordon_wave_reduction {n α k : ℝ} (hα : α ≠ 0) (hk : 1 - k ^ 2 ≠ 0)
    {U : ℝ → ℝ} (hU1 : Differentiable ℝ U) (hU2 : Differentiable ℝ (deriv U)) (x t : ℝ) :
    sineGordonResidual n (travellingWave α k U) x t = 0 ↔
      sineGordonNodeResidual n α k U (α * (x - k * t)) = 0 := by
  simp only [sineGordonResidual, sineGordonNodeResidual]
  rw [partialXX_real_tw α k hU1 hU2, partialTT_real_tw α k hU1 hU2]
  simp only [travellingWave_def]
  set ζ := α * (x - k * t)
  have hden : α ^ 2 * (1 - k ^ 2) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) hk
  have hid : α ^ 2 * deriv (deriv U) ζ - α ^ 2 * k ^ 2 * deriv (deriv U) ζ -
      n ^ 2 * Real.sin (U ζ) =
      (α ^ 2 * (1 - k ^ 2)) *
        (deriv (deriv U) ζ - (n ^ 2 / (α ^ 2 * (1 - k ^ 2))) * Real.sin (U ζ)) := by
    field_simp [hden]
  rw [hid, mul_eq_zero]
  simp [hden]

/-- First-integral energy functional `(U' / 2)² - (n² / (α² (1 - k²))) sin²(U / 2)` (`sng:3`). -/
noncomputable def sineGordonEnergy (n α k : ℝ) (U : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  (deriv U ζ / 2) ^ 2 - (n ^ 2 / (α ^ 2 * (1 - k ^ 2))) * (Real.sin (U ζ / 2)) ^ 2

/-- Conservation of the first integral along any twice-differentiable solution of (`sng:2`). -/
theorem sineGordon_first_integral {n α k : ℝ} {U : ℝ → ℝ}
    (hU1 : Differentiable ℝ U) (hU2 : Differentiable ℝ (deriv U))
    (hnode : ∀ ζ : ℝ, sineGordonNodeResidual n α k U ζ = 0) (ζ : ℝ) :
    sineGordonEnergy n α k U ζ = sineGordonEnergy n α k U 0 := by
  apply is_const_of_deriv_eq_zero
  · intro z
    have h1 : DifferentiableAt ℝ (fun w ↦ (deriv U w / 2) ^ 2) z :=
      ((hU2 z).div_const 2).pow 2
    have h2 : DifferentiableAt ℝ (fun w ↦ Real.sin (U w / 2) ^ 2) z :=
      (Real.differentiable_sin.differentiableAt.comp z ((hU1 z).div_const 2)).pow 2
    exact h1.sub (h2.const_mul _)
  · intro z
    have hd1 : HasDerivAt (fun w ↦ (deriv U w / 2) ^ 2)
        (2 * (deriv U z / 2) ^ 1 * (deriv (deriv U) z / 2)) z :=
      ((hU2 z).hasDerivAt.div_const 2).pow 2
    have hsin :=
      HasDerivAt.comp z (Real.hasDerivAt_sin (U z / 2)) ((hU1 z).hasDerivAt.div_const 2)
    have hd2 : HasDerivAt (fun w ↦ Real.sin (U w / 2) ^ 2)
        (2 * Real.sin (U z / 2) ^ 1 * (Real.cos (U z / 2) * (deriv U z / 2))) z :=
      hsin.pow 2
    have htot : HasDerivAt (sineGordonEnergy n α k U)
        (2 * (deriv U z / 2) ^ 1 * (deriv (deriv U) z / 2) -
          (n ^ 2 / (α ^ 2 * (1 - k ^ 2))) *
            (2 * Real.sin (U z / 2) ^ 1 * (Real.cos (U z / 2) * (deriv U z / 2)))) z :=
      hd1.sub (hd2.const_mul (n ^ 2 / (α ^ 2 * (1 - k ^ 2))))
    rw [htot.deriv]
    have hode : deriv (deriv U) z = (n ^ 2 / (α ^ 2 * (1 - k ^ 2))) * Real.sin (U z) :=
      sub_eq_zero.mp (hnode z)
    have hsin2 : Real.sin (U z) = 2 * Real.sin (U z / 2) * Real.cos (U z / 2) := by
      have h := Real.sin_two_mul (U z / 2)
      have harg : 2 * (U z / 2) = U z := by ring
      rwa [harg] at h
    rw [hode, hsin2]
    ring

/-- Zero-energy specialization (`Q = 0`, `ω = U / 2`, `b² = n² / (α² (1 - k²))`) yielding
`(ω')² = b² sin²(ω)` (`sng:4`) and `(ω')² = sin²(ω)` at `b = 1` (`sng:5`). -/
theorem sineGordon_zero_energy_ode {n α k b : ℝ} {U : ℝ → ℝ}
    (hU1 : Differentiable ℝ U) (hU2 : Differentiable ℝ (deriv U))
    (hnode : ∀ ζ : ℝ, sineGordonNodeResidual n α k U ζ = 0)
    (hQ : sineGordonEnergy n α k U 0 = 0)
    (hb : b ^ 2 = n ^ 2 / (α ^ 2 * (1 - k ^ 2))) (ζ : ℝ) :
    (deriv (fun z ↦ U z / 2) ζ) ^ 2 = b ^ 2 * (Real.sin (U ζ / 2)) ^ 2 := by
  have he := sineGordon_first_integral hU1 hU2 hnode ζ
  rw [hQ] at he
  simp only [sineGordonEnergy] at he
  have hd : deriv (fun z ↦ U z / 2) ζ = deriv U ζ / 2 :=
    ((hU1 ζ).hasDerivAt.div_const 2).deriv
  rw [hd, hb]
  exact sub_eq_zero.mp he

/-- Real hyperbolic secant `sech(ζ) = (cosh ζ)⁻¹`. -/
@[expose] noncomputable def sech (ζ : ℝ) : ℝ :=
  (Real.cosh ζ)⁻¹

/-- Complex-valued hyperbolic secant `csech(ζ) = (cosh ζ)⁻¹` along the real axis. -/
@[expose] noncomputable def csech (ζ : ℝ) : ℂ :=
  ((Real.cosh ζ : ℂ))⁻¹

/-- Complex-valued hyperbolic tangent `ctanh(ζ) = tanh ζ` along the real axis. -/
@[expose] noncomputable def ctanh (ζ : ℝ) : ℂ :=
  (Real.tanh ζ : ℂ)

theorem sech_def (ζ : ℝ) : sech ζ = (Real.cosh ζ)⁻¹ := rfl

theorem csech_def (ζ : ℝ) : csech ζ = ((Real.cosh ζ : ℂ))⁻¹ := rfl

theorem ctanh_def (ζ : ℝ) : ctanh ζ = (Real.tanh ζ : ℂ) := rfl

theorem sech_pos (ζ : ℝ) : 0 < sech ζ :=
  inv_pos.mpr (Real.cosh_pos ζ)

theorem sech_ne_zero (ζ : ℝ) : sech ζ ≠ 0 :=
  (sech_pos ζ).ne'

theorem csech_ne_zero (ζ : ℝ) : csech ζ ≠ 0 := by
  rw [csech_def]
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.cosh_pos ζ).ne')

theorem sech_sq_add_tanh_sq (ζ : ℝ) : sech ζ ^ 2 + Real.tanh ζ ^ 2 = 1 := by
  have h := Real.one_sub_tanh_sq ζ
  rw [sech_def, inv_pow, one_div] at *
  linarith

theorem csech_sq_add_ctanh_sq (ζ : ℝ) : csech ζ ^ 2 + ctanh ζ ^ 2 = 1 := by
  have h := sech_sq_add_tanh_sq ζ
  have hc : (sech ζ : ℂ) = csech ζ := by simp [sech_def, csech_def]
  rw [← hc, ctanh_def]
  exact_mod_cast h

theorem csech_sq (ζ : ℝ) : csech ζ ^ 2 = 1 - ctanh ζ ^ 2 :=
  eq_sub_of_add_eq (csech_sq_add_ctanh_sq ζ)

/-- Rational exponential formula for `sech(ζ)` at `d = 1` (`sng:6`). -/
theorem two_mul_exp_div_sq_add_one_eq_sech (ζ : ℝ) :
    2 * Real.exp ζ / (Real.exp (2 * ζ) + 1) = sech ζ := by
  rw [sech_def, Real.cosh_eq]
  have h1 : Real.exp (2 * ζ) = Real.exp ζ * Real.exp ζ := by
    rw [two_mul, Real.exp_add]
  have h2 : Real.exp (-ζ) = (Real.exp ζ)⁻¹ := Real.exp_neg ζ
  have hexp : Real.exp ζ ≠ 0 := Real.exp_ne_zero ζ
  rw [h1, h2]
  field_simp [hexp]

/-- Rational exponential formula for `tanh(ζ)` at `d = 1` (`sng:7`). -/
theorem exp_sq_sub_one_div_add_one_eq_tanh (ζ : ℝ) :
    (Real.exp (2 * ζ) - 1) / (Real.exp (2 * ζ) + 1) = Real.tanh ζ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * ζ) = Real.exp ζ * Real.exp ζ := by
    rw [two_mul, Real.exp_add]
  have h2 : Real.exp (-ζ) = (Real.exp ζ)⁻¹ := Real.exp_neg ζ
  have hexp : Real.exp ζ ≠ 0 := Real.exp_ne_zero ζ
  rw [h1, h2]
  field_simp [hexp]

/-- Explicit phase function `ω(ζ) = 2 arctan(exp(-ζ))` realizing `sin(ω) = sech(ζ)` and
`cos(ω) = tanh(ζ)` (`sng:6`–`sng:7`). -/
@[expose] noncomputable def sgemPhase (ζ : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (-ζ))

theorem sin_sgemPhase (ζ : ℝ) : Real.sin (sgemPhase ζ) = sech ζ := by
  simp only [sgemPhase]
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hy_pos : 0 < 1 + Real.exp (-ζ) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + Real.exp (-ζ) ^ 2) * Real.sqrt (1 + Real.exp (-ζ) ^ 2) =
      1 + Real.exp (-ζ) ^ 2 :=
    Real.mul_self_sqrt hy_pos.le
  have hfrac : 2 * (Real.exp (-ζ) / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) *
      (1 / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) =
      2 * Real.exp (-ζ) / (1 + Real.exp (-ζ) ^ 2) := by
    calc 2 * (Real.exp (-ζ) / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) *
          (1 / Real.sqrt (1 + Real.exp (-ζ) ^ 2))
        = (2 * Real.exp (-ζ)) /
            (Real.sqrt (1 + Real.exp (-ζ) ^ 2) * Real.sqrt (1 + Real.exp (-ζ) ^ 2)) := by ring
      _ = 2 * Real.exp (-ζ) / (1 + Real.exp (-ζ) ^ 2) := by rw [hsq]
  rw [hfrac, sech_def, Real.cosh_eq, Real.exp_neg]
  have hexp : Real.exp ζ ≠ 0 := Real.exp_ne_zero ζ
  field_simp [hexp]

theorem cos_sgemPhase (ζ : ℝ) : Real.cos (sgemPhase ζ) = Real.tanh ζ := by
  simp only [sgemPhase]
  rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan]
  have hy_pos : 0 < 1 + Real.exp (-ζ) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + Real.exp (-ζ) ^ 2) ^ 2 = 1 + Real.exp (-ζ) ^ 2 :=
    Real.sq_sqrt hy_pos.le
  have hfrac : (1 / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) ^ 2 -
      (Real.exp (-ζ) / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) ^ 2 =
      (1 - Real.exp (-ζ) ^ 2) / (1 + Real.exp (-ζ) ^ 2) := by
    calc (1 / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) ^ 2 -
          (Real.exp (-ζ) / Real.sqrt (1 + Real.exp (-ζ) ^ 2)) ^ 2
        = (1 - Real.exp (-ζ) ^ 2) / (Real.sqrt (1 + Real.exp (-ζ) ^ 2) ^ 2) := by ring
      _ = (1 - Real.exp (-ζ) ^ 2) / (1 + Real.exp (-ζ) ^ 2) := by rw [hsq]
  rw [hfrac, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hexp : Real.exp ζ ≠ 0 := Real.exp_ne_zero ζ
  field_simp [hexp]

theorem hasDerivAt_sgemPhase (ζ : ℝ) : HasDerivAt sgemPhase (-Real.sin (sgemPhase ζ)) ζ := by
  have hexp : HasDerivAt (fun z ↦ Real.exp (-z)) (Real.exp (-ζ) * (-1)) ζ :=
    HasDerivAt.comp ζ (Real.hasDerivAt_exp (-ζ)) (hasDerivAt_neg ζ)
  have hatan := HasDerivAt.comp ζ (Real.hasDerivAt_arctan (Real.exp (-ζ))) hexp
  have harc : HasDerivAt sgemPhase
      (2 * ((1 / (1 + Real.exp (-ζ) ^ 2)) * (Real.exp (-ζ) * (-1)))) ζ :=
    hatan.const_mul 2
  convert harc using 1
  rw [sin_sgemPhase, sech_def, Real.cosh_eq, Real.exp_neg]
  have hexp1 : Real.exp ζ ≠ 0 := Real.exp_ne_zero ζ
  field_simp [hexp1]

theorem hasDerivAt_sech (ζ : ℝ) : HasDerivAt sech (-sech ζ * Real.tanh ζ) ζ := by
  have h : HasDerivAt sech (-Real.tanh ζ * (Real.cosh ζ)⁻¹) ζ :=
    Real.hasDerivAt_inv_cosh ζ
  convert h using 1
  simp only [sech_def]
  ring

theorem hasDerivAt_csech (ζ : ℝ) : HasDerivAt csech (-csech ζ * ctanh ζ) ζ := by
  have h : HasDerivAt (fun y ↦ (sech y : ℂ)) ((-sech ζ * Real.tanh ζ : ℝ) : ℂ) ζ :=
    (hasDerivAt_sech ζ).ofReal_comp
  convert h using 1
  · ext y; simp [sech_def, csech_def]
  · simp [sech_def, csech_def, ctanh_def]

theorem hasDerivAt_ctanh (ζ : ℝ) : HasDerivAt ctanh (csech ζ ^ 2) ζ := by
  have h : HasDerivAt ctanh ((1 / Real.cosh ζ ^ 2 : ℝ) : ℂ) ζ :=
    (Real.hasDerivAt_tanh ζ).ofReal_comp
  convert h using 1
  simp [csech_def]

theorem differentiable_csech : Differentiable ℝ csech :=
  fun ζ ↦ (hasDerivAt_csech ζ).differentiableAt

theorem differentiable_ctanh : Differentiable ℝ ctanh :=
  fun ζ ↦ (hasDerivAt_ctanh ζ).differentiableAt

theorem hasDerivAt_ctanh_sq (ζ : ℝ) :
    HasDerivAt (fun z ↦ ctanh z ^ 2) (2 * ctanh ζ * csech ζ ^ 2) ζ := by
  have h := (hasDerivAt_ctanh ζ).pow 2
  convert h using 1
  ring

theorem hasDerivAt_csech_mul_ctanh (ζ : ℝ) :
    HasDerivAt (fun z ↦ csech z * ctanh z) (csech ζ * (1 - 2 * ctanh ζ ^ 2)) ζ := by
  have h : HasDerivAt (fun z ↦ csech z * ctanh z)
      ((-csech ζ * ctanh ζ) * ctanh ζ + csech ζ * csech ζ ^ 2) ζ :=
    (hasDerivAt_csech ζ).mul (hasDerivAt_ctanh ζ)
  convert h using 1
  rw [csech_sq]
  ring

theorem deriv_ctanh_sq :
    deriv (fun z ↦ ctanh z ^ 2) = fun z ↦ 2 * ctanh z * csech z ^ 2 :=
  funext fun ζ ↦ (hasDerivAt_ctanh_sq ζ).deriv

theorem deriv_csech_mul_ctanh :
    deriv (fun z ↦ csech z * ctanh z) = fun z ↦ csech z * (1 - 2 * ctanh z ^ 2) :=
  funext fun ζ ↦ (hasDerivAt_csech_mul_ctanh ζ).deriv

theorem hasDerivAt_deriv_ctanh_sq (ζ : ℝ) :
    HasDerivAt (deriv (fun z ↦ ctanh z ^ 2))
      (2 - 8 * ctanh ζ ^ 2 + 6 * ctanh ζ ^ 4) ζ := by
  rw [deriv_ctanh_sq]
  have h1 : HasDerivAt (fun z ↦ 2 * ctanh z) (2 * csech ζ ^ 2) ζ :=
    (hasDerivAt_ctanh ζ).const_mul 2
  have h2 : HasDerivAt (fun z ↦ csech z ^ 2) (2 * csech ζ ^ 1 * (-csech ζ * ctanh ζ)) ζ :=
    (hasDerivAt_csech ζ).pow 2
  have h : HasDerivAt (fun z ↦ (2 * ctanh z) * csech z ^ 2)
      ((2 * csech ζ ^ 2) * csech ζ ^ 2 +
        (2 * ctanh ζ) * (2 * csech ζ ^ 1 * (-csech ζ * ctanh ζ))) ζ :=
    h1.mul h2
  convert h using 1
  have hsq4 : csech ζ ^ 4 = (1 - ctanh ζ ^ 2) ^ 2 := by
    calc csech ζ ^ 4 = (csech ζ ^ 2) ^ 2 := by ring
      _ = (1 - ctanh ζ ^ 2) ^ 2 := by rw [csech_sq]
  ring_nf
  rw [hsq4, csech_sq]
  ring

theorem hasDerivAt_deriv_csech_mul_ctanh (ζ : ℝ) :
    HasDerivAt (deriv (fun z ↦ csech z * ctanh z))
      (csech ζ * ctanh ζ * (-5 + 6 * ctanh ζ ^ 2)) ζ := by
  rw [deriv_csech_mul_ctanh]
  have h2 : HasDerivAt (fun z ↦ 1 - 2 * ctanh z ^ 2)
      (0 - 2 * (2 * ctanh ζ * csech ζ ^ 2)) ζ :=
    (hasDerivAt_const ζ 1).sub ((hasDerivAt_ctanh_sq ζ).const_mul 2)
  have h : HasDerivAt (fun z ↦ csech z * (1 - 2 * ctanh z ^ 2))
      ((-csech ζ * ctanh ζ) * (1 - 2 * ctanh ζ ^ 2) +
        csech ζ * (0 - 2 * (2 * ctanh ζ * csech ζ ^ 2))) ζ :=
    (hasDerivAt_csech ζ).mul h2
  convert h using 1
  have hsq3 : csech ζ ^ 3 = csech ζ * (1 - ctanh ζ ^ 2) := by
    calc csech ζ ^ 3 = csech ζ * csech ζ ^ 2 := by ring
      _ = csech ζ * (1 - ctanh ζ ^ 2) := by rw [csech_sq]
  ring_nf
  rw [hsq3]
  ring

theorem deriv2_ctanh_sq (ζ : ℝ) :
    deriv (deriv (fun z ↦ ctanh z ^ 2)) ζ = 2 - 8 * ctanh ζ ^ 2 + 6 * ctanh ζ ^ 4 :=
  (hasDerivAt_deriv_ctanh_sq ζ).deriv

theorem deriv2_csech_mul_ctanh (ζ : ℝ) :
    deriv (deriv (fun z ↦ csech z * ctanh z)) ζ =
      csech ζ * ctanh ζ * (-5 + 6 * ctanh ζ ^ 2) :=
  (hasDerivAt_deriv_csech_mul_ctanh ζ).deriv

theorem isFourTimesDiff_ctanh_sq : IsFourTimesDiff (fun ζ ↦ ctanh ζ ^ 2) := by
  rw [isFourTimesDiff_iff]
  have hd1 : Differentiable ℝ (fun ζ ↦ ctanh ζ ^ 2) := differentiable_ctanh.pow 2
  have hd2 : Differentiable ℝ (deriv (fun ζ ↦ ctanh ζ ^ 2)) :=
    fun ζ ↦ (hasDerivAt_deriv_ctanh_sq ζ).differentiableAt
  have hd3_eq : deriv (deriv (fun ζ ↦ ctanh ζ ^ 2)) =
      fun ζ ↦ 2 - 8 * ctanh ζ ^ 2 + 6 * ctanh ζ ^ 4 :=
    funext deriv2_ctanh_sq
  have hd3 : Differentiable ℝ (deriv (deriv (fun ζ ↦ ctanh ζ ^ 2))) := by
    rw [hd3_eq]
    exact ((differentiable_const 2).sub ((differentiable_ctanh.pow 2).const_mul 8)).add
      ((differentiable_ctanh.pow 4).const_mul 6)
  have hd4_eq : deriv (deriv (deriv (fun ζ ↦ ctanh ζ ^ 2))) =
      fun ζ ↦ (-16 * ctanh ζ + 24 * ctanh ζ ^ 3) * csech ζ ^ 2 := by
    rw [hd3_eq]
    ext ζ
    have h := ((hasDerivAt_const ζ 2).sub ((hasDerivAt_ctanh_sq ζ).const_mul 8)).add
      (((hasDerivAt_ctanh ζ).pow 4).const_mul 6)
    convert h.deriv using 1
    ring
  refine ⟨hd1, hd2, hd3, ?_⟩
  rw [hd4_eq]
  exact (((differentiable_ctanh.const_mul (-16)).add
    ((differentiable_ctanh.pow 3).const_mul 24))).mul (differentiable_csech.pow 2)

theorem isFourTimesDiff_csech_mul_ctanh : IsFourTimesDiff (fun ζ ↦ csech ζ * ctanh ζ) := by
  rw [isFourTimesDiff_iff]
  have hd1 : Differentiable ℝ (fun ζ ↦ csech ζ * ctanh ζ) :=
    differentiable_csech.mul differentiable_ctanh
  have hd2 : Differentiable ℝ (deriv (fun ζ ↦ csech ζ * ctanh ζ)) :=
    fun ζ ↦ (hasDerivAt_deriv_csech_mul_ctanh ζ).differentiableAt
  have hd3_eq : deriv (deriv (fun ζ ↦ csech ζ * ctanh ζ)) =
      fun ζ ↦ csech ζ * ctanh ζ * (-5 + 6 * ctanh ζ ^ 2) :=
    funext deriv2_csech_mul_ctanh
  have hd3 : Differentiable ℝ (deriv (deriv (fun ζ ↦ csech ζ * ctanh ζ))) := by
    rw [hd3_eq]
    exact (differentiable_csech.mul differentiable_ctanh).mul
      ((differentiable_const (-5)).add ((differentiable_ctanh.pow 2).const_mul 6))
  have hd4_eq : deriv (deriv (deriv (fun ζ ↦ csech ζ * ctanh ζ))) =
      fun ζ ↦ (csech ζ * (1 - 2 * ctanh ζ ^ 2)) * (-5 + 6 * ctanh ζ ^ 2) +
        (csech ζ * ctanh ζ) * (12 * ctanh ζ * csech ζ ^ 2) := by
    rw [hd3_eq]
    ext ζ
    have h2 : HasDerivAt (fun z ↦ -5 + 6 * ctanh z ^ 2) (12 * ctanh ζ * csech ζ ^ 2) ζ := by
      have h := (hasDerivAt_const ζ (-5)).add ((hasDerivAt_ctanh_sq ζ).const_mul 6)
      convert h using 1
      ring
    exact ((hasDerivAt_csech_mul_ctanh ζ).mul h2).deriv
  refine ⟨hd1, hd2, hd3, ?_⟩
  rw [hd4_eq]
  exact ((differentiable_csech.mul ((differentiable_const 1).sub
      ((differentiable_ctanh.pow 2).const_mul 2))).mul
      ((differentiable_const (-5)).add ((differentiable_ctanh.pow 2).const_mul 6))).add
    ((differentiable_csech.mul differentiable_ctanh).mul
      ((differentiable_ctanh.const_mul 12).mul (differentiable_csech.pow 2)))

/-- General order-`m` hyperbolic SGEM expansion (`sng:9`). -/
noncomputable def sgemAnsatz (m : ℕ) (A0 : ℂ) (A B : ℕ → ℂ) (ζ : ℝ) : ℂ :=
  (∑ i ∈ Finset.Icc 1 m, ctanh ζ ^ (i - 1) * (B i * csech ζ + A i * ctanh ζ)) + A0

/-- General order-`m` trigonometric SGEM expansion (`sng:10`). -/
noncomputable def sgemTrigAnsatz (m : ℕ) (A0 : ℂ) (A B : ℕ → ℂ) (ω : ℂ) : ℂ :=
  (∑ i ∈ Finset.Icc 1 m, Complex.cos ω ^ (i - 1) * (B i * Complex.sin ω + A i * Complex.cos ω)) + A0

/-- Equivalence of the hyperbolic (`sng:9`) and trigonometric (`sng:10`) SGEM expansions when
`sin(ω) = sech(ζ)` and `cos(ω) = tanh(ζ)`. -/
theorem sgemAnsatz_eq_trigAnsatz (m : ℕ) (A0 : ℂ) (A B : ℕ → ℂ) (ζ : ℝ) (ω : ℂ)
    (hsin : Complex.sin ω = csech ζ) (hcos : Complex.cos ω = ctanh ζ) :
    sgemAnsatz m A0 A B ζ = sgemTrigAnsatz m A0 A B ω := by
  simp only [sgemAnsatz, sgemTrigAnsatz, hsin, hcos]

/-- Degree-`m = 2` SGEM travelling-wave profile (`mee:3`):
`U(ζ) = B₁ sech(ζ) + A₁ tanh(ζ) + B₂ tanh(ζ) sech(ζ) + A₂ tanh²(ζ) + A₀`. -/
noncomputable def sgemDegreeTwo (A0 A1 B1 A2 B2 : ℂ) (ζ : ℝ) : ℂ :=
  B1 * csech ζ + A1 * ctanh ζ + B2 * ctanh ζ * csech ζ + A2 * ctanh ζ ^ 2 + A0

/-- Even-odd reduced degree-`2` SGEM profile (`A₁ = B₁ = 0`) used in Cases 1–6:
`U(ζ) = A₀ + A₂ tanh²(ζ) + B₂ sech(ζ) tanh(ζ)`. -/
@[expose] noncomputable def sgemReducedProfile (A0 A2 B2 : ℂ) (ζ : ℝ) : ℂ :=
  A0 + A2 * ctanh ζ ^ 2 + B2 * (csech ζ * ctanh ζ)

theorem sgemReducedProfile_def (A0 A2 B2 : ℂ) (ζ : ℝ) :
    sgemReducedProfile A0 A2 B2 ζ = A0 + A2 * ctanh ζ ^ 2 + B2 * (csech ζ * ctanh ζ) := rfl

theorem sgemDegreeTwo_zero_one (A0 A2 B2 : ℂ) (ζ : ℝ) :
    sgemDegreeTwo A0 0 0 A2 B2 ζ = sgemReducedProfile A0 A2 B2 ζ := by
  simp only [sgemDegreeTwo, sgemReducedProfile]
  ring

private lemma hasDerivAt_sgemReducedProfile (A0 A2 B2 : ℂ) (ζ : ℝ) :
    HasDerivAt (sgemReducedProfile A0 A2 B2)
      (A2 * deriv (fun z ↦ ctanh z ^ 2) ζ + B2 * deriv (fun z ↦ csech z * ctanh z) ζ) ζ := by
  have ha := (isFourTimesDiff_iff _).mp isFourTimesDiff_ctanh_sq
  have hb := (isFourTimesDiff_iff _).mp isFourTimesDiff_csech_mul_ctanh
  have h : HasDerivAt (sgemReducedProfile A0 A2 B2)
      (0 + A2 * deriv (fun z ↦ ctanh z ^ 2) ζ + B2 * deriv (fun z ↦ csech z * ctanh z) ζ) ζ :=
    ((hasDerivAt_const ζ A0).add ((ha.1 ζ).hasDerivAt.const_mul A2)).add
      ((hb.1 ζ).hasDerivAt.const_mul B2)
  convert h using 1
  ring

private lemma deriv_sgemReducedProfile (A0 A2 B2 : ℂ) :
    deriv (sgemReducedProfile A0 A2 B2) =
      fun z ↦ A2 * deriv (fun w ↦ ctanh w ^ 2) z + B2 * deriv (fun w ↦ csech w * ctanh w) z :=
  funext fun ζ ↦ (hasDerivAt_sgemReducedProfile A0 A2 B2 ζ).deriv

theorem isFourTimesDiff_sgemReducedProfile (A0 A2 B2 : ℂ) :
    IsFourTimesDiff (sgemReducedProfile A0 A2 B2) := by
  rw [isFourTimesDiff_iff]
  have ha := (isFourTimesDiff_iff _).mp isFourTimesDiff_ctanh_sq
  have hb := (isFourTimesDiff_iff _).mp isFourTimesDiff_csech_mul_ctanh
  rcases ha with ⟨_, ha2, ha3, ha4⟩
  rcases hb with ⟨_, hb2, hb3, hb4⟩
  have h1 : Differentiable ℝ (sgemReducedProfile A0 A2 B2) :=
    fun ζ ↦ (hasDerivAt_sgemReducedProfile A0 A2 B2 ζ).differentiableAt
  have h2 : Differentiable ℝ (deriv (sgemReducedProfile A0 A2 B2)) := by
    rw [deriv_sgemReducedProfile]
    exact (ha2.const_mul A2).add (hb2.const_mul B2)
  have hd2 : deriv (deriv (sgemReducedProfile A0 A2 B2)) =
      fun ζ ↦ A2 * deriv (deriv (fun z ↦ ctanh z ^ 2)) ζ +
        B2 * deriv (deriv (fun z ↦ csech z * ctanh z)) ζ := by
    rw [deriv_sgemReducedProfile]
    ext ζ
    have h : HasDerivAt
        (fun w ↦ A2 * deriv (fun z ↦ ctanh z ^ 2) w + B2 * deriv (fun z ↦ csech z * ctanh z) w)
        (A2 * deriv (deriv (fun z ↦ ctanh z ^ 2)) ζ +
          B2 * deriv (deriv (fun z ↦ csech z * ctanh z)) ζ) ζ :=
      ((ha2 ζ).hasDerivAt.const_mul A2).add ((hb2 ζ).hasDerivAt.const_mul B2)
    exact h.deriv
  have h3 : Differentiable ℝ (deriv (deriv (sgemReducedProfile A0 A2 B2))) := by
    rw [hd2]
    exact (ha3.const_mul A2).add (hb3.const_mul B2)
  have hd3 : deriv (deriv (deriv (sgemReducedProfile A0 A2 B2))) =
      fun ζ ↦ A2 * deriv (deriv (deriv (fun z ↦ ctanh z ^ 2))) ζ +
        B2 * deriv (deriv (deriv (fun z ↦ csech z * ctanh z))) ζ := by
    rw [hd2]
    ext ζ
    have h : HasDerivAt
        (fun w ↦ A2 * deriv (deriv (fun z ↦ ctanh z ^ 2)) w +
          B2 * deriv (deriv (fun z ↦ csech z * ctanh z)) w)
        (A2 * deriv (deriv (deriv (fun z ↦ ctanh z ^ 2))) ζ +
          B2 * deriv (deriv (deriv (fun z ↦ csech z * ctanh z))) ζ) ζ :=
      ((ha3 ζ).hasDerivAt.const_mul A2).add ((hb3 ζ).hasDerivAt.const_mul B2)
    exact h.deriv
  refine ⟨h1, h2, h3, ?_⟩
  rw [hd3]
  exact (ha4.const_mul A2).add (hb4.const_mul B2)

/-- Explicit second derivative of `sgemReducedProfile A0 A2 B2`. -/
theorem deriv2_sgemReducedProfile (A0 A2 B2 : ℂ) (ζ : ℝ) :
    deriv (deriv (sgemReducedProfile A0 A2 B2)) ζ =
      A2 * (2 - 8 * ctanh ζ ^ 2 + 6 * ctanh ζ ^ 4) +
        B2 * (csech ζ * ctanh ζ * (-5 + 6 * ctanh ζ ^ 2)) := by
  have ha := (isFourTimesDiff_iff _).mp isFourTimesDiff_ctanh_sq
  have hb := (isFourTimesDiff_iff _).mp isFourTimesDiff_csech_mul_ctanh
  rw [deriv_sgemReducedProfile]
  have h : HasDerivAt
      (fun w ↦ A2 * deriv (fun z ↦ ctanh z ^ 2) w + B2 * deriv (fun z ↦ csech z * ctanh z) w)
      (A2 * deriv (deriv (fun z ↦ ctanh z ^ 2)) ζ +
        B2 * deriv (deriv (fun z ↦ csech z * ctanh z)) ζ) ζ :=
    ((ha.2.1 ζ).hasDerivAt.const_mul A2).add ((hb.2.1 ζ).hasDerivAt.const_mul B2)
  rw [h.deriv, deriv2_ctanh_sq, deriv2_csech_mul_ctanh]

/-- The five polynomial coefficient balance equations obtained by collecting powers of
`tanh(ζ)` and `sech(ζ) tanh(ζ)` in the NODE (`mee:2`) for `sgemReducedProfile A0 A2 B2`. -/
@[expose] def sgemBalanceHold (c0 p k μ A0 A2 B2 : ℂ) : Prop :=
  (4 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A0 + c0 ^ 2 * A0 ^ 2 = 0) ∧
  (-16 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A2 +
    c0 ^ 2 * (2 * A0 * A2 + B2 ^ 2) = 0) ∧
  (12 * p * k ^ 2 * μ ^ 2 * A2 + c0 ^ 2 * (A2 ^ 2 - B2 ^ 2) = 0) ∧
  (-10 * p * k ^ 2 * μ ^ 2 * B2 - 2 * (k ^ 2 - c0 ^ 2) * B2 + 2 * c0 ^ 2 * A0 * B2 = 0) ∧
  (12 * p * k ^ 2 * μ ^ 2 * B2 + 2 * c0 ^ 2 * A2 * B2 = 0)

/-- Polynomial decomposition of the NODE residual applied to `sgemReducedProfile A0 A2 B2`. -/
theorem meeNodeResidual_sgemReducedProfile (c0 p k μ A0 A2 B2 : ℂ) (ζ : ℝ) :
    meeNodeResidual c0 p k μ (sgemReducedProfile A0 A2 B2) ζ =
      (4 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A0 + c0 ^ 2 * A0 ^ 2) +
      (-16 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A2 +
        c0 ^ 2 * (2 * A0 * A2 + B2 ^ 2)) * ctanh ζ ^ 2 +
      (12 * p * k ^ 2 * μ ^ 2 * A2 + c0 ^ 2 * (A2 ^ 2 - B2 ^ 2)) * ctanh ζ ^ 4 +
      (-10 * p * k ^ 2 * μ ^ 2 * B2 - 2 * (k ^ 2 - c0 ^ 2) * B2 +
        2 * c0 ^ 2 * A0 * B2) * (csech ζ * ctanh ζ) +
      (12 * p * k ^ 2 * μ ^ 2 * B2 + 2 * c0 ^ 2 * A2 * B2) * (csech ζ * ctanh ζ ^ 3) := by
  rw [meeNodeResidual_def, deriv2_sgemReducedProfile]
  simp only [sgemReducedProfile]
  have hsq := csech_sq ζ
  linear_combination (c0 ^ 2 * B2 ^ 2 * ctanh ζ ^ 2) * hsq

/-- Sufficiency of the SGEM polynomial balance system for solving the NODE (`mee:2`). -/
theorem isMeeNodeSolution_of_sgemBalanceHold {c0 p k μ A0 A2 B2 : ℂ}
    (hbal : sgemBalanceHold c0 p k μ A0 A2 B2) :
    IsMeeNodeSolution c0 p k μ (sgemReducedProfile A0 A2 B2) := by
  rw [isMeeNodeSolution_iff]
  rcases hbal with ⟨h0, h2, h4, h1, h3⟩
  intro ζ
  rw [meeNodeResidual_sgemReducedProfile, h0, h2, h4, h1, h3]
  ring

private lemma ctanh_neg (ζ : ℝ) : ctanh (-ζ) = -ctanh ζ := by
  simp [ctanh_def, Real.tanh_neg]

private lemma csech_neg (ζ : ℝ) : csech (-ζ) = csech ζ := by
  simp [csech_def, Real.cosh_neg]

private lemma ctanh_ne_zero_of_ne_zero {ζ : ℝ} (hζ : ζ ≠ 0) : ctanh ζ ≠ 0 := by
  rw [ctanh_def]
  intro h
  have ht : Real.tanh ζ = 0 := Complex.ofReal_eq_zero.mp h
  have h0 : Real.tanh ζ = Real.tanh 0 := by rw [ht, Real.tanh_zero]
  exact hζ (Real.tanh_injective h0)

private lemma ctanh_sq_ne_ctanh_sq {ζ₁ ζ₂ : ℝ} (h1 : 0 < ζ₁) (h2 : 0 < ζ₂) (hne : ζ₁ ≠ ζ₂) :
    ctanh ζ₁ ^ 2 ≠ ctanh ζ₂ ^ 2 := by
  rw [ctanh_def, ctanh_def]
  intro h
  have hr : Real.tanh ζ₁ ^ 2 = Real.tanh ζ₂ ^ 2 := by exact_mod_cast h
  have hpos1 : 0 ≤ Real.tanh ζ₁ := Real.tanh_nonneg h1.le
  have hpos2 : 0 ≤ Real.tanh ζ₂ := Real.tanh_nonneg h2.le
  have heq : Real.tanh ζ₁ = Real.tanh ζ₂ := by
    nlinarith [sq_nonneg (Real.tanh ζ₁ - Real.tanh ζ₂)]
  exact hne (Real.tanh_injective heq)

/-- Necessity of the SGEM polynomial balance system: if `sgemReducedProfile A0 A2 B2` solves
the NODE (`mee:2`) everywhere on `ℝ`, all five coefficient equations hold. -/
theorem sgemBalanceHold_of_isMeeNodeSolution {c0 p k μ A0 A2 B2 : ℂ}
    (hnode : IsMeeNodeSolution c0 p k μ (sgemReducedProfile A0 A2 B2)) :
    sgemBalanceHold c0 p k μ A0 A2 B2 := by
  rw [isMeeNodeSolution_iff] at hnode
  set C0 := 4 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A0 + c0 ^ 2 * A0 ^ 2
  set C2 := -16 * p * k ^ 2 * μ ^ 2 * A2 - 2 * (k ^ 2 - c0 ^ 2) * A2 +
    c0 ^ 2 * (2 * A0 * A2 + B2 ^ 2)
  set C4 := 12 * p * k ^ 2 * μ ^ 2 * A2 + c0 ^ 2 * (A2 ^ 2 - B2 ^ 2)
  set D1 := -10 * p * k ^ 2 * μ ^ 2 * B2 - 2 * (k ^ 2 - c0 ^ 2) * B2 + 2 * c0 ^ 2 * A0 * B2
  set D3 := 12 * p * k ^ 2 * μ ^ 2 * B2 + 2 * c0 ^ 2 * A2 * B2
  have hres : ∀ ζ : ℝ,
      C0 + C2 * ctanh ζ ^ 2 + C4 * ctanh ζ ^ 4 +
        D1 * (csech ζ * ctanh ζ) + D3 * (csech ζ * ctanh ζ ^ 3) = 0 := by
    intro ζ
    have h := hnode ζ
    rwa [meeNodeResidual_sgemReducedProfile] at h
  have hC0 : C0 = 0 := by
    have h0 := hres 0
    have ht0 : ctanh 0 = 0 := by simp [ctanh_def]
    rw [ht0] at h0
    simpa using h0
  have heven : ∀ ζ : ℝ, C2 * ctanh ζ ^ 2 + C4 * ctanh ζ ^ 4 = 0 := by
    intro ζ
    have hp := hres ζ
    have hm := hres (-ζ)
    rw [ctanh_neg, csech_neg, hC0] at hm
    rw [hC0] at hp
    linear_combination (1 / 2 : ℂ) * hp + (1 / 2 : ℂ) * hm
  have hodd : ∀ ζ : ℝ, D1 * (csech ζ * ctanh ζ) + D3 * (csech ζ * ctanh ζ ^ 3) = 0 := by
    intro ζ
    have hp := hres ζ
    have hm := hres (-ζ)
    rw [ctanh_neg, csech_neg, hC0] at hm
    rw [hC0] at hp
    linear_combination (1 / 2 : ℂ) * hp - (1 / 2 : ℂ) * hm
  have hC24 : ∀ ζ : ℝ, ζ ≠ 0 → C2 + C4 * ctanh ζ ^ 2 = 0 := by
    intro ζ hζ
    have h := heven ζ
    have hfac : ctanh ζ ^ 2 * (C2 + C4 * ctanh ζ ^ 2) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (ctanh_ne_zero_of_ne_zero hζ))
  have h1 := hC24 1 one_ne_zero
  have h2 := hC24 2 two_ne_zero
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have hdiff : ctanh 1 ^ 2 - ctanh 2 ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (ctanh_sq_ne_ctanh_sq zero_lt_one zero_lt_two h12)
  have hC4 : C4 = 0 := by
    have hsub : C4 * (ctanh 1 ^ 2 - ctanh 2 ^ 2) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp hsub).resolve_right hdiff
  have hC2 : C2 = 0 := by linear_combination h1 - ctanh 1 ^ 2 * hC4
  have hD13 : ∀ ζ : ℝ, ζ ≠ 0 → D1 + D3 * ctanh ζ ^ 2 = 0 := by
    intro ζ hζ
    have h := hodd ζ
    have hfac : (csech ζ * ctanh ζ) * (D1 + D3 * ctanh ζ ^ 2) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (csech_ne_zero ζ) (ctanh_ne_zero_of_ne_zero hζ))
  have hd1 := hD13 1 one_ne_zero
  have hd2 := hD13 2 two_ne_zero
  have hD3 : D3 = 0 := by
    have hsub : D3 * (ctanh 1 ^ 2 - ctanh 2 ^ 2) = 0 := by linear_combination hd1 - hd2
    exact (mul_eq_zero.mp hsub).resolve_right hdiff
  have hD1 : D1 = 0 := by linear_combination hd1 - ctanh 1 ^ 2 * hD3
  exact ⟨hC0, hC2, hC4, hD1, hD3⟩

/-- Complete equivalence between solving the travelling-wave NODE (`mee:2`) with a reduced
degree-2 SGEM profile and satisfying the five polynomial balance equations. -/
theorem isMeeNodeSolution_sgemReducedProfile_iff (c0 p k μ A0 A2 B2 : ℂ) :
    IsMeeNodeSolution c0 p k μ (sgemReducedProfile A0 A2 B2) ↔
      sgemBalanceHold c0 p k μ A0 A2 B2 :=
  ⟨sgemBalanceHold_of_isMeeNodeSolution, isMeeNodeSolution_of_sgemBalanceHold⟩

end

end Papers.arxiv_1707_05686
