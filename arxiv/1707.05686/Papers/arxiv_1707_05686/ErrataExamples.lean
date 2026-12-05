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
public import Papers.arxiv_1707_05686.SineGordonMethod

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Statement Discrepancies in `arXiv:1707.05686v1`

This module contains compiling counterexamples on genuine carriers demonstrating that five
printed coefficient/sign formulas in `MEEequation.tex` fail
their claimed ODE identities at concrete non-degenerate parameter values.

## Main declarations

- `erratum_sng5_sng7_sign_discrepancy`: no real function `ω` simultaneously satisfies
  `ω'(ζ) = +sin(ω(ζ))` (2.5) and `cos(ω(ζ)) = tanh(ζ)` (2.7) at `ζ = 0`.
- `erratum_case1_A0_counterexample`: `Case-1`'s printed `A₀ = 4 (c₀² - k²) / c₀²` produces a
  nonzero NODE residual (`432 ≠ 0`) at `k = 2, c₀ = 1, μ = 3, ζ = 0`.
- `erratum_eq_mee5_denominator_counterexample`: Eq. (3.5)'s printed denominator `p² μ² - 1`
  produces a nonzero NODE residual at `k = 2, p = 1, μ = 3, ζ = 1`.
- `erratum_case3_eq_mee6_counterexample`: `Case-3` / Eq. (3.6)'s printed parameters and
  unscaled coefficients produce a nonzero NODE residual (`-117 ≠ 0`) at
  `k = 2, c₀ = 1, p = 1, ζ = 0`.
- `erratum_case4_eq_mee7_counterexample`: `Case-4` / Eq. (3.7)'s printed `A₀ = (c₀² - k²) / c₀²`
  produces a nonzero NODE residual (`54 ≠ 0`) at `k = 2, c₀ = 1, μ = 3, ζ = 0`.

## Source correspondence

- `MEEequation.tex` (`arXiv:1707.05686v1`), Section 2,
  Eqs. (2.5)–(2.7), and Section 3, `Case-1`–`Case-4`, Eqs. (3.5)–(3.7).
-/

namespace Papers.arxiv_1707_05686

public section

/-- Counterexample for Eqs. (2.5) and (2.7): no real differentiable function `ω` can
satisfy `ω'(0) = sin(ω(0))` and `cos(ω(ζ)) = tanh(ζ)` simultaneously, since differentiating
`cos(ω(ζ)) = tanh(ζ)` at `ζ = 0` yields `-(sin(ω(0)))² = 1`. -/
theorem erratum_sng5_sng7_sign_discrepancy (ω : ℝ → ℝ)
    (hode : HasDerivAt ω (Real.sin (ω 0)) 0)
    (hcos : ∀ ζ : ℝ, Real.cos (ω ζ) = Real.tanh ζ) : False := by
  have h1 : HasDerivAt (fun ζ ↦ Real.cos (ω ζ)) (-Real.sin (ω 0) * Real.sin (ω 0)) 0 :=
    HasDerivAt.comp 0 (Real.hasDerivAt_cos (ω 0)) hode
  have h2 : HasDerivAt Real.tanh 1 0 := by
    simpa using Real.hasDerivAt_tanh 0
  have heq : (fun ζ ↦ Real.cos (ω ζ)) = Real.tanh := funext hcos
  rw [heq] at h1
  have huniq : (-Real.sin (ω 0) * Real.sin (ω 0)) = 1 := h1.unique h2
  nlinarith [sq_nonneg (Real.sin (ω 0))]

/-- Counterexample for `Case-1`: with `k = 2, c₀ = 1, μ = 3, p = (k² - c₀²) / (k² μ²) = 1 / 12`,
the printed `A₀ = 4 (c₀² - k²) / c₀² = -12` yields NODE residual `432 ≠ 0` at `ζ = 0`. -/
theorem erratum_case1_A0_counterexample :
    meeNodeResidual 1 (1 / 12) 2 3 (sgemReducedProfile (-12) 18 (18 * Complex.I)) 0 ≠ 0 := by
  rw [meeNodeResidual_sgemReducedProfile]
  have ht0 : ctanh 0 = 0 := by simp [ctanh_def]
  rw [ht0]
  norm_num

/-- Counterexample for Eq. (3.5): with `k = 2, p = 1, μ = 3, c₀ = -2 √10`, Eq. (3.5)'s
printed denominator `p² μ² - 1 = 8` gives `B₂ = 54 i`, yielding a nonzero NODE residual at
`ζ = 1`. -/
theorem erratum_eq_mee5_denominator_counterexample :
    meeNodeResidual (-2 * Real.sqrt 10) 1 2 3
      (sgemReducedProfile (18 / 5) (-27 / 5) (54 * Complex.I)) 1 ≠ 0 := by
  rw [meeNodeResidual_sgemReducedProfile]
  have hc0 : (-2 * (Real.sqrt 10 : ℂ)) ^ 2 = 40 := by
    have hsq : (Real.sqrt 10 : ℂ) ^ 2 = 10 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    linear_combination 4 * hsq
  rw [hc0]
  have hI2 : (54 * Complex.I) ^ 2 = (-2916 : ℂ) := by
    calc (54 * Complex.I) ^ 2 = 2916 * Complex.I ^ 2 := by ring
      _ = -2916 := by rw [Complex.I_sq]; ring
  rw [hI2]
  have ht1 : Real.tanh 1 ≠ 0 := by
    intro h
    have h0 : Real.tanh 1 = Real.tanh 0 := by rw [h, Real.tanh_zero]
    exact one_ne_zero (Real.tanh_injective h0)
  intro hzero
  simp only [ctanh_def, csech_def] at hzero
  have hre := congrArg Complex.re hzero
  norm_num at hre
  have h1c : Complex.tanh 1 = ((Real.tanh 1 : ℝ) : ℂ) := by
    simp
  rw [h1c, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hre
  have hpos : 0 < Real.tanh 1 ^ 2 := sq_pos_of_ne_zero ht1
  have hlt : Real.tanh 1 ^ 2 < 1 := Real.tanh_sq_lt_one 1
  nlinarith

/-- Counterexample for `Case-3` / Eq. (3.6): with `k = 2, c₀ = 1, p = 1`, the printed
`μ = -(1 / (k √p)) (k² - c₀²) = -3 / 2` and unscaled coefficients `A₀ = 3, A₂ = -3, B₂ = 3 i`
yield NODE residual `-117 ≠ 0` at `ζ = 0`. -/
theorem erratum_case3_eq_mee6_counterexample :
    meeNodeResidual 1 1 2 (-3 / 2) (sgemReducedProfile 3 (-3) (3 * Complex.I)) 0 ≠ 0 := by
  rw [meeNodeResidual_sgemReducedProfile]
  have ht0 : ctanh 0 = 0 := by simp [ctanh_def]
  rw [ht0]
  norm_num

/-- Counterexample for `Case-4` / Eq. (3.7): with `k = 2, c₀ = 1, μ = 3, p = 1 / 48`, the
printed `A₀ = (c₀² - k²) / c₀² = -3`, `A₂ = 9`, `B₂ = 0` yield NODE residual `54 ≠ 0` at
`ζ = 0`. -/
theorem erratum_case4_eq_mee7_counterexample :
    meeNodeResidual 1 (1 / 48) 2 3 (sgemReducedProfile (-3) 9 0) 0 ≠ 0 := by
  rw [meeNodeResidual_sgemReducedProfile]
  have ht0 : ctanh 0 = 0 := by simp [ctanh_def]
  rw [ht0]
  norm_num

end

end Papers.arxiv_1707_05686
