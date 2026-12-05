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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Analytical Travelling-Wave Solutions for the MEE Circular Rod

This module formalizes the six analytical travelling-wave solution families (`Case-1` through
`Case-6`, Eqs. (`mee:4`)–(`mee:9`)) derived in Section 3 of `arXiv:1707.05686v1`, together
with their structural properties discussed in Section 4:
1. `profile1` / `wave1` (`Case-1`, Eq. (`mee:4`)): complex hyperbolic solitary wave.
2. `profile2` / `wave2` (`Case-2`, Eq. (`mee:5`)): complex hyperbolic solitary wave.
3. `profile3` / `wave3` (`Case-3`, Eq. (`mee:6`)): complex hyperbolic solitary wave.
4. `profile4` / `wave4` / `wave4Real` (`Case-4`, Eq. (`mee:7`)): bright `sech²` soliton.
5. `profile5` / `wave5` / `wave5Real` (`Case-5`, Eq. (`mee:8`)): dark/bright `tanh²` soliton.
6. `profile6` / `wave6` (`Case-6`, Eq. (`mee:9`)): periodic singular `tan²` wave.

## Main declarations

- `wave1`, `wave1_isMeeWaveSolution`: Case-1 complex hyperbolic travelling wave.
- `wave2`, `wave2_isMeeWaveSolution`: Case-2 complex hyperbolic travelling wave.
- `wave3`, `wave3_isMeeWaveSolution`: Case-3 complex hyperbolic travelling wave.
- `wave4`, `wave4Real`, `wave4_isMeeWaveSolution`, `wave4Real_isMeeWaveRealSolution`: Case-4
  bright solitary wave.
- `wave5`, `wave5Real`, `wave5_isMeeWaveSolution`, `wave5Real_isMeeWaveRealSolution`: Case-5
  hyperbolic tangent travelling wave.
- `wave6`, `profile6_node_residual_eq_zero`, `wave6_pde_residual_eq_zero`: Case-6 singular
  periodic tangent wave away from its pole locus.
- `wave1_re`, `wave1_im`, `profile6_periodic`: Section 4 real/imaginary decomposition and
  periodicity properties.

## Source correspondence

- `MEEequation.tex` (`arXiv:1707.05686v1`), Section 3,
  `Case-1`–`Case-6`, Eqs. (`mee:4`)–(`mee:9`), and Section 4.

## Formalization Notes

- `Case-1` prints `A₀ = 4 (c₀² - k²) / c₀²` whereas Eq. (`mee:4`) uses `6 (k² - c₀²) / c₀²`;
  Eq. (`mee:4`) is formalized directly as `wave1`.
- Eq. (`mee:5`) prints denominator `p² μ² - 1` instead of `Case-2`'s `p² μ⁴ - 1`; `wave2` uses
  the reduced `Case-2` coefficient `6 p μ² / (1 + p μ²) i`.
- `Case-3` / Eq. (`mee:6`) omit `√` in `μ` and a factor of `6` in Eq. (`mee:6`); `wave3` uses
  the exact NODE parameters `p k² μ² = c₀² - k²` and factor `6`.
- `Case-4` / Eq. (`mee:7`) print `A₀ = (c₀² - k²) / c₀²` instead of `3 (k² - c₀²) / c₀²`;
  `wave4` uses the exact bright-soliton amplitude `3 (k² - c₀²) / c₀²`.
- `Case-6` prints `(k² - c₀²)` instead of `√(k² - c₀²)` in `μ`, while Eq. (`mee:9`) restores
  `√(k² - c₀²)`; `wave6` formalizes Eq. (`mee:9`) verbatim.
-/

namespace Papers.arxiv_1707_05686

public section

/-! ### Case 1 (Eq. `mee:4`) -/

/-- Travelling-wave profile for Case 1 / Eq. (`mee:4`):
`U₁(ζ) = ((k² - c₀²) / c₀²) (6 + 6 i sech(ζ) tanh(ζ) - 6 tanh²(ζ))`. -/
noncomputable def profile1 (c0 : ℂ) (k : ℝ) (ζ : ℝ) : ℂ :=
  (((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2) *
    (6 + 6 * Complex.I * (csech ζ * ctanh ζ) - 6 * ctanh ζ ^ 2)

/-- Travelling-wave solution `u₁(x, t) = U₁(μ (x - k t))` for Case 1 / Eq. (`mee:4`). -/
noncomputable def wave1 (c0 : ℂ) (k μ : ℝ) (x t : ℝ) : ℂ :=
  travellingWave μ k (profile1 c0 k) x t

theorem profile1_eq_sgemReducedProfile (c0 : ℂ) (k : ℝ) :
    profile1 c0 k =
      sgemReducedProfile
        (6 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2)
        (-6 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2)
        (6 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2 * Complex.I) := by
  ext ζ
  simp only [profile1, sgemReducedProfile_def]
  ring

theorem profile1_isMeeNodeSolution {c0 : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hk : (k : ℂ) ≠ 0) (hμ : (μ : ℂ) ≠ 0) :
    IsMeeNodeSolution c0 (((k : ℂ) ^ 2 - c0 ^ 2) / ((k : ℂ) ^ 2 * (μ : ℂ) ^ 2))
      (k : ℂ) (μ : ℂ) (profile1 c0 k) := by
  rw [profile1_eq_sgemReducedProfile]
  apply isMeeNodeSolution_of_sgemBalanceHold
  have hden : (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hk) (pow_ne_zero 2 hμ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hc0, hden]; ring
  · field_simp [hc0, hden]; rw [Complex.I_sq]; ring
  · field_simp [hc0, hden]; rw [Complex.I_sq]; ring
  · field_simp [hc0, hden]; ring
  · field_simp [hc0, hden]; ring

theorem wave1_isMeeWaveSolution {c0 : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hk : (k : ℂ) ≠ 0) (hμ : (μ : ℂ) ≠ 0) :
    IsMeeWaveSolution c0 (((k : ℂ) ^ 2 - c0 ^ 2) / ((k : ℂ) ^ 2 * (μ : ℂ) ^ 2))
      (wave1 c0 k μ) := by
  unfold wave1
  apply isMeeWaveSolution_of_isMeeNodeSolution
  · rw [profile1_eq_sgemReducedProfile]
    exact isFourTimesDiff_sgemReducedProfile _ _ _
  · exact profile1_isMeeNodeSolution hc0 hk hμ

/-! ### Case 2 (Eq. `mee:5`) -/

/-- Algebraic simplification of `Case-2`'s `B₂` coefficient:
`6 p μ² (p μ² - 1) / (p² μ⁴ - 1) = 6 p μ² / (1 + p μ²)`. -/
theorem case2_coeff_simplify {p : ℂ} {μ : ℝ}
    (h1 : 1 + p * (μ : ℂ) ^ 2 ≠ 0) (h2 : p * (μ : ℂ) ^ 2 - 1 ≠ 0) :
    6 * p * (μ : ℂ) ^ 2 * (p * (μ : ℂ) ^ 2 - 1) / (p ^ 2 * (μ : ℂ) ^ 4 - 1) =
      6 * p * (μ : ℂ) ^ 2 / (1 + p * (μ : ℂ) ^ 2) := by
  have hfac : p ^ 2 * (μ : ℂ) ^ 4 - 1 = (1 + p * (μ : ℂ) ^ 2) * (p * (μ : ℂ) ^ 2 - 1) := by
    ring
  rw [hfac]
  field_simp [h1, h2]

/-- Travelling-wave profile for Case 2 / Eq. (`mee:5`):
`U₂(ζ) = (1 - 1 / (1 + p μ²)) (4 - 6 tanh²(ζ)) + (6 p μ² / (1 + p μ²)) i sech(ζ) tanh(ζ)`. -/
noncomputable def profile2 (p : ℂ) (μ : ℝ) (ζ : ℝ) : ℂ :=
  (1 - 1 / (1 + p * (μ : ℂ) ^ 2)) * (4 - 6 * ctanh ζ ^ 2) +
    (6 * p * (μ : ℂ) ^ 2 / (1 + p * (μ : ℂ) ^ 2)) * Complex.I * (csech ζ * ctanh ζ)

/-- Travelling-wave solution `u₂(x, t) = U₂(μ (x - k t))` for Case 2 / Eq. (`mee:5`). -/
noncomputable def wave2 (p : ℂ) (μ k : ℝ) (x t : ℝ) : ℂ :=
  travellingWave μ k (profile2 p μ) x t

theorem profile2_eq_sgemReducedProfile (p : ℂ) (μ : ℝ) :
    profile2 p μ =
      sgemReducedProfile
        (4 * (1 - 1 / (1 + p * (μ : ℂ) ^ 2)))
        (6 * (1 / (1 + p * (μ : ℂ) ^ 2) - 1))
        ((6 * p * (μ : ℂ) ^ 2 / (1 + p * (μ : ℂ) ^ 2)) * Complex.I) := by
  ext ζ
  simp only [profile2, sgemReducedProfile_def]
  ring

theorem profile2_isMeeNodeSolution {c0 p : ℂ} {k μ : ℝ}
    (hp : 1 + p * (μ : ℂ) ^ 2 ≠ 0)
    (hc0 : c0 ^ 2 = (k : ℂ) ^ 2 * (1 + p * (μ : ℂ) ^ 2)) :
    IsMeeNodeSolution c0 p (k : ℂ) (μ : ℂ) (profile2 p μ) := by
  rw [profile2_eq_sgemReducedProfile]
  apply isMeeNodeSolution_of_sgemBalanceHold
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; field_simp [hp]; ring
  · rw [hc0]; field_simp [hp]; rw [Complex.I_sq]; ring
  · rw [hc0]; field_simp [hp]; rw [Complex.I_sq]; ring
  · rw [hc0]; field_simp [hp]; ring
  · rw [hc0]; field_simp [hp]; ring

theorem wave2_isMeeWaveSolution {c0 p : ℂ} {k μ : ℝ}
    (hp : 1 + p * (μ : ℂ) ^ 2 ≠ 0)
    (hc0 : c0 ^ 2 = (k : ℂ) ^ 2 * (1 + p * (μ : ℂ) ^ 2)) :
    IsMeeWaveSolution c0 p (wave2 p μ k) := by
  unfold wave2
  apply isMeeWaveSolution_of_isMeeNodeSolution
  · rw [profile2_eq_sgemReducedProfile]
    exact isFourTimesDiff_sgemReducedProfile _ _ _
  · exact profile2_isMeeNodeSolution hp hc0

/-! ### Case 3 (Eq. `mee:6`) -/

/-- Travelling-wave profile for Case 3 / Eq. (`mee:6`):
`U₃(ζ) = ((c₀² - k²) / c₀²) (4 - 6 i sech(ζ) tanh(ζ) - 6 tanh²(ζ))`. -/
noncomputable def profile3 (c0 : ℂ) (k : ℝ) (ζ : ℝ) : ℂ :=
  ((c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) *
    (4 - 6 * Complex.I * (csech ζ * ctanh ζ) - 6 * ctanh ζ ^ 2)

/-- Travelling-wave solution `u₃(x, t) = U₃(μ (x - k t))` for Case 3 / Eq. (`mee:6`). -/
noncomputable def wave3 (c0 : ℂ) (k μ : ℝ) (x t : ℝ) : ℂ :=
  travellingWave μ k (profile3 c0 k) x t

theorem profile3_eq_sgemReducedProfile (c0 : ℂ) (k : ℝ) :
    profile3 c0 k =
      sgemReducedProfile
        (4 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2)
        (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2)
        (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) := by
  ext ζ
  simp only [profile3, sgemReducedProfile_def]
  ring

theorem profile3_isMeeNodeSolution {c0 p : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hdisp : p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 = c0 ^ 2 - (k : ℂ) ^ 2) :
    IsMeeNodeSolution c0 p (k : ℂ) (μ : ℂ) (profile3 c0 k) := by
  rw [profile3_eq_sgemReducedProfile]
  apply isMeeNodeSolution_of_sgemBalanceHold
  have h1 : 4 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) =
      4 * (c0 ^ 2 - (k : ℂ) ^ 2) * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) := by
    linear_combination (-24 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) * hdisp
  have h2 : -16 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) =
      -16 * (c0 ^ 2 - (k : ℂ) ^ 2) * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) := by
    linear_combination (96 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) * hdisp
  have h3 : 12 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) =
      12 * (c0 ^ 2 - (k : ℂ) ^ 2) * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) := by
    linear_combination (-72 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2) * hdisp
  have h4 : -10 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 *
      (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) =
      -10 * (c0 ^ 2 - (k : ℂ) ^ 2) * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) := by
    linear_combination (60 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) * hdisp
  have h5 : 12 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 *
      (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) =
      12 * (c0 ^ 2 - (k : ℂ) ^ 2) * (-6 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) := by
    linear_combination (-72 * (c0 ^ 2 - (k : ℂ) ^ 2) / c0 ^ 2 * Complex.I) * hdisp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; field_simp [hc0]; ring
  · rw [h2]; field_simp [hc0]; rw [Complex.I_sq]; ring
  · rw [h3]; field_simp [hc0]; rw [Complex.I_sq]; ring
  · rw [h4]; field_simp [hc0]; ring
  · rw [h5]; field_simp [hc0]; ring

theorem wave3_isMeeWaveSolution {c0 p : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hdisp : p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 = c0 ^ 2 - (k : ℂ) ^ 2) :
    IsMeeWaveSolution c0 p (wave3 c0 k μ) := by
  unfold wave3
  apply isMeeWaveSolution_of_isMeeNodeSolution
  · rw [profile3_eq_sgemReducedProfile]
    exact isFourTimesDiff_sgemReducedProfile _ _ _
  · exact profile3_isMeeNodeSolution hc0 hdisp

/-! ### Case 4 (Eq. `mee:7`) -/

/-- Travelling-wave profile for Case 4 / Eq. (`mee:7`) (bright soliton):
`U₄(ζ) = (3 (k² - c₀²) / c₀²) (1 - tanh²(ζ))`. -/
noncomputable def profile4 (c0 : ℂ) (k : ℝ) (ζ : ℝ) : ℂ :=
  (3 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2) * (1 - ctanh ζ ^ 2)

/-- Real-valued bright-soliton profile `U₄(ζ) = (3 (k² - c₀²) / c₀²) sech²(ζ)`. -/
noncomputable def profile4Real (c0 k : ℝ) (ζ : ℝ) : ℝ :=
  (3 * (k ^ 2 - c0 ^ 2) / c0 ^ 2) * sech ζ ^ 2

/-- Complex travelling-wave solution `u₄(x, t) = U₄(μ (x - k t))` for Case 4 / Eq. (`mee:7`). -/
noncomputable def wave4 (c0 : ℂ) (k μ : ℝ) (x t : ℝ) : ℂ :=
  travellingWave μ k (profile4 c0 k) x t

/-- Real travelling-wave bright soliton `u₄(x, t) = U₄(μ (x - k t))`. -/
noncomputable def wave4Real (c0 k μ : ℝ) (x t : ℝ) : ℝ :=
  travellingWave μ k (profile4Real c0 k) x t

theorem profile4_eq_sgemReducedProfile (c0 : ℂ) (k : ℝ) :
    profile4 c0 k =
      sgemReducedProfile
        (3 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2)
        (-3 * ((k : ℂ) ^ 2 - c0 ^ 2) / c0 ^ 2)
        0 := by
  ext ζ
  simp only [profile4, sgemReducedProfile_def]
  ring

theorem profile4_isMeeNodeSolution {c0 : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hk : (k : ℂ) ≠ 0) (hμ : (μ : ℂ) ≠ 0) :
    IsMeeNodeSolution c0 (((k : ℂ) ^ 2 - c0 ^ 2) / (4 * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2))
      (k : ℂ) (μ : ℂ) (profile4 c0 k) := by
  rw [profile4_eq_sgemReducedProfile]
  apply isMeeNodeSolution_of_sgemBalanceHold
  have hden : 4 * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hk)) (pow_ne_zero 2 hμ)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hc0, hden]; ring
  · field_simp [hc0, hden]; ring
  · field_simp [hc0, hden]; ring
  · ring
  · ring

theorem wave4_isMeeWaveSolution {c0 : ℂ} {k μ : ℝ}
    (hc0 : c0 ≠ 0) (hk : (k : ℂ) ≠ 0) (hμ : (μ : ℂ) ≠ 0) :
    IsMeeWaveSolution c0 (((k : ℂ) ^ 2 - c0 ^ 2) / (4 * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2))
      (wave4 c0 k μ) := by
  unfold wave4
  apply isMeeWaveSolution_of_isMeeNodeSolution
  · rw [profile4_eq_sgemReducedProfile]
    exact isFourTimesDiff_sgemReducedProfile _ _ _
  · exact profile4_isMeeNodeSolution hc0 hk hμ

theorem wave4Real_isMeeWaveRealSolution {c0 k μ : ℝ}
    (hc0 : c0 ≠ 0) (hk : k ≠ 0) (hμ : μ ≠ 0) :
    IsMeeWaveRealSolution c0 ((k ^ 2 - c0 ^ 2) / (4 * k ^ 2 * μ ^ 2))
      (wave4Real c0 k μ) := by
  apply isMeeWaveRealSolution_of_complex
  have hc0' : (c0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  have h := wave4_isMeeWaveSolution hc0' hk' hμ'
  have hp : (((k : ℂ) ^ 2 - (c0 : ℂ) ^ 2) / (4 * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2)) =
      (((k ^ 2 - c0 ^ 2) / (4 * k ^ 2 * μ ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have hw : wave4 (c0 : ℂ) k μ = fun x t ↦ (wave4Real c0 k μ x t : ℂ) := by
    ext x t
    simp only [wave4, wave4Real, travellingWave_def, profile4, profile4Real]
    have hsech : (sech (μ * (x - k * t)) : ℂ) ^ 2 = 1 - ctanh (μ * (x - k * t)) ^ 2 := by
      have hc : (sech (μ * (x - k * t)) : ℂ) = csech (μ * (x - k * t)) := by
        simp [sech_def, csech_def]
      rw [hc, csech_sq]
    push_cast
    rw [hsech]
  rwa [hp, hw] at h

/-! ### Case 5 (Eq. `mee:8`) -/

/-- Travelling-wave profile for Case 5 / Eq. (`mee:8`):
`U₅(ζ) = (4 p μ² / (1 + 4 p μ²)) (1 - 3 tanh²(ζ))`. -/
noncomputable def profile5 (p : ℂ) (μ : ℝ) (ζ : ℝ) : ℂ :=
  (4 * p * (μ : ℂ) ^ 2 / (1 + 4 * p * (μ : ℂ) ^ 2)) * (1 - 3 * ctanh ζ ^ 2)

/-- Real-valued travelling-wave profile for Case 5 / Eq. (`mee:8`). -/
noncomputable def profile5Real (p μ : ℝ) (ζ : ℝ) : ℝ :=
  (4 * p * μ ^ 2 / (1 + 4 * p * μ ^ 2)) * (1 - 3 * Real.tanh ζ ^ 2)

/-- Complex travelling-wave solution `u₅(x, t) = U₅(μ (x - k t))` for Case 5 / Eq. (`mee:8`). -/
noncomputable def wave5 (p : ℂ) (μ k : ℝ) (x t : ℝ) : ℂ :=
  travellingWave μ k (profile5 p μ) x t

/-- Real travelling-wave solution `u₅(x, t) = U₅(μ (x - k t))` for Case 5 / Eq. (`mee:8`). -/
noncomputable def wave5Real (p μ k : ℝ) (x t : ℝ) : ℝ :=
  travellingWave μ k (profile5Real p μ) x t

theorem profile5_eq_sgemReducedProfile (p : ℂ) (μ : ℝ) :
    profile5 p μ =
      sgemReducedProfile
        (4 * p * (μ : ℂ) ^ 2 / (1 + 4 * p * (μ : ℂ) ^ 2))
        (-12 * p * (μ : ℂ) ^ 2 / (1 + 4 * p * (μ : ℂ) ^ 2))
        0 := by
  ext ζ
  simp only [profile5, sgemReducedProfile_def]
  ring

theorem profile5_isMeeNodeSolution {c0 p : ℂ} {k μ : ℝ}
    (hp : 1 + 4 * p * (μ : ℂ) ^ 2 ≠ 0)
    (hc0 : c0 ^ 2 = (k : ℂ) ^ 2 * (4 * p * (μ : ℂ) ^ 2 + 1)) :
    IsMeeNodeSolution c0 p (k : ℂ) (μ : ℂ) (profile5 p μ) := by
  rw [profile5_eq_sgemReducedProfile]
  apply isMeeNodeSolution_of_sgemBalanceHold
  have hp2 : (1 + 4 * p * (μ : ℂ) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; field_simp [hp]; ring
  · rw [hc0]
    apply (mul_eq_zero.mp ?_).resolve_left hp2
    field_simp [hp]
    ring
  · rw [hc0]
    apply (mul_eq_zero.mp ?_).resolve_left hp2
    field_simp [hp]
    ring
  · ring
  · ring

theorem wave5_isMeeWaveSolution {c0 p : ℂ} {k μ : ℝ}
    (hp : 1 + 4 * p * (μ : ℂ) ^ 2 ≠ 0)
    (hc0 : c0 ^ 2 = (k : ℂ) ^ 2 * (4 * p * (μ : ℂ) ^ 2 + 1)) :
    IsMeeWaveSolution c0 p (wave5 p μ k) := by
  unfold wave5
  apply isMeeWaveSolution_of_isMeeNodeSolution
  · rw [profile5_eq_sgemReducedProfile]
    exact isFourTimesDiff_sgemReducedProfile _ _ _
  · exact profile5_isMeeNodeSolution hp hc0

theorem wave5Real_isMeeWaveRealSolution {p μ k : ℝ}
    (hp : 0 < 4 * p * μ ^ 2 + 1) :
    IsMeeWaveRealSolution (k * Real.sqrt (4 * p * μ ^ 2 + 1)) p (wave5Real p μ k) := by
  apply isMeeWaveRealSolution_of_complex
  have hp' : 1 + 4 * (p : ℂ) * (μ : ℂ) ^ 2 ≠ 0 := by
    have hne : (1 + 4 * p * μ ^ 2 : ℝ) ≠ 0 := by linarith
    exact_mod_cast hne
  have hc0 : ((k * Real.sqrt (4 * p * μ ^ 2 + 1) : ℝ) : ℂ) ^ 2 =
      (k : ℂ) ^ 2 * (4 * (p : ℂ) * (μ : ℂ) ^ 2 + 1) := by
    have hsq : Real.sqrt (4 * p * μ ^ 2 + 1) ^ 2 = 4 * p * μ ^ 2 + 1 := Real.sq_sqrt hp.le
    have hr : (k * Real.sqrt (4 * p * μ ^ 2 + 1)) ^ 2 = k ^ 2 * (4 * p * μ ^ 2 + 1) := by
      calc (k * Real.sqrt (4 * p * μ ^ 2 + 1)) ^ 2
          = k ^ 2 * Real.sqrt (4 * p * μ ^ 2 + 1) ^ 2 := by ring
        _ = k ^ 2 * (4 * p * μ ^ 2 + 1) := by rw [hsq]
    exact_mod_cast hr
  have h := wave5_isMeeWaveSolution (k := k) (μ := μ) hp' hc0
  have hw : wave5 (p : ℂ) μ k = fun x t ↦ (wave5Real p μ k x t : ℂ) := by
    ext x t
    simp only [wave5, wave5Real, travellingWave_def, profile5, profile5Real, ctanh_def]
    push_cast
    ring
  rwa [hw] at h

/-! ### Case 6 (Eq. `mee:9`) -/

/-- Spatial-temporal wavenumber `α₆ = √(k² - c₀²) / (2 k √p)` for Case 6 / Eq. (`mee:9`). -/
noncomputable def wave6Freq (c0 k p : ℝ) : ℝ :=
  Real.sqrt (k ^ 2 - c0 ^ 2) / (2 * k * Real.sqrt p)

/-- Travelling-wave profile for Case 6 / Eq. (`mee:9`):
`U₆(ξ) = -((k² - c₀²) / c₀²) (1 + 3 tan²((√(k² - c₀²) / (2 k √p)) ξ))`. -/
noncomputable def profile6 (c0 k p : ℝ) (ξ : ℝ) : ℝ :=
  -((k ^ 2 - c0 ^ 2) / c0 ^ 2) * (1 + 3 * Real.tan (wave6Freq c0 k p * ξ) ^ 2)

/-- Periodic singular trigonometric travelling wave `u₆(x, t) = U₆(x - k t)`
from Case 6 / Eq. (`mee:9`). -/
noncomputable def wave6 (c0 k p : ℝ) (x t : ℝ) : ℝ :=
  profile6 c0 k p (x - k * t)

theorem wave6_eq_travellingWave (c0 k p : ℝ) :
    wave6 c0 k p = travellingWave 1 k (profile6 c0 k p) := by
  ext x t
  simp [wave6, travellingWave_def]

private lemma wave6Freq_sq {c0 k p : ℝ}
    (hp : 0 < p) (hdisc : 0 ≤ k ^ 2 - c0 ^ 2) :
    wave6Freq c0 k p ^ 2 = (k ^ 2 - c0 ^ 2) / (4 * k ^ 2 * p) := by
  simp only [wave6Freq]
  rw [div_pow, Real.sq_sqrt hdisc]
  have hpsq : (2 * k * Real.sqrt p) ^ 2 = 4 * k ^ 2 * p := by
    calc (2 * k * Real.sqrt p) ^ 2 = 4 * k ^ 2 * Real.sqrt p ^ 2 := by ring
      _ = 4 * k ^ 2 * p := by rw [Real.sq_sqrt hp.le]
  rw [hpsq]

private lemma hasDerivAt_tan_point {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan θ ^ 2) θ := by
  have hd := (Real.hasDerivAt_sin θ).div (Real.hasDerivAt_cos θ) hcos
  have heq : (Real.sin / Real.cos : ℝ → ℝ) = Real.tan := by
    ext z; exact (Real.tan_eq_sin_div_cos z).symm
  rw [heq] at hd
  convert hd using 1
  rw [Real.tan_eq_sin_div_cos]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  field_simp [hcos]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma hasDerivAt_tan_linear (ω : ℝ) {ξ : ℝ} (hcos : Real.cos (ω * ξ) ≠ 0) :
    HasDerivAt (fun z ↦ Real.tan (ω * z)) (ω * (1 + Real.tan (ω * ξ) ^ 2)) ξ := by
  have hlin : HasDerivAt (fun z ↦ ω * z) (ω * 1) ξ := (hasDerivAt_id' ξ).const_mul ω
  have htan : HasDerivAt (fun z ↦ Real.tan (ω * z))
      ((1 + Real.tan (ω * ξ) ^ 2) * (ω * 1)) ξ :=
    HasDerivAt.comp ξ (hasDerivAt_tan_point hcos) hlin
  convert htan using 1
  ring

private lemma hasDerivAt_tan_sq_linear (ω : ℝ) {ξ : ℝ} (hcos : Real.cos (ω * ξ) ≠ 0) :
    HasDerivAt (fun z ↦ Real.tan (ω * z) ^ 2)
      (2 * ω * Real.tan (ω * ξ) * (1 + Real.tan (ω * ξ) ^ 2)) ξ := by
  have h := (hasDerivAt_tan_linear ω hcos).pow 2
  convert h using 1
  ring

private lemma hasDerivAt_profile6 (c0 k p : ℝ) {ξ : ℝ}
    (hcos : Real.cos (wave6Freq c0 k p * ξ) ≠ 0) :
    HasDerivAt (profile6 c0 k p)
      (-((k ^ 2 - c0 ^ 2) / c0 ^ 2) *
        (6 * wave6Freq c0 k p * Real.tan (wave6Freq c0 k p * ξ) *
          (1 + Real.tan (wave6Freq c0 k p * ξ) ^ 2))) ξ := by
  have h : HasDerivAt (profile6 c0 k p)
      (-((k ^ 2 - c0 ^ 2) / c0 ^ 2) *
        (0 + 3 * (2 * wave6Freq c0 k p * Real.tan (wave6Freq c0 k p * ξ) *
          (1 + Real.tan (wave6Freq c0 k p * ξ) ^ 2)))) ξ :=
    ((hasDerivAt_const ξ 1).add
      ((hasDerivAt_tan_sq_linear (wave6Freq c0 k p) hcos).const_mul 3)).const_mul
      (-((k ^ 2 - c0 ^ 2) / c0 ^ 2))
  convert h using 1
  ring

private lemma hasDerivAt_profile6_deriv (c0 k p : ℝ) {ξ : ℝ}
    (hcos : Real.cos (wave6Freq c0 k p * ξ) ≠ 0) :
    HasDerivAt (profile6 c0 k p) (deriv (profile6 c0 k p) ξ) ξ := by
  have h := hasDerivAt_profile6 c0 k p hcos
  rw [h.deriv]
  exact h

private lemma hasDerivAt_deriv_profile6 (c0 k p : ℝ) {ξ : ℝ}
    (hcos : Real.cos (wave6Freq c0 k p * ξ) ≠ 0) :
    HasDerivAt (deriv (profile6 c0 k p))
      (-((k ^ 2 - c0 ^ 2) / c0 ^ 2) *
        (6 * wave6Freq c0 k p ^ 2 *
          (1 + 4 * Real.tan (wave6Freq c0 k p * ξ) ^ 2 +
            3 * Real.tan (wave6Freq c0 k p * ξ) ^ 4))) ξ := by
  let ω := wave6Freq c0 k p
  let A := -((k ^ 2 - c0 ^ 2) / c0 ^ 2)
  have hcont : ContinuousAt (fun z ↦ Real.cos (ω * z)) ξ :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
  have hev : ∀ᶠ z in nhds ξ, Real.cos (ω * z) ≠ 0 :=
    hcont.eventually_ne hcos
  have heq : deriv (profile6 c0 k p) =ᶠ[nhds ξ]
      fun z ↦ A * (6 * ω * Real.tan (ω * z) * (1 + Real.tan (ω * z) ^ 2)) := by
    filter_upwards [hev] with z hz
    exact (hasDerivAt_profile6 c0 k p hz).deriv
  have ht := hasDerivAt_tan_linear ω hcos
  have htsq := hasDerivAt_tan_sq_linear ω hcos
  have hprod : HasDerivAt
      (fun z ↦ A * (6 * ω * Real.tan (ω * z) * (1 + Real.tan (ω * z) ^ 2)))
      (A * (6 * ω ^ 2 * (1 + 4 * Real.tan (ω * ξ) ^ 2 + 3 * Real.tan (ω * ξ) ^ 4))) ξ := by
    have h1 : HasDerivAt (fun z ↦ 6 * ω * Real.tan (ω * z))
        (6 * ω * (ω * (1 + Real.tan (ω * ξ) ^ 2))) ξ :=
      ht.const_mul (6 * ω)
    have h2 : HasDerivAt (fun z ↦ 1 + Real.tan (ω * z) ^ 2)
        (0 + 2 * ω * Real.tan (ω * ξ) * (1 + Real.tan (ω * ξ) ^ 2)) ξ :=
      (hasDerivAt_const ξ 1).add htsq
    have hm := (h1.mul h2).const_mul A
    convert hm using 1
    ring
  exact hprod.congr_of_eventuallyEq heq

private lemma hasDerivAt_deriv_profile6_deriv (c0 k p : ℝ) {ξ : ℝ}
    (hcos : Real.cos (wave6Freq c0 k p * ξ) ≠ 0) :
    HasDerivAt (deriv (profile6 c0 k p)) (deriv (deriv (profile6 c0 k p)) ξ) ξ := by
  have h := hasDerivAt_deriv_profile6 c0 k p hcos
  rw [h.deriv]
  exact h

/-- Pointwise NODE verification for `profile6` (`Case-6`, Eq. (`mee:9`)) at every regular point
`ξ` where `cos((√(k² - c₀²) / (2 k √p)) ξ) ≠ 0`. -/
theorem profile6_node_residual_eq_zero {c0 k p ξ : ℝ}
    (hc0 : c0 ≠ 0) (hk : k ≠ 0) (hp : 0 < p) (hdisc : 0 ≤ k ^ 2 - c0 ^ 2)
    (hcos : Real.cos (wave6Freq c0 k p * ξ) ≠ 0) :
    2 * p * k ^ 2 * deriv (deriv (profile6 c0 k p)) ξ -
      2 * (k ^ 2 - c0 ^ 2) * profile6 c0 k p ξ +
      c0 ^ 2 * (profile6 c0 k p ξ) ^ 2 = 0 := by
  rw [(hasDerivAt_deriv_profile6 c0 k p hcos).deriv, wave6Freq_sq hp hdisc]
  simp only [profile6]
  field_simp [hc0, hk, hp.ne']
  ring

/-- Pointwise MEE wave PDE verification for `wave6` (`Case-6`, Eq. (`mee:9`)) at every regular
point `(x, t)` where `cos((√(k² - c₀²) / (2 k √p)) (x - k t)) ≠ 0`. -/
theorem wave6_pde_residual_eq_zero {c0 k p x t : ℝ}
    (hc0 : c0 ≠ 0) (hk : k ≠ 0) (hp : 0 < p) (hdisc : 0 ≤ k ^ 2 - c0 ^ 2)
    (hcos : Real.cos (wave6Freq c0 k p * (x - k * t)) ≠ 0) :
    meeWaveResidualReal c0 p (wave6 c0 k p) x t = 0 := by
  let U := profile6 c0 k p
  let ω := wave6Freq c0 k p
  have hcont_x : ContinuousAt (fun s ↦ Real.cos (ω * (s - k * t))) x :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt
  have hev_x : ∀ᶠ s in nhds x, Real.cos (ω * (s - k * t)) ≠ 0 :=
    hcont_x.eventually_ne hcos
  have hXX_val : partialXX (wave6 c0 k p) x t = deriv (deriv U) (x - k * t) := by
    have heq : (fun s ↦ partialX (wave6 c0 k p) s t) =ᶠ[nhds x]
        fun s ↦ deriv U (s - k * t) := by
      filter_upwards [hev_x] with s hs
      have hlin : HasDerivAt (fun r ↦ r - k * t) 1 s := (hasDerivAt_id' s).sub_const (k * t)
      have hU : HasDerivAt (fun r ↦ wave6 c0 k p r t) (deriv U (s - k * t) * 1) s :=
        HasDerivAt.comp s (hasDerivAt_profile6_deriv c0 k p hs) hlin
      rw [partialX_def]
      convert hU.deriv using 1
      ring
    have hlin : HasDerivAt (fun s ↦ s - k * t) 1 x := (hasDerivAt_id' x).sub_const (k * t)
    have hd2 : HasDerivAt (fun s ↦ deriv U (s - k * t))
        (deriv (deriv U) (x - k * t) * 1) x :=
      HasDerivAt.comp x (hasDerivAt_deriv_profile6_deriv c0 k p hcos) hlin
    have hd2' : HasDerivAt (fun s ↦ partialX (wave6 c0 k p) s t)
        (deriv (deriv U) (x - k * t)) x := by
      refine (hd2.congr_of_eventuallyEq heq).congr_deriv ?_
      ring
    rw [partialXX_def, partialX_def]
    exact hd2'.deriv
  have hTT_eq_x : ∀ᶠ s in nhds x,
      partialTT (wave6 c0 k p) s t = k ^ 2 * deriv (deriv U) (s - k * t) := by
    filter_upwards [hev_x] with s hs
    have hcont_ts : ContinuousAt (fun r ↦ Real.cos (ω * (s - k * r))) t :=
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub (continuous_const.mul continuous_id)))).continuousAt
    have hev_ts : ∀ᶠ r in nhds t, Real.cos (ω * (s - k * r)) ≠ 0 :=
      hcont_ts.eventually_ne hs
    have heq_t : (fun r ↦ partialT (wave6 c0 k p) s r) =ᶠ[nhds t]
        fun r ↦ -k * deriv U (s - k * r) := by
      filter_upwards [hev_ts] with r hr
      have hlin : HasDerivAt (fun w ↦ s - k * w) (0 - k * 1) r :=
        (hasDerivAt_const r s).sub ((hasDerivAt_id' r).const_mul k)
      have hU : HasDerivAt (fun w ↦ wave6 c0 k p s w)
          (deriv U (s - k * r) * (0 - k * 1)) r :=
        HasDerivAt.comp r (hasDerivAt_profile6_deriv c0 k p hr) hlin
      rw [partialT_def]
      convert hU.deriv using 1
      ring
    have hlin_t : HasDerivAt (fun r ↦ s - k * r) (0 - k * 1) t :=
      (hasDerivAt_const t s).sub ((hasDerivAt_id' t).const_mul k)
    have hd2 : HasDerivAt (fun r ↦ -k * deriv U (s - k * r))
        (-k * (deriv (deriv U) (s - k * t) * (0 - k * 1))) t :=
      (HasDerivAt.comp t (hasDerivAt_deriv_profile6_deriv c0 k p hs) hlin_t).const_mul (-k)
    have hd2' : HasDerivAt (fun r ↦ partialT (wave6 c0 k p) s r)
        (k ^ 2 * deriv (deriv U) (s - k * t)) t := by
      refine (hd2.congr_of_eventuallyEq heq_t).congr_deriv ?_
      ring
    rw [partialTT_def, partialT_def]
    exact hd2'.deriv
  have hTT_val : partialTT (wave6 c0 k p) x t = k ^ 2 * deriv (deriv U) (x - k * t) :=
    hTT_eq_x.self_of_nhds
  have hode_loc : ∀ᶠ s in nhds x,
      2 * p * k ^ 2 * deriv (deriv U) (s - k * t) -
        2 * (k ^ 2 - c0 ^ 2) * U (s - k * t) +
        c0 ^ 2 * (U (s - k * t)) ^ 2 = 0 := by
    filter_upwards [hev_x] with s hs
    exact profile6_node_residual_eq_zero hc0 hk hp hdisc hs
  have hU2_loc : ∀ᶠ s in nhds x,
      deriv (deriv U) (s - k * t) =
        ((k ^ 2 - c0 ^ 2) / (p * k ^ 2)) * U (s - k * t) -
          (c0 ^ 2 / (2 * p * k ^ 2)) * (U (s - k * t)) ^ 2 := by
    filter_upwards [hode_loc] with s hs
    field_simp [hp.ne', hk]
    linarith
  have hcomb_eq : (fun s ↦ (c0 ^ 2 / 2) * (wave6 c0 k p s t) ^ 2 +
      p * partialTT (wave6 c0 k p) s t) =ᶠ[nhds x]
      fun s ↦ (k ^ 2 - c0 ^ 2) * U (s - k * t) := by
    filter_upwards [hTT_eq_x, hU2_loc] with s hTTs hU2s
    rw [hTTs, hU2s]
    change (c0 ^ 2 / 2) * (U (s - k * t)) ^ 2 +
      p * (k ^ 2 * (((k ^ 2 - c0 ^ 2) / (p * k ^ 2)) * U (s - k * t) -
        (c0 ^ 2 / (2 * p * k ^ 2)) * (U (s - k * t)) ^ 2)) =
      (k ^ 2 - c0 ^ 2) * U (s - k * t)
    field_simp [hp.ne', hk]
    ring
  have hcomb_d1 : (fun s ↦ partialX (fun x' t' ↦ (c0 ^ 2 / 2) * (wave6 c0 k p x' t') ^ 2 +
      p * partialTT (wave6 c0 k p) x' t') s t) =ᶠ[nhds x]
      fun s ↦ (k ^ 2 - c0 ^ 2) * deriv U (s - k * t) := by
    rcases eventually_nhds_iff.mp hcomb_eq with ⟨V, hV, hVopen, hxV⟩
    filter_upwards [hVopen.mem_nhds hxV, hev_x] with s hsV hs
    have heq_s : (fun r ↦ (c0 ^ 2 / 2) * (wave6 c0 k p r t) ^ 2 +
        p * partialTT (wave6 c0 k p) r t) =ᶠ[nhds s]
        fun r ↦ (k ^ 2 - c0 ^ 2) * U (r - k * t) := by
      filter_upwards [hVopen.mem_nhds hsV] with r hr
      exact hV r hr
    have hlin : HasDerivAt (fun r ↦ r - k * t) 1 s := (hasDerivAt_id' s).sub_const (k * t)
    have hd : HasDerivAt (fun r ↦ (k ^ 2 - c0 ^ 2) * U (r - k * t))
        ((k ^ 2 - c0 ^ 2) * (deriv U (s - k * t) * 1)) s :=
      (HasDerivAt.comp s (hasDerivAt_profile6_deriv c0 k p hs) hlin).const_mul (k ^ 2 - c0 ^ 2)
    have hd' : HasDerivAt
        (fun r ↦ (c0 ^ 2 / 2) * (wave6 c0 k p r t) ^ 2 + p * partialTT (wave6 c0 k p) r t)
        ((k ^ 2 - c0 ^ 2) * deriv U (s - k * t)) s := by
      refine (hd.congr_of_eventuallyEq heq_s).congr_deriv ?_
      ring
    rw [partialX_def]
    exact hd'.deriv
  have hcomb_d2 : partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * (wave6 c0 k p x' t') ^ 2 +
      p * partialTT (wave6 c0 k p) x' t') x t =
      (k ^ 2 - c0 ^ 2) * deriv (deriv U) (x - k * t) := by
    have hlin : HasDerivAt (fun s ↦ s - k * t) 1 x := (hasDerivAt_id' x).sub_const (k * t)
    have hd : HasDerivAt (fun s ↦ (k ^ 2 - c0 ^ 2) * deriv U (s - k * t))
        ((k ^ 2 - c0 ^ 2) * (deriv (deriv U) (x - k * t) * 1)) x :=
      (HasDerivAt.comp x (hasDerivAt_deriv_profile6_deriv c0 k p hcos) hlin).const_mul
        (k ^ 2 - c0 ^ 2)
    have hd' : HasDerivAt
        (fun s ↦ partialX (fun x' t' ↦ (c0 ^ 2 / 2) * (wave6 c0 k p x' t') ^ 2 +
          p * partialTT (wave6 c0 k p) x' t') s t)
        ((k ^ 2 - c0 ^ 2) * deriv (deriv U) (x - k * t)) x := by
      refine (hd.congr_of_eventuallyEq hcomb_d1).congr_deriv ?_
      ring
    rw [partialXX_def, partialX_def]
    exact hd'.deriv
  rw [meeWaveResidualReal_def, hTT_val, hXX_val, hcomb_d2]
  ring

/-! ### Section 4 Structural Properties -/

/-- Real part of `wave1` for real parameters `(c₀, k, μ)`:
`Re(u₁(x, t)) = (6 (k² - c₀²) / c₀²) sech²(μ (x - k t))` (Fig. 2). -/
theorem wave1_re (c0 k μ x t : ℝ) :
    (wave1 (c0 : ℂ) k μ x t).re =
      (6 * (k ^ 2 - c0 ^ 2) / c0 ^ 2) * sech (μ * (x - k * t)) ^ 2 := by
  simp only [wave1, travellingWave_def, profile1, csech_def, ctanh_def, sech_def]
  set ζ := μ * (x - k * t)
  have h1 : 1 - Real.tanh ζ ^ 2 = (Real.cosh ζ)⁻¹ ^ 2 := by
    have h := Real.one_sub_tanh_sq ζ
    rw [one_div] at h
    calc 1 - Real.tanh ζ ^ 2 = (Real.cosh ζ ^ 2)⁻¹ := h
      _ = (Real.cosh ζ)⁻¹ ^ 2 := by ring
  have hamp : (((k : ℂ) ^ 2 - (c0 : ℂ) ^ 2) / (c0 : ℂ) ^ 2) =
      (((k ^ 2 - c0 ^ 2) / c0 ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hfac : ((6 : ℂ) + 6 * Complex.I * (((Real.cosh ζ : ℂ))⁻¹ * (Real.tanh ζ : ℂ)) -
      6 * (Real.tanh ζ : ℂ) ^ 2) =
      ((6 - 6 * Real.tanh ζ ^ 2 : ℝ) : ℂ) +
        ((6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hamp, hfac, mul_add, Complex.add_re, Complex.re_ofReal_mul]
  have him : ((((k ^ 2 - c0 ^ 2) / c0 ^ 2 : ℝ) : ℂ) *
      (((6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ) : ℝ) : ℂ) * Complex.I)).re = 0 := by
    have hassoc : (((k ^ 2 - c0 ^ 2) / c0 ^ 2 : ℝ) : ℂ) *
        (((6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ) : ℝ) : ℂ) * Complex.I) =
        ((((k ^ 2 - c0 ^ 2) / c0 ^ 2) * (6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ)) : ℝ) : ℂ) *
          Complex.I := by
      push_cast; ring
    rw [hassoc, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [him, Complex.ofReal_re, add_zero]
  linear_combination (6 * (k ^ 2 - c0 ^ 2) / c0 ^ 2) * h1

/-- Imaginary part of `wave1` for real parameters `(c₀, k, μ)`:
`Im(u₁(x, t)) = (6 (k² - c₀²) / c₀²) sech(μ (x - k t)) tanh(μ (x - k t))` (Fig. 1). -/
theorem wave1_im (c0 k μ x t : ℝ) :
    (wave1 (c0 : ℂ) k μ x t).im =
      (6 * (k ^ 2 - c0 ^ 2) / c0 ^ 2) *
        (sech (μ * (x - k * t)) * Real.tanh (μ * (x - k * t))) := by
  simp only [wave1, travellingWave_def, profile1, csech_def, ctanh_def, sech_def]
  set ζ := μ * (x - k * t)
  have hamp : (((k : ℂ) ^ 2 - (c0 : ℂ) ^ 2) / (c0 : ℂ) ^ 2) =
      (((k ^ 2 - c0 ^ 2) / c0 ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hfac : ((6 : ℂ) + 6 * Complex.I * (((Real.cosh ζ : ℂ))⁻¹ * (Real.tanh ζ : ℂ)) -
      6 * (Real.tanh ζ : ℂ) ^ 2) =
      ((6 - 6 * Real.tanh ζ ^ 2 : ℝ) : ℂ) +
        ((6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hamp, hfac, mul_add, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im,
    mul_zero, zero_add]
  have hassoc : (((k ^ 2 - c0 ^ 2) / c0 ^ 2 : ℝ) : ℂ) *
      (((6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ) : ℝ) : ℂ) * Complex.I) =
      ((((k ^ 2 - c0 ^ 2) / c0 ^ 2) * (6 * ((Real.cosh ζ)⁻¹ * Real.tanh ζ)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [hassoc, Complex.mul_I_im, Complex.ofReal_re]
  ring

/-- Half-period invariance of `profile6`: shifting `ξ` by `π / wave6Freq c0 k p` leaves
`profile6` invariant. -/
theorem profile6_periodic {c0 k p : ℝ} (hω : wave6Freq c0 k p ≠ 0) (ξ : ℝ) :
    profile6 c0 k p (ξ + Real.pi / wave6Freq c0 k p) = profile6 c0 k p ξ := by
  simp only [profile6]
  have harg : wave6Freq c0 k p * (ξ + Real.pi / wave6Freq c0 k p) =
      wave6Freq c0 k p * ξ + Real.pi := by
    field_simp [hω]
  rw [harg, Real.tan_add_pi]

end

end Papers.arxiv_1707_05686
