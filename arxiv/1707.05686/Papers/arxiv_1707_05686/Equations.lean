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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-!
# MEE Circular Rod Longitudinal Wave Equation and Travelling-Wave NODE

This module formalizes the nonlinear dispersive longitudinal wave partial differential equation
in a magneto-electro-elastic (MEE) circular rod and its reduction under the travelling-wave
transformation `u(x, t) = U(μ (x - k t))` to a second-order nonlinear ordinary differential
equation (NODE).

## Main declarations

- `partialX`, `partialT`, `partialXX`, `partialTT`, `partialTTXX`: coordinate partial
  derivatives defined via `deriv`.
- `meeWaveResidualRaw`, `IsMeeWaveRawSolution`: the raw PDE residual with linear wave velocity
  `v₀` and dispersion parameter `M`.
- `meeWaveResidual`, `IsMeeWaveSolution`, `meeWaveResidualReal`, `IsMeeWaveRealSolution`:
  the velocity-squared normalized PDE residual with parameters `(c₀, p)` matching the NODE
  parameterization.
- `meeNodeResidual`, `IsMeeNodeSolution`: the travelling-wave NODE residual.
- `isMeeWaveSolution_of_isMeeNodeSolution`: any four-times differentiable solution `U` of the
  NODE yields an exact travelling-wave solution `u(x, t) = U(μ (x - k t))` of the full
  fourth-order MEE longitudinal wave PDE.

## Source correspondence

- `MEEequation.tex` (`arXiv:1707.05686v1`), Section 1,
  Eq. (1.1), and Section 3, Eq. (3.1).
- Eq. (1.1) writes `u_{tt} - v₀² u_{xx} - ((v₀ / 2) u² + M u_{tt})_{xx} = 0`, whereas
  Eq. (3.1) uses parameters `(c₀, p)` corresponding to `v₀² ↦ c₀²` in the linear term and
  `v₀ / 2 ↦ c₀² / 2` in the nonlinear term (`M ↦ p`). Both `meeWaveResidualRaw` and
  `meeWaveResidual` are formalized and related explicitly.
-/

namespace Papers.arxiv_1707_05686

public section

/-- First-order spatial partial derivative `∂u/∂x` at `(x, t)`. -/
@[expose] noncomputable def partialX {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) : F :=
  deriv (fun s ↦ u s t) x

/-- First-order temporal partial derivative `∂u/∂t` at `(x, t)`. -/
@[expose] noncomputable def partialT {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) : F :=
  deriv (fun s ↦ u x s) t

/-- Second-order spatial partial derivative `∂²u/∂x²` at `(x, t)`. -/
@[expose] noncomputable def partialXX {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) : F :=
  partialX (partialX u) x t

/-- Second-order temporal partial derivative `∂²u/∂t²` at `(x, t)`. -/
@[expose] noncomputable def partialTT {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) : F :=
  partialT (partialT u) x t

/-- Mixed fourth-order partial derivative `∂⁴u/(∂x² ∂t²)` at `(x, t)`. -/
@[expose] noncomputable def partialTTXX {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) : F :=
  partialXX (partialTT u) x t

theorem partialX_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) :
    partialX u x t = deriv (fun s ↦ u s t) x := rfl

theorem partialT_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) :
    partialT u x t = deriv (fun s ↦ u x s) t := rfl

theorem partialXX_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) :
    partialXX u x t = partialX (partialX u) x t := rfl

theorem partialTT_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) :
    partialTT u x t = partialT (partialT u) x t := rfl

theorem partialTTXX_def {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (u : 𝕜 → 𝕜 → F) (x t : 𝕜) :
    partialTTXX u x t = partialXX (partialTT u) x t := rfl

/-- Travelling-wave ansatz `u(x, t) = U(μ (x - k t))`. -/
@[expose] def travellingWave (μ k : ℝ) {F : Type*} (U : ℝ → F) (x t : ℝ) : F :=
  U (μ * (x - k * t))

theorem travellingWave_def (μ k : ℝ) {F : Type*} (U : ℝ → F) (x t : ℝ) :
    travellingWave μ k U x t = U (μ * (x - k * t)) := rfl

/-- Raw longitudinal wave PDE residual `u_{tt} - v₀² u_{xx} - ((v₀ / 2) u² + M u_{tt})_{xx}`
for complex-valued fields. -/
noncomputable def meeWaveResidualRaw (v0 M : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  partialTT u x t - v0 ^ 2 * partialXX u x t -
    partialXX (fun x' t' ↦ (v0 / 2) * (u x' t') ^ 2 + M * partialTT u x' t') x t

/-- Predicate asserting that `u` solves the raw longitudinal wave PDE everywhere on `ℝ²`. -/
def IsMeeWaveRawSolution (v0 M : ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, meeWaveResidualRaw v0 M u x t = 0

theorem isMeeWaveRawSolution_iff (v0 M : ℂ) (u : ℝ → ℝ → ℂ) :
    IsMeeWaveRawSolution v0 M u ↔ ∀ x t : ℝ, meeWaveResidualRaw v0 M u x t = 0 :=
  Iff.rfl

/-- Longitudinal wave PDE residual `u_{tt} - c₀² u_{xx} - ((c₀² / 2) u² + p u_{tt})_{xx}`
in the `(c₀, p)` parameterization matching the travelling-wave NODE. -/
noncomputable def meeWaveResidual (c0 p : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  partialTT u x t - c0 ^ 2 * partialXX u x t -
    partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * (u x' t') ^ 2 + p * partialTT u x' t') x t

/-- Predicate asserting that `u` solves the `(c₀, p)`-normalized longitudinal wave PDE
everywhere on `ℝ²`. -/
def IsMeeWaveSolution (c0 p : ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  ∀ x t : ℝ, meeWaveResidual c0 p u x t = 0

theorem isMeeWaveSolution_iff (c0 p : ℂ) (u : ℝ → ℝ → ℂ) :
    IsMeeWaveSolution c0 p u ↔ ∀ x t : ℝ, meeWaveResidual c0 p u x t = 0 :=
  Iff.rfl

/-- Real-valued longitudinal wave PDE residual
`u_{tt} - c₀² u_{xx} - ((c₀² / 2) u² + p u_{tt})_{xx}` for real-valued wave fields
`u : ℝ → ℝ → ℝ`. -/
@[expose] noncomputable def meeWaveResidualReal (c0 p : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialTT u x t - c0 ^ 2 * partialXX u x t -
    partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * (u x' t') ^ 2 + p * partialTT u x' t') x t

theorem meeWaveResidualReal_def (c0 p : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    meeWaveResidualReal c0 p u x t =
      partialTT u x t - c0 ^ 2 * partialXX u x t -
        partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * (u x' t') ^ 2 + p * partialTT u x' t') x t :=
  rfl

/-- Predicate asserting that `u : ℝ → ℝ → ℝ` solves the real longitudinal wave PDE on `ℝ²`. -/
def IsMeeWaveRealSolution (c0 p : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, meeWaveResidualReal c0 p u x t = 0

theorem isMeeWaveRealSolution_iff (c0 p : ℝ) (u : ℝ → ℝ → ℝ) :
    IsMeeWaveRealSolution c0 p u ↔ ∀ x t : ℝ, meeWaveResidualReal c0 p u x t = 0 :=
  Iff.rfl

/-- Exact difference between the `(c₀, p)`-normalized residual and the raw `(c₀, p)` residual. -/
theorem meeWaveResidual_sub_raw (c0 p : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    meeWaveResidual c0 p u x t - meeWaveResidualRaw c0 p u x t =
      partialXX (fun x' t' ↦ (c0 / 2) * (u x' t') ^ 2 + p * partialTT u x' t') x t -
        partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * (u x' t') ^ 2 + p * partialTT u x' t') x t := by
  simp only [meeWaveResidual, meeWaveResidualRaw]
  ring

/-- Travelling-wave nonlinear ordinary differential equation (NODE) residual
`2 p k² μ² U''(ζ) - 2 (k² - c₀²) U(ζ) + c₀² U(ζ)²`. -/
@[expose] noncomputable def meeNodeResidual (c0 p k μ : ℂ) (U : ℝ → ℂ) (ζ : ℝ) : ℂ :=
  2 * p * k ^ 2 * μ ^ 2 * deriv (deriv U) ζ - 2 * (k ^ 2 - c0 ^ 2) * U ζ + c0 ^ 2 * (U ζ) ^ 2

theorem meeNodeResidual_def (c0 p k μ : ℂ) (U : ℝ → ℂ) (ζ : ℝ) :
    meeNodeResidual c0 p k μ U ζ =
      2 * p * k ^ 2 * μ ^ 2 * deriv (deriv U) ζ -
        2 * (k ^ 2 - c0 ^ 2) * U ζ + c0 ^ 2 * (U ζ) ^ 2 := rfl

/-- Predicate asserting that `U : ℝ → ℂ` satisfies the travelling-wave NODE on `ℝ`. -/
def IsMeeNodeSolution (c0 p k μ : ℂ) (U : ℝ → ℂ) : Prop :=
  ∀ ζ : ℝ, meeNodeResidual c0 p k μ U ζ = 0

theorem isMeeNodeSolution_iff (c0 p k μ : ℂ) (U : ℝ → ℂ) :
    IsMeeNodeSolution c0 p k μ U ↔ ∀ ζ : ℝ, meeNodeResidual c0 p k μ U ζ = 0 :=
  Iff.rfl

/-- Predicate asserting that `U : ℝ → ℂ` is four-times differentiable on `ℝ`. -/
def IsFourTimesDiff (U : ℝ → ℂ) : Prop :=
  Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
    Differentiable ℝ (deriv (deriv U)) ∧ Differentiable ℝ (deriv (deriv (deriv U)))

theorem isFourTimesDiff_iff (U : ℝ → ℂ) :
    IsFourTimesDiff U ↔
      Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
        Differentiable ℝ (deriv (deriv U)) ∧ Differentiable ℝ (deriv (deriv (deriv U))) :=
  Iff.rfl

private lemma hasDerivAt_comp_linear_x (μ k t : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) (x : ℝ) :
    HasDerivAt (fun s ↦ f (μ * (s - k * t))) ((μ : ℂ) * deriv f (μ * (x - k * t))) x := by
  have h1 : HasDerivAt (fun s ↦ μ * (s - k * t)) (μ * 1) x :=
    ((hasDerivAt_id' x).sub_const (k * t)).const_mul μ
  have h2 : HasDerivAt (fun s ↦ f (μ * (s - k * t)))
      ((μ * 1) • deriv f (μ * (x - k * t))) x :=
    (hf (μ * (x - k * t))).hasDerivAt.scomp x h1
  convert h2 using 1
  rw [Complex.real_smul]
  push_cast
  ring

private lemma hasDerivAt_comp_linear_t (μ k x : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) (t : ℝ) :
    HasDerivAt (fun s ↦ f (μ * (x - k * s)))
      ((-((μ * k : ℝ) : ℂ)) * deriv f (μ * (x - k * t))) t := by
  have h1 : HasDerivAt (fun s ↦ μ * (x - k * s)) (μ * (0 - k * 1)) t :=
    ((hasDerivAt_const t x).sub ((hasDerivAt_id' t).const_mul k)).const_mul μ
  have h2 : HasDerivAt (fun s ↦ f (μ * (x - k * s)))
      ((μ * (0 - k * 1)) • deriv f (μ * (x - k * t))) t :=
    (hf (μ * (x - k * t))).hasDerivAt.scomp t h1
  convert h2 using 1
  rw [Complex.real_smul]
  push_cast
  ring

private lemma partialX_travellingWave (μ k : ℝ) {f : ℝ → ℂ} (hf : Differentiable ℝ f) :
    partialX (travellingWave μ k f) = travellingWave μ k (fun ζ ↦ (μ : ℂ) * deriv f ζ) := by
  ext x t
  exact (hasDerivAt_comp_linear_x μ k t hf x).deriv

private lemma partialXX_travellingWave (μ k : ℝ) {f : ℝ → ℂ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) :
    partialXX (travellingWave μ k f) =
      travellingWave μ k (fun ζ ↦ ((μ : ℂ) ^ 2) * deriv (deriv f) ζ) := by
  ext x t
  rw [partialXX_def, partialX_travellingWave μ k hf1]
  have hdiff : Differentiable ℝ (fun ζ ↦ (μ : ℂ) * deriv f ζ) := hf2.const_mul (μ : ℂ)
  rw [partialX_travellingWave μ k hdiff]
  simp only [travellingWave]
  rw [deriv_const_mul _ (hf2 _)]
  ring

private lemma partialTT_travellingWave (μ k : ℝ) {f : ℝ → ℂ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) :
    partialTT (travellingWave μ k f) =
      travellingWave μ k (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv f) ζ) := by
  have hT1 : partialT (travellingWave μ k f) =
      travellingWave μ k (fun ζ ↦ (-((μ * k : ℝ) : ℂ)) * deriv f ζ) := by
    ext x t
    exact (hasDerivAt_comp_linear_t μ k x hf1 t).deriv
  have hdiff : Differentiable ℝ (fun ζ ↦ (-((μ * k : ℝ) : ℂ)) * deriv f ζ) :=
    hf2.const_mul _
  ext x t
  rw [partialTT_def, hT1]
  have hT2 := (hasDerivAt_comp_linear_t μ k x hdiff t).deriv
  rw [partialT_def]
  simp only [travellingWave] at hT2 ⊢
  rw [hT2, deriv_const_mul _ (hf2 _)]
  push_cast
  ring

private lemma partialTTXX_travellingWave (μ k : ℝ) {U : ℝ → ℂ} (hU : IsFourTimesDiff U) :
    partialTTXX (travellingWave μ k U) =
      travellingWave μ k (fun ζ ↦
        ((μ : ℂ) ^ 4 * (k : ℂ) ^ 2) * deriv (deriv (deriv (deriv U))) ζ) := by
  rcases hU with ⟨h1, h2, h3, h4⟩
  have g1 : Differentiable ℝ (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ) :=
    h3.const_mul _
  have hd1 : deriv (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ) =
      fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv (deriv U)) ζ := by
    ext ζ
    exact deriv_const_mul _ (h3 ζ)
  have g2 : Differentiable ℝ (deriv (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ)) := by
    rw [hd1]
    exact h4.const_mul _
  ext x t
  rw [partialTTXX_def, partialTT_travellingWave μ k h1 h2, partialXX_travellingWave μ k g1 g2]
  simp only [travellingWave]
  rw [hd1, deriv_const_mul _ (h4 _)]
  ring

private lemma partialXX_linear_comb (c0 p : ℂ) (f g : ℝ → ℝ → ℂ) (x t : ℝ)
    (hf1 : Differentiable ℝ (fun s ↦ f s t))
    (hf2 : Differentiable ℝ (fun s ↦ partialX f s t))
    (hg1 : Differentiable ℝ (fun s ↦ g s t))
    (hg2 : Differentiable ℝ (fun s ↦ partialX g s t)) :
    partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * f x' t' + p * g x' t') x t =
      (c0 ^ 2 / 2) * partialXX f x t + p * partialXX g x t := by
  have h1 : (fun s ↦ partialX (fun x' t' ↦ (c0 ^ 2 / 2) * f x' t' + p * g x' t') s t) =
      fun s ↦ (c0 ^ 2 / 2) * partialX f s t + p * partialX g s t := by
    ext s
    simp only [partialX]
    have hds : HasDerivAt (fun r ↦ (c0 ^ 2 / 2) * f r t + p * g r t)
        ((c0 ^ 2 / 2) * deriv (fun r ↦ f r t) s + p * deriv (fun r ↦ g r t) s) s :=
      ((hf1 s).hasDerivAt.const_mul (c0 ^ 2 / 2)).add ((hg1 s).hasDerivAt.const_mul p)
    exact hds.deriv
  rw [partialXX_def, partialX_def, h1]
  have hds2 : HasDerivAt (fun s ↦ (c0 ^ 2 / 2) * partialX f s t + p * partialX g s t)
      ((c0 ^ 2 / 2) * deriv (fun s ↦ partialX f s t) x +
        p * deriv (fun s ↦ partialX g s t) x) x :=
    ((hf2 x).hasDerivAt.const_mul (c0 ^ 2 / 2)).add ((hg2 x).hasDerivAt.const_mul p)
  exact hds2.deriv

/-- Main PDE-NODE bridge: if `U : ℝ → ℂ` is four-times differentiable and satisfies the
travelling-wave NODE (`meeNodeResidual c0 p k μ U ζ = 0`) for all `ζ : ℝ`, then the travelling
wave `u(x, t) = U(μ (x - k t))` satisfies the fourth-order MEE longitudinal wave PDE
(`meeWaveResidual c0 p u x t = 0`) everywhere on `ℝ²`. -/
theorem isMeeWaveSolution_of_isMeeNodeSolution {c0 p : ℂ} {μ k : ℝ} {U : ℝ → ℂ}
    (hU : IsFourTimesDiff U) (hnode : IsMeeNodeSolution c0 p k μ U) :
    IsMeeWaveSolution c0 p (travellingWave μ k U) := by
  rcases hU with ⟨h1, h2, h3, h4⟩
  have hU_sq1 : Differentiable ℝ (fun ζ ↦ (U ζ) ^ 2) := h1.pow 2
  have hU_sq_deriv : deriv (fun ζ ↦ (U ζ) ^ 2) = fun ζ ↦ 2 * U ζ * deriv U ζ := by
    ext ζ
    have hd : HasDerivAt (fun z ↦ (U z) ^ 2) (2 * U ζ ^ 1 * deriv U ζ) ζ :=
      (h1 ζ).hasDerivAt.pow 2
    convert hd.deriv using 1
    ring
  have hU_sq2 : Differentiable ℝ (deriv (fun ζ ↦ (U ζ) ^ 2)) := by
    rw [hU_sq_deriv]
    exact (h1.const_mul 2).mul h2
  have hU_sq_deriv2 : deriv (deriv (fun ζ ↦ (U ζ) ^ 2)) =
      fun ζ ↦ 2 * (deriv U ζ) ^ 2 + 2 * U ζ * deriv (deriv U) ζ := by
    rw [hU_sq_deriv]
    ext ζ
    have hd : HasDerivAt (fun z ↦ 2 * U z * deriv U z)
        ((2 * deriv U ζ) * deriv U ζ + (2 * U ζ) * deriv (deriv U) ζ) ζ :=
      ((h1 ζ).hasDerivAt.const_mul 2).mul (h2 ζ).hasDerivAt
    convert hd.deriv using 1
    ring
  have hnode_d1 : ∀ ζ : ℝ,
      2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv U)) ζ -
        2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv U ζ +
        c0 ^ 2 * deriv (fun z ↦ (U z) ^ 2) ζ = 0 := by
    intro ζ
    have hfun : (fun z ↦ meeNodeResidual c0 p k μ U z) = fun _ ↦ (0 : ℂ) := funext hnode
    have hd0 : deriv (fun z ↦ meeNodeResidual c0 p k μ U z) ζ = 0 := by
      rw [hfun, deriv_const]
    have hd_calc : HasDerivAt (fun z ↦ meeNodeResidual c0 p k μ U z)
        (2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv U)) ζ -
          2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv U ζ +
          c0 ^ 2 * deriv (fun z ↦ (U z) ^ 2) ζ) ζ :=
      (((h3 ζ).hasDerivAt.const_mul (2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2)).sub
        ((h1 ζ).hasDerivAt.const_mul (2 * ((k : ℂ) ^ 2 - c0 ^ 2)))).add
        ((hU_sq1 ζ).hasDerivAt.const_mul (c0 ^ 2))
    rw [hd_calc.deriv] at hd0
    exact hd0
  have hnode_d2 : ∀ ζ : ℝ,
      2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv (deriv U))) ζ -
        2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv (deriv U) ζ +
        c0 ^ 2 * deriv (deriv (fun z ↦ (U z) ^ 2)) ζ = 0 := by
    intro ζ
    have hfun : (fun z ↦ 2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv U)) z -
        2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv U z +
        c0 ^ 2 * deriv (fun w ↦ (U w) ^ 2) z) = fun _ ↦ (0 : ℂ) := funext hnode_d1
    have hd0 : deriv (fun z ↦ 2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv U)) z -
        2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv U z +
        c0 ^ 2 * deriv (fun w ↦ (U w) ^ 2) z) ζ = 0 := by
      rw [hfun, deriv_const]
    have hd_calc : HasDerivAt
        (fun z ↦ 2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv U)) z -
          2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv U z +
          c0 ^ 2 * deriv (fun w ↦ (U w) ^ 2) z)
        (2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv (deriv U))) ζ -
          2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv (deriv U) ζ +
          c0 ^ 2 * deriv (deriv (fun w ↦ (U w) ^ 2)) ζ) ζ :=
      (((h4 ζ).hasDerivAt.const_mul (2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2)).sub
        ((h2 ζ).hasDerivAt.const_mul (2 * ((k : ℂ) ^ 2 - c0 ^ 2)))).add
        ((hU_sq2 ζ).hasDerivAt.const_mul (c0 ^ 2))
    rw [hd_calc.deriv] at hd0
    exact hd0
  intro x t
  let u := travellingWave μ k U
  let usq := travellingWave μ k (fun ζ ↦ (U ζ) ^ 2)
  have h_lin : Differentiable ℝ (fun s ↦ μ * (s - k * t)) :=
    ((differentiable_id).sub_const (k * t)).const_mul μ
  have hf1 : Differentiable ℝ (fun s ↦ usq s t) := hU_sq1.comp h_lin
  have hf2 : Differentiable ℝ (fun s ↦ partialX usq s t) := by
    have heq : (fun s ↦ partialX usq s t) =
        fun s ↦ travellingWave μ k (fun ζ ↦ (μ : ℂ) * deriv (fun w ↦ (U w) ^ 2) ζ) s t := by
      ext s
      exact congrFun (congrFun (partialX_travellingWave μ k hU_sq1) s) t
    rw [heq]
    exact (hU_sq2.const_mul (μ : ℂ)).comp h_lin
  have hg1 : Differentiable ℝ (fun s ↦ partialTT u s t) := by
    have heq : (fun s ↦ partialTT u s t) =
        fun s ↦ travellingWave μ k
          (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ) s t := by
      ext s
      exact congrFun (congrFun (partialTT_travellingWave μ k h1 h2) s) t
    rw [heq]
    exact (h3.const_mul _).comp h_lin
  have hg2 : Differentiable ℝ (fun s ↦ partialX (partialTT u) s t) := by
    have heq1 : partialTT u =
        travellingWave μ k (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ) :=
      partialTT_travellingWave μ k h1 h2
    have gdiff : Differentiable ℝ (fun ζ ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ) :=
      h3.const_mul _
    have heq2 : (fun s ↦ partialX (partialTT u) s t) =
        fun s ↦ travellingWave μ k
          (fun ζ ↦ (μ : ℂ) * deriv (fun w ↦
            ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) w) ζ) s t := by
      ext s
      rw [heq1]
      exact congrFun (congrFun (partialX_travellingWave μ k gdiff) s) t
    rw [heq2]
    have hd_g : deriv (fun w ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) w) =
        fun w ↦ ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv (deriv U)) w := by
      ext w
      exact deriv_const_mul _ (h3 w)
    rw [hd_g]
    exact ((h4.const_mul _).const_mul _).comp h_lin
  unfold meeWaveResidual
  change partialTT u x t - c0 ^ 2 * partialXX u x t -
    partialXX (fun x' t' ↦ (c0 ^ 2 / 2) * usq x' t' + p * partialTT u x' t') x t = 0
  rw [partialXX_linear_comb c0 p usq (partialTT u) x t hf1 hf2 hg1 hg2]
  have hTT := congrFun (congrFun (partialTT_travellingWave μ k h1 h2) x) t
  have hXX := congrFun (congrFun (partialXX_travellingWave μ k h1 h2) x) t
  have hUsqXX := congrFun (congrFun (partialXX_travellingWave μ k hU_sq1 hU_sq2) x) t
  have hTTXX := congrFun (congrFun (partialTTXX_travellingWave μ k ⟨h1, h2, h3, h4⟩) x) t
  change partialTT u x t - c0 ^ 2 * partialXX u x t -
    ((c0 ^ 2 / 2) * partialXX usq x t + p * partialTTXX u x t) = 0
  rw [hTT, hXX, hUsqXX, hTTXX]
  simp only [travellingWave]
  set ζ := μ * (x - k * t)
  have hscale :
      ((μ : ℂ) ^ 2 * (k : ℂ) ^ 2) * deriv (deriv U) ζ -
        c0 ^ 2 * ((μ : ℂ) ^ 2 * deriv (deriv U) ζ) -
        ((c0 ^ 2 / 2) * ((μ : ℂ) ^ 2 * deriv (deriv (fun w ↦ (U w) ^ 2)) ζ) +
          p * (((μ : ℂ) ^ 4 * (k : ℂ) ^ 2) * deriv (deriv (deriv (deriv U))) ζ)) =
      -((μ : ℂ) ^ 2 / 2) *
        (2 * p * (k : ℂ) ^ 2 * (μ : ℂ) ^ 2 * deriv (deriv (deriv (deriv U))) ζ -
          2 * ((k : ℂ) ^ 2 - c0 ^ 2) * deriv (deriv U) ζ +
          c0 ^ 2 * deriv (deriv (fun w ↦ (U w) ^ 2)) ζ) := by
    ring
  rw [hscale, hnode_d2 ζ, mul_zero]

private lemma deriv_ofReal_line (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun s ↦ (f s : ℂ)) z = ((deriv f z : ℝ) : ℂ) := by
  by_cases hd : DifferentiableAt ℝ f z
  · exact hd.hasDerivAt.ofReal_comp.deriv
  · have hdc : ¬DifferentiableAt ℝ (fun s ↦ (f s : ℂ)) z := by
      intro h
      have hre : ((⇑Complex.reCLM) ∘ fun s ↦ (f s : ℂ)) = f := by ext s; simp
      exact hd (hre ▸ Complex.reCLM.differentiableAt.comp z h)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hdc,
      Complex.ofReal_zero]

/-- Real-valued specialization: if a real-valued travelling wave lifts to a complex
solution of the MEE wave PDE, its real part solves the real MEE wave PDE. -/
theorem isMeeWaveRealSolution_of_complex {c0 p : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : IsMeeWaveSolution (c0 : ℂ) (p : ℂ) (fun x t ↦ (u x t : ℂ))) :
    IsMeeWaveRealSolution c0 p u := by
  intro x t
  have hX : ∀ (v : ℝ → ℝ → ℝ) (x' t' : ℝ),
      partialX (fun a b ↦ (v a b : ℂ)) x' t' = ((partialX v x' t' : ℝ) : ℂ) :=
    fun v x' t' ↦ deriv_ofReal_line (fun s ↦ v s t') x'
  have hT : ∀ (v : ℝ → ℝ → ℝ) (x' t' : ℝ),
      partialT (fun a b ↦ (v a b : ℂ)) x' t' = ((partialT v x' t' : ℝ) : ℂ) :=
    fun v x' t' ↦ deriv_ofReal_line (fun s ↦ v x' s) t'
  have hXX : ∀ (v : ℝ → ℝ → ℝ) (x' t' : ℝ),
      partialXX (fun a b ↦ (v a b : ℂ)) x' t' = ((partialXX v x' t' : ℝ) : ℂ) := by
    intro v x' t'
    rw [partialXX_def, partialXX_def]
    have hfun : partialX (fun a b ↦ (v a b : ℂ)) =
        fun a b ↦ ((partialX v a b : ℝ) : ℂ) := by
      ext a b; exact hX v a b
    rw [hfun, hX]
  have hTT : ∀ (v : ℝ → ℝ → ℝ) (x' t' : ℝ),
      partialTT (fun a b ↦ (v a b : ℂ)) x' t' = ((partialTT v x' t' : ℝ) : ℂ) := by
    intro v x' t'
    rw [partialTT_def, partialTT_def]
    have hfun : partialT (fun a b ↦ (v a b : ℂ)) =
        fun a b ↦ ((partialT v a b : ℝ) : ℂ) := by
      ext a b; exact hT v a b
    rw [hfun, hT]
  have h0 := hc x t
  simp only [meeWaveResidual] at h0
  have hTTu : partialTT (fun a b ↦ (u a b : ℂ)) =
      fun a b ↦ ((partialTT u a b : ℝ) : ℂ) := by
    ext a b; exact hTT u a b
  rw [hTT u x t, hXX u x t, hTTu] at h0
  have hcomb : (fun x' t' ↦ ((c0 : ℂ) ^ 2 / 2) * (u x' t' : ℂ) ^ 2 +
      (p : ℂ) * ((partialTT u x' t' : ℝ) : ℂ)) =
      fun x' t' ↦ (((c0 ^ 2 / 2) * (u x' t') ^ 2 +
        p * (partialTT u x' t' : ℝ) : ℝ) : ℂ) := by
    ext x' t'; push_cast; ring
  rw [hcomb, hXX] at h0
  apply Complex.ofReal_eq_zero.mp
  simp only [meeWaveResidualReal]
  push_cast
  exact h0

end

end Papers.arxiv_1707_05686
