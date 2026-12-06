module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v1, https://arxiv.org/abs/1705.02373v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.Riccati

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Planar Linear Periodic Systems, Floquet Multipliers, and Associated Riccati Equations

This module formalizes the Section 1 foundations of planar periodic linear systems and their
associated scalar Riccati equations from Araujo, Lemos, Alves, and Pedroso (`arXiv:1705.02373v1`),
building on `PaperLib.Analysis.ODE.Floquet` and `PaperLib.Analysis.ODE.Riccati`.

## Main declarations

* `Papers.arxiv_1705_02373.planarMatrix`: the `2 × 2` coefficient matrix `P(t)` of the planar
  linear system `\dot{u} = p_{11}(t) u + p_{12}(t) v`, `\dot{v} = p_{21}(t) u + p_{22}(t) v`,
  with entrywise `@[simp, grind =]` evaluation lemmas, trace, continuity, and periodicity.
* `Papers.arxiv_1705_02373.IsPlanarLinearSolOn`, `Papers.arxiv_1705_02373.IsPlanarLinearSol`:
  local and global solution predicates for the planar linear differential system, together with
  the matrix vector ODE bridge to `HasDerivAt x (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t *ᵥ x t) t`.
* `Papers.arxiv_1705_02373.IsNormalSol`, `Papers.arxiv_1705_02373.IsFloquetMultiplier`:
  normal solutions `(u, v)` with multiplier `\lambda` and complex Floquet multipliers as roots of
  the characteristic polynomial of the planar monodromy matrix `TauCeti.monodromyOp P T 0`, plus
  `Papers.arxiv_1705_02373.IsNormalSol.isFloquetMultiplier` and
  `Papers.arxiv_1705_02373.prod_floquetMultipliers_eq_exp_integral_trace` (the Liouville–Floquet
  product formula `\lambda_1 \lambda_2 = \exp \int_0^T \mathrm{tr}\, P(t)\,dt`).
* `Papers.arxiv_1705_02373.assocRiccatiA`, `Papers.arxiv_1705_02373.assocRiccatiB`,
  `Papers.arxiv_1705_02373.assocRiccatiC`, `Papers.arxiv_1705_02373.IsAssocRiccatiSolOn`,
  `Papers.arxiv_1705_02373.IsAssocRiccatiSol`: the associated scalar Riccati equation
  `\dot{x} = p_{12}(t) + (p_{11}(t) - p_{22}(t)) x - p_{21}(t) x^2`.
* `Papers.arxiv_1705_02373.prop1_1_part1_counterexample`,
  `Papers.arxiv_1705_02373.prop1_1_part1`, `Papers.arxiv_1705_02373.prop1_1_part2`,
  `Papers.arxiv_1705_02373.prop1_1_part3`: Proctor's correspondence between planar linear
  solutions and associated Riccati solutions, including a counterexample to the literal
  nonvanishing hypothesis in part (1) when `\varphi_2` vanishes identically while
  `\varphi_1 \neq 0`, the sharp repaired statement requiring `\varphi_2(t) \neq 0`, the
  exponential reconstruction (2), and the periodic normal-solution / Floquet-multiplier
  theorem (3).

## Source correspondence

- Specification file: `arXiv:1705.02373v1` (`main.tex`, Section 1, lines 234–296).
- Planar linear periodic system (Eq. (1)): `planarMatrix`, `IsPlanarLinearSolOn`,
  `IsPlanarLinearSol`, `IsNormalSol`, `IsFloquetMultiplier`.
- Floquet multiplier product identity (Eq. (2)):
  `prod_floquetMultipliers_eq_exp_integral_trace`.
- Associated Riccati equation (Eq. (3), Eq. (4)): `assocRiccatiA`, `assocRiccatiB`,
  `assocRiccatiC`, `IsAssocRiccatiSolOn`, `IsAssocRiccatiSol`.
- Proctor's Riccati–Floquet correspondence (Proposition 1.1, Eq. (5)):
  `prop1_1_part1_counterexample`, `prop1_1_part1`, `prop1_1_part2`, `prop1_1_part3`.

## Formalization notes

- In Section 1 (Proposition 1.1, part (1)), the source states that if
  `\varphi = (\varphi_1, \varphi_2)` solves the planar system, then `\sigma = \varphi_1 / \varphi_2`
  solves the associated Riccati equation on any interval where `\varphi` does not vanish. For the
  constant-coefficient system `\dot{u} = v`, `\dot{v} = 0` (`p_{11} = p_{21} = p_{22} = 0`,
  `p_{12} = 1`), `\varphi = (1, 0)` is nowhere zero on `\mathbb{R}`, yet `\varphi_2 \equiv 0` and
  `\varphi_1 / \varphi_2` fails to solve `\dot{x} = 1`. The hypothesis required is
  `\varphi_2(t) \neq 0` on the interval (`prop1_1_part1_counterexample`, `prop1_1_part1`).
-/

@[expose] public section

open Set intervalIntegral Polynomial
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1705_02373

/-! ### 1. Planar Linear System, Normal Solutions, and Floquet Multipliers -/

/-- The `2 × 2` coefficient matrix `P(t)` of the planar linear differential system
`u'(t) = p₁₁(t) u(t) + p₁₂(t) v(t)`, `v'(t) = p₂₁(t) u(t) + p₂₂(t) v(t)`. -/
def planarMatrix (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then p₁₁ t else p₁₂ t) else (if j = 0 then p₂₁ t else p₂₂ t)

/-- Unfolded `Matrix.of` formula for `planarMatrix`. -/
theorem planarMatrix_def (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then p₁₁ t else p₁₂ t) else (if j = 0 then p₂₁ t else p₂₂ t) := by
  rfl

/-- Top-left `(0, 0)` entry of `planarMatrix`. -/
@[simp, grind =] theorem planarMatrix_apply_zero_zero (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t 0 0 = p₁₁ t := by rfl

/-- Top-right `(0, 1)` entry of `planarMatrix`. -/
@[simp, grind =] theorem planarMatrix_apply_zero_one (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t 0 1 = p₁₂ t := by rfl

/-- Bottom-left `(1, 0)` entry of `planarMatrix`. -/
@[simp, grind =] theorem planarMatrix_apply_one_zero (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t 1 0 = p₂₁ t := by rfl

/-- Bottom-right `(1, 1)` entry of `planarMatrix`. -/
@[simp, grind =] theorem planarMatrix_apply_one_one (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t 1 1 = p₂₂ t := by rfl

/-- The trace of `planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t` equals `p₁₁ t + p₂₂ t`. -/
@[simp, grind =] theorem trace_planarMatrix (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t).trace = p₁₁ t + p₂₂ t := by
  simp [Matrix.trace_fin_two]

/-- Continuity of the four coefficient functions transfers to `planarMatrix`. -/
theorem continuous_planarMatrix {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ}
    (hp₁₁ : Continuous p₁₁) (hp₁₂ : Continuous p₁₂)
    (hp₂₁ : Continuous p₂₁) (hp₂₂ : Continuous p₂₂) :
    Continuous (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    first
    | simpa using hp₁₁
    | simpa using hp₁₂
    | simpa using hp₂₁
    | simpa using hp₂₂

/-- Periodicity of the four coefficient functions transfers to `planarMatrix`. -/
theorem periodic_planarMatrix {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ} {T : ℝ}
    (hp₁₁ : Function.Periodic p₁₁ T) (hp₁₂ : Function.Periodic p₁₂ T)
    (hp₂₁ : Function.Periodic p₂₁ T) (hp₂₂ : Function.Periodic p₂₂ T) :
    Function.Periodic (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T := fun t ↦ by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp₁₁ t, hp₁₂ t, hp₂₁ t, hp₂₂ t]

/-- A pair `(u, v)` of real functions solves the planar linear differential system
`u' = p₁₁ * u + p₁₂ * v`, `v' = p₂₁ * u + p₂₂ * v` on a subset `S ⊆ ℝ` if both component
derivatives hold within `S` at every `t ∈ S`. -/
def IsPlanarLinearSolOn (p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt u (p₁₁ t * u t + p₁₂ t * v t) S t ∧
    HasDerivWithinAt v (p₂₁ t * u t + p₂₂ t * v t) S t

/-- Unfolded defining formula for `IsPlanarLinearSolOn`. -/
theorem isPlanarLinearSolOn_def (p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ) (S : Set ℝ) :
    IsPlanarLinearSolOn p₁₁ p₁₂ p₂₁ p₂₂ u v S =
      (∀ t ∈ S, HasDerivWithinAt u (p₁₁ t * u t + p₁₂ t * v t) S t ∧
        HasDerivWithinAt v (p₂₁ t * u t + p₂₂ t * v t) S t) := by rfl

/-- Characterization of `IsPlanarLinearSolOn` via pointwise `HasDerivWithinAt` on `S`. -/
@[grind =] theorem isPlanarLinearSolOn_iff {p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ} {S : Set ℝ} :
    IsPlanarLinearSolOn p₁₁ p₁₂ p₂₁ p₂₂ u v S ↔
      ∀ t ∈ S, HasDerivWithinAt u (p₁₁ t * u t + p₁₂ t * v t) S t ∧
        HasDerivWithinAt v (p₂₁ t * u t + p₂₂ t * v t) S t := by rfl

/-- A pair `(u, v)` of real functions solves the planar linear differential system globally on `ℝ`
if `u'(t) = p₁₁(t) u(t) + p₁₂(t) v(t)` and `v'(t) = p₂₁(t) u(t) + p₂₂(t) v(t)` at every `t : ℝ`. -/
def IsPlanarLinearSol (p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (p₁₁ t * u t + p₁₂ t * v t) t ∧
    HasDerivAt v (p₂₁ t * u t + p₂₂ t * v t) t

/-- Unfolded defining formula for `IsPlanarLinearSol`. -/
theorem isPlanarLinearSol_def (p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ) :
    IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v =
      (∀ t : ℝ, HasDerivAt u (p₁₁ t * u t + p₁₂ t * v t) t ∧
        HasDerivAt v (p₂₁ t * u t + p₂₂ t * v t) t) := by rfl

/-- Characterization of `IsPlanarLinearSol` via pointwise `HasDerivAt` on `ℝ`. -/
@[grind =] theorem isPlanarLinearSol_iff {p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ} :
    IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v ↔
      ∀ t : ℝ, HasDerivAt u (p₁₁ t * u t + p₁₂ t * v t) t ∧
        HasDerivAt v (p₂₁ t * u t + p₂₂ t * v t) t := by rfl

/-- Solving the planar linear system within `Set.univ` is equivalent to solving it globally. -/
theorem isPlanarLinearSolOn_univ {p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ} :
    IsPlanarLinearSolOn p₁₁ p₁₂ p₂₁ p₂₂ u v Set.univ ↔
      IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v := by
  simp [isPlanarLinearSolOn_iff, isPlanarLinearSol_iff, hasDerivWithinAt_univ]

/-- Equivalence between `IsPlanarLinearSol` for `(u, v)` and the `2 × 2` matrix vector differential
equation `x'(t) = planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t *ᵥ x(t)` for `x(t) = (u(t), v(t))`. -/
theorem isPlanarLinearSol_iff_hasDerivAt_mulVec {p₁₁ p₁₂ p₂₁ p₂₂ u v : ℝ → ℝ} :
    IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v ↔
      ∀ t : ℝ, HasDerivAt (fun s (i : Fin 2) ↦ if i = 0 then u s else v s)
        (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t *ᵥ fun i : Fin 2 ↦ if i = 0 then u t else v t) t := by
  rw [isPlanarLinearSol_iff]
  refine forall_congr' fun t ↦ ?_
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ
      (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t *ᵥ fun i : Fin 2 ↦ if i = 0 then u t else v t) =
      ContinuousLinearMap.pi fun i : Fin 2 ↦ ContinuousLinearMap.toSpanSingleton ℝ
        ((planarMatrix p₁₁ p₁₂ p₂₁ p₂₂ t *ᵥ fun j : Fin 2 ↦ if j = 0 then u t else v t) i) :=
    ContinuousLinearMap.ext fun r ↦ funext fun i ↦ by simp
  rw [hasDerivAt_iff_hasFDerivAt (f := fun s (i : Fin 2) ↦ if i = 0 then u s else v s),
    hclm, hasFDerivAt_pi]
  constructor
  · rintro ⟨hu, hv⟩ i
    rw [← hasDerivAt_iff_hasFDerivAt]
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hu
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        hasDerivAt_iff_hasFDerivAt.mpr (h 0)
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        hasDerivAt_iff_hasFDerivAt.mpr (h 1)

/-- A nontrivial global solution `(u, v)` of the planar linear system is a **normal solution** over
period `T` with real multiplier `lam` if `(u(t + T), v(t + T)) = lam • (u(t), v(t))` for all `t`. -/
def IsNormalSol (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (T lam : ℝ) (u v : ℝ → ℝ) : Prop :=
  IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v ∧ (∃ t, u t ≠ 0 ∨ v t ≠ 0) ∧
    ∀ t, u (t + T) = lam * u t ∧ v (t + T) = lam * v t

/-- Unfolded defining formula for `IsNormalSol`. -/
theorem isNormalSol_def (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (T lam : ℝ) (u v : ℝ → ℝ) :
    IsNormalSol p₁₁ p₁₂ p₂₁ p₂₂ T lam u v =
      (IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v ∧ (∃ t, u t ≠ 0 ∨ v t ≠ 0) ∧
        ∀ t, u (t + T) = lam * u t ∧ v (t + T) = lam * v t) := by rfl

/-- Characterization of `IsNormalSol`. -/
@[grind =] theorem isNormalSol_iff {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ} {T lam : ℝ} {u v : ℝ → ℝ} :
    IsNormalSol p₁₁ p₁₂ p₂₁ p₂₂ T lam u v ↔
      IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v ∧ (∃ t, u t ≠ 0 ∨ v t ≠ 0) ∧
        ∀ t, u (t + T) = lam * u t ∧ v (t + T) = lam * v t := by rfl

/-- A complex number `lam : ℂ` is a **Floquet multiplier** of the planar linear system over period
`T` if it is a root of the characteristic polynomial of the monodromy matrix
`TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0`. -/
noncomputable def IsFloquetMultiplier (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (T : ℝ) (lam : ℂ) : Prop :=
  ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map Complex.ofReal).charpoly.eval lam =
    0

/-- Unfolded characteristic-polynomial definition of `IsFloquetMultiplier`. -/
theorem isFloquetMultiplier_def (p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ) (T : ℝ) (lam : ℂ) :
    IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T lam =
      (((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
        Complex.ofReal).charpoly.eval lam = 0) := by rfl

/-- Characterization of `IsFloquetMultiplier` as a root of the monodromy characteristic
polynomial. -/
@[grind =] theorem isFloquetMultiplier_iff {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ} {T : ℝ} {lam : ℂ} :
    IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T lam ↔
      ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
        Complex.ofReal).charpoly.eval lam = 0 := by rfl

/-- Every real normal solution `(u, v)` with multiplier `lam : ℝ` of a continuous planar linear
system determines a nonzero initial eigenvector `(u 0, v 0)` of the monodromy matrix at `t₀ = 0`,
and hence `(lam : ℂ)` is a Floquet multiplier (`IsFloquetMultiplier`). -/
theorem IsNormalSol.isFloquetMultiplier {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ}
    (hp₁₁ : Continuous p₁₁) (hp₁₂ : Continuous p₁₂)
    (hp₂₁ : Continuous p₂₁) (hp₂₂ : Continuous p₂₂)
    {T lam : ℝ} {u v : ℝ → ℝ} (hnorm : IsNormalSol p₁₁ p₁₂ p₂₁ p₂₂ T lam u v) :
    IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ T (lam : ℂ) := by
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP : Continuous P := continuous_planarMatrix hp₁₁ hp₁₂ hp₂₁ hp₂₂
  let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then u t else v t
  have hx_deriv : ∀ t, HasDerivAt x (P t *ᵥ x t) t :=
    isPlanarLinearSol_iff_hasDerivAt_mulVec.mp hnorm.1
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := hnorm.2.1
    have hxt : x t = 0 := by
      rw [TauCeti.eq_dysonSeriesLeft_mulVec hP hx_deriv t, h0, Matrix.mulVec_zero]
    rcases ht with hu | hv
    · exact hu (by simpa [x] using congrFun hxt 0)
    · exact hv (by simpa [x] using congrFun hxt 1)
  have heig : TauCeti.monodromyOp P T 0 *ᵥ x 0 = lam • x 0 := by
    rw [TauCeti.monodromyOp_zero_right, ← TauCeti.eq_dysonSeriesLeft_mulVec hP hx_deriv T]
    ext i
    fin_cases i
    · simpa [x] using (hnorm.2.2 0).1
    · simpa [x] using (hnorm.2.2 0).2
  have hdet0 : (TauCeti.monodromyOp P T 0 - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x 0, hx0_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  have hquad : lam ^ 2 - (TauCeti.monodromyOp P T 0).trace * lam +
      (TauCeti.monodromyOp P T 0).det = 0 := by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two (TauCeti.monodromyOp P T 0) 1 lam
    simp only [one_smul, one_pow, one_mul] at hp
    linarith
  have htr_map : ((TauCeti.monodromyOp P T 0).map Complex.ofReal).trace =
      Complex.ofReal (TauCeti.monodromyOp P T 0).trace := by
    simp [Matrix.trace_fin_two]
  have hdet_map : ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det =
      Complex.ofReal (TauCeti.monodromyOp P T 0).det := by
    simp [Matrix.det_fin_two]
  rw [isFloquetMultiplier_iff, Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  change (lam : ℂ) ^ 2 - ((TauCeti.monodromyOp P T 0).map Complex.ofReal).trace * (lam : ℂ) +
    ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det = 0
  rw [htr_map, hdet_map]
  exact_mod_cast hquad

/-- **Liouville–Floquet product formula**: for continuous `T`-periodic coefficients `pᵢⱼ` and any
two complex roots `lam₁, lam₂ : ℂ` (counting multiplicity) of the characteristic polynomial of the
planar monodromy matrix, `lam₁ * lam₂ = Complex.exp (∫ t in 0..T, (p₁₁ t + p₂₂ t))`. -/
theorem prod_floquetMultipliers_eq_exp_integral_trace {p₁₁ p₁₂ p₂₁ p₂₂ : ℝ → ℝ}
    (hp₁₁ : Continuous p₁₁) (hp₁₂ : Continuous p₁₂)
    (hp₂₁ : Continuous p₂₁) (hp₂₂ : Continuous p₂₂)
    {T : ℝ}
    (hp₁₁_per : Function.Periodic p₁₁ T) (hp₁₂_per : Function.Periodic p₁₂ T)
    (hp₂₁_per : Function.Periodic p₂₁ T) (hp₂₂_per : Function.Periodic p₂₂ T)
    {lam₁ lam₂ : ℂ}
    (hpoly : (Polynomial.X - Polynomial.C lam₁) * (Polynomial.X - Polynomial.C lam₂) =
      ((TauCeti.monodromyOp (planarMatrix p₁₁ p₁₂ p₂₁ p₂₂) T 0).map
        Complex.ofReal).charpoly) :
    lam₁ * lam₂ = Complex.exp (∫ t in 0..T, (p₁₁ t + p₂₂ t)) := by
  let P := planarMatrix p₁₁ p₁₂ p₂₁ p₂₂
  have hP : Continuous P := continuous_planarMatrix hp₁₁ hp₁₂ hp₂₁ hp₂₂
  have hP_per : Function.Periodic P T :=
    periodic_planarMatrix hp₁₁_per hp₁₂_per hp₂₁_per hp₂₂_per
  have heval := congrArg (fun f : Polynomial ℂ ↦ f.eval 0) hpoly
  rw [Matrix.charpoly_fin_two] at heval
  simp only [eval_mul, eval_sub, eval_X, eval_C, zero_sub, neg_mul_neg, eval_add, eval_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, zero_add] at heval
  have hdet_map : ((TauCeti.monodromyOp P T 0).map Complex.ofReal).det =
      Complex.ofReal (TauCeti.monodromyOp P T 0).det := by
    simp [Matrix.det_fin_two]
  have hdet := TauCeti.det_monodromyOp_eq_exp_integral_trace hP hP_per 0
  simp only [P, trace_planarMatrix] at hdet
  have hrhs : Complex.exp (∫ t in 0..T, ((p₁₁ t : ℂ) + (p₂₂ t : ℂ))) =
      Complex.ofReal (Real.exp (∫ t in 0..T, (p₁₁ t + p₂₂ t))) := by
    simp_rw [← Complex.ofReal_add]
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_exp]
  rw [heval, hdet_map, hdet, hrhs]

/-! ### 2. Associated Scalar Riccati Equation and Proctor's Correspondence -/

/-- Quadratic coefficient `a(t) = -p₂₁(t)` of the scalar Riccati equation associated with the
planar linear system. -/
def assocRiccatiA (p₂₁ : ℝ → ℝ) (t : ℝ) : ℝ := -p₂₁ t

/-- Unfolded defining formula for `assocRiccatiA`. -/
theorem assocRiccatiA_def (p₂₁ : ℝ → ℝ) (t : ℝ) : assocRiccatiA p₂₁ t = -p₂₁ t := by rfl

/-- Linear coefficient `b(t) = p₁₁(t) - p₂₂(t)` of the scalar Riccati equation associated with the
planar linear system. -/
def assocRiccatiB (p₁₁ p₂₂ : ℝ → ℝ) (t : ℝ) : ℝ := p₁₁ t - p₂₂ t

/-- Unfolded defining formula for `assocRiccatiB`. -/
theorem assocRiccatiB_def (p₁₁ p₂₂ : ℝ → ℝ) (t : ℝ) :
    assocRiccatiB p₁₁ p₂₂ t = p₁₁ t - p₂₂ t := by rfl

/-- Constant term `c(t) = p₁₂(t)` of the scalar Riccati equation associated with the planar
linear system. -/
def assocRiccatiC (p₁₂ : ℝ → ℝ) (t : ℝ) : ℝ := p₁₂ t

/-- Unfolded defining formula for `assocRiccatiC`. -/
theorem assocRiccatiC_def (p₁₂ : ℝ → ℝ) (t : ℝ) : assocRiccatiC p₁₂ t = p₁₂ t := by rfl

/-- A function `σ : ℝ → ℝ` solves the associated scalar Riccati equation
`x' = p₁₂(t) + (p₁₁(t) - p₂₂(t)) x - p₂₁(t) x ^ 2` on a subset `S ⊆ ℝ`. -/
def IsAssocRiccatiSolOn (p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ODE.IsRiccatiSolOn (assocRiccatiC p₁₂) (assocRiccatiB p₁₁ p₂₂) (assocRiccatiA p₂₁) σ S

/-- Unfolded defining formula for `IsAssocRiccatiSolOn`. -/
theorem isAssocRiccatiSolOn_def (p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ) (S : Set ℝ) :
    IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ σ S =
      ODE.IsRiccatiSolOn (assocRiccatiC p₁₂) (assocRiccatiB p₁₁ p₂₂) (assocRiccatiA p₂₁) σ S := by
  rfl

/-- Characterization of `IsAssocRiccatiSolOn` via pointwise `HasDerivWithinAt` on `S`. -/
@[grind =] theorem isAssocRiccatiSolOn_iff {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ} {S : Set ℝ} :
    IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ σ S ↔
      ∀ t ∈ S, HasDerivWithinAt σ
        (p₁₂ t + (p₁₁ t - p₂₂ t) * σ t + (-p₂₁ t) * σ t ^ 2) S t :=
  ODE.isRiccatiSolOn_iff

/-- A function `σ : ℝ → ℝ` solves the associated scalar Riccati equation
`x' = p₁₂(t) + (p₁₁(t) - p₂₂(t)) x - p₂₁(t) x ^ 2` globally on `ℝ`. -/
def IsAssocRiccatiSol (p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ) : Prop :=
  ODE.IsRiccatiSol (assocRiccatiC p₁₂) (assocRiccatiB p₁₁ p₂₂) (assocRiccatiA p₂₁) σ

/-- Unfolded defining formula for `IsAssocRiccatiSol`. -/
theorem isAssocRiccatiSol_def (p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ) :
    IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ =
      ODE.IsRiccatiSol (assocRiccatiC p₁₂) (assocRiccatiB p₁₁ p₂₂) (assocRiccatiA p₂₁) σ := by
  rfl

/-- Characterization of `IsAssocRiccatiSol` via pointwise `HasDerivAt` on `ℝ`. -/
@[grind =] theorem isAssocRiccatiSol_iff {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ} :
    IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ ↔
      ∀ t : ℝ, HasDerivAt σ (p₁₂ t + (p₁₁ t - p₂₂ t) * σ t + (-p₂₁ t) * σ t ^ 2) t :=
  ODE.isRiccatiSol_iff

/-- Solving the associated Riccati equation within `Set.univ` is equivalent to solving it
globally. -/
theorem isAssocRiccatiSolOn_univ {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ} :
    IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ σ Set.univ ↔
      IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ :=
  ODE.isRiccatiSolOn_univ

/-- Counterexample showing that nonvanishing of the vector `(φ₁, φ₂)` alone does not suffice for
`φ₁ / φ₂` to solve the associated Riccati equation: for `u' = v`, `v' = 0`, `φ = (1, 0)` is a
nowhere-zero global solution, yet `φ₂ ≡ 0` and `φ₁ / φ₂` fails to solve `x' = 1` on `ℝ`. -/
theorem prop1_1_part1_counterexample :
    let p₁₁ : ℝ → ℝ := fun _ ↦ 0
    let p₁₂ : ℝ → ℝ := fun _ ↦ 1
    let p₂₁ : ℝ → ℝ := fun _ ↦ 0
    let p₂₂ : ℝ → ℝ := fun _ ↦ 0
    let φ₁ : ℝ → ℝ := fun _ ↦ 1
    let φ₂ : ℝ → ℝ := fun _ ↦ 0
    IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ φ₁ φ₂ ∧
      (∀ t : ℝ, φ₁ t ≠ 0 ∨ φ₂ t ≠ 0) ∧
      (∀ t : ℝ, φ₂ t = 0) ∧
      ¬ IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ (fun t ↦ φ₁ t / φ₂ t) Set.univ := by
  dsimp only
  refine ⟨fun t ↦ ⟨?_, ?_⟩, fun _ ↦ Or.inl one_ne_zero, fun _ ↦ rfl, fun h ↦ ?_⟩
  · simpa using hasDerivAt_const t (1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)
  · have h0 := hasDerivWithinAt_univ.mp (isAssocRiccatiSolOn_iff.mp h 0 (mem_univ 0))
    have heq := h0.unique (hasDerivAt_const 0 ((1 : ℝ) / 0))
    simp at heq

/-- **Proctor's planar-to-Riccati quotient correspondence**: if `(φ₁, φ₂)` solves the planar
linear system on `I` and `φ₂(t) ≠ 0` for all `t ∈ I`, then `σ(t) = φ₁(t) / φ₂(t)` solves the
associated scalar Riccati equation on `I`. -/
theorem prop1_1_part1 {p₁₁ p₁₂ p₂₁ p₂₂ φ₁ φ₂ : ℝ → ℝ} {I : Set ℝ}
    (hsol : IsPlanarLinearSolOn p₁₁ p₁₂ p₂₁ p₂₂ φ₁ φ₂ I)
    (hφ₂_ne : ∀ t ∈ I, φ₂ t ≠ 0) :
    IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ (fun t ↦ φ₁ t / φ₂ t) I := by
  rw [isAssocRiccatiSolOn_iff]
  intro t ht
  obtain ⟨hφ₁, hφ₂⟩ := hsol t ht
  have hne : φ₂ t ≠ 0 := hφ₂_ne t ht
  refine (hφ₁.div hφ₂ hne).congr_deriv ?_
  field_simp [hne]
  ring

private lemma hasDerivWithinAt_integral_of_convex {J : Set ℝ} (hJ : Convex ℝ J)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) J t := by
  have hJc : J.OrdConnected := hJ.ordConnected
  have hunion : J = (J ∩ Ici t) ∪ (J ∩ Iic t) :=
    Set.ext fun x ↦ ⟨fun hx ↦ (le_total t x).imp (⟨hx, ·⟩) (⟨hx, ·⟩), (·.elim And.left And.left)⟩
  have h_int : IntervalIntegrable g MeasureTheory.volume t₀ t :=
    (hg.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable
  have h_sing : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) {t} t := by
    rw [hasDerivWithinAt_iff_isLittleO]; simp [nhdsWithin_singleton]
  have h_icc {a b : ℝ} (hsub : Icc a b ⊆ J) (hmem : t ∈ Icc a b) :
      HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Icc a b) t :=
    have hftc : Fact (t ∈ Icc a b) := ⟨hmem⟩
    intervalIntegral.integral_hasDerivWithinAt_right h_int
      ((hg.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hg t ht).mono hsub)
  have h_right : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Ici t) t := by
    by_cases hex : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := hex
      exact ((h_icc (hJc.out ht hb) ⟨le_rfl, htb.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE htb)).mono inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, htx⟩ ↦ mem_singleton_iff.mpr (le_antisymm (hex x hxJ) htx)
  have h_left : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (J ∩ Iic t) t := by
    by_cases hex : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := hex
      exact ((h_icc (hJc.out ha ht) ⟨hat.le, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE hat)).mono inter_subset_right
    · push Not at hex
      exact h_sing.mono fun x ⟨hxJ, hxt⟩ ↦ mem_singleton_iff.mpr (le_antisymm hxt (hex x hxJ))
  exact hunion ▸ h_right.union h_left

/-- **Proctor's Riccati-to-planar exponential reconstruction**: if `σ` solves the associated
scalar Riccati equation on a convex interval `I` containing `k`, and `p₂₁, p₂₂` are continuous on
`I`, then `u(t) = σ(t) exp(∫_k^t (p₂₁(s) σ(s) + p₂₂(s)) ds)` and
`v(t) = exp(∫_k^t (p₂₁(s) σ(s) + p₂₂(s)) ds)` solve the planar linear system on `I`. -/
theorem prop1_1_part2 {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ} {I : Set ℝ} {k : ℝ}
    (hσ : IsAssocRiccatiSolOn p₁₁ p₁₂ p₂₁ p₂₂ σ I)
    (hI : Convex ℝ I) (hk : k ∈ I)
    (hp₂₁ : ContinuousOn p₂₁ I) (hp₂₂ : ContinuousOn p₂₂ I) :
    let u : ℝ → ℝ := fun t ↦ σ t * Real.exp (∫ s in k..t, (p₂₁ s * σ s + p₂₂ s))
    let v : ℝ → ℝ := fun t ↦ Real.exp (∫ s in k..t, (p₂₁ s * σ s + p₂₂ s))
    IsPlanarLinearSolOn p₁₁ p₁₂ p₂₁ p₂₂ u v I := by
  dsimp only
  have hg : ContinuousOn (fun s ↦ p₂₁ s * σ s + p₂₂ s) I :=
    (hp₂₁.mul hσ.continuousOn).add hp₂₂
  intro t ht
  have hint : HasDerivWithinAt (fun r ↦ ∫ s in k..r, (p₂₁ s * σ s + p₂₂ s))
      (p₂₁ t * σ t + p₂₂ t) I t :=
    hasDerivWithinAt_integral_of_convex hI hg hk ht
  have hv : HasDerivWithinAt (fun r ↦ Real.exp (∫ s in k..r, (p₂₁ s * σ s + p₂₂ s)))
      ((p₂₁ t * σ t + p₂₂ t) * Real.exp (∫ s in k..t, (p₂₁ s * σ s + p₂₂ s))) I t :=
    (hint.exp).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · refine ((isAssocRiccatiSolOn_iff.mp hσ t ht).mul hv).congr_deriv ?_
    ring
  · refine hv.congr_deriv ?_
    ring

/-- **Periodic Riccati solution to normal solution and Floquet multiplier**: if `p₁₁, p₁₂, p₂₁, p₂₂`
are continuous, `p₂₁` and `p₂₂` are `T`-periodic (`0 < T`), `n : ℕ` (`0 < n`), `σ` is a global
`(n * T)`-periodic solution of the associated scalar Riccati equation, and `f` is the mean value of
`p₂₁ * σ + p₂₂` over `[0, n * T]`, then the reconstructed pair `(u, v)` anchored at `0` is a normal
solution over period `n * T` with Floquet multiplier `exp(n * T * f)`. -/
theorem prop1_1_part3 {p₁₁ p₁₂ p₂₁ p₂₂ σ : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (hp₁₁ : Continuous p₁₁) (hp₁₂ : Continuous p₁₂)
    (hp₂₁ : Continuous p₂₁) (hp₂₂ : Continuous p₂₂)
    (hT : 0 < T) (hn : 0 < n)
    (hp₂₁_per : Function.Periodic p₂₁ T) (hp₂₂_per : Function.Periodic p₂₂ T)
    (hσ : IsAssocRiccatiSol p₁₁ p₁₂ p₂₁ p₂₂ σ)
    (hσ_per : Function.Periodic σ ((n : ℝ) * T)) :
    let P : ℝ := (n : ℝ) * T
    let f : ℝ := P⁻¹ * ∫ s in 0..P, (p₂₁ s * σ s + p₂₂ s)
    let u : ℝ → ℝ := fun t ↦ σ t * Real.exp (∫ s in 0..t, (p₂₁ s * σ s + p₂₂ s))
    let v : ℝ → ℝ := fun t ↦ Real.exp (∫ s in 0..t, (p₂₁ s * σ s + p₂₂ s))
    IsNormalSol p₁₁ p₁₂ p₂₁ p₂₂ P (Real.exp (P * f)) u v ∧
      IsFloquetMultiplier p₁₁ p₁₂ p₂₁ p₂₂ P (Real.exp (P * f)) := by
  dsimp only
  set P : ℝ := (n : ℝ) * T
  set g : ℝ → ℝ := fun s ↦ p₂₁ s * σ s + p₂₂ s
  set f : ℝ := P⁻¹ * ∫ s in 0..P, g s
  set u : ℝ → ℝ := fun t ↦ σ t * Real.exp (∫ s in 0..t, g s)
  set v : ℝ → ℝ := fun t ↦ Real.exp (∫ s in 0..t, g s)
  have hP_pos : 0 < P := mul_pos (Nat.cast_pos.mpr hn) hT
  have hPf : P * f = ∫ s in 0..P, g s := mul_inv_cancel_left₀ hP_pos.ne' _
  have hg_cont : Continuous g := (hp₂₁.mul hσ.continuous).add hp₂₂
  have hg_per : Function.Periodic g P := fun s ↦ by
    simp only [g, P, hp₂₁_per.nat_mul n s, hp₂₂_per.nat_mul n s, hσ_per s]
  have hsol : IsPlanarLinearSol p₁₁ p₁₂ p₂₁ p₂₂ u v :=
    isPlanarLinearSolOn_univ.mp
      (prop1_1_part2 (hσ.isRiccatiSolOn Set.univ) convex_univ (mem_univ 0)
        hp₂₁.continuousOn hp₂₂.continuousOn)
  have hne : ∃ t, u t ≠ 0 ∨ v t ≠ 0 := ⟨0, Or.inr (by simp [v])⟩
  have hshift : ∀ t, u (t + P) = Real.exp (P * f) * u t ∧
      v (t + P) = Real.exp (P * f) * v t := by
    intro t
    have hint_add : ∫ s in 0..(t + P), g s = (∫ s in 0..P, g s) + (∫ s in 0..t, g s) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 P)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) P (t + P))
      have hper_int : ∫ s in P..(t + P), g s = ∫ s in 0..t, g s := by
        have hcomp := intervalIntegral.integral_comp_add_right g P (a := 0) (b := t)
        have hg_eq : (fun s ↦ g (s + P)) = g := funext hg_per
        rw [zero_add, hg_eq] at hcomp
        exact hcomp.symm
      rw [← hadj, hper_int]
    have hv_shift : v (t + P) = Real.exp (P * f) * v t := by
      simp only [v, hint_add, hPf, Real.exp_add]
    refine ⟨?_, hv_shift⟩
    simp only [u, hσ_per t]
    rw [show Real.exp (∫ s in 0..(t + P), g s) = v (t + P) from rfl, hv_shift]
    ring
  have hnorm : IsNormalSol p₁₁ p₁₂ p₂₁ p₂₂ P (Real.exp (P * f)) u v := ⟨hsol, hne, hshift⟩
  exact ⟨hnorm, hnorm.isFloquetMultiplier hp₁₁ hp₁₂ hp₂₁ hp₂₂⟩

end Papers.arxiv_1705_02373
