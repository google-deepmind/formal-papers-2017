module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anderson L. A. de Araujo, Abílio Lemos,
   Alexandre Miranda Alves, Kennedy Martins Pedroso, "Some results on Ricatti Equations, Floquet
   Theory and Applications", arXiv:1705.02373v1, https://arxiv.org/abs/1705.02373. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Nonautonomous Stability Predicates, Linear Propagators, and Duhamel Formula

This module defines Lyapunov stability, uniform stability, uniform asymptotic stability, and
instability for nonautonomous differential systems `X' = f t X` on `EuclideanSpace ℝ (Fin n)`,
together with radial ball clamping for local-to-global forward continuation, the continuous linear
propagator `propCLM`, Duhamel's variation-of-constants formula, and periodic propagator
decomposition used in Sections 4 and 5 of Araujo, Lemos, Alves, and Pedroso (`arXiv:1705.02373v1`).

## Main declarations

* `Papers.arxiv_1705_02373.IsNonautSolOn`, `Papers.arxiv_1705_02373.IsLyapunovStableNonaut`,
  `Papers.arxiv_1705_02373.IsUniformlyStableNonaut`,
  `Papers.arxiv_1705_02373.IsUniformlyAsymptoticallyStableNonaut`,
  `Papers.arxiv_1705_02373.IsUnstableNonaut`: stability notions for `X' = f t X` on
  `EuclideanSpace ℝ (Fin n)` asserting both forward global continuation on `[s, ∞)` and
  finite-horizon bounds on `[s, b]`.
* `Papers.arxiv_1705_02373.linearField`, `Papers.arxiv_1705_02373.IsFloquetMultiplierN`,
  `Papers.arxiv_1705_02373.IsSemisimpleEigenvalue`: linear matrix vector fields, complex Floquet
  multipliers of `TauCeti.monodromyOp A T 0`, and semisimple eigenvalues.
* `Papers.arxiv_1705_02373.propCLM`, `Papers.arxiv_1705_02373.eq_propCLM_of_isNonautSolOn_Icc`,
  `Papers.arxiv_1705_02373.eq_propCLM_of_isNonautSolOn`, `Papers.arxiv_1705_02373.duhamel_on_Icc`,
  `Papers.arxiv_1705_02373.clampBall`,
  `Papers.arxiv_1705_02373.exists_global_sol_of_local_lip_and_stay`,
  `Papers.arxiv_1705_02373.exists_period_propagator_bound`: propagator representation,
  variation-of-constants formula, local-Lipschitz continuation, and periodic propagator bounds.

## Source correspondence

- Source file: `arXiv:1705.02373v1` (`main.tex`, Section 4, lines 591–622).

## Formalization notes

None in the definitions and propagator lemmas; see `FloquetStability.lean` and
`LinearizationStability.lean` for formalization notes on Theorems 4.1(i) and 4.2.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Polynomial Real Set Topology
open scoped Matrix Matrix.Norms.Operator Topology

namespace Papers.arxiv_1705_02373

/-! ### 1. Nonautonomous Stability Predicates and Floquet Multipliers -/

section StabilityDefs

/-- A curve `X : ℝ → EuclideanSpace ℝ (Fin n)` is a **solution on `S`** of the nonautonomous
system `X' = f t X` if `X` has derivative within `S` equal to `f t (X t)` at every `t ∈ S`. -/
def IsNonautSolOn {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : ℝ → EuclideanSpace ℝ (Fin n)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivWithinAt X (f t (X t)) S t

/-- Unfolded definition of `IsNonautSolOn`. -/
theorem isNonautSolOn_def {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (X : ℝ → EuclideanSpace ℝ (Fin n)) (S : Set ℝ) :
    IsNonautSolOn f X S = ∀ t ∈ S, HasDerivWithinAt X (f t (X t)) S t := rfl

/-- Characterization of `IsNonautSolOn`. -/
@[grind =] theorem isNonautSolOn_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ} :
    IsNonautSolOn f X S ↔ ∀ t ∈ S, HasDerivWithinAt X (f t (X t)) S t := Iff.rfl

/-- Restricting a solution `IsNonautSolOn f X S` to a subset `T ⊆ S`. -/
theorem IsNonautSolOn.mono {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {X : ℝ → EuclideanSpace ℝ (Fin n)} {S T : Set ℝ}
    (hX : IsNonautSolOn f X S) (hTS : T ⊆ S) : IsNonautSolOn f X T :=
  fun t ht ↦ (hX t (hTS ht)).mono hTS

/-- The trivial solution of `X' = f t X` is **Lyapunov stable at `t₀`** if for every `ε > 0`
there exists `δ > 0` such that:
1. every initial state `x₀` with `‖x₀‖ < δ` admits a forward global solution `X` on `[t₀, ∞)`
   with `X t₀ = x₀` and `‖X t‖ < ε` for all `t ≥ t₀`; and
2. every finite-horizon solution `X` on `[t₀, b]` (`t₀ ≤ b`) with `‖X t₀‖ < δ` satisfies
   `‖X t‖ < ε` for all `t ∈ [t₀, b]`. -/
def IsLyapunovStableNonaut {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
      ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
        IsNonautSolOn f X (Set.Ici t₀) ∧ X t₀ = x₀ ∧ ∀ t ≥ t₀, ‖X t‖ < ε) ∧
    (∀ b ≥ t₀, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautSolOn f X (Set.Icc t₀ b) → ‖X t₀‖ < δ → ∀ t ∈ Set.Icc t₀ b, ‖X t‖ < ε)

/-- Unfolded definition of `IsLyapunovStableNonaut`. -/
theorem isLyapunovStableNonaut_def {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsLyapunovStableNonaut f t₀ =
      ∀ ε > 0, ∃ δ > 0,
        (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
          ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Ici t₀) ∧ X t₀ = x₀ ∧ ∀ t ≥ t₀, ‖X t‖ < ε) ∧
        (∀ b ≥ t₀, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
          IsNonautSolOn f X (Set.Icc t₀ b) → ‖X t₀‖ < δ → ∀ t ∈ Set.Icc t₀ b, ‖X t‖ < ε) := rfl

/-- Characterization of `IsLyapunovStableNonaut`. -/
@[grind =] theorem isLyapunovStableNonaut_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    IsLyapunovStableNonaut f t₀ ↔
      ∀ ε > 0, ∃ δ > 0,
        (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
          ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Ici t₀) ∧ X t₀ = x₀ ∧ ∀ t ≥ t₀, ‖X t‖ < ε) ∧
        (∀ b ≥ t₀, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
          IsNonautSolOn f X (Set.Icc t₀ b) → ‖X t₀‖ < δ → ∀ t ∈ Set.Icc t₀ b, ‖X t‖ < ε) :=
  Iff.rfl

/-- The trivial solution of `X' = f t X` is **uniformly stable on `[t₀, ∞)`** if `δ > 0` can be
chosen independently of the initial time `s ≥ t₀` for both forward global continuation on `[s, ∞)`
and finite-horizon bounds on `[s, b]`. -/
def IsUniformlyStableNonaut {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ s ≥ t₀,
    (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
      ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
        IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀ ∧ ∀ t ≥ s, ‖X t‖ < ε) ∧
    (∀ b ≥ s, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ → ∀ t ∈ Set.Icc s b, ‖X t‖ < ε)

/-- Unfolded definition of `IsUniformlyStableNonaut`. -/
theorem isUniformlyStableNonaut_def {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsUniformlyStableNonaut f t₀ =
      ∀ ε > 0, ∃ δ > 0, ∀ s ≥ t₀,
        (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
          ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀ ∧ ∀ t ≥ s, ‖X t‖ < ε) ∧
        (∀ b ≥ s, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
          IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ → ∀ t ∈ Set.Icc s b, ‖X t‖ < ε) := rfl

/-- Characterization of `IsUniformlyStableNonaut`. -/
@[grind =] theorem isUniformlyStableNonaut_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    IsUniformlyStableNonaut f t₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ s ≥ t₀,
        (∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ →
          ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀ ∧ ∀ t ≥ s, ‖X t‖ < ε) ∧
        (∀ b ≥ s, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
          IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ → ∀ t ∈ Set.Icc s b, ‖X t‖ < ε) := Iff.rfl

/-- The trivial solution of `X' = f t X` is **uniformly asymptotically stable on `[t₀, ∞)`** if
it is uniformly stable on `[t₀, ∞)` and there exists a uniform basin radius `δ₀ > 0` such that
every initial state with `‖x₀‖ < δ₀` at any `s ≥ t₀` admits a forward global solution on `[s, ∞)`,
and every finite-horizon solution on `[s, b]` (`s + τ ≤ b`) starting with `‖X s‖ < δ₀` decays
below any `ε > 0` on `[s + τ, b]` after a uniform lag `τ ≥ 0`. -/
def IsUniformlyAsymptoticallyStableNonaut {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  IsUniformlyStableNonaut f t₀ ∧
    ∃ δ₀ > 0,
      (∀ s ≥ t₀, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ₀ →
        ∃ X : ℝ → EuclideanSpace ℝ (Fin n), IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀) ∧
      ∀ ε > 0, ∃ τ ≥ 0, ∀ s ≥ t₀, ∀ b ≥ s + τ, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
        IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ₀ → ∀ t ∈ Set.Icc (s + τ) b, ‖X t‖ < ε

/-- Unfolded definition of `IsUniformlyAsymptoticallyStableNonaut`. -/
theorem isUniformlyAsymptoticallyStableNonaut_def {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsUniformlyAsymptoticallyStableNonaut f t₀ =
      (IsUniformlyStableNonaut f t₀ ∧
        ∃ δ₀ > 0,
          (∀ s ≥ t₀, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ₀ →
            ∃ X : ℝ → EuclideanSpace ℝ (Fin n), IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀) ∧
          ∀ ε > 0, ∃ τ ≥ 0, ∀ s ≥ t₀, ∀ b ≥ s + τ, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ₀ → ∀ t ∈ Set.Icc (s + τ) b, ‖X t‖ < ε) :=
  rfl

/-- Characterization of `IsUniformlyAsymptoticallyStableNonaut`. -/
@[grind =] theorem isUniformlyAsymptoticallyStableNonaut_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    IsUniformlyAsymptoticallyStableNonaut f t₀ ↔
      IsUniformlyStableNonaut f t₀ ∧
        ∃ δ₀ > 0,
          (∀ s ≥ t₀, ∀ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ < δ₀ →
            ∃ X : ℝ → EuclideanSpace ℝ (Fin n), IsNonautSolOn f X (Set.Ici s) ∧ X s = x₀) ∧
          ∀ ε > 0, ∃ τ ≥ 0, ∀ s ≥ t₀, ∀ b ≥ s + τ, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
            IsNonautSolOn f X (Set.Icc s b) → ‖X s‖ < δ₀ → ∀ t ∈ Set.Icc (s + τ) b, ‖X t‖ < ε :=
  Iff.rfl

/-- The trivial solution of `X' = f t X` is **unstable at `t₀`** if it fails to be Lyapunov
stable at `t₀`. -/
def IsUnstableNonaut {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) : Prop :=
  ¬ IsLyapunovStableNonaut f t₀

/-- Unfolded definition of `IsUnstableNonaut`. -/
theorem isUnstableNonaut_def {n : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    IsUnstableNonaut f t₀ = ¬ IsLyapunovStableNonaut f t₀ := rfl

/-- Characterization of `IsUnstableNonaut`. -/
@[grind =] theorem isUnstableNonaut_iff {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} :
    IsUnstableNonaut f t₀ ↔ ¬ IsLyapunovStableNonaut f t₀ := Iff.rfl

/-- The linear time-dependent vector field `x ↦ A(t) x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearField {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A t *ᵥ x.ofLp)

/-- Unfolded definition of `linearField`. -/
theorem linearField_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearField A t x = WithLp.toLp 2 (A t *ᵥ x.ofLp) := rfl

/-- Pointwise evaluation of `linearField`. -/
@[simp, grind =] theorem linearField_apply {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearField A t x = WithLp.toLp 2 (A t *ᵥ x.ofLp) := rfl

/-- A complex number `lam : ℂ` is a **Floquet multiplier** of a `T`-periodic matrix path
`A : ℝ → Matrix (Fin n) (Fin n) ℝ` if it is a root of the characteristic polynomial of the
complexified monodromy matrix `(TauCeti.monodromyOp A T 0).map Complex.ofReal`. -/
def IsFloquetMultiplierN {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ)
    (lam : ℂ) : Prop :=
  ((TauCeti.monodromyOp A T 0).map Complex.ofReal).charpoly.eval lam = 0

/-- Unfolded definition of `IsFloquetMultiplierN`. -/
theorem isFloquetMultiplierN_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) (lam : ℂ) :
    IsFloquetMultiplierN A T lam =
      (((TauCeti.monodromyOp A T 0).map Complex.ofReal).charpoly.eval lam = 0) := rfl

/-- Characterization of `IsFloquetMultiplierN`. -/
@[grind =] theorem isFloquetMultiplierN_iff {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {T : ℝ}
    {lam : ℂ} :
    IsFloquetMultiplierN A T lam ↔
      ((TauCeti.monodromyOp A T 0).map Complex.ofReal).charpoly.eval lam = 0 := Iff.rfl

/-- A complex scalar `lam : ℂ` is a **semisimple eigenvalue** of `M : Matrix (Fin n) (Fin n) ℝ` if
the generalized eigenspace `ker ((M - lam I)^2)` coincides with the eigenspace `ker (M - lam I)`. -/
def IsSemisimpleEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) : Prop :=
  LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin ^ 2) =
    LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin)

/-- Unfolded definition of `IsSemisimpleEigenvalue`. -/
theorem isSemisimpleEigenvalue_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℂ) :
    IsSemisimpleEigenvalue M lam =
      (LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin ^ 2) =
        LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin)) :=
  rfl

/-- Characterization of `IsSemisimpleEigenvalue`. -/
@[grind =] theorem isSemisimpleEigenvalue_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℂ} :
    IsSemisimpleEigenvalue M lam ↔
      LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin ^ 2) =
        LinearMap.ker ((M.map Complex.ofReal - lam • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) :=
  Iff.rfl

end StabilityDefs

/-! ### 2. Propagator Representation and Variation of Constants -/

section LinearPropagatorBridge

/-- Sup-norm bound on `x.ofLp` in terms of the `L²` norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_ofLp_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x.ofLp‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  exact PiLp.norm_apply_le x i

/-- Euclidean `L²` norm bound in terms of the sup-norm on `Fin n → ℝ`. -/
theorem norm_toLp_le {n : ℕ} (v : Fin n → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ≤ Real.sqrt n * ‖v‖ := by
  have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (Real.sqrt n * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ i : Fin n, (v i) ^ 2
        ≤ ∑ _ : Fin n, ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq.2 (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i)
      _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)),
    mul_nonneg (Real.sqrt_nonneg n) (norm_nonneg v)]

/-- Operator norm bound for matrix multiplication on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_toLp_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤
      Real.sqrt n * ‖M‖ * ‖x‖ := by
  calc ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin n))‖
      ≤ Real.sqrt n * ‖M *ᵥ x.ofLp‖ := norm_toLp_le _
    _ ≤ Real.sqrt n * (‖M‖ * ‖x.ofLp‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec M x.ofLp) (Real.sqrt_nonneg n)
    _ ≤ Real.sqrt n * (‖M‖ * ‖x‖) := by gcongr; exact norm_ofLp_le x
    _ = Real.sqrt n * ‖M‖ * ‖x‖ := by ring

/-- Continuous linear propagator `Φ(t, s)` lifted to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def propCLM {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((TauCeti.linearPropagator A t s).mulVecLin.comp
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

/-- Unfolded definition of `propCLM`. -/
theorem propCLM_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    propCLM A t s =
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
        ((TauCeti.linearPropagator A t s).mulVecLin.comp
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap := rfl

/-- Pointwise evaluation of `propCLM`. -/
@[simp, grind =] theorem propCLM_apply {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    propCLM A t s x = WithLp.toLp 2 (TauCeti.linearPropagator A t s *ᵥ x.ofLp) := rfl

/-- Identity property `propCLM A s s x = x`. -/
theorem propCLM_self {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : propCLM A s s x = x := by
  rw [propCLM_apply, TauCeti.linearPropagator_self hA s, Matrix.one_mulVec]

/-- Chapman–Kolmogorov semigroup identity `propCLM A t u (propCLM A u s x) = propCLM A t s x`. -/
theorem propCLM_comp {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    (t u s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    propCLM A t u (propCLM A u s x) = propCLM A t s x := by
  simp only [propCLM_apply, Matrix.mulVec_mulVec,
    TauCeti.linearPropagator_mul_linearPropagator hA t u s]

/-- Norm bound for `propCLM A t s x` in terms of the matrix norm of `linearPropagator A t s`. -/
theorem norm_propCLM_apply_le {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖propCLM A t s x‖ ≤ Real.sqrt n * ‖TauCeti.linearPropagator A t s‖ * ‖x‖ :=
  norm_toLp_mulVec_le (TauCeti.linearPropagator A t s) x

/-- Derivative of `τ ↦ propCLM A τ s x`. -/
theorem hasDerivAt_propCLM_apply {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun τ ↦ propCLM A τ s x) (linearField A t (propCLM A t s x)) t := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    ((Matrix.mulVecBilin ℝ ℝ).flip x.ofLp).toContinuousLinearMap
  have h1 : HasDerivAt (fun τ ↦ TauCeti.linearPropagator A τ s *ᵥ x.ofLp)
      (A t *ᵥ (TauCeti.linearPropagator A t s *ᵥ x.ofLp)) t := by
    rw [Matrix.mulVec_mulVec]
    exact L.hasFDerivAt.comp_hasDerivAt t (TauCeti.hasDerivAt_linearPropagator_left hA t s)
  exact e.hasFDerivAt.comp_hasDerivAt t h1

/-- Every trajectory `τ ↦ propCLM A τ s x` solves `X' = linearField A t X` on any set `S`. -/
theorem isNonautSolOn_propCLM {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (S : Set ℝ) :
    IsNonautSolOn (linearField A) (fun τ ↦ propCLM A τ s x) S :=
  fun t _ ↦ (hasDerivAt_propCLM_apply hA s x t).hasDerivWithinAt

/-- Uniqueness of finite-horizon linear trajectories on `[s, b]`: `X t = propCLM A t s (X s)`. -/
theorem eq_propCLM_of_isNonautSolOn_Icc {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {s b t : ℝ} (ht : t ∈ Set.Icc s b)
    {X : ℝ → EuclideanSpace ℝ (Fin n)} (hX : IsNonautSolOn (linearField A) X (Set.Icc s b)) :
    X t = propCLM A t s (X s) := by
  have hsb : s ≤ b := ht.1.trans ht.2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn (s := Set.Icc s b))
  set K := Real.sqrt n * max C 0
  have hdiff : ∀ τ ∈ Set.Icc s b,
      HasDerivWithinAt (fun u ↦ X u - propCLM A u s (X s))
        (linearField A τ (X τ - propCLM A τ s (X s))) (Set.Icc s b) τ := by
    intro τ hτ
    have hd1 := hX τ hτ
    have hd2 := (hasDerivAt_propCLM_apply hA s (X s) τ).hasDerivWithinAt (s := Set.Icc s b)
    refine (hd1.sub hd2).congr_deriv ?_
    ext i
    simp [linearField, Matrix.mulVec_sub]
  have hcont : ContinuousOn (fun u ↦ X u - propCLM A u s (X s)) (Set.Icc s b) :=
    fun τ hτ ↦ (hdiff τ hτ).continuousWithinAt
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := s) (b := b) (t₀ := s)
    (δ := 0) (K := K) (ε := 0) ⟨le_rfl, hsb⟩ hcont
    (fun τ hτ ↦ (hdiff τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (by simp [propCLM_self hA s])
    (fun τ hτ ↦ by
      rw [add_zero]
      have hAτ : ‖A τ‖ ≤ max C 0 := (hC τ (Set.Ioo_subset_Icc_self hτ)).trans (le_max_left C 0)
      exact (norm_toLp_mulVec_le (A τ) _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAτ (Real.sqrt_nonneg n)) (norm_nonneg _)))
    t ht
  rw [gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hgr)

/-- Uniqueness of forward linear trajectories on `[s, ∞)`: `X t = propCLM A t s (X s)`. -/
theorem eq_propCLM_of_isNonautSolOn {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {s t : ℝ} (hst : s ≤ t) {X : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : IsNonautSolOn (linearField A) X (Set.Ici s)) :
    X t = propCLM A t s (X s) :=
  eq_propCLM_of_isNonautSolOn_Icc hA ⟨hst, le_rfl⟩ (hX.mono fun _ hu ↦ hu.1)

/-- **Duhamel's variation-of-constants formula** on `[s, b]` for `X' = A(t) X + g(t)`. -/
theorem duhamel_on_Icc {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {s b : ℝ} (hsb : s ≤ b)
    (hg_cont : ContinuousOn g (Set.Icc s b)) {X : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX_cont : ContinuousOn X (Set.Icc s b))
    (hX_deriv : ∀ τ ∈ Set.Icc s b,
      HasDerivWithinAt X (linearField A τ (X τ) + g τ) (Set.Icc s b) τ) :
    ∀ t ∈ Set.Icc s b,
      X t = propCLM A t s (X s) + ∫ u in s..t, propCLM A t u (g u) := by
  let gExt : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦ g (projIcc s b hsb u)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hsb)))
      fun u ↦ (projIcc s b hsb u).2
  let M_op : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    fun u ↦ (A u).mulVecLin.toContinuousLinearMap
  have hM_cont : Continuous M_op := by
    let φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
      { toFun := fun B ↦ B.mulVecLin.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext v i; simp
        map_smul' := fun _ _ ↦ by ext v i; simp }
    exact (LinearMap.continuous_of_finiteDimensional φ).comp hA
  have hprop_eq (t u : ℝ) (v : Fin n → ℝ) :
      TauCeti.linearPropagator M_op t u v = TauCeti.linearPropagator A t u *ᵥ v := by
    let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
      ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
    have hsol : ∀ τ, HasDerivAt (fun r ↦ TauCeti.linearPropagator A r u *ᵥ v)
        (M_op τ (TauCeti.linearPropagator A τ u *ᵥ v)) τ := fun τ ↦ by
      dsimp only [M_op]
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
      exact L.hasFDerivAt.comp_hasDerivAt τ (TauCeti.hasDerivAt_linearPropagator_left hA τ u)
    have heq := (TauCeti.eq_linearPropagator_apply hM_cont hsol t u).symm
    simpa [TauCeti.linearPropagator_self hA u] using heq
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let Y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    e (TauCeti.linearPropagator M_op t s (X s).ofLp +
      ∫ u in s..t, TauCeti.linearPropagator M_op t u (gExt u).ofLp)
  have hY_eq (t : ℝ) :
      Y t = propCLM A t s (X s) + ∫ u in s..t, propCLM A t u (gExt u) := by
    have hint : IntervalIntegrable (fun u ↦ TauCeti.linearPropagator M_op t u (gExt u).ofLp)
        MeasureTheory.volume s t := by
      refine Continuous.intervalIntegrable ?_ s t
      have hc1 : Continuous fun u ↦ TauCeti.linearPropagator M_op t u :=
        (TauCeti.continuous_linearPropagator hM_cont).comp (continuous_const.prodMk continuous_id)
      have hc2 : Continuous fun u ↦ (gExt u).ofLp :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous.comp hgExt_cont
      exact hc1.clm_apply hc2
    dsimp only [Y]
    rw [map_add, ← e.intervalIntegral_comp_comm hint]
    congr 1
    · ext i; simp [e, propCLM_apply, hprop_eq]
    · refine intervalIntegral.integral_congr fun u _ ↦ ?_
      ext i; simp [e, propCLM_apply, hprop_eq]
  have hY_deriv (t : ℝ) : HasDerivAt Y (linearField A t (Y t) + gExt t) t := by
    have hg_ofLp : Continuous fun u ↦ (gExt u).ofLp :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous.comp hgExt_cont
    have hd := TauCeti.hasDerivAt_linearPropagator_apply_add_integral hM_cont hg_ofLp s (X s).ofLp t
    refine (e.hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
    ext i
    simp [Y, e, M_op, linearField]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn (s := Set.Icc s b))
  set K := Real.sqrt n * max C 0
  have hdiff : ∀ τ ∈ Set.Icc s b,
      HasDerivWithinAt (fun u ↦ X u - Y u) (linearField A τ (X τ - Y τ)) (Set.Icc s b) τ := by
    intro τ hτ
    have hd1 := hX_deriv τ hτ
    have hd2 := (hY_deriv τ).hasDerivWithinAt (s := Set.Icc s b)
    rw [show gExt τ = g τ by simp [gExt, projIcc_of_mem hsb hτ]] at hd2
    refine (hd1.sub hd2).congr_deriv ?_
    ext i
    simp [linearField, Matrix.mulVec_sub]
  intro t ht
  have hgr_t := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := s) (b := b) (t₀ := s)
    (δ := 0) (K := K) (ε := 0) ⟨le_rfl, hsb⟩
    (hX_cont.sub (fun τ _ ↦ (hY_deriv τ).continuousAt.continuousWithinAt))
    (fun τ hτ ↦ (hdiff τ (Set.Ioo_subset_Icc_self hτ)).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
    (by
      simp only [Pi.sub_apply, hY_eq s, intervalIntegral.integral_same, add_zero, propCLM_self hA s,
        sub_self, norm_zero, le_rfl])
    (fun τ hτ ↦ by
      rw [add_zero]
      have hAτ : ‖A τ‖ ≤ max C 0 := (hC τ (Set.Ioo_subset_Icc_self hτ)).trans (le_max_left C 0)
      exact (norm_toLp_mulVec_le (A τ) _).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAτ (Real.sqrt_nonneg n)) (norm_nonneg _)))
    t ht
  rw [gronwallBound_ε0_δ0] at hgr_t
  have hXY : X t = Y t := sub_eq_zero.1 (norm_le_zero_iff.1 hgr_t)
  rw [hXY, hY_eq t]
  congr 1
  exact intervalIntegral.integral_congr fun u hu ↦ by
    simp [gExt, projIcc_of_mem hsb (uIcc_subset_Icc ⟨le_rfl, hsb⟩ ht hu)]

end LinearPropagatorBridge

/-! ### 3. Periodic Propagator Period-Shift and Powers -/

section PeriodicPropagator

/-- Period-shift invariance of `TauCeti.linearPropagator` by integer multiples of `T`. -/
theorem linearPropagator_shift_nat_mul {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (t s : ℝ) (k : ℕ) :
    TauCeti.linearPropagator A (t + k * T) (s + k * T) = TauCeti.linearPropagator A t s := by
  induction k with
  | zero => simp
  | succ m ih =>
    have ht : t + ((m + 1 : ℕ) : ℝ) * T = (t + (m : ℝ) * T) + T := by push_cast; ring
    have hs : s + ((m + 1 : ℕ) : ℝ) * T = (s + (m : ℝ) * T) + T := by push_cast; ring
    rw [ht, hs, TauCeti.linearPropagator_add_period hA hper, ih]

/-- Conjugation formula for powers of the monodromy matrix at basepoint `s₀`. -/
theorem monodromyOp_conj_pow {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (s₀ : ℝ) (k : ℕ) :
    TauCeti.monodromyOp A T s₀ ^ k =
      TauCeti.linearPropagator A s₀ 0 * (TauCeti.monodromyOp A T 0 ^ k) *
        TauCeti.linearPropagator A 0 s₀ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, TauCeti.linearPropagator_mul_swap hA s₀ 0]
  | succ m ih =>
    rw [pow_succ, ih, TauCeti.monodromyOp_conj hA hper s₀]
    calc (TauCeti.linearPropagator A s₀ 0 * TauCeti.monodromyOp A T 0 ^ m *
            TauCeti.linearPropagator A 0 s₀) *
          (TauCeti.linearPropagator A s₀ 0 * TauCeti.monodromyOp A T 0 *
            TauCeti.linearPropagator A 0 s₀)
        = TauCeti.linearPropagator A s₀ 0 * TauCeti.monodromyOp A T 0 ^ m *
            (TauCeti.linearPropagator A 0 s₀ * TauCeti.linearPropagator A s₀ 0) *
            TauCeti.monodromyOp A T 0 * TauCeti.linearPropagator A 0 s₀ := by
          simp only [Matrix.mul_assoc]
      _ = TauCeti.linearPropagator A s₀ 0 * (TauCeti.monodromyOp A T 0 ^ (m + 1)) *
            TauCeti.linearPropagator A 0 s₀ := by
          rw [TauCeti.linearPropagator_mul_swap hA 0 s₀, Matrix.mul_one, pow_succ]
          simp only [Matrix.mul_assoc]

/-- Floor decomposition `x = ⌊x / T⌋.toNat * T + r` with `r ∈ [0, T]` for `x ≥ 0` and `T > 0`. -/
theorem floor_nat_decomp {x T : ℝ} (hx : 0 ≤ x) (hT : 0 < T) :
    ∃ r : ℝ, r ∈ Set.Icc 0 T ∧ x = (⌊x / T⌋.toNat : ℝ) * T + r := by
  let k : ℕ := ⌊x / T⌋.toNat
  have hk_cast : (k : ℝ) = (⌊x / T⌋ : ℝ) := by
    dsimp only [k]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (div_nonneg hx hT.le))
  refine ⟨x - (k : ℝ) * T, ⟨?_, ?_⟩, by ring⟩
  · have hle := mul_le_mul_of_nonneg_right (hk_cast ▸ Int.floor_le (x / T)) hT.le
    rw [div_mul_cancel₀ x hT.ne'] at hle
    linarith
  · have hlt := mul_lt_mul_of_pos_right (hk_cast ▸ Int.lt_floor_add_one (x / T)) hT
    rw [div_mul_cancel₀ x hT.ne'] at hlt
    linarith

/-- Uniform bound on `‖linearPropagator A t s‖` in terms of `‖monodromyOp A T 0 ^ ⌊(t - s)/T⌋‖`. -/
theorem exists_period_propagator_bound {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic A T) :
    ∃ C > 0, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      let k := ⌊(t - s) / T⌋.toNat
      ‖TauCeti.linearPropagator A t s‖ ≤ C * ‖TauCeti.monodromyOp A T 0 ^ k‖ := by
  have hcont := TauCeti.continuous_linearPropagator hA
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ ↦ TauCeti.linearPropagator A (p.1 + p.2) p.1)
    ((hcont.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst)).continuousOn)
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s₀ : ℝ ↦ TauCeti.linearPropagator A s₀ 0)
    ((hcont.comp (continuous_id.prodMk continuous_const)).continuousOn)
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s₀ : ℝ ↦ TauCeti.linearPropagator A 0 s₀)
    ((hcont.comp (continuous_const.prodMk continuous_id)).continuousOn)
  let B := max C₁ 1 * max C₂ 1 * max C₃ 1
  have hB : 0 < B := by positivity
  refine ⟨B, hB, fun {s t} hs hst ↦ ?_⟩
  dsimp only
  obtain ⟨s₀, hs₀, hs_eq⟩ := floor_nat_decomp hs hT
  obtain ⟨r, hr, hts_eq⟩ := floor_nat_decomp (sub_nonneg.2 hst) hT
  set m : ℕ := ⌊s / T⌋.toNat
  set k : ℕ := ⌊(t - s) / T⌋.toNat
  have hs_comm : s = s₀ + (m : ℝ) * T := by linarith
  have h1 : TauCeti.linearPropagator A t (s + (k : ℝ) * T) =
      TauCeti.linearPropagator A (s₀ + r) s₀ := by
    have ht1 : t = (s₀ + r) + ((k + m : ℕ) : ℝ) * T := by push_cast; linarith
    have hs1 : s + (k : ℝ) * T = s₀ + ((k + m : ℕ) : ℝ) * T := by push_cast; linarith
    rw [ht1, hs1, linearPropagator_shift_nat_mul hA hper (s₀ + r) s₀ (k + m)]
  have h2 : TauCeti.linearPropagator A (s + (k : ℝ) * T) s =
      TauCeti.monodromyOp A T s₀ ^ k := by
    have hs2 : s₀ + (m : ℝ) * T + T = (s₀ + T) + (m : ℝ) * T := by ring
    rw [← TauCeti.monodromyOp_def, TauCeti.monodromyOp_natCast_mul hA hper k s, hs_comm,
      TauCeti.monodromyOp_def, hs2,
      linearPropagator_shift_nat_mul hA hper (s₀ + T) s₀ m, ← TauCeti.monodromyOp_def]
  rw [← TauCeti.linearPropagator_mul_linearPropagator hA t (s + (k : ℝ) * T) s, h1, h2,
    monodromyOp_conj_pow hA hper s₀ k]
  have hb1 : ‖TauCeti.linearPropagator A (s₀ + r) s₀‖ ≤ max C₁ 1 :=
    (hC₁ (s₀, r) ⟨hs₀, hr⟩).trans (le_max_left _ _)
  have hb2 : ‖TauCeti.linearPropagator A s₀ 0‖ ≤ max C₂ 1 :=
    (hC₂ s₀ hs₀).trans (le_max_left _ _)
  have hb3 : ‖TauCeti.linearPropagator A 0 s₀‖ ≤ max C₃ 1 :=
    (hC₃ s₀ hs₀).trans (le_max_left _ _)
  calc ‖TauCeti.linearPropagator A (s₀ + r) s₀ *
          (TauCeti.linearPropagator A s₀ 0 * TauCeti.monodromyOp A T 0 ^ k *
            TauCeti.linearPropagator A 0 s₀)‖
      ≤ ‖TauCeti.linearPropagator A (s₀ + r) s₀‖ *
          (‖TauCeti.linearPropagator A s₀ 0‖ * ‖TauCeti.monodromyOp A T 0 ^ k‖ *
            ‖TauCeti.linearPropagator A 0 s₀‖) := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ max C₁ 1 * (max C₂ 1 * ‖TauCeti.monodromyOp A T 0 ^ k‖ * max C₃ 1) := by gcongr
    _ = B * ‖TauCeti.monodromyOp A T 0 ^ k‖ := by dsimp [B]; ring

end PeriodicPropagator

/-! ### 4. Radial Ball Clamping and Local-Lipschitz Global Forward Continuation -/

section LocalLipschitzContinuation

/-- Radial clamping onto the closed ball of radius `R > 0`: `x ↦ (R / max R ‖x‖) • x`. -/
noncomputable def clampBall {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (R / max R ‖x‖) • x

/-- Unfolded definition of `clampBall`. -/
theorem clampBall_def {n : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    clampBall R x = (R / max R ‖x‖) • x := rfl

/-- Continuity of radial clamping `clampBall R` for `0 < R`. -/
theorem continuous_clampBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    Continuous (clampBall (n := n) R) := by
  have hpos : ∀ x : EuclideanSpace ℝ (Fin n), max R ‖x‖ ≠ 0 :=
    fun x ↦ (lt_of_lt_of_le hR (le_max_left R ‖x‖)).ne'
  exact (continuous_const.div (continuous_const.max continuous_norm) hpos).smul continuous_id

/-- Radial clamping always lands inside the closed ball of radius `R`. -/
theorem norm_clampBall_le {n : ℕ} {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖clampBall R x‖ ≤ R := by
  have hmax : 0 < max R ‖x‖ := lt_of_lt_of_le hR (le_max_left _ _)
  rw [clampBall_def, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hmax.le),
    div_mul_eq_mul_div, div_le_iff₀ hmax]
  exact mul_le_mul_of_nonneg_left (le_max_right R ‖x‖) hR.le

/-- Radial clamping fixes every point in the closed ball of radius `R`. -/
theorem clampBall_eq_self {n : ℕ} {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ R) : clampBall R x = x := by
  rw [clampBall_def, max_eq_left hx, div_self hR.ne', one_smul]

/-- Radial clamping `clampBall R` is globally `2`-Lipschitz for `0 < R`. -/
theorem norm_clampBall_sub_le {n : ℕ} {R : ℝ} (hR : 0 < R) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖clampBall R x - clampBall R y‖ ≤ 2 * ‖x - y‖ := by
  let a : ℝ := max R ‖x‖
  let b : ℝ := max R ‖y‖
  have ha : 0 < a := lt_of_lt_of_le hR (le_max_left _ _)
  have hb : 0 < b := lt_of_lt_of_le hR (le_max_left _ _)
  have hRa : R / a ≤ 1 := (div_le_one ha).2 (le_max_left _ _)
  have hyb : ‖y‖ / b ≤ 1 := (div_le_one hb).2 (le_max_right _ _)
  have hsplit : clampBall R x - clampBall R y = (R / a) • (x - y) + (R / a - R / b) • y := by
    simp only [clampBall_def, a, b, smul_sub, sub_smul]
    abel
  have h1 : ‖(R / a) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) hRa
  have hmax_lip : |b - a| ≤ ‖x - y‖ := by
    have hmax_sub : |max R ‖y‖ - max R ‖x‖| ≤ |‖y‖ - ‖x‖| := by
      rcases le_total R ‖y‖ with h1' | h1' <;> rcases le_total R ‖x‖ with h2' | h2'
      · simp [max_eq_right h1', max_eq_right h2']
      · rw [max_eq_right h1', max_eq_left h2', abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h1', max_eq_right h2', abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left h1', max_eq_left h2']
    exact hmax_sub.trans ((abs_norm_sub_norm_le y x).trans (by rw [norm_sub_rev]))
  have h2 : ‖(R / a - R / b) • y‖ ≤ ‖x - y‖ := by
    have hdiff : R / a - R / b = (R / a) * (b - a) / b := by
      field_simp [ha.ne', hb.ne']
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (div_pos hR ha), abs_of_pos hb]
    calc (R / a) * |b - a| / b * ‖y‖
        = (R / a) * (‖y‖ / b) * |b - a| := by ring
      _ ≤ 1 * 1 * ‖x - y‖ := by gcongr
      _ = ‖x - y‖ := by ring
  rw [hsplit]
  calc ‖(R / a) • (x - y) + (R / a - R / b) • y‖
      ≤ ‖(R / a) • (x - y)‖ + ‖(R / a - R / b) • y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add h1 h2
    _ = 2 * ‖x - y‖ := by ring

/-- Joint continuity of `linearField A` for continuous `A`. -/
private lemma continuous_uncurry_linearField {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) : Continuous (Function.uncurry (linearField A)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  refine e.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hsum_cont : ∀ S : Finset (Fin n),
      Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ S, A p.1 i j * p.2 j := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (((continuous_apply a).comp
        ((continuous_apply i).comp (hA.comp continuous_fst))).mul
          ((continuous_apply a).comp (e.continuous.comp continuous_snd))).add ih
  exact hsum_cont Finset.univ

/-- **Local-Lipschitz forward global continuation via radial ball clamping**: if `A` is continuous,
`F` is jointly continuous and uniformly Lipschitz in `x` on `Metric.ball 0 r`, `0 < R < r`,
`‖x₀‖ < R`, and every finite-horizon solution on `[s, b]` starting at `x₀` that remains in
`‖X u‖ ≤ R` actually satisfies `‖X u‖ < R`, then there exists a global forward solution `X` of
`X' = A(t) X + F(t, X)` on `[s, ∞)` with `X s = x₀` and `‖X t‖ < R` for all `t ≥ s`. -/
theorem exists_global_sol_of_local_lip_and_stay {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_cont : Continuous (Function.uncurry F))
    {r L R : ℝ}
    (hF_lip : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖F t x - F t y‖ ≤ L * ‖x - y‖)
    (hR_pos : 0 < R) (hR_lt : R < r)
    {s : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ < R)
    (htrap : ∀ b ≥ s, ∀ X : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Icc s b) →
      X s = x₀ → (∀ u ∈ Set.Icc s b, ‖X u‖ ≤ R) → ∀ u ∈ Set.Icc s b, ‖X u‖ < R) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin n),
      IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Ici s) ∧
        X s = x₀ ∧ ∀ t ≥ s, ‖X t‖ < R := by
  let F_c : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ F t (clampBall R x)
  let f_c : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t x ↦ linearField A t x + F_c t x
  have hFc_cont : Continuous (Function.uncurry F_c) :=
    hF_cont.comp (continuous_fst.prodMk ((continuous_clampBall hR_pos).comp continuous_snd))
  have hfc_cont : Continuous (Function.uncurry f_c) :=
    (continuous_uncurry_linearField hA).add hFc_cont
  have hFc_lip : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖F_c t x - F_c t y‖ ≤ (2 * max L 0) * ‖x - y‖ := by
    intro t x y
    have hx_mem : clampBall R x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_ball_zero_iff]
      exact (norm_clampBall_le hR_pos x).trans_lt hR_lt
    have hy_mem : clampBall R y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_ball_zero_iff]
      exact (norm_clampBall_le hR_pos y).trans_lt hR_lt
    calc ‖F t (clampBall R x) - F t (clampBall R y)‖
        ≤ L * ‖clampBall R x - clampBall R y‖ := hF_lip t _ hx_mem _ hy_mem
      _ ≤ max L 0 * ‖clampBall R x - clampBall R y‖ :=
          mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)
      _ ≤ max L 0 * (2 * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (norm_clampBall_sub_le hR_pos x y) (le_max_right L 0)
      _ = (2 * max L 0) * ‖x - y‖ := by ring
  let X : ℝ → EuclideanSpace ℝ (Fin n) := ODE.nonautFlowGlobal f_c s x₀
  have hX_init : X s = x₀ := ODE.nonautFlowGlobal_init f_c s x₀
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (f_c t (X t)) t := by
    intro t
    let a := min s t - 1; let b := max s t + 1
    obtain ⟨Cab, hCab⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA.continuousOn (s := Set.Icc a b))
    have hlip_ab : ∀ τ ∈ Set.Icc a b, ∀ x y : EuclideanSpace ℝ (Fin n),
        ‖f_c τ x - f_c τ y‖ ≤ (Real.sqrt n * max Cab 0 + 2 * max L 0) * ‖x - y‖ := by
      intro τ hτ x y
      rw [show f_c τ x - f_c τ y = linearField A τ (x - y) + (F_c τ x - F_c τ y) by
        ext i; simp [f_c, linearField_apply, Matrix.mulVec_sub]; ring]
      calc ‖linearField A τ (x - y) + (F_c τ x - F_c τ y)‖
          ≤ ‖linearField A τ (x - y)‖ + ‖F_c τ x - F_c τ y‖ := norm_add_le _ _
        _ ≤ Real.sqrt n * ‖A τ‖ * ‖x - y‖ + (2 * max L 0) * ‖x - y‖ :=
            add_le_add (norm_toLp_mulVec_le (A τ) (x - y)) (hFc_lip τ x y)
        _ ≤ Real.sqrt n * max Cab 0 * ‖x - y‖ + (2 * max L 0) * ‖x - y‖ := by
            gcongr
            exact (hCab τ hτ).trans (le_max_left _ _)
        _ = (Real.sqrt n * max Cab 0 + 2 * max L 0) * ‖x - y‖ := by ring
    have hsab : s ∈ Set.Icc a b :=
      ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    have htab : t ∈ Set.Ioo a b :=
      ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
    have hd := (ODE.hasDerivAt_nonautFlow hsab hfc_cont.continuousOn hlip_ab x₀
      htab).congr_of_eventuallyEq (by
        filter_upwards [Icc_mem_nhds htab.1 htab.2] with u hu
        exact ODE.nonautFlowGlobal_eq_nonautFlow hsab hu hfc_cont.continuousOn hlip_ab x₀)
    rw [← ODE.nonautFlowGlobal_eq_nonautFlow hsab ⟨htab.1.le, htab.2.le⟩
      hfc_cont.continuousOn hlip_ab x₀] at hd
    exact hd
  have hX_cont : Continuous X := continuous_iff_continuousAt.2 fun t ↦ (hX_deriv t).continuousAt
  have hstay : ∀ t ≥ s, ‖X t‖ < R := by
    intro t₁ ht₁
    by_contra hge; push Not at hge
    let S_exit : Set ℝ := {t ∈ Set.Icc s t₁ | R ≤ ‖X t‖}
    have hS_closed : IsClosed S_exit :=
      hX_cont.continuousOn.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S_exit.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow S_exit := ⟨s, fun _ hu ↦ hu.1.1⟩
    let tstar := sInf S_exit
    have htstar_mem : tstar ∈ S_exit := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_gt : s < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      have : R ≤ ‖X s‖ := heq ▸ htstar_mem.2
      rw [hX_init] at this
      linarith
    have hX_le_R : ∀ u ∈ Set.Icc s tstar, ‖X u‖ ≤ R := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · refine ContinuousWithinAt.closure_le (by rwa [closure_Ioo htstar_gt.ne])
          (hX_cont.norm.continuousAt.continuousWithinAt) continuousWithinAt_const fun v hv ↦ ?_
        by_contra hv_ge; push Not at hv_ge
        exact notMem_of_lt_csInf hv.2 hS_bdd
          ⟨⟨hv.1.le, hv.2.le.trans htstar_mem.1.2⟩, hv_ge.le⟩
      · by_contra hu_ge; push Not at hu_ge
        exact notMem_of_lt_csInf hlt hS_bdd ⟨⟨hu.1, hu.2.trans htstar_mem.1.2⟩, hu_ge.le⟩
    have hX_on : IsNonautSolOn (fun t x ↦ linearField A t x + F t x) X (Set.Icc s tstar) := by
      intro u hu
      have heq : f_c u (X u) = linearField A u (X u) + F u (X u) := by
        simp [f_c, F_c, clampBall_eq_self hR_pos (hX_le_R u hu)]
      dsimp only
      rw [← heq]
      exact (hX_deriv u).hasDerivWithinAt
    have hlt_R := htrap tstar htstar_mem.1.1 X hX_on hX_init hX_le_R tstar ⟨htstar_mem.1.1, le_rfl⟩
    linarith [htstar_mem.2]
  refine ⟨X, fun t ht ↦ ?_, hX_init, hstay⟩
  have heq : f_c t (X t) = linearField A t (X t) + F t (X t) := by
    simp [f_c, F_c, clampBall_eq_self hR_pos (hstay t ht).le]
  dsimp only
  rw [← heq]
  exact (hX_deriv t).hasDerivWithinAt

end LocalLipschitzContinuation

end Papers.arxiv_1705_02373
