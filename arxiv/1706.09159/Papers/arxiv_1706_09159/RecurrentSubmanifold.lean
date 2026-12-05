module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal, "Invariant submanifolds of
(LCS)_n-Manifolds with respect to quarter symmetric metric connection", arXiv:1706.09159 (v1),
https://arxiv.org/abs/1706.09159v1. Original paper copyright (c) 2017 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_1706_09159.InvariantSubmanifold

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Recurrent Invariant Submanifolds of `(LCS)_n`-Manifolds Under Quarter-Symmetric Metric Connections

Formalization of Section 5 (and the tensor-recurrence preliminaries of Section 2) of Shyamal Kumar
Hui, Laurian-Ioan Piscoran, and Tanumoy Pal, *Invariant submanifolds of $(LCS)_n$-Manifolds with
respect to quarter symmetric metric connection* (`arXiv:1706.09159v1`).

## Main declarations

- `Papers.arxiv_1706_09159.IsRoterRecurrentSFF`,
  `Papers.arxiv_1706_09159.IsRecurrentSFF`,
  `Papers.arxiv_1706_09159.isRoterRecurrentSFF_of_isRecurrentSFF`:
  Roter bilinear-product and `1`-form recurrence of `secondFundForm`.
- `Papers.arxiv_1706_09159.HasParallelThirdFundForm`,
  `Papers.arxiv_1706_09159.IsRoterTwoRecurrentSFF`,
  `Papers.arxiv_1706_09159.IsTwoRecurrentSFF`,
  `Papers.arxiv_1706_09159.IsGeneralizedTwoRecurrentSFF`:
  parallel third fundamental form (`∇² σ = 0`), `2`-recurrence, and generalized `2`-recurrence of
  `secondFundForm`.
- `IsInvariantSubmanifold.covDerivSFF_qsmcConnection_apply`,
  `IsInvariantSubmanifold.secondCovDerivSFF_qsmcConnection_apply`,
  `IsInvariantSubmanifold.covDerivSFF_qsmcConnection_ξ_right`,
  `IsInvariantSubmanifold.secondCovDerivSFF_qsmcConnection_ξ_ξ`:
  van der Waerden--Bortolotti evaluations of `σ` with respect to `S.qsmcConnection` (Eqs. `(5.1)`
  and `(5.2)`) and exact Reeb contractions `-(α - 1) • σ(v, u)` and `2 (α - 1)² • σ(u, v)`.
- `IsInvariantSubmanifold.isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic` (Theorem 5.1),
  `IsInvariantSubmanifold.hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic`
  (Theorem 5.2),
  `IsInvariantSubmanifold.isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic` (Corollary 5.1),
  `IsInvariantSubmanifold.isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`
  (Theorem 5.3),
  `IsInvariantSubmanifold.tfae_qsmc_recurrent_invariantSubmanifold` (repaired Theorem 5.4).

## Source correspondence

- `main.tex` (`arXiv:1706.09159v1`):
  - Section 2, Eqs. `(2.1)`–`(2.5)` (`lines 103–139`):
    `IsRoterRecurrentSFF`, `IsRecurrentSFF`, `IsRoterTwoRecurrentSFF`, `IsTwoRecurrentSFF`,
    `IsGeneralizedTwoRecurrentSFF`.
  - Section 5, Eqs. `(5.1)`–`(5.2)` (`lines 723–728`):
    `covDerivSFF_qsmcConnection_apply`, `secondCovDerivSFF_qsmcConnection_apply`.
  - Section 5, Theorem 5.1 (`lines 730–747`):
    `isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`,
    `isRoterRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`.
  - Section 5, Theorem 5.2 (`lines 749–780`):
    `hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic`.
  - Section 5, Corollary 5.1 (`lines 782–794`):
    `isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`,
    `isRoterTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`.
  - Section 5, Theorem 5.3 (`lines 796–823`):
    `isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic`.
  - Section 5, Theorem 5.4 (`lines 828–830`):
    `tfae_qsmc_recurrent_invariantSubmanifold`.

## Formalization notes

- In Theorem 5.4 (`main.tex:828–830`), item `(1)` ("`σ` is recurrent") omits the hypothesis
  `α ≠ 1` that Theorem 5.1 (`main.tex:731`) explicitly requires, and items `(2)`–`(4)` attach
  `with α ≠ 1` inside the individual clauses so `(5) → (2)` fails when `α = 1`. Under the standing
  hypothesis `∀ x, S.α (f x) ≠ 1`, all five conditions are equivalent
  (`tfae_qsmc_recurrent_invariantSubmanifold`); when `α = 1` (LP-Sasakian case), a connected
  non-totally-geodesic cylinder in `expGrwLorentzianConcircularStructure 1` has QSMC-recurrent `σ`
  (proved in `Papers.arxiv_1706_09159.CylinderCounterexamples`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1706_09159

/-! ### 1. Recurrence, `2`-Recurrence, Generalized `2`-Recurrence, and Parallel Third SFF -/

section RecurrenceDefinitions

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (f : C^∞⟮I, M; J, N⟯)
  (hf : IsPseudoIsometricImmersion gM gN f)

/-- **Roter bilinear recurrence** of `secondFundForm`: viewing `σ` via `gN` as the `(0, 3)` scalar
tensor `T(v, w, V) = gN(σ(v, w), V)`, `(∇_u T)(v₁, w₁, V₁) T(v₂, w₂, V₂) =`
`(∇_u T)(v₂, w₂, V₂) T(v₁, w₁, V₁)` for all tangent vectors and arbitrary normal vectors `V₁, V₂`
at `x`. -/
def IsRoterRecurrentSFF : Prop :=
  ∀ (x : M) (u v₁ w₁ v₂ w₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
    gN (f x) (covDerivSFF cov gM gN f hf x u v₁ w₁) V₁ *
      gN (f x) (secondFundForm cov gM gN f x v₂ w₂) V₂ =
    gN (f x) (covDerivSFF cov gM gN f hf x u v₂ w₂) V₂ *
      gN (f x) (secondFundForm cov gM gN f x v₁ w₁) V₁

/-- Propositional unfolding of `IsRoterRecurrentSFF`. -/
theorem isRoterRecurrentSFF_def :
    IsRoterRecurrentSFF cov gM gN f hf ↔
      ∀ (x : M) (u v₁ w₁ v₂ w₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
        gN (f x) (covDerivSFF cov gM gN f hf x u v₁ w₁) V₁ *
          gN (f x) (secondFundForm cov gM gN f x v₂ w₂) V₂ =
        gN (f x) (covDerivSFF cov gM gN f hf x u v₂ w₂) V₂ *
          gN (f x) (secondFundForm cov gM gN f x v₁ w₁) V₁ := Iff.rfl

/-- Characterization of `IsRoterRecurrentSFF`. -/
@[simp, grind =]
theorem isRoterRecurrentSFF_iff :
    IsRoterRecurrentSFF cov gM gN f hf ↔
      ∀ (x : M) (u v₁ w₁ v₂ w₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
        gN (f x) (covDerivSFF cov gM gN f hf x u v₁ w₁) V₁ *
          gN (f x) (secondFundForm cov gM gN f x v₂ w₂) V₂ =
        gN (f x) (covDerivSFF cov gM gN f hf x u v₂ w₂) V₂ *
          gN (f x) (secondFundForm cov gM gN f x v₁ w₁) V₁ := Iff.rfl

/-- **`1`-form recurrence of `secondFundForm`**: there exists a smooth `1`-form `θ` on `M` such that
`(∇_u σ)(v, w) = θ_x(u) • σ(v, w)` at every point `x : M`. -/
def IsRecurrentSFF : Prop :=
  ∃ θ : Π x : M, TangentSpace I x →L[ℝ] ℝ,
    (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      covDerivSFF cov gM gN f hf x u v w = θ x u • secondFundForm cov gM gN f x v w

/-- Propositional unfolding of `IsRecurrentSFF`. -/
theorem isRecurrentSFF_def :
    IsRecurrentSFF cov gM gN f hf ↔
      ∃ θ : Π x : M, TangentSpace I x →L[ℝ] ℝ,
        (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          covDerivSFF cov gM gN f hf x u v w = θ x u • secondFundForm cov gM gN f x v w := Iff.rfl

/-- Characterization of `IsRecurrentSFF`. -/
@[simp, grind =]
theorem isRecurrentSFF_iff :
    IsRecurrentSFF cov gM gN f hf ↔
      ∃ θ : Π x : M, TangentSpace I x →L[ℝ] ℝ,
        (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          covDerivSFF cov gM gN f hf x u v w = θ x u • secondFundForm cov gM gN f x v w := Iff.rfl

/-- Every `1`-form recurrent second fundamental form satisfies Roter's bilinear recurrence
condition. -/
theorem isRoterRecurrentSFF_of_isRecurrentSFF (h : IsRecurrentSFF cov gM gN f hf) :
    IsRoterRecurrentSFF cov gM gN f hf := by
  obtain ⟨θ, _, hθ⟩ := h
  intro x u v₁ w₁ v₂ w₂ V₁ V₂
  rw [hθ x u v₁ w₁, hθ x u v₂ w₂, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Parallel third fundamental form**: `(∇_u ∇_v σ)(w, z) = 0` for all `x, u, v, w, z`. -/
def HasParallelThirdFundForm : Prop :=
  ∀ (x : M) (u v w z : TangentSpace I x),
    secondCovDerivSFF cov gM gN f hf x u v w z = 0

/-- Propositional unfolding of `HasParallelThirdFundForm`. -/
theorem hasParallelThirdFundForm_def :
    HasParallelThirdFundForm cov gM gN f hf ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        secondCovDerivSFF cov gM gN f hf x u v w z = 0 := Iff.rfl

/-- Characterization of `HasParallelThirdFundForm`. -/
@[simp, grind =]
theorem hasParallelThirdFundForm_iff :
    HasParallelThirdFundForm cov gM gN f hf ↔
      ∀ (x : M) (u v w z : TangentSpace I x),
        secondCovDerivSFF cov gM gN f hf x u v w z = 0 := Iff.rfl

/-- **Roter bilinear `2`-recurrence** of `secondFundForm`. -/
def IsRoterTwoRecurrentSFF : Prop :=
  ∀ (x : M) (u v w₁ z₁ w₂ z₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
    gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₁ z₁) V₁ *
      gN (f x) (secondFundForm cov gM gN f x w₂ z₂) V₂ =
    gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₂ z₂) V₂ *
      gN (f x) (secondFundForm cov gM gN f x w₁ z₁) V₁

/-- Propositional unfolding of `IsRoterTwoRecurrentSFF`. -/
theorem isRoterTwoRecurrentSFF_def :
    IsRoterTwoRecurrentSFF cov gM gN f hf ↔
      ∀ (x : M) (u v w₁ z₁ w₂ z₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
        gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₁ z₁) V₁ *
          gN (f x) (secondFundForm cov gM gN f x w₂ z₂) V₂ =
        gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₂ z₂) V₂ *
          gN (f x) (secondFundForm cov gM gN f x w₁ z₁) V₁ := Iff.rfl

/-- Characterization of `IsRoterTwoRecurrentSFF`. -/
@[simp, grind =]
theorem isRoterTwoRecurrentSFF_iff :
    IsRoterTwoRecurrentSFF cov gM gN f hf ↔
      ∀ (x : M) (u v w₁ z₁ w₂ z₂ : TangentSpace I x) (V₁ V₂ : TangentSpace J (f x)),
        gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₁ z₁) V₁ *
          gN (f x) (secondFundForm cov gM gN f x w₂ z₂) V₂ =
        gN (f x) (secondCovDerivSFF cov gM gN f hf x u v w₂ z₂) V₂ *
          gN (f x) (secondFundForm cov gM gN f x w₁ z₁) V₁ := Iff.rfl

/-- **`2`-recurrence of `secondFundForm`**: there exists a smooth `(0, 2)`-tensor field `ψ` on `M`
such that `(∇_u ∇_v σ)(w, z) = ψ_x(u, v) • σ(w, z)` at every point `x : M`. -/
def IsTwoRecurrentSFF : Prop :=
  ∃ ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
    (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
    ∀ (x : M) (u v w z : TangentSpace I x),
      secondCovDerivSFF cov gM gN f hf x u v w z =
        ψ x u v • secondFundForm cov gM gN f x w z

/-- Propositional unfolding of `IsTwoRecurrentSFF`. -/
theorem isTwoRecurrentSFF_def :
    IsTwoRecurrentSFF cov gM gN f hf ↔
      ∃ ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
        (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
        ∀ (x : M) (u v w z : TangentSpace I x),
          secondCovDerivSFF cov gM gN f hf x u v w z =
            ψ x u v • secondFundForm cov gM gN f x w z := Iff.rfl

/-- Characterization of `IsTwoRecurrentSFF`. -/
@[simp, grind =]
theorem isTwoRecurrentSFF_iff :
    IsTwoRecurrentSFF cov gM gN f hf ↔
      ∃ ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
        (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
        ∀ (x : M) (u v w z : TangentSpace I x),
          secondCovDerivSFF cov gM gN f hf x u v w z =
            ψ x u v • secondFundForm cov gM gN f x w z := Iff.rfl

/-- Every `2`-recurrent second fundamental form satisfies Roter's bilinear `2`-recurrence
condition. -/
theorem isRoterTwoRecurrentSFF_of_isTwoRecurrentSFF (h : IsTwoRecurrentSFF cov gM gN f hf) :
    IsRoterTwoRecurrentSFF cov gM gN f hf := by
  obtain ⟨ψ, _, hψ⟩ := h
  intro x u v w₁ z₁ w₂ z₂ V₁ V₂
  rw [hψ x u v w₁ z₁, hψ x u v w₂ z₂, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Generalized `2`-recurrence of `secondFundForm`**: there exist a smooth `1`-form `θ` and a
smooth `(0, 2)`-tensor field `ψ` on `M` such that
`(∇_u ∇_v σ)(w, z) = ψ_x(u, v) • σ(w, z) + θ_x(u) • (∇_v σ)(w, z)`. -/
def IsGeneralizedTwoRecurrentSFF : Prop :=
  ∃ (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
    (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
    (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
    ∀ (x : M) (u v w z : TangentSpace I x),
      secondCovDerivSFF cov gM gN f hf x u v w z =
        ψ x u v • secondFundForm cov gM gN f x w z +
          θ x u • covDerivSFF cov gM gN f hf x v w z

/-- Propositional unfolding of `IsGeneralizedTwoRecurrentSFF`. -/
theorem isGeneralizedTwoRecurrentSFF_def :
    IsGeneralizedTwoRecurrentSFF cov gM gN f hf ↔
      ∃ (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
        (ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
        (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
        ∀ (x : M) (u v w z : TangentSpace I x),
          secondCovDerivSFF cov gM gN f hf x u v w z =
            ψ x u v • secondFundForm cov gM gN f x w z +
              θ x u • covDerivSFF cov gM gN f hf x v w z := Iff.rfl

/-- Characterization of `IsGeneralizedTwoRecurrentSFF`. -/
@[simp, grind =]
theorem isGeneralizedTwoRecurrentSFF_iff :
    IsGeneralizedTwoRecurrentSFF cov gM gN f hf ↔
      ∃ (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ)
        (ψ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ),
        (∀ {X : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (X x))) ∧
        (∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
          ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ψ x (X x) (Y x))) ∧
        ∀ (x : M) (u v w z : TangentSpace I x),
          secondCovDerivSFF cov gM gN f hf x u v w z =
            ψ x u v • secondFundForm cov gM gN f x w z +
              θ x u • covDerivSFF cov gM gN f hf x v w z := Iff.rfl

end RecurrenceDefinitions

/-! ### 2. Reeb Contractions and Total Geodesicity Characterizations (Section 5) -/

namespace IsInvariantSubmanifold

private lemma normalConn_zero {EM HM M EN HN N : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
    (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
    (f : C^∞⟮I, M; J, N⟯) (x : M) (u : TangentSpace I x) :
    normalConn cov gM gN f 0 x u = 0 := by
  let Z0 : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := 0
  have hw : ((cov.pullback I f) Z0 x u : TangentSpace J (f x)) = 0 := by
    rw [(cov.pullback I f).isCovariantDerivativeOnUniv.zero, zero_apply]
  rw [normalConn_def]
  exact (congrArg (norProj gM gN f x) hw).trans (norProj_zero gM gN f x)

section Section5

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N] [T2Space N]
  {S : LorentzianConcircularStructure J N}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : C^∞⟮I, M; J, N⟯}

/-- **First van der Waerden--Bortolotti QSMC derivative formula**: on an invariant submanifold `M`,
`(∇̄̃_u σ̄)(Y, Z) = ∇^⊥_u(σ(Y, Z)) - σ(∇̄_u Y, Z) - σ(Y, ∇̄_u Z)`. -/
theorem covDerivSFF_qsmcConnection_apply (hinv : IsInvariantSubmanifold S gM f)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) (u : TangentSpace I x) :
    covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x u (Y x) (Z x) =
      normalConn S.g.leviCivitaConnection gM S.g f
          (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (Z y)) x u -
        secondFundForm S.g.leviCivitaConnection gM S.g f x
          (hinv.inducedLCS.qsmcConnection Y x u) (Z x) -
        secondFundForm S.g.leviCivitaConnection gM S.g f x (Y x)
          (hinv.inducedLCS.qsmcConnection Z x u) := by
  have hsff_eq : (fun y ↦ secondFundForm S.qsmcConnection gM S.g f y (Y y) (Z y)) =
      fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (Z y) :=
    funext fun y ↦ hinv.secondFundForm_qsmcConnection_eq y (Y y) (Z y)
  have hsm := contMDiff_secondFundForm_apply S.g.leviCivitaConnection gM S.g f hinv.isometric hY hZ
  rw [covDerivSFF_apply S.qsmcConnection gM S.g f hinv.isometric hY hZ x u, hsff_eq,
    hinv.normalConn_qsmcConnection_eq
      (isNormalAt_secondFundForm S.g.leviCivitaConnection gM S.g f hinv.isometric x (Y x) (Z x))
      (hsm.mdifferentiable (by simp) x) u,
    hinv.secondFundForm_qsmcConnection_eq, hinv.secondFundForm_qsmcConnection_eq,
    hinv.inducedConn_qsmcConnection_eq (hY.mdifferentiable (by simp) x) u,
    hinv.inducedConn_qsmcConnection_eq (hZ.mdifferentiable (by simp) x) u]

/-- **Second van der Waerden--Bortolotti QSMC derivative formula**: on an invariant submanifold
`M`, `(∇̄̃_u ∇̄̃_Y σ̄)(Z, W) = ∇^⊥_u((∇̄̃_Y σ̄)(Z, W)) - (∇̄̃_Y σ̄)(∇̄_u Z, W)`
`- (∇̄̃_Y σ̄)(Z, ∇̄_u W) - (∇̄̃_{∇̄_u Y} σ̄)(Z, W)`. -/
theorem secondCovDerivSFF_qsmcConnection_apply (hinv : IsInvariantSubmanifold S gM f)
    {Y Z W : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W))
    (x : M) (u : TangentSpace I x) :
    secondCovDerivSFF S.qsmcConnection gM S.g f hinv.isometric x u (Y x) (Z x) (W x) =
      normalConn S.g.leviCivitaConnection gM S.g f
          (fun y ↦ covDerivSFF S.qsmcConnection gM S.g f hinv.isometric y (Y y) (Z y) (W y)) x u -
        covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x (Y x)
          (hinv.inducedLCS.qsmcConnection Z x u) (W x) -
        covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x (Y x) (Z x)
          (hinv.inducedLCS.qsmcConnection W x u) -
        covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x
          (hinv.inducedLCS.qsmcConnection Y x u) (Z x) (W x) := by
  have hsm := contMDiff_covDerivSFF_apply S.qsmcConnection gM S.g f hinv.isometric hY hZ hW
  rw [secondCovDerivSFF_apply S.qsmcConnection gM S.g f hinv.isometric hY hZ hW x u,
    hinv.normalConn_qsmcConnection_eq
      (isNormalAt_covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x (Y x) (Z x) (W x))
      (hsm.mdifferentiable (by simp) x) u,
    hinv.inducedConn_qsmcConnection_eq (hZ.mdifferentiable (by simp) x) u,
    hinv.inducedConn_qsmcConnection_eq (hW.mdifferentiable (by simp) x) u,
    hinv.inducedConn_qsmcConnection_eq (hY.mdifferentiable (by simp) x) u]

/-- **Reeb contraction of `(∇̄̃_u σ̄)`**: on any invariant submanifold `M`,
`(∇̄̃_u σ̄)(v, ξ_M) = -(S.α (f x) - 1) • σ(u, v)`. -/
theorem covDerivSFF_qsmcConnection_ξ_right (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x u v (hinv.ξ x) =
      -(S.α (f x) - 1) • secondFundForm S.g.leviCivitaConnection gM S.g f x u v := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  have hsff0 : (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (hinv.ξ y)) = 0 :=
    funext fun y ↦ by rw [hinv.secondFundForm_ξ_right, Pi.zero_apply]
  have hnc0 : normalConn S.g.leviCivitaConnection gM S.g f
      (fun y ↦ secondFundForm S.g.leviCivitaConnection gM S.g f y (Y y) (hinv.ξ y)) x u = 0 := by
    rw [hsff0, normalConn_zero]
  rw [hinv.covDerivSFF_qsmcConnection_apply hY hinv.contMDiff_ξ x u, hnc0,
    hinv.secondFundForm_ξ_right, sub_zero, zero_sub,
    ← hinv.inducedLCS_ξ, hinv.inducedLCS.qsmcConnection_ξ,
    hinv.inducedLCS_α, secondFundForm_smul_right S.g.leviCivitaConnection gM S.g f hinv.isometric,
    (hinv.secondFundForm_φ_identities x (Y x) u).1,
    secondFundForm_comm_of_torsion_eq_zero S.g.leviCivitaConnection gM S.g f
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion hinv.isometric x (Y x) u,
    neg_smul]

/-- Symmetry consequence `(∇̄̃_u σ̄)(ξ_M, v) = -(S.α (f x) - 1) • σ(u, v)`. -/
theorem covDerivSFF_qsmcConnection_ξ_left (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x u (hinv.ξ x) v =
      -(S.α (f x) - 1) • secondFundForm S.g.leviCivitaConnection gM S.g f x u v := by
  rw [covDerivSFF_comm_last S.qsmcConnection gM S.g f hinv.isometric
      hinv.secondFundForm_qsmcConnection_comm,
    hinv.covDerivSFF_qsmcConnection_ξ_right]

/-- **Double Reeb contraction of `(∇̄̃_u ∇̄̃_v σ̄)`**: on any invariant submanifold `M`,
`(∇̄̃_u ∇̄̃_v σ̄)(ξ_M, ξ_M) = (2 * (S.α (f x) - 1) ^ 2) • σ(u, v)`. -/
theorem secondCovDerivSFF_qsmcConnection_ξ_ξ (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    secondCovDerivSFF S.qsmcConnection gM S.g f hinv.isometric x u v (hinv.ξ x) (hinv.ξ x) =
      (2 * (S.α (f x) - 1) ^ 2) • secondFundForm S.g.leviCivitaConnection gM S.g f x u v := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I EM ∞ v
  have hsec0 : (fun y ↦ covDerivSFF S.qsmcConnection gM S.g f hinv.isometric y (Y y)
      (hinv.ξ y) (hinv.ξ y)) = 0 :=
    funext fun y ↦ by
      rw [hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.secondFundForm_ξ_right, smul_zero,
        Pi.zero_apply]
  have hnc0 : normalConn S.g.leviCivitaConnection gM S.g f
      (fun y ↦ covDerivSFF S.qsmcConnection gM S.g f hinv.isometric y (Y y)
        (hinv.ξ y) (hinv.ξ y)) x u = 0 := by
    rw [hsec0, normalConn_zero]
  have hlast0 : covDerivSFF S.qsmcConnection gM S.g f hinv.isometric x
      (hinv.inducedLCS.qsmcConnection Y x u) (hinv.ξ x) (hinv.ξ x) = 0 := by
    rw [hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.secondFundForm_ξ_right, smul_zero]
  rw [hinv.secondCovDerivSFF_qsmcConnection_apply hY hinv.contMDiff_ξ hinv.contMDiff_ξ x u,
    hnc0, hlast0, sub_zero, zero_sub,
    ← hinv.inducedLCS_ξ, hinv.inducedLCS.qsmcConnection_ξ,
    hinv.inducedLCS_α, hinv.inducedLCS_ξ,
    hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.covDerivSFF_qsmcConnection_ξ_left,
    secondFundForm_smul_right S.g.leviCivitaConnection gM S.g f hinv.isometric,
    (hinv.secondFundForm_φ_identities x (Y x) u).1,
    secondFundForm_comm_of_torsion_eq_zero S.g.leviCivitaConnection gM S.g f
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion hinv.isometric x (Y x) u]
  module

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S` with `∀ x, S.α (f x) ≠ 1`, the
second fundamental form is `1`-form recurrent with respect to `S.qsmcConnection` if and only if `M`
is totally geodesic with respect to `S.g.leviCivitaConnection`. -/
theorem isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    IsRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · rintro ⟨θ, _, hθ⟩
    rw [isTotallyGeodesic_iff]
    intro x u v
    have h1 := hθ x u v (hinv.ξ x)
    rw [hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.secondFundForm_qsmcConnection_ξ_right,
      smul_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr (hα x)))
  · intro htg
    refine ⟨fun _ ↦ 0, fun _ ↦ by simpa using contMDiff_const, fun x u v w ↦ ?_⟩
    have htg' := hinv.isTotallyGeodesic_qsmcConnection_iff.mpr htg
    rw [covDerivSFF_eq_zero_of_isTotallyGeodesic S.qsmcConnection gM S.g f hinv.isometric htg',
      zero_apply, zero_smul]

/-- Under `∀ x, S.α (f x) ≠ 1`, Roter bilinear recurrence of `σ` with respect to `S.qsmcConnection`
is equivalent to `M` being totally geodesic with respect to `S.g.leviCivitaConnection`. -/
theorem isRoterRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    IsRoterRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · intro hR
    rw [isTotallyGeodesic_iff]
    intro x u v
    rw [← sub_eq_zero]
    refine (S.g.nondegenerate (f x)).1 _ fun V ↦ ?_
    change S.g (f x) (secondFundForm S.g.leviCivitaConnection gM S.g f x u v - 0) V = 0
    rw [sub_zero]
    have h1 := hR x u v (hinv.ξ x) u v V V
    rw [hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.secondFundForm_qsmcConnection_ξ_right,
      hinv.secondFundForm_qsmcConnection_eq, map_zero, zero_apply, mul_zero,
      map_smul, smul_apply, smul_eq_mul] at h1
    have hsq : -(S.α (f x) - 1) *
        (S.g (f x) (secondFundForm S.g.leviCivitaConnection gM S.g f x u v) V) ^ 2 = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hsq).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr (hα x)))
    exact sq_eq_zero_iff.mp h0
  · intro htg
    exact isRoterRecurrentSFF_of_isRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric
      ((hinv.isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic hα).mpr htg)

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S` with `∀ x, S.α (f x) ≠ 1`, `M` has
parallel third fundamental form with respect to `S.qsmcConnection` if and only if `M` is totally
geodesic with respect to `S.g.leviCivitaConnection`. -/
theorem hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    HasParallelThirdFundForm S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · intro hP
    rw [isTotallyGeodesic_iff]
    intro x u v
    have h1 := hP x u v (hinv.ξ x) (hinv.ξ x)
    rw [hinv.secondCovDerivSFF_qsmcConnection_ξ_ξ] at h1
    have hc : 2 * (S.α (f x) - 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hα x)))
    exact (smul_eq_zero.mp h1).resolve_left hc
  · intro htg
    rw [hasParallelThirdFundForm_def]
    intro x u v w z
    exact secondCovDerivSFF_eq_zero_of_isTotallyGeodesic S.qsmcConnection gM S.g f hinv.isometric
      (hinv.isTotallyGeodesic_qsmcConnection_iff.mpr htg) x u v w z

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S` with `∀ x, S.α (f x) ≠ 1`, the
second fundamental form is `2`-recurrent with respect to `S.qsmcConnection` if and only if `M` is
totally geodesic with respect to `S.g.leviCivitaConnection`. -/
theorem isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    IsTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · rintro ⟨ψ, _, hψ⟩
    rw [isTotallyGeodesic_iff]
    intro x u v
    have h1 := hψ x u v (hinv.ξ x) (hinv.ξ x)
    rw [hinv.secondCovDerivSFF_qsmcConnection_ξ_ξ, hinv.secondFundForm_qsmcConnection_ξ_right,
      smul_zero] at h1
    have hc : 2 * (S.α (f x) - 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hα x)))
    exact (smul_eq_zero.mp h1).resolve_left hc
  · intro htg
    refine ⟨fun _ ↦ 0, fun _ _ ↦ by simpa using contMDiff_const, fun x u v w z ↦ ?_⟩
    have htg' := hinv.isTotallyGeodesic_qsmcConnection_iff.mpr htg
    rw [secondCovDerivSFF_eq_zero_of_isTotallyGeodesic S.qsmcConnection gM S.g f
        hinv.isometric htg']
    simp only [zero_apply, zero_smul]

/-- Under `∀ x, S.α (f x) ≠ 1`, Roter bilinear `2`-recurrence of `σ` with respect to
`S.qsmcConnection` is equivalent to `M` being totally geodesic with respect to
`S.g.leviCivitaConnection`. -/
theorem isRoterTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    IsRoterTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · intro hR
    rw [isTotallyGeodesic_iff]
    intro x u v
    rw [← sub_eq_zero]
    refine (S.g.nondegenerate (f x)).1 _ fun V ↦ ?_
    change S.g (f x) (secondFundForm S.g.leviCivitaConnection gM S.g f x u v - 0) V = 0
    rw [sub_zero]
    have h1 := hR x u v (hinv.ξ x) (hinv.ξ x) u v V V
    rw [hinv.secondCovDerivSFF_qsmcConnection_ξ_ξ, hinv.secondFundForm_qsmcConnection_ξ_right,
      hinv.secondFundForm_qsmcConnection_eq, map_zero, zero_apply, mul_zero,
      map_smul, smul_apply, smul_eq_mul] at h1
    have hsq : 2 * (S.α (f x) - 1) ^ 2 *
        (S.g (f x) (secondFundForm S.g.leviCivitaConnection gM S.g f x u v) V) ^ 2 = 0 := by
      linarith
    have hc : 2 * (S.α (f x) - 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hα x)))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hc)
  · intro htg
    exact isRoterTwoRecurrentSFF_of_isTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric
      ((hinv.isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic hα).mpr htg)

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S` with `∀ x, S.α (f x) ≠ 1`, the
second fundamental form is generalized `2`-recurrent with respect to `S.qsmcConnection` if and only
if `M` is totally geodesic with respect to `S.g.leviCivitaConnection`. -/
theorem isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    IsGeneralizedTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric ↔
      IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f := by
  constructor
  · rintro ⟨θ, ψ, _, _, hθψ⟩
    rw [isTotallyGeodesic_iff]
    intro x u v
    have h1 := hθψ x u v (hinv.ξ x) (hinv.ξ x)
    rw [hinv.secondCovDerivSFF_qsmcConnection_ξ_ξ, hinv.secondFundForm_qsmcConnection_ξ_right,
      hinv.covDerivSFF_qsmcConnection_ξ_right, hinv.secondFundForm_ξ_right] at h1
    simp only [smul_zero, add_zero] at h1
    have hc : 2 * (S.α (f x) - 1) ^ 2 ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (hα x)))
    exact (smul_eq_zero.mp h1).resolve_left hc
  · intro htg
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by simpa using contMDiff_const,
      fun _ _ ↦ by simpa using contMDiff_const, fun x u v w z ↦ ?_⟩
    have htg' := hinv.isTotallyGeodesic_qsmcConnection_iff.mpr htg
    rw [secondCovDerivSFF_eq_zero_of_isTotallyGeodesic S.qsmcConnection gM S.g f
        hinv.isometric htg',
      covDerivSFF_eq_zero_of_isTotallyGeodesic S.qsmcConnection gM S.g f hinv.isometric htg']
    simp only [zero_apply, zero_smul, add_zero]

/-- On an invariant submanifold `M` of an `(LCS)_n`-manifold `S` satisfying `∀ x, S.α (f x) ≠ 1`,
the following five extrinsic curvature conditions with respect to `S.qsmcConnection` are mutually
equivalent:
1. `σ` is recurrent (`IsRecurrentSFF`);
2. `σ` is `2`-recurrent (`IsTwoRecurrentSFF`);
3. `σ` is generalized `2`-recurrent (`IsGeneralizedTwoRecurrentSFF`);
4. `M` has parallel third fundamental form (`HasParallelThirdFundForm`);
5. `M` is totally geodesic with respect to `S.g.leviCivitaConnection` (`IsTotallyGeodesic`). -/
theorem tfae_qsmc_recurrent_invariantSubmanifold
    (hinv : IsInvariantSubmanifold S gM f) (hα : ∀ x : M, S.α (f x) ≠ 1) :
    List.TFAE
      [IsRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric,
       IsTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric,
       IsGeneralizedTwoRecurrentSFF S.qsmcConnection gM S.g f hinv.isometric,
       HasParallelThirdFundForm S.qsmcConnection gM S.g f hinv.isometric,
       IsTotallyGeodesic S.g.leviCivitaConnection gM S.g f] := by
  tfae_have 1 ↔ 5 := hinv.isRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic hα
  tfae_have 2 ↔ 5 := hinv.isTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic hα
  tfae_have 3 ↔ 5 := hinv.isGeneralizedTwoRecurrentSFF_qsmcConnection_iff_isTotallyGeodesic hα
  tfae_have 4 ↔ 5 := hinv.hasParallelThirdFundForm_qsmcConnection_iff_isTotallyGeodesic hα
  tfae_finish

end Section5

end IsInvariantSubmanifold

end Papers.arxiv_1706_09159

end
