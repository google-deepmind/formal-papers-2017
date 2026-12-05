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

public import PaperLib.Geometry.Lorentzian.ConcircularStructure
public import PaperLib.Geometry.PseudoRiemannian.SubmanifoldCurvature

import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Preliminaries and Quarter-Symmetric Metric Connections on `(LCS)_n`-Manifolds

Formalization of Sections 2 and 3 of Shyamal Kumar Hui, Laurian-Ioan Piscoran, and Tanumoy Pal,
*Invariant submanifolds of $(LCS)_n$-Manifolds with respect to quarter symmetric metric connection*
(`arXiv:1706.09159v1`).

## Main declarations

- `Papers.arxiv_1706_09159.IsClosedOneForm`,
  `Papers.arxiv_1706_09159.IsConcircularVectorField`,
  `Papers.arxiv_1706_09159.isConcircularVectorField_ξ`: Yano concircular vector fields on
  Lorentzian manifolds and verification that the characteristic field `S.ξ` of any `(LCS)_n`
  structure is a unit timelike concircular vector field with closed associated `1`-form `S.η`.
- `Papers.arxiv_1706_09159.β`, `Papers.arxiv_1706_09159.mvfderiv_ρ_eq`:
  gradient identity `dρ(u) = β η(u)` with `β = -(ξ ρ)`.
- `Papers.arxiv_1706_09159.curvatureTensor_eq_φ_sub_ξ`,
  `Papers.arxiv_1706_09159.exists_counterexample_printed_curvature_φ_add`: repaired
  curvature projection identity
  `R(u, v) w = φ(R(u, v) w) - (α² - ρ) (g(v, w) η(u) - g(u, w) η(v)) ξ` and concrete
  `4`-dimensional `(LCS)_4` counterexample refuting the printed `+` sign.
- `Papers.arxiv_1706_09159.wedgeEndo`,
  `Papers.arxiv_1706_09159.tachibanaSFF`,
  `Papers.arxiv_1706_09159.normalCurvature`,
  `Papers.arxiv_1706_09159.curvDerivSFF`,
  `Papers.arxiv_1706_09159.curvDerivSFF_eq_normalCurvature_sub`,
  `Papers.arxiv_1706_09159.IsPseudoparallelImmersion`,
  `Papers.arxiv_1706_09159.IsSemiparallelImmersion`,
  `Papers.arxiv_1706_09159.IsRicciGeneralizedPseudoparallel`,
  `Papers.arxiv_1706_09159.IsEtaParallelSFF`: Deszcz--Tachibana and Yano--Kon extrinsic
  curvature operators and predicates.
- `Papers.arxiv_1706_09159.IsInvariantSubmanifold`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.of_ξ_tan`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.inducedLCS`: invariant submanifolds of
  `(LCS)_n`-manifolds and canonical induced `(LCS)_m`-structure on the submanifold.
- `Papers.arxiv_1706_09159.IsInvariantSubmanifold.leviCivita_ξ`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.secondFundForm_ξ_right`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.secondFundForm_ξ_left`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.curvatureTensor_ξ_right`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.ricciTensor_ξ_right`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.ricciOp_ξ`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.covDerivPhi_eq`,
  `Papers.arxiv_1706_09159.IsInvariantSubmanifold.secondFundForm_φ_identities`:
  intrinsic and extrinsic identities on an invariant submanifold, with submanifold dimension `m`
  repairing the printed ambient dimension `n` in the submanifold Ricci identities.
- `Papers.arxiv_1706_09159.qsmcCurvatureSymmetries`: symmetry identities for the
  quarter-symmetric metric connection curvature tensor.

## Source correspondence

- `main.tex` (`arXiv:1706.09159v1`):
  - Section 2, Definition 2.1 (`lines 151–167`) & Eqs. `(2.6)`–`(2.10)`:
    `IsClosedOneForm`, `IsConcircularVectorField`, `isConcircularVectorField_ξ`.
  - Section 2, Eqs. `(2.11)`–`(2.21)` (`lines 212–281`): `β`, `mvfderiv_ρ_eq`,
    `curvatureTensor_eq_φ_sub_ξ`, `exists_counterexample_printed_curvature_φ_add`.
  - Section 2, Eqs. `(2.22)`–`(2.33)` (`lines 290–377`): `wedgeEndo`, `tachibanaSFF`,
    `normalCurvature`, `curvDerivSFF`, `curvDerivSFF_eq_normalCurvature_sub`,
    `IsPseudoparallelImmersion`, `IsSemiparallelImmersion`, `IsRicciGeneralizedPseudoparallel`,
    `IsEtaParallelSFF`.
  - Section 2, Definition 2.2 (`lines 381–385`) & Eqs. `(2.34)`–`(2.41)`
    (`lines 389–430`): `IsInvariantSubmanifold`, `IsInvariantSubmanifold.inducedLCS`,
    `IsInvariantSubmanifold.leviCivita_ξ`, `IsInvariantSubmanifold.secondFundForm_ξ_right`,
    `IsInvariantSubmanifold.curvatureTensor_ξ_right`,
    `IsInvariantSubmanifold.ricciTensor_ξ_right`, `IsInvariantSubmanifold.ricciOp_ξ`,
    `IsInvariantSubmanifold.covDerivPhi_eq`,
    `IsInvariantSubmanifold.secondFundForm_φ_identities`.
  - Section 3, Eqs. `(3.1)`–`(3.14)` & Theorem 3.1 (`lines 433–507`):
    `qsmcCurvatureSymmetries` (re-exporting and packaging
    `TauCeti.Manifold.LorentzianConcircularStructure` Section 3 identities).

## Formalization notes

- In Eq. `(2.21)` (`main.tex:277`), the sign before `(α² - ρ)` is `-`
  rather than `+`; proved as `curvatureTensor_eq_φ_sub_ξ` and refuted for `+` in
  `exists_counterexample_printed_curvature_φ_add` on a `4`-dimensional `(LCS)_4` manifold
  (`n = 4 > 2`).
- In Eq. `(2.39)` (`main.tex:421`), the Ricci tensor and Ricci operator of an
  `m`-dimensional invariant submanifold (`m < n`) carry factor `(m - 1)` rather than `(n - 1)`;
  proved as `IsInvariantSubmanifold.ricciTensor_ξ_right` and `IsInvariantSubmanifold.ricciOp_ξ`
  (with concrete `m = 3 < n = 5` counterexample in `Papers.arxiv_1706_09159.Example`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set TauCeti.Manifold
  TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_1706_09159

/-! ### 1. Concircular Vector Fields and `(LCS)_n` Scalar Identities -/

section ClosedOneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth `1`-form `θ : Π x : M, TangentSpace I x →L[ℝ] ℝ` is **closed** (`dθ = 0`) if it maps
smooth vector fields to smooth functions and satisfies `X(θ(Y)) - Y(θ(X)) - θ([X, Y]) = 0` for all
smooth vector fields `X, Y` on `M`. -/
def IsClosedOneForm (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  (∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) →
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ θ y (Y y))) ∧
  ∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
    ∀ x : M, mvfderiv I (fun y ↦ θ y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ θ y (X y)) x (Y x) - θ x (mlieBracket I X Y x) = 0

/-- Propositional unfolding of `IsClosedOneForm`. -/
theorem isClosedOneForm_def (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsClosedOneForm θ ↔
      (∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) →
        ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ θ y (Y y))) ∧
      ∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        ∀ x : M, mvfderiv I (fun y ↦ θ y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ θ y (X y)) x (Y x) - θ x (mlieBracket I X Y x) = 0 := Iff.rfl

/-- Characterization of `IsClosedOneForm`. -/
@[simp, grind =]
theorem isClosedOneForm_iff (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ) :
    IsClosedOneForm θ ↔
      (∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) →
        ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ θ y (Y y))) ∧
      ∀ {X Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
        ∀ x : M, mvfderiv I (fun y ↦ θ y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ θ y (X y)) x (Y x) - θ x (mlieBracket I X Y x) = 0 := Iff.rfl

end ClosedOneForm

section ConcircularField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Yano's concircular vector field**: on a pseudo-Riemannian (in particular, Lorentzian) manifold
`(M, g)`, a smooth vector field `P` with metric-dual `1`-form `A_x(u) = g_x(u, P_x)` is concircular
if there exist a smooth nowhere-vanishing scalar function `α` and a closed smooth `1`-form `θ` such
that `(∇_u A)(Y) = α (g(u, Y) + θ(u) A(Y))` for all smooth vector fields `Y`. -/
def IsConcircularVectorField (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% P) ∧
    ∃ (α : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ),
      ContMDiff I 𝓘(ℝ) ∞ α ∧ (∀ x, α x ≠ 0) ∧ IsClosedOneForm θ ∧
      ∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) → ∀ (x : M) (u : TangentSpace I x),
        mvfderiv I (fun y ↦ g y (Y y) (P y)) x u - g x (g.leviCivitaConnection Y x u) (P x) =
          α x * (g x u (Y x) + θ x u * g x (Y x) (P x))

/-- Propositional unfolding of `IsConcircularVectorField`. -/
theorem isConcircularVectorField_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) :
    IsConcircularVectorField g P ↔
      CMDiff ∞ (T% P) ∧
        ∃ (α : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ),
          ContMDiff I 𝓘(ℝ) ∞ α ∧ (∀ x, α x ≠ 0) ∧ IsClosedOneForm θ ∧
          ∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) → ∀ (x : M) (u : TangentSpace I x),
            mvfderiv I (fun y ↦ g y (Y y) (P y)) x u - g x (g.leviCivitaConnection Y x u) (P x) =
              α x * (g x u (Y x) + θ x u * g x (Y x) (P x)) := Iff.rfl

/-- Characterization of `IsConcircularVectorField`. -/
@[simp, grind =]
theorem isConcircularVectorField_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (P : Π x : M, TangentSpace I x) :
    IsConcircularVectorField g P ↔
      CMDiff ∞ (T% P) ∧
        ∃ (α : M → ℝ) (θ : Π x : M, TangentSpace I x →L[ℝ] ℝ),
          ContMDiff I 𝓘(ℝ) ∞ α ∧ (∀ x, α x ≠ 0) ∧ IsClosedOneForm θ ∧
          ∀ {Y : Π x : M, TangentSpace I x}, CMDiff ∞ (T% Y) → ∀ (x : M) (u : TangentSpace I x),
            mvfderiv I (fun y ↦ g y (Y y) (P y)) x u - g x (g.leviCivitaConnection Y x u) (P x) =
              α x * (g x u (Y x) + θ x u * g x (Y x) (P x)) := Iff.rfl

/-- The characteristic `1`-form `S.η` of any `(LCS)_n`-structure `S` is smooth and closed
(`dη = 0`). -/
theorem isClosedOneForm_η (S : LorentzianConcircularStructure I M) :
    IsClosedOneForm S.η := by
  refine ⟨fun hY ↦ S.contMDiff_η_apply hY, fun {X Y} hX hY x ↦ ?_⟩
  have h1 := S.covDerivEta_eq hY x (X x)
  have h2 := S.covDerivEta_eq hX x (Y x)
  have htor : S.g.leviCivitaConnection Y x (X x) - S.g.leviCivitaConnection X x (Y x) =
      mlieBracket I X Y x :=
    (S.g.leviCivitaConnection.torsion_eq_zero_iff.mp
      S.g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have hη_tor : S.η x (mlieBracket I X Y x) =
      S.η x (S.g.leviCivitaConnection Y x (X x)) -
        S.η x (S.g.leviCivitaConnection X x (Y x)) := by
    rw [← htor, map_sub]
  rw [hη_tor]
  rw [S.g.apply_comm x (Y x) (X x)] at h2
  linarith

/-- The characteristic vector field `S.ξ` of any `(LCS)_n`-structure `S` is a unit timelike
concircular vector field in the sense of `IsConcircularVectorField`, witnessed by `α = S.α` and
`θ = S.η`. -/
theorem isConcircularVectorField_ξ (S : LorentzianConcircularStructure I M) :
    IsConcircularVectorField S.g S.ξ := by
  refine ⟨S.contMDiff_ξ, S.α, S.η, S.contMDiff_α, S.α_ne_zero, isClosedOneForm_η S, ?_⟩
  intro Y hY x u
  have h := S.covDerivEta_eq hY x u
  have hfun : (fun y ↦ S.g y (Y y) (S.ξ y)) = fun y ↦ S.η y (Y y) :=
    funext fun y ↦ S.g_ξ_right y (Y y)
  rw [hfun, S.g_ξ_right, S.g_ξ_right]
  exact h

/-- The second auxiliary scalar function `β(x) = -(ξ ρ)(x)` on an `(LCS)_n`-manifold. -/
def β (S : LorentzianConcircularStructure I M) (x : M) : ℝ :=
  -(mvfderiv I S.ρ x (S.ξ x))

/-- Propositional unfolding of `β`. -/
theorem β_def (S : LorentzianConcircularStructure I M) (x : M) :
    β S x = -(mvfderiv I S.ρ x (S.ξ x)) := by rfl

/-- Smoothness of `β = -(ξ ρ)` on an `(LCS)_n`-manifold. -/
theorem contMDiff_β (S : LorentzianConcircularStructure I M) :
    ContMDiff I 𝓘(ℝ) ∞ (β S) :=
  (S.contMDiff_ρ.mvfderiv S.contMDiff_ξ le_rfl).neg

/-- **Gradient identity for `ρ`**: `dρ(u) = β(x) * η_x(u)` at every point `x` of an
`(LCS)_n`-manifold `S` (proved unconditionally from `d²α = 0` and `dη = 0`). -/
theorem mvfderiv_ρ_eq [T2Space M] (S : LorentzianConcircularStructure I M)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I S.ρ x u = β S x * S.η x u := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  have hcomm := mvfderiv_mlieBracket (S.contMDiff_α x) (by simp)
    (hX.mdifferentiable (by simp) x) (S.mdifferentiableAt_ξ x)
  have hf2 : (fun y ↦ mvfderiv I S.α y (X y)) = S.ρ * fun y ↦ S.η y (X y) :=
    funext fun y ↦ S.mvfderiv_α_eq y (X y)
  have hf1' : (fun y ↦ mvfderiv I S.α y (S.ξ y)) = -S.ρ := by
    ext y
    rw [Pi.neg_apply, S.mvfderiv_α_eq y (S.ξ y), S.η_ξ]
    ring
  rw [S.mvfderiv_α_eq x (mlieBracket I X S.ξ x), hf1', hf2] at hcomm
  have hd_neg : mvfderiv I (-S.ρ) x (X x) = -(mvfderiv I S.ρ x (X x)) := by
    rw [mvfderiv_neg]; rfl
  have hd_mul : mvfderiv I (S.ρ * fun y ↦ S.η y (X y)) x (S.ξ x) =
      S.ρ x * mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) +
        mvfderiv I S.ρ x (S.ξ x) * S.η x (X x) := by
    rw [mvfderiv_mul (S.contMDiff_ρ.mdifferentiable (by simp) x) (S.mdifferentiableAt_η_apply hX x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hdη0 : mvfderiv I (fun y ↦ S.η y (S.ξ y)) x (X x) = 0 := by
    rw [show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (-1 : ℝ) from funext S.η_ξ, mvfderiv_const,
      zero_apply]
  have hclosed := (isClosedOneForm_η S).2 hX S.contMDiff_ξ x
  rw [hdη0] at hclosed
  have hη_br : S.η x (mlieBracket I X S.ξ x) = -(mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x)) := by
    linarith
  rw [hd_neg, hd_mul, hη_br] at hcomm
  rw [β_def]
  linarith

/-- **Orthogonal curvature decomposition**: on any `(LCS)_n`-manifold `S`,
`R(u, v) w = φ(R(u, v) w) - (α² - ρ) (g(v, w) η(u) - g(u, w) η(v)) ξ`. -/
theorem curvatureTensor_eq_φ_sub_ξ [T2Space M] (S : LorentzianConcircularStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    S.g.leviCivitaConnection.curvatureTensor x u v w =
      S.φ x (S.g.leviCivitaConnection.curvatureTensor x u v w) -
        ((S.α x ^ 2 - S.ρ x) * (S.g x v w * S.η x u - S.g x u w * S.η x v)) • S.ξ x :=
  S.curvatureTensor_eq_φ_sub x u v w

/-- **Counterexample to the `+` sign in the `φ`-curvature decomposition**: on the `4`-dimensional
(`n = 4 > 2`) `(LCS)_4`-manifold `expGrwLorentzianConcircularStructure 2` (`α = 2 ≠ 0`, `ρ = 0`),
there exist a point `p` and tangent vectors `u, v, w` at `p` for which
`R(u, v) w ≠ φ(R(u, v) w) + (α² - ρ) (g(v, w) η(u) - g(u, w) η(v)) ξ`. -/
theorem exists_counterexample_printed_curvature_φ_add :
    ∃ (S : LorentzianConcircularStructure (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        ((⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3)))
      (p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3))
      (u v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p),
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 ∧
      S.g.leviCivitaConnection.curvatureTensor p u v w ≠
        S.φ p (S.g.leviCivitaConnection.curvatureTensor p u v w) +
          ((S.α p ^ 2 - S.ρ p) * (S.g p v w * S.η p u - S.g p u w * S.η p v)) • S.ξ p := by
  let S := expGrwLorentzianConcircularStructure 2 (by norm_num)
  let p : (⊤ : Opens ℝ) × EuclideanSpace ℝ (Fin 3) := (⟨0, trivial⟩, 0)
  let e₁ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p.2 := EuclideanSpace.single 0 1
  let v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) p :=
    (tangentSpaceProdEquiv p).symm (0, e₁)
  refine ⟨S, p, S.ξ p, v, v, ?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin]
  · intro hbad
    have htrue := S.curvatureTensor_eq_φ_sub p (S.ξ p) v v
    have hdiff : (((S.α p ^ 2 - S.ρ p) *
        (S.g p v v * S.η p (S.ξ p) - S.g p (S.ξ p) v * S.η p v)) • S.ξ p) =
      -(((S.α p ^ 2 - S.ρ p) *
        (S.g p v v * S.η p (S.ξ p) - S.g p (S.ξ p) v * S.η p v)) • S.ξ p) := by
      have h1 : S.φ p (S.g.leviCivitaConnection.curvatureTensor p (S.ξ p) v v) +
          ((S.α p ^ 2 - S.ρ p) * (S.g p v v * S.η p (S.ξ p) - S.g p (S.ξ p) v * S.η p v)) • S.ξ p =
        S.φ p (S.g.leviCivitaConnection.curvatureTensor p (S.ξ p) v v) -
          ((S.α p ^ 2 - S.ρ p) * (S.g p v v * S.η p (S.ξ p) - S.g p (S.ξ p) v * S.η p v)) • S.ξ p :=
        hbad.symm.trans htrue
      exact add_left_cancel (by simpa only [sub_eq_add_neg, ← neg_smul] using h1)
    have hη_ξ : S.η p (S.ξ p) = -1 := S.η_ξ p
    have hv_prod : tangentSpaceProdEquiv p v = (0, e₁) :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    have hη_v : S.η p v = 0 := by
      rw [S.η_apply, expGrwLorentzianConcircularStructure_g_apply,
        expGrwLorentzianConcircularStructure_ξ, tangentSpaceProdEquiv_grwUnitTimeField, hv_prod]
      dsimp only
      rw [map_zero, map_zero, zero_mul, neg_zero, zero_add, map_zero, inner_zero_right, mul_zero]
    have hvv : S.g p v v = 1 := by
      rw [expGrwLorentzianConcircularStructure_g_apply, hv_prod]
      dsimp only [p]
      have h1 : inner ℝ (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3)) e₁)
          (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 3)) e₁) = 1 := by
        change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1
        simp
      rw [map_zero, map_zero, zero_mul, neg_zero, zero_add, mul_zero, Real.exp_zero, one_pow,
        one_mul, h1]
    have hscalar : (S.α p ^ 2 - S.ρ p) *
        (S.g p v v * S.η p (S.ξ p) - S.g p (S.ξ p) v * S.η p v) = -4 := by
      rw [expGrwLorentzianConcircularStructure_α, expGrwLorentzianConcircularStructure_ρ,
        S.g_ξ_left, hη_ξ, hη_v, hvv]
      norm_num
    rw [hscalar] at hdiff
    have hξ0 : S.g p (((-4 : ℝ) • S.ξ p)) (S.ξ p) = S.g p (-((-4 : ℝ) • S.ξ p)) (S.ξ p) :=
      congrArg (fun w ↦ S.g p w (S.ξ p)) hdiff
    simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul, S.g_ξ_ξ] at hξ0
    linarith

end ConcircularField

/-! ### 2. Deszcz--Tachibana Operators and Extrinsic Curvature Predicates -/

/-- The **wedge endomorphism** `(u ∧_B v) z = B(v, z) u - B(u, z) v` associated to a bilinear form
`B` on a module `V`. -/
def wedgeEndo {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v z : V) : V :=
  B v z • u - B u z • v

/-- Propositional unfolding of `wedgeEndo`. -/
@[simp, grind =]
theorem wedgeEndo_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v z : V) :
    wedgeEndo B u v z = B v z • u - B u z • v := by rfl

/-- The **Tachibana operator** `Q(B, σ)(z, w; u, v) = -σ((u ∧_B v) z, w) - σ(z, (u ∧_B v) w)`
acting on a normal-valued `(0, 2)`-tensor `σ`. -/
def tachibanaSFF {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (σ : V → V → W) (u v z w : V) : W :=
  -σ (wedgeEndo B u v z) w - σ z (wedgeEndo B u v w)

/-- Propositional unfolding of `tachibanaSFF`. -/
@[simp, grind =]
theorem tachibanaSFF_apply {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (σ : V → V → W) (u v z w : V) :
    tachibanaSFF B σ u v z w = -σ (wedgeEndo B u v z) w - σ z (wedgeEndo B u v w) := by rfl

section ExtrinsicPredicates

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]
  (cov : CovariantDerivative J EN (TangentSpace J : N → Type _))
  (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
  (gN : ContMDiffNondegenerateMetric (I := J) (M := N))
  (f : C^∞⟮I, M; J, N⟯)

/-- The **normal curvature operator**
`R^⊥(X, Y) V = ∇^⊥_X(∇^⊥_Y V) - ∇^⊥_Y(∇^⊥_X V) - ∇^⊥_{[X,Y]} V` acting on a section `V` of
`f *ᵖ TN`. -/
def normalCurvature (X Y : Π x : M, TangentSpace I x)
    (V : Π x : M, TangentSpace J (f x)) (x : M) : TangentSpace J (f x) :=
  normalConn cov gM gN f (fun y ↦ normalConn cov gM gN f V y (Y y)) x (X x) -
    normalConn cov gM gN f (fun y ↦ normalConn cov gM gN f V y (X y)) x (Y x) -
    normalConn cov gM gN f V x (mlieBracket I X Y x)

/-- Propositional unfolding of `normalCurvature`. -/
theorem normalCurvature_def (X Y : Π x : M, TangentSpace I x)
    (V : Π x : M, TangentSpace J (f x)) (x : M) :
    normalCurvature cov gM gN f X Y V x =
      normalConn cov gM gN f (fun y ↦ normalConn cov gM gN f V y (Y y)) x (X x) -
        normalConn cov gM gN f (fun y ↦ normalConn cov gM gN f V y (X y)) x (Y x) -
        normalConn cov gM gN f V x (mlieBracket I X Y x) := by rfl

section T2SubmanifoldOps

variable [T2Space M] (hf : IsPseudoIsometricImmersion gM gN f)

/-- The **van der Waerden--Bortolotti curvature action** `(R̃(X, Y) · σ)(Z, W)` of the connection
built from `normalConn` and `inducedConn` on the `(0, 2)` normal-valued tensor `σ`:
`∇^⊥_X((∇̃_Y σ)(Z, W)) - (∇̃_Y σ)(∇_X Z, W) - (∇̃_Y σ)(Z, ∇_X W)`
`- (∇^⊥_Y((∇̃_X σ)(Z, W)) - (∇̃_X σ)(∇_Y Z, W) - (∇̃_X σ)(Z, ∇_Y W)) - (∇̃_{[X,Y]} σ)(Z, W)`. -/
def curvDerivSFF (X Y Z W : Π x : M, TangentSpace I x) (x : M) : TangentSpace J (f x) :=
  (normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) x (X x) -
      covDerivSFF cov gM gN f hf x (Y x) (inducedConn cov gM gN f hf Z x (X x)) (W x) -
      covDerivSFF cov gM gN f hf x (Y x) (Z x) (inducedConn cov gM gN f hf W x (X x))) -
    (normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (X y) (Z y) (W y)) x (Y x) -
      covDerivSFF cov gM gN f hf x (X x) (inducedConn cov gM gN f hf Z x (Y x)) (W x) -
      covDerivSFF cov gM gN f hf x (X x) (Z x) (inducedConn cov gM gN f hf W x (Y x))) -
    covDerivSFF cov gM gN f hf x (mlieBracket I X Y x) (Z x) (W x)

/-- Propositional unfolding of `curvDerivSFF`. -/
theorem curvDerivSFF_def (X Y Z W : Π x : M, TangentSpace I x) (x : M) :
    curvDerivSFF cov gM gN f hf X Y Z W x =
      (normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (Y y) (Z y) (W y)) x (X x) -
          covDerivSFF cov gM gN f hf x (Y x) (inducedConn cov gM gN f hf Z x (X x)) (W x) -
          covDerivSFF cov gM gN f hf x (Y x) (Z x) (inducedConn cov gM gN f hf W x (X x))) -
        (normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (X y) (Z y) (W y)) x (Y x) -
          covDerivSFF cov gM gN f hf x (X x) (inducedConn cov gM gN f hf Z x (Y x)) (W x) -
          covDerivSFF cov gM gN f hf x (X x) (Z x) (inducedConn cov gM gN f hf W x (Y x))) -
        covDerivSFF cov gM gN f hf x (mlieBracket I X Y x) (Z x) (W x) := by rfl

/-- An isometric immersion `f` is **pseudoparallel** (Deszcz) with factor `L₁ : M → ℝ` if
`(R̃(X, Y) · σ)(Z, W) = L₁(x) • Q(g_M, σ)(Z, W; X, Y)`. -/
def IsPseudoparallelImmersion (L₁ : M → ℝ) : Prop :=
  ∀ {X Y Z W : Π x : M, TangentSpace I x},
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
    ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
      L₁ x • tachibanaSFF (gM x).toBilinForm (secondFundForm cov gM gN f x) (X x) (Y x) (Z x) (W x)

/-- Propositional unfolding of `IsPseudoparallelImmersion`. -/
theorem isPseudoparallelImmersion_def (L₁ : M → ℝ) :
    IsPseudoparallelImmersion cov gM gN f hf L₁ ↔
      ∀ {X Y Z W : Π x : M, TangentSpace I x},
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
          L₁ x • tachibanaSFF (gM x).toBilinForm (secondFundForm cov gM gN f x)
            (X x) (Y x) (Z x) (W x) := Iff.rfl

/-- Characterization of `IsPseudoparallelImmersion`. -/
@[simp, grind =]
theorem isPseudoparallelImmersion_iff (L₁ : M → ℝ) :
    IsPseudoparallelImmersion cov gM gN f hf L₁ ↔
      ∀ {X Y Z W : Π x : M, TangentSpace I x},
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
          L₁ x • tachibanaSFF (gM x).toBilinForm (secondFundForm cov gM gN f x)
            (X x) (Y x) (Z x) (W x) := Iff.rfl

/-- An isometric immersion `f` is **semiparallel** if `R̃(X, Y) · σ = 0` for all smooth tangent
vector fields `X, Y, Z, W` on `M`. -/
def IsSemiparallelImmersion : Prop :=
  IsPseudoparallelImmersion cov gM gN f hf (fun _ ↦ 0)

/-- Propositional unfolding of `IsSemiparallelImmersion`. -/
theorem isSemiparallelImmersion_def :
    IsSemiparallelImmersion cov gM gN f hf ↔
      IsPseudoparallelImmersion cov gM gN f hf (fun _ ↦ 0) := Iff.rfl

/-- Characterization of `IsSemiparallelImmersion`. -/
@[simp, grind =]
theorem isSemiparallelImmersion_iff :
    IsSemiparallelImmersion cov gM gN f hf ↔
      IsPseudoparallelImmersion cov gM gN f hf (fun _ ↦ 0) := Iff.rfl

/-- The second fundamental form of `f` is **`η`-parallel** with respect to an endomorphism field
`φM` on `TM` if `(∇_u σ)(φM v, φM w) = 0` for all `x, u, v, w`. -/
def IsEtaParallelSFF (φM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    covDerivSFF cov gM gN f hf x u (φM x v) (φM x w) = 0

/-- Propositional unfolding of `IsEtaParallelSFF`. -/
theorem isEtaParallelSFF_def (φM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsEtaParallelSFF cov gM gN f hf φM ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        covDerivSFF cov gM gN f hf x u (φM x v) (φM x w) = 0 := Iff.rfl

/-- Characterization of `IsEtaParallelSFF`. -/
@[simp, grind =]
theorem isEtaParallelSFF_iff (φM : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsEtaParallelSFF cov gM gN f hf φM ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        covDerivSFF cov gM gN f hf x u (φM x v) (φM x w) = 0 := Iff.rfl

end T2SubmanifoldOps

section SmoothAmbientCurvatureOps

variable [T2Space M] [T2Space N] [ContMDiffCovariantDerivative cov ∞]
  (hf : IsPseudoIsometricImmersion gM gN f)

/-- Tensorial expression of `curvDerivSFF` via `secondCovDerivSFF` when the induced connection is
torsion-free: `(R̃(X, Y) · σ)(Z, U) = (∇̃² σ)(Z, U; X, Y) - (∇̃² σ)(Z, U; Y, X)`. -/
theorem curvDerivSFF_eq_secondCovDerivSFF_sub
    (htM : (inducedConn cov gM gN f hf).torsion = 0)
    {X Y Z U : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hU : CMDiff ∞ (T% U))
    (x : M) :
    curvDerivSFF cov gM gN f hf X Y Z U x =
      secondCovDerivSFF cov gM gN f hf x (X x) (Y x) (Z x) (U x) -
        secondCovDerivSFF cov gM gN f hf x (Y x) (X x) (Z x) (U x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have htor : (inducedConn cov gM gN f hf) Y x (X x) - (inducedConn cov gM gN f hf) X x (Y x) =
      mlieBracket I X Y x :=
    ((inducedConn cov gM gN f hf).torsion_eq_zero_iff.mp htM)
      (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
  have hbr : covDerivSFF cov gM gN f hf x (mlieBracket I X Y x) (Z x) (U x) =
      covDerivSFF cov gM gN f hf x ((inducedConn cov gM gN f hf) Y x (X x)) (Z x) (U x) -
        covDerivSFF cov gM gN f hf x ((inducedConn cov gM gN f hf) X x (Y x)) (Z x) (U x) := by
    rw [← htor, sub_eq_add_neg, covDerivSFF_add_first,
      ← neg_one_smul ℝ ((inducedConn cov gM gN f hf) X x (Y x)), covDerivSFF_smul_first,
      neg_one_smul, ← sub_eq_add_neg]
  rw [curvDerivSFF_def, secondCovDerivSFF_apply cov gM gN f hf hY hZ hU x (X x),
    secondCovDerivSFF_apply cov gM gN f hf hX hZ hU x (Y x), hbr]
  abel

/-- **Ricci identity for the second fundamental form**: for any smooth ambient connection `cov`,
`(R̃(X, Y) · σ)(Z, U) = R^⊥(X, Y)(σ(Z, U)) - σ(R_M(X, Y) Z, U) - σ(Z, R_M(X, Y) U)`. -/
theorem curvDerivSFF_eq_normalCurvature_sub
    {X Y Z U : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hU : CMDiff ∞ (T% U))
    (x : M) :
    curvDerivSFF cov gM gN f hf X Y Z U x =
      normalCurvature cov gM gN f X Y (fun y ↦ secondFundForm cov gM gN f y (Z y) (U y)) x -
        secondFundForm cov gM gN f x ((inducedConn cov gM gN f hf).curvatureTensor x (X x) (Y x)
          (Z x)) (U x) -
        secondFundForm cov gM gN f x (Z x) ((inducedConn cov gM gN f hf).curvatureTensor x
          (X x) (Y x) (U x)) := by
  let covM := inducedConn cov gM gN f hf
  have hZ1 : CMDiff (∞ + 1) (T% Z) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hZ
  have hU1 : CMDiff (∞ + 1) (T% U) := by simpa only [show (∞ : ℕ∞ω) + 1 = ∞ by simp] using hU
  have hdYZ := covM.contMDiff_apply hY hZ1
  have hdXZ := covM.contMDiff_apply hX hZ1
  have hdYU := covM.contMDiff_apply hY hU1
  have hdXU := covM.contMDiff_apply hX hU1
  have hsub_sec {S₁ S₂ : Π y : M, TangentSpace J (f y)}
      (h₁ : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (S₁ y)))
      (h₂ : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (S₂ y)))
      (u : TangentSpace I x) :
      normalConn cov gM gN f (S₁ - S₂) x u =
        normalConn cov gM gN f S₁ x u - normalConn cov gM gN f S₂ x u := by
    have hneg : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y ((-S₂) y)) :=
      ((contMDiff_const (c := (-1 : ℝ))).smul_section h₂).congr fun y ↦
        congrArg (TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y)
          (neg_one_smul ℝ (S₂ y)).symm
    have hadd := normalConn_add_section cov gM gN f (V := S₁) (W := -S₂)
      (h₁.mdifferentiable (by simp) x) (hneg.mdifferentiable (by simp) x) u
    have hneg_eq : normalConn cov gM gN f (-S₂) x u = -normalConn cov gM gN f S₂ x u := by
      let S₂' : Π y : M, ((f : M → N) *ᵖ (TangentSpace J)) y := S₂
      let w₀ : TangentSpace J (f x) := (cov.pullback I f) S₂' x u
      have hp : ((cov.pullback I f) (-S₂') x u : TangentSpace J (f x)) = -w₀ :=
        congrArg (fun L ↦ L u)
          ((cov.pullback I f).isCovariantDerivativeOnUniv.neg (σ := S₂')
            (h₂.mdifferentiable (by simp) x))
      rw [normalConn_def, normalConn_def]
      change norProj gM gN f x ((cov.pullback I f) (-S₂') x u : TangentSpace J (f x)) =
        -norProj gM gN f x w₀
      rw [hp, ← neg_one_smul ℝ w₀, norProj_smul, neg_one_smul]
    calc normalConn cov gM gN f (S₁ - S₂) x u
        = normalConn cov gM gN f (S₁ + -S₂) x u := by rw [sub_eq_add_neg]
      _ = normalConn cov gM gN f S₁ x u + normalConn cov gM gN f (-S₂) x u := hadd
      _ = normalConn cov gM gN f S₁ x u - normalConn cov gM gN f S₂ x u := by
          rw [hneg_eq, ← sub_eq_add_neg]
  have hnc_exp (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) :
      normalConn cov gM gN f (fun y ↦ covDerivSFF cov gM gN f hf y (B y) (Z y) (U y)) x (A x) =
        normalConn cov gM gN f (fun y ↦ normalConn cov gM gN f
            (fun q ↦ secondFundForm cov gM gN f q (Z q) (U q)) y (B y)) x (A x) -
          normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (covM Z y (B y)) (U y))
            x (A x) -
          normalConn cov gM gN f (fun y ↦ secondFundForm cov gM gN f y (Z y) (covM U y (B y)))
            x (A x) := by
    let T₁ : Π y : M, TangentSpace J (f y) :=
      fun y ↦ normalConn cov gM gN f (fun q ↦ secondFundForm cov gM gN f q (Z q) (U q)) y (B y)
    let T₂ : Π y : M, TangentSpace J (f y) :=
      fun y ↦ secondFundForm cov gM gN f y (covM Z y (B y)) (U y)
    let T₃ : Π y : M, TangentSpace J (f y) :=
      fun y ↦ secondFundForm cov gM gN f y (Z y) (covM U y (B y))
    have hfn : (fun y ↦ covDerivSFF cov gM gN f hf y (B y) (Z y) (U y)) = T₁ - T₂ - T₃ :=
      funext fun y ↦ covDerivSFF_apply cov gM gN f hf hZ hU y (B y)
    have hdBZ := covM.contMDiff_apply hB hZ1
    have hdBU := covM.contMDiff_apply hB hU1
    have hsm1 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (T₁ y)) :=
      contMDiff_normalConn_apply cov gM gN f hB
        (contMDiff_secondFundForm_apply cov gM gN f hf hZ hU)
    have hsm2 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (T₂ y)) :=
      contMDiff_secondFundForm_apply cov gM gN f hf hdBZ hU
    have hsm3 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y (T₃ y)) :=
      contMDiff_secondFundForm_apply cov gM gN f hf hZ hdBU
    have hsm12 : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) y ((T₁ - T₂) y)) :=
      hsm1.sub_section hsm2
    rw [hfn]
    exact (hsub_sec hsm12 hsm3 (A x)).trans
      (congrArg (· - normalConn cov gM gN f T₃ x (A x)) (hsub_sec hsm1 hsm2 (A x)))
  have hsff_sub_l (a b c : TangentSpace I x) :
      secondFundForm cov gM gN f x (a - b) c =
        secondFundForm cov gM gN f x a c - secondFundForm cov gM gN f x b c := by
    rw [sub_eq_add_neg, secondFundForm_add_left, ← neg_one_smul ℝ b,
      secondFundForm_smul_left, neg_one_smul, ← sub_eq_add_neg]
  have hsff_sub_r (a b c : TangentSpace I x) :
      secondFundForm cov gM gN f x a (b - c) =
        secondFundForm cov gM gN f x a b - secondFundForm cov gM gN f x a c := by
    rw [sub_eq_add_neg, secondFundForm_add_right cov gM gN f hf, ← neg_one_smul ℝ c,
      secondFundForm_smul_right cov gM gN f hf, neg_one_smul, ← sub_eq_add_neg]
  rw [curvDerivSFF_def, hnc_exp X Y hY, hnc_exp Y X hX,
    covDerivSFF_apply cov gM gN f hf hdXZ hU x (Y x),
    covDerivSFF_apply cov gM gN f hf hZ hdXU x (Y x),
    covDerivSFF_apply cov gM gN f hf hdYZ hU x (X x),
    covDerivSFF_apply cov gM gN f hf hZ hdYU x (X x),
    covDerivSFF_apply cov gM gN f hf hZ hU x (mlieBracket I X Y x),
    normalCurvature_def,
    covM.curvatureTensor_apply x hX hY hZ, covM.curvatureOperator_apply,
    covM.curvatureTensor_apply x hX hY hU, covM.curvatureOperator_apply,
    hsff_sub_l, hsff_sub_l, hsff_sub_r, hsff_sub_r]
  abel

/-- An isometric immersion `f` is **Ricci-generalized pseudoparallel** with factor `L₂ : M → ℝ` if
`(R̃(X, Y) · σ)(Z, W) = L₂(x) • Q(Ric_M, σ)(Z, W; X, Y)`. -/
def IsRicciGeneralizedPseudoparallel (L₂ : M → ℝ) : Prop :=
  ∀ {X Y Z W : Π x : M, TangentSpace I x},
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
    ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
      L₂ x • tachibanaSFF ((inducedConn cov gM gN f hf).ricciTensor x)
        (secondFundForm cov gM gN f x) (X x) (Y x) (Z x) (W x)

/-- Propositional unfolding of `IsRicciGeneralizedPseudoparallel`. -/
theorem isRicciGeneralizedPseudoparallel_def (L₂ : M → ℝ) :
    IsRicciGeneralizedPseudoparallel cov gM gN f hf L₂ ↔
      ∀ {X Y Z W : Π x : M, TangentSpace I x},
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
          L₂ x • tachibanaSFF ((inducedConn cov gM gN f hf).ricciTensor x)
            (secondFundForm cov gM gN f x) (X x) (Y x) (Z x) (W x) := Iff.rfl

/-- Characterization of `IsRicciGeneralizedPseudoparallel`. -/
@[simp, grind =]
theorem isRicciGeneralizedPseudoparallel_iff (L₂ : M → ℝ) :
    IsRicciGeneralizedPseudoparallel cov gM gN f hf L₂ ↔
      ∀ {X Y Z W : Π x : M, TangentSpace I x},
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → CMDiff ∞ (T% W) →
        ∀ x : M, curvDerivSFF cov gM gN f hf X Y Z W x =
          L₂ x • tachibanaSFF ((inducedConn cov gM gN f hf).ricciTensor x)
            (secondFundForm cov gM gN f x) (X x) (Y x) (Z x) (W x) := Iff.rfl

end SmoothAmbientCurvatureOps

end ExtrinsicPredicates

/-! ### 3. Invariant Submanifolds of `(LCS)_n`-Manifolds and Induced `(LCS)_m`-Structure -/

section InvariantSubmanifold

variable {EM HM M EN HN N : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold J ∞ N]

/-- **Invariant submanifold of an `(LCS)_n`-manifold** (Bejancu--Papaghiuc): a smooth
pseudo-Riemannian isometric immersion `f : (M, gM) → (N, S.g)` into an `(LCS)_n`-manifold `S` is
invariant if at every point `x : M`, `S.ξ (f x)` belongs to `df_x(T_x M)` and
`S.φ (f x) (df_x(T_x M)) ⊆ df_x(T_x M)`. -/
structure IsInvariantSubmanifold (S : LorentzianConcircularStructure J N)
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : C^∞⟮I, M; J, N⟯) : Prop where
  /-- Pseudo-Riemannian isometric immersion property `S.g (df u, df v) = gM(u, v)`. -/
  isometric : IsPseudoIsometricImmersion gM S.g f
  /-- Tangency of the characteristic vector field `ξ` at every point of `M`. -/
  ξ_tan : ∀ x : M, ∃ u : TangentSpace I x, mfderiv I J f x u = S.ξ (f x)
  /-- Invariance `φ(df(T_x M)) ⊆ df(T_x M)` of the tangent spaces under `φ`. -/
  φ_tan : ∀ (x : M) (u : TangentSpace I x),
    ∃ v : TangentSpace I x, mfderiv I J f x v = S.φ (f x) (mfderiv I J f x u)

/-- Propositional unfolding of `IsInvariantSubmanifold`. -/
theorem isInvariantSubmanifold_def (S : LorentzianConcircularStructure J N)
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : C^∞⟮I, M; J, N⟯) :
    IsInvariantSubmanifold S gM f ↔
      IsPseudoIsometricImmersion gM S.g f ∧
      (∀ x : M, ∃ u : TangentSpace I x, mfderiv I J f x u = S.ξ (f x)) ∧
      (∀ (x : M) (u : TangentSpace I x),
        ∃ v : TangentSpace I x, mfderiv I J f x v = S.φ (f x) (mfderiv I J f x u)) :=
  ⟨fun h ↦ ⟨h.isometric, h.ξ_tan, h.φ_tan⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Characterization of `IsInvariantSubmanifold` (`@[grind =]` only, as `IsInvariantSubmanifold`
serves as a side-condition hypothesis in `@[simp]` lemmas). -/
@[grind =]
theorem isInvariantSubmanifold_iff (S : LorentzianConcircularStructure J N)
    (gM : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : C^∞⟮I, M; J, N⟯) :
    IsInvariantSubmanifold S gM f ↔
      IsPseudoIsometricImmersion gM S.g f ∧
      (∀ x : M, ∃ u : TangentSpace I x, mfderiv I J f x u = S.ξ (f x)) ∧
      (∀ (x : M) (u : TangentSpace I x),
        ∃ v : TangentSpace I x, mfderiv I J f x v = S.φ (f x) (mfderiv I J f x u)) :=
  isInvariantSubmanifold_def S gM f

namespace IsInvariantSubmanifold

/-- Because `φ(w) = w + η(w) ξ` on any `(LCS)_n`-manifold, tangency of `ξ` along a pseudo-Riemannian
isometric immersion `f` automatically implies `φ(df(TM)) ⊆ df(TM)`. -/
theorem of_ξ_tan {S : LorentzianConcircularStructure J N}
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M)} {f : C^∞⟮I, M; J, N⟯}
    (hf : IsPseudoIsometricImmersion gM S.g f)
    (hξ : ∀ x : M, ∃ u : TangentSpace I x, mfderiv I J f x u = S.ξ (f x)) :
    IsInvariantSubmanifold S gM f := by
  refine ⟨hf, hξ, fun x u ↦ ?_⟩
  obtain ⟨ξ₀, hξ₀⟩ := hξ x
  exact ⟨u + S.η (f x) (mfderiv I J f x u) • ξ₀, by
    rw [map_add, map_smul, hξ₀, S.φ_apply]⟩

section Basic

variable {S : LorentzianConcircularStructure J N}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : C^∞⟮I, M; J, N⟯}

/-- The induced characteristic vector field `ξ_M(x)` on an invariant submanifold `M`, uniquely
determined by `df_x (hinv.ξ x) = S.ξ (f x)`. -/
def ξ (hinv : IsInvariantSubmanifold S gM f) (x : M) : TangentSpace I x :=
  Classical.choose (hinv.ξ_tan x)

/-- Pushforward of `hinv.ξ x` by `df_x` equals the ambient `S.ξ (f x)`. -/
@[simp, grind =]
theorem mfderiv_ξ (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    mfderiv I J f x (hinv.ξ x) = S.ξ (f x) :=
  Classical.choose_spec (hinv.ξ_tan x)

/-- Every normal vector `V` at `x` is orthogonal to `S.ξ (f x)`: `η(V) = 0`. -/
theorem η_of_isNormalAt (hinv : IsInvariantSubmanifold S gM f)
    {x : M} {V : TangentSpace J (f x)} (hV : IsNormalAt S.g f x V) :
    S.η (f x) V = 0 := by
  rw [S.η_apply, ← hinv.mfderiv_ξ x]
  exact (isNormalAt_def S.g f x V).mp hV (hinv.ξ x)

/-- Action of `S.φ (f x)` on any normal vector `V` at `x` fixes `V`: `φ(V) = V`. -/
theorem φ_of_isNormalAt (hinv : IsInvariantSubmanifold S gM f)
    {x : M} {V : TangentSpace J (f x)} (hV : IsNormalAt S.g f x V) :
    S.φ (f x) V = V := by
  rw [S.φ_apply, hinv.η_of_isNormalAt hV, zero_smul, add_zero]

/-- Unit timelike normalization `gM(ξ_M, ξ_M) = -1` on `M`. -/
@[simp, grind =]
theorem gM_ξ_ξ (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    gM x (hinv.ξ x) (hinv.ξ x) = -1 := by
  rw [← (isPseudoIsometricImmersion_def gM S.g f).mp hinv.isometric x, hinv.mfderiv_ξ, S.g_ξ_ξ]

/-- Metric pairing on `M` with `hinv.ξ x` equals `S.η (f x) (df_x u)`. -/
theorem gM_ξ_right (hinv : IsInvariantSubmanifold S gM f) (x : M) (u : TangentSpace I x) :
    gM x u (hinv.ξ x) = S.η (f x) (mfderiv I J f x u) := by
  rw [← (isPseudoIsometricImmersion_def gM S.g f).mp hinv.isometric x, hinv.mfderiv_ξ,
    S.g_ξ_right]

variable [FiniteDimensional ℝ EM]

/-- Tangential-pullback formula `hinv.ξ x = tanPull gM S.g f x (S.ξ (f x))`. -/
theorem ξ_def (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    hinv.ξ x = tanPull gM S.g f x (S.ξ (f x)) := by
  rw [← hinv.mfderiv_ξ x, tanPull_mfderiv hinv.isometric]

/-- Normal projection of `S.ξ (f x)` vanishes on an invariant submanifold. -/
@[simp, grind =]
theorem norProj_ξ (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    norProj gM S.g f x (S.ξ (f x)) = 0 := by
  rw [← hinv.mfderiv_ξ x, norProj_mfderiv hinv.isometric]

/-- Smoothness of `hinv.ξ` on `M`. -/
theorem contMDiff_ξ (hinv : IsInvariantSubmanifold S gM f) : CMDiff ∞ (T% hinv.ξ) := by
  rw [show hinv.ξ = fun x ↦ tanPull gM S.g f x (S.ξ (f x)) from funext hinv.ξ_def]
  let V : Π x : M, ((f : M → N) *ᵖ (TangentSpace J)) x := fun x ↦ S.ξ (f x)
  have hξ_pb : ContMDiff I (I.prod 𝓘(ℝ, EN)) ∞
      (fun x ↦ TotalSpace.mk' EN (E := (f : M → N) *ᵖ (TangentSpace J)) x (V x)) := by
    intro x
    rw [Bundle.contMDiffAt_section_iff]
    have hcomp := (S.contMDiff_ξ (f x)).comp x (f.contMDiff x)
    exact (contMDiffAt_totalSpace_iff.mp hcomp).2
  exact contMDiff_tanPull gM S.g f le_rfl hξ_pb

/-- Any invariant submanifold `(M, gM)` of an `(LCS)_n`-manifold `(N, S)` automatically has
Lorentzian signature `(dim M - 1, 1)` (derived from the tangent timelike vector `ξ_M` and positive
definiteness of `S.g` on `ξ^\perp`). -/
theorem isLorentzianMetric_gM (hinv : IsInvariantSubmanifold S gM f) :
    IsLorentzianMetric (Module.finrank ℝ EM - 1) gM := by
  rw [isLorentzianMetric_iff]
  intro x
  have hT : gM x (hinv.ξ x) (hinv.ξ x) < 0 := by rw [hinv.gM_ξ_ξ]; norm_num
  have hortho_pos : ∀ u : TangentSpace I x, gM x (hinv.ξ x) u = 0 → u ≠ 0 → 0 < gM x u u := by
    intro u hu hu0
    rw [← (isPseudoIsometricImmersion_def gM S.g f).mp hinv.isometric x u u]
    refine S.pos_of_ortho_ξ (f x) (fun hdf ↦ hu0 (hinv.isometric.injective_mfderiv x
      (by simpa only [map_zero] using hdf))) ?_
    rw [S.η_apply, S.g.apply_comm, ← hinv.mfderiv_ξ x,
      (isPseudoIsometricImmersion_def gM S.g f).mp hinv.isometric x]
    exact hu
  let Q := (gM x).toBilinForm.toQuadraticMap
  let A : Submodule ℝ (TangentSpace I x) := ℝ ∙ hinv.ξ x
  let B : Submodule ℝ (TangentSpace I x) := LinearMap.ker (gM x (hinv.ξ x)).toLinearMap
  have hξ0 : hinv.ξ x ≠ 0 := by
    intro h0
    have h1 := hinv.gM_ξ_ξ x
    rw [h0, map_zero] at h1
    norm_num at h1
  have hAB : IsCompl A B := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]; intro v hv
      rcases hv with ⟨hvA, hvB⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvA
      have hc0 : gM x (hinv.ξ x) (c • hinv.ξ x) = 0 := hvB
      rw [map_smul, smul_eq_mul, hinv.gM_ξ_ξ] at hc0
      have hc : c = 0 := by linarith
      simp [hc]
    · rw [eq_top_iff]; intro v _
      have hv_split : v = (-gM x (hinv.ξ x) v) • hinv.ξ x +
          (v - (-gM x (hinv.ξ x) v) • hinv.ξ x) := by abel
      rw [hv_split]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
      change gM x (hinv.ξ x) (v - (-gM x (hinv.ξ x) v) • hinv.ξ x) = 0
      rw [map_sub, map_smul, smul_eq_mul, hinv.gM_ξ_ξ]
      ring
  have hA_neg : ((-Q).restrict A).PosDef := by
    rintro ⟨v, hv⟩ hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := by rintro rfl; exact hv0 (by simp)
    change 0 < -(gM x (c • hinv.ξ x) (c • hinv.ξ x))
    simp only [map_smul, smul_apply, smul_eq_mul, hinv.gM_ξ_ξ]
    nlinarith [mul_self_pos.mpr hc]
  have hB_pos : (Q.restrict B).PosDef := by
    rintro ⟨v, hv⟩ hv0
    exact hortho_pos v hv (by simpa only [ne_eq, Submodule.mk_eq_zero] using hv0)
  have hneg1 : sigNeg Q = 1 := by
    rw [QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hA_neg
      (fun v hv ↦ by
        by_cases hv0 : v = 0
        · subst hv0; simp
        · exact (hortho_pos v hv hv0).le)]
    exact finrank_span_singleton hξ0
  have hndQ : Q.Nondegenerate :=
    (gM.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (gM.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hndQ
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ EM := rfl
  rw [hdim, hneg1] at hsum
  refine Prod.ext ?_ ?_
  · rw [gM.signature_fst]; exact_mod_cast (by omega : sigPos Q = Module.finrank ℝ EM - 1)
  · rw [gM.signature_snd]; exact hneg1

/-- **Intrinsic `(LCS)_m`-structure on an invariant submanifold**: every invariant submanifold
`(M, gM)` of an `(LCS)_n`-manifold `(N, S)` canonically inherits a smooth
`LorentzianConcircularStructure I M` with characteristic field `hinv.ξ` and concircular factor
`S.α ∘ f`. -/
def inducedLCS (hinv : IsInvariantSubmanifold S gM f) :
    LorentzianConcircularStructure I M where
  g := gM
  isLorentzian := hinv.isLorentzianMetric_gM
  ξ := hinv.ξ
  contMDiff_ξ := hinv.contMDiff_ξ
  g_ξ_ξ := hinv.gM_ξ_ξ
  α x := S.α (f x)
  contMDiff_α := S.contMDiff_α.comp f.contMDiff
  α_ne_zero x := S.α_ne_zero (f x)
  leviCivita_ξ x u := by
    have hpush : pushforwardVec f hinv.ξ = fun y ↦ S.ξ (f y) :=
      funext fun y ↦ (pushforwardVec_def f hinv.ξ y).trans (hinv.mfderiv_ξ y)
    have hgauss := pullback_pushforwardVec_eq_add_secondFundForm S.g.leviCivitaConnection gM S.g f
      hinv.isometric (hinv.contMDiff_ξ.mdifferentiable (by simp) x) u
    have hcomp : ((S.g.leviCivitaConnection.pullback I f) (pushforwardVec f hinv.ξ) x u :
        TangentSpace J (f x)) = S.g.leviCivitaConnection S.ξ (f x) (mfderiv I J f x u) := by
      rw [hpush]
      exact pullback_comp_apply S.g.leviCivitaConnection f
        (f.contMDiff.mdifferentiable (by simp) x) (S.mdifferentiableAt_ξ (f x)) u
    have htan := congrArg (tanPull gM S.g f x) (hcomp.symm.trans hgauss)
    rw [tanPull_add, tanPull_mfderiv hinv.isometric,
      tanPull_of_isNormalAt gM S.g f
        (isNormalAt_secondFundForm S.g.leviCivitaConnection gM S.g f hinv.isometric x u _),
      add_zero, inducedConn_leviCivitaConnection_eq gM S.g f hinv.isometric
        (hinv.contMDiff_ξ.mdifferentiable (by simp) x) u,
      S.leviCivita_ξ (f x) (mfderiv I J f x u), tanPull_smul, tanPull_add,
      tanPull_mfderiv hinv.isometric, tanPull_smul, ← hinv.ξ_def, S.g_ξ_right,
      ← hinv.gM_ξ_right] at htan
    exact htan.symm
  mvfderiv_α x u := by
    have h1 : mvfderiv I (fun y ↦ S.α (f y)) x u = mvfderiv J S.α (f x) (mfderiv I J f x u) :=
      mfderiv_comp_apply x (S.mdifferentiableAt_α (f x))
        (f.contMDiff.mdifferentiable (by simp) x) u
    have h2 : mvfderiv I (fun y ↦ S.α (f y)) x (hinv.ξ x) = mvfderiv J S.α (f x) (S.ξ (f x)) :=
      (mfderiv_comp_apply x (S.mdifferentiableAt_α (f x))
        (f.contMDiff.mdifferentiable (by simp) x) (hinv.ξ x)).trans
        (congrArg (mvfderiv J S.α (f x)) (hinv.mfderiv_ξ x))
    rw [h1, h2, S.mvfderiv_α (f x) (mfderiv I J f x u), hinv.gM_ξ_right, S.g_ξ_right]

/-- The metric of `hinv.inducedLCS` is `gM`. -/
@[simp, grind =]
theorem inducedLCS_g (hinv : IsInvariantSubmanifold S gM f) :
    hinv.inducedLCS.g = gM := by rfl

/-- The characteristic vector field of `hinv.inducedLCS` is `hinv.ξ`. -/
@[simp, grind =]
theorem inducedLCS_ξ (hinv : IsInvariantSubmanifold S gM f) :
    hinv.inducedLCS.ξ = hinv.ξ := by rfl

/-- The concircular factor of `hinv.inducedLCS` at `x` is `S.α (f x)`. -/
@[simp, grind =]
theorem inducedLCS_α (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    hinv.inducedLCS.α x = S.α (f x) := by rfl

/-- The `1`-form `η_M` of `hinv.inducedLCS` pulls back `S.η`: `η_M(u) = η(df u)`. -/
@[simp, grind =]
theorem inducedLCS_η_apply (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    hinv.inducedLCS.η x u = S.η (f x) (mfderiv I J f x u) := by
  rw [LorentzianConcircularStructure.η_apply, inducedLCS_g, inducedLCS_ξ, hinv.gM_ξ_right]

/-- Pushforward of `φ_M(u)` by `df_x` equals `φ(df_x u)`. -/
@[simp, grind =]
theorem mfderiv_inducedLCS_φ (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    mfderiv I J f x (hinv.inducedLCS.φ x u) = S.φ (f x) (mfderiv I J f x u) := by
  rw [LorentzianConcircularStructure.φ_apply, map_add, map_smul, hinv.inducedLCS_η_apply,
    inducedLCS_ξ, hinv.mfderiv_ξ, S.φ_apply]

/-- Tangential pullback of `φ(df_x u)` equals `φ_M(u)`. -/
@[simp, grind =]
theorem tanPull_φ_mfderiv (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    tanPull gM S.g f x (S.φ (f x) (mfderiv I J f x u)) = hinv.inducedLCS.φ x u := by
  rw [← hinv.mfderiv_inducedLCS_φ, tanPull_mfderiv hinv.isometric]

/-- Normal projection of `φ(df_x u)` vanishes on an invariant submanifold. -/
@[simp, grind =]
theorem norProj_φ_mfderiv (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    norProj gM S.g f x (S.φ (f x) (mfderiv I J f x u)) = 0 := by
  rw [← hinv.mfderiv_inducedLCS_φ, norProj_mfderiv hinv.isometric]

/-- The scalar `ρ_M` of `hinv.inducedLCS` at `x` equals `S.ρ (f x)`. -/
@[simp, grind =]
theorem inducedLCS_ρ (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    hinv.inducedLCS.ρ x = S.ρ (f x) := by
  rw [LorentzianConcircularStructure.ρ_def, LorentzianConcircularStructure.ρ_def,
    show hinv.inducedLCS.α = S.α ∘ f from rfl, inducedLCS_ξ]
  exact congrArg Neg.neg ((mfderiv_comp_apply x (S.mdifferentiableAt_α (f x))
    (f.contMDiff.mdifferentiable (by simp) x) (hinv.ξ x)).trans
    (congrArg (mvfderiv J S.α (f x)) (hinv.mfderiv_ξ x)))

/-- Intrinsic Levi-Civita derivative `∇^M_u ξ_M = α(f x) • φ_M(u)` on an invariant submanifold. -/
theorem leviCivita_ξ (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    gM.leviCivitaConnection hinv.ξ x u = S.α (f x) • hinv.inducedLCS.φ x u :=
  hinv.inducedLCS.leviCivita_ξ_eq_α_smul_φ x u

/-- Vanishing `σ(u, ξ_M) = 0` of the Levi-Civita second fundamental form along `ξ_M` on an
invariant submanifold. -/
@[simp, grind =]
theorem secondFundForm_ξ_right (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    secondFundForm S.g.leviCivitaConnection gM S.g f x u (hinv.ξ x) = 0 := by
  have hpush : pushforwardVec f hinv.ξ = fun y ↦ S.ξ (f y) :=
    funext fun y ↦ (pushforwardVec_def f hinv.ξ y).trans (hinv.mfderiv_ξ y)
  rw [secondFundForm_eq_norProj_pullback S.g.leviCivitaConnection gM S.g f hinv.isometric
      (hinv.contMDiff_ξ.mdifferentiable (by simp) x) u, hpush,
    pullback_comp_apply S.g.leviCivitaConnection f
      (f.contMDiff.mdifferentiable (by simp) x) (S.mdifferentiableAt_ξ (f x)) u,
    S.leviCivita_ξ_eq_α_smul_φ, norProj_smul, hinv.norProj_φ_mfderiv, smul_zero]

/-- Symmetry consequence `σ(ξ_M, u) = 0` on an invariant submanifold. -/
@[simp, grind =]
theorem secondFundForm_ξ_left (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    secondFundForm S.g.leviCivitaConnection gM S.g f x (hinv.ξ x) u = 0 := by
  rw [secondFundForm_comm_of_torsion_eq_zero S.g.leviCivitaConnection gM S.g f
    S.g.isLeviCivitaConnection_leviCivitaConnection.torsion hinv.isometric,
    hinv.secondFundForm_ξ_right]

/-- Intrinsic covariant derivative
`(∇^M_u φ_M)(Y) = α (gM(u, Y) ξ_M + 2 η_M(u) η_M(Y) ξ_M + η_M(Y) u)` on an invariant submanifold. -/
theorem covDerivPhi_eq (hinv : IsInvariantSubmanifold S gM f)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) (u : TangentSpace I x) :
    gM.leviCivitaConnection (fun y ↦ hinv.inducedLCS.φ y (Y y)) x u -
        hinv.inducedLCS.φ x (gM.leviCivitaConnection Y x u) =
      S.α (f x) • (gM x u (Y x) • hinv.ξ x +
        (2 * hinv.inducedLCS.η x u * hinv.inducedLCS.η x (Y x)) • hinv.ξ x +
        hinv.inducedLCS.η x (Y x) • u) :=
  hinv.inducedLCS.covDerivPhi_eq hY x u

/-- All four `φ`-invariance identities for the Levi-Civita second fundamental form on an invariant
submanifold: `σ(u, φ_M v) = σ(u, v)`, `φ(σ(u, v)) = σ(u, v)`, `σ(φ_M u, v) = σ(u, v)`, and
`σ(φ_M u, φ_M v) = σ(u, v)`. -/
theorem secondFundForm_φ_identities (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    secondFundForm S.g.leviCivitaConnection gM S.g f x u (hinv.inducedLCS.φ x v) =
      secondFundForm S.g.leviCivitaConnection gM S.g f x u v ∧
    S.φ (f x) (secondFundForm S.g.leviCivitaConnection gM S.g f x u v) =
      secondFundForm S.g.leviCivitaConnection gM S.g f x u v ∧
    secondFundForm S.g.leviCivitaConnection gM S.g f x (hinv.inducedLCS.φ x u) v =
      secondFundForm S.g.leviCivitaConnection gM S.g f x u v ∧
    secondFundForm S.g.leviCivitaConnection gM S.g f x
        (hinv.inducedLCS.φ x u) (hinv.inducedLCS.φ x v) =
      secondFundForm S.g.leviCivitaConnection gM S.g f x u v := by
  have hr (a b : TangentSpace I x) :
      secondFundForm S.g.leviCivitaConnection gM S.g f x a (hinv.inducedLCS.φ x b) =
        secondFundForm S.g.leviCivitaConnection gM S.g f x a b := by
    rw [LorentzianConcircularStructure.φ_apply,
      secondFundForm_add_right S.g.leviCivitaConnection gM S.g f hinv.isometric,
      secondFundForm_smul_right S.g.leviCivitaConnection gM S.g f hinv.isometric,
      inducedLCS_ξ, hinv.secondFundForm_ξ_right, smul_zero, add_zero]
  have hl (a b : TangentSpace I x) :
      secondFundForm S.g.leviCivitaConnection gM S.g f x (hinv.inducedLCS.φ x a) b =
        secondFundForm S.g.leviCivitaConnection gM S.g f x a b := by
    rw [LorentzianConcircularStructure.φ_apply, secondFundForm_add_left, secondFundForm_smul_left,
      inducedLCS_ξ, hinv.secondFundForm_ξ_left, smul_zero, add_zero]
  refine ⟨hr u v, ?_, hl u v, (hl u (hinv.inducedLCS.φ x v)).trans (hr u v)⟩
  exact hinv.φ_of_isNormalAt
    (isNormalAt_secondFundForm S.g.leviCivitaConnection gM S.g f hinv.isometric x u v)

end Basic

section SubmanifoldCurvatureIdentities

variable [FiniteDimensional ℝ EM] [T2Space M] {S : LorentzianConcircularStructure J N}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {f : C^∞⟮I, M; J, N⟯}

/-- Intrinsic Reeb curvature identity `R_M(u, v) ξ_M = (α² - ρ) (η_M(v) u - η_M(u) v)` on an
invariant submanifold. -/
theorem curvatureTensor_ξ_right (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u v : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
      gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gM.leviCivitaConnection.curvatureTensor x u v (hinv.ξ x) =
      (S.α (f x) ^ 2 - S.ρ (f x)) •
        (hinv.inducedLCS.η x v • u - hinv.inducedLCS.η x u • v) := by
  let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
    gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  simpa only [inducedLCS_g, inducedLCS_ξ, inducedLCS_α, inducedLCS_ρ] using
    hinv.inducedLCS.curvatureTensor_ξ_right x u v

/-- Intrinsic Ricci curvature along `ξ_M` on an invariant submanifold `M`:
`S_M(u, ξ_M) = (dim M - 1) * (α² - ρ) * η_M(u)`. -/
theorem ricciTensor_ξ_right (hinv : IsInvariantSubmanifold S gM f)
    (x : M) (u : TangentSpace I x) :
    let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
      gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gM.leviCivitaConnection.ricciTensor x u (hinv.ξ x) =
      ((Module.finrank ℝ EM : ℝ) - 1) * (S.α (f x) ^ 2 - S.ρ (f x)) *
        hinv.inducedLCS.η x u := by
  let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
    gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  simpa only [inducedLCS_g, inducedLCS_ξ, inducedLCS_α, inducedLCS_ρ] using
    hinv.inducedLCS.ricciTensor_ξ_right x u

/-- Intrinsic Ricci operator along `ξ_M` on an invariant submanifold `M`:
`Q_M(ξ_M) = ((dim M - 1) * (α² - ρ)) • ξ_M`. -/
theorem ricciOp_ξ (hinv : IsInvariantSubmanifold S gM f) (x : M) :
    let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
      gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    gM.ricciOp gM.leviCivitaConnection x (hinv.ξ x) =
      (((Module.finrank ℝ EM : ℝ) - 1) * (S.α (f x) ^ 2 - S.ρ (f x))) • hinv.ξ x := by
  let _ : ContMDiffCovariantDerivative gM.leviCivitaConnection ∞ :=
    gM.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  simpa only [inducedLCS_g, inducedLCS_ξ, inducedLCS_α, inducedLCS_ρ] using
    hinv.inducedLCS.ricciOp_ξ x

end SubmanifoldCurvatureIdentities

end IsInvariantSubmanifold

end InvariantSubmanifold

/-! ### 4. Curvature Symmetries of the Quarter-Symmetric Metric Connection -/

section Section3Symmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Algebraic curvature symmetries of the quarter-symmetric metric connection**: on any
`(LCS)_n`-manifold `S`, the curvature tensor of `S.qsmcConnection` satisfies:
1. First Bianchi identity `R̄(u, v) w + R̄(v, w) u + R̄(w, u) v = 0`;
2. First-pair antisymmetry `g(R̄(u, v) w, z) + g(R̄(v, u) w, z) = 0`;
3. Second-pair antisymmetry `g(R̄(u, v) w, z) + g(R̄(u, v) z, w) = 0`;
4. Pair-interchange symmetry `g(R̄(u, v) w, z) - g(R̄(w, z) u, v) = 0`. -/
theorem qsmcCurvatureSymmetries (S : LorentzianConcircularStructure I M)
    (x : M) (u v w z : TangentSpace I x) :
    S.qsmcConnection.curvatureTensor x u v w + S.qsmcConnection.curvatureTensor x v w u +
        S.qsmcConnection.curvatureTensor x w u v = 0 ∧
      S.g x (S.qsmcConnection.curvatureTensor x u v w) z +
        S.g x (S.qsmcConnection.curvatureTensor x v u w) z = 0 ∧
      S.g x (S.qsmcConnection.curvatureTensor x u v w) z +
        S.g x (S.qsmcConnection.curvatureTensor x u v z) w = 0 ∧
      S.g x (S.qsmcConnection.curvatureTensor x u v w) z -
        S.g x (S.qsmcConnection.curvatureTensor x w z u) v = 0 :=
  ⟨S.curvatureTensor_qsmcConnection_cyclic_eq_zero x u v w,
   S.g_curvatureTensor_qsmcConnection_skew_left x u v w z,
   S.g_curvatureTensor_qsmcConnection_skew_right x u v w z,
   S.g_curvatureTensor_qsmcConnection_swap_pairs x u v w z⟩

end Section3Symmetries

end Papers.arxiv_1706_09159

end
