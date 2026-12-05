module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Haradhan Kundu, Musavvir
   Ali, Zafar Ahsan, "Curvature properties of a special type of pure radiation metrics",
   arXiv:1703.10734 (v1), https://arxiv.org/abs/1703.10734. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1703_10734.Defs

/-!
# Curvature-Restricted Geometric Structures on Semi-Riemannian Manifolds

Formalizes the twelve curvature-restricted geometric structure families on smooth semi-Riemannian
manifolds introduced in Section 2 of `arXiv:1703.10734v1`, together with their structural
implications and the second-Bianchi equivalence between recurrency of Riemann curvature 2-forms and
Venzi `R`-spaces.

## Main declarations

* Symmetry, Codazzi, and cyclic-parallel structures:
  `Papers.«arxiv-1703.10734».IsSymmetric02`, `Papers.«arxiv-1703.10734».IsSymmetric04`,
  `Papers.«arxiv-1703.10734».IsLocallySymmetric`, `Papers.«arxiv-1703.10734».IsRicciSymmetric`,
  `Papers.«arxiv-1703.10734».IsConformallySymmetric`, `Papers.«arxiv-1703.10734».IsCodazziBilin`,
  `Papers.«arxiv-1703.10734».IsCyclicParallelSumBilin`.
* Semisymmetry and Deszcz pseudosymmetry:
  `Papers.«arxiv-1703.10734».IsSemisymmetric02`, `Papers.«arxiv-1703.10734».IsSemisymmetric04`,
  `Papers.«arxiv-1703.10734».IsPseudosymmetricCombination04`,
  `Papers.«arxiv-1703.10734».IsSemisymmetricManifold`,
  `Papers.«arxiv-1703.10734».IsRicciGeneralizedPseudosymmetric`.
* Einstein, quasi-Einstein, and generalized Einstein polynomial conditions:
  `Papers.«arxiv-1703.10734».IsEinstein`, `Papers.«arxiv-1703.10734».IsKQuasiEinstein`,
  `Papers.«arxiv-1703.10734».IsQuasiEinstein`, `Papers.«arxiv-1703.10734».IsTwoQuasiEinstein`,
  `Papers.«arxiv-1703.10734».IsThreeQuasiEinstein`, `Papers.«arxiv-1703.10734».IsRicciSimple`,
  `Papers.«arxiv-1703.10734».IsEin2`, `Papers.«arxiv-1703.10734».IsEin3`,
  `Papers.«arxiv-1703.10734».IsEin4`.
* Tensor compatibility:
  `Papers.«arxiv-1703.10734».IsCompatible04`, `Papers.«arxiv-1703.10734».IsCompatibleLiteral04`,
  `Papers.«arxiv-1703.10734».isCompatible04_iff_literal_of_pairSymm`,
  `Papers.«arxiv-1703.10734».IsOneFormCompatible04`.
* Generalized recurrency, weak symmetry, Chaki pseudosymmetry, form recurrency, and Venzi spaces:
  `Papers.«arxiv-1703.10734».IsSuperGeneralizedRecurrentWith`,
  `Papers.«arxiv-1703.10734».IsSuperGeneralizedRecurrent`,
  `Papers.«arxiv-1703.10734».IsRecurrentManifold`,
  `Papers.«arxiv-1703.10734».IsWeaklyGeneralizedRecurrent`,
  `Papers.«arxiv-1703.10734».IsHyperGeneralizedRecurrent`,
  `Papers.«arxiv-1703.10734».IsWeaklyDSymmetricWith`,
  `Papers.«arxiv-1703.10734».IsWeaklyDSymmetric`,
  `Papers.«arxiv-1703.10734».IsChakiDPseudosymmetric`, `Papers.«arxiv-1703.10734».IsDRecurrent`,
  `Papers.«arxiv-1703.10734».IsWeaklyZSymmetricWith`,
  `Papers.«arxiv-1703.10734».IsWeaklyZSymmetric`,
  `Papers.«arxiv-1703.10734».IsChakiPseudoZSymmetric`, `Papers.«arxiv-1703.10734».IsZRecurrent`,
  `Papers.«arxiv-1703.10734».IsRicciRecurrent`,
  `Papers.«arxiv-1703.10734».IsWeaklyCyclicRicciSymmetricWith`,
  `Papers.«arxiv-1703.10734».IsWeaklyCyclicRicciSymmetric`,
  `Papers.«arxiv-1703.10734».AreCurvatureTwoFormsRecurrentWith`,
  `Papers.«arxiv-1703.10734».AreCurvatureTwoFormsRecurrent`,
  `Papers.«arxiv-1703.10734».AreOneFormsRecurrentWith`,
  `Papers.«arxiv-1703.10734».AreOneFormsRecurrent`,
  `Papers.«arxiv-1703.10734».IsVenziOneForm`, `Papers.«arxiv-1703.10734».venziSpace`,
  `Papers.«arxiv-1703.10734».IsVenziSpace`,
  `Papers.«arxiv-1703.10734».areCurvatureTwoFormsRecurrentWith_riemann_iff_isVenziOneForm`.

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`), Section 2 (`\label{preli}`,
lines 155–248), covering Definitions 2.1 through 2.12 (`\label{def2.6}`, `\label{man}`) and the
equivalence on line 247.

## Formalization Notes

* In Definition 2.2 (lines 159–163), the prose order "cyclic parallel (resp, Codazzi type)" is
  transposed relative to the displayed Gray equations; `IsCodazziBilin` and
  `IsCyclicParallelSumBilin` follow the standard Gray terminology used in Section 3 (`\eqref{cst}`,
  `\eqref{codt}`, Theorem 3.2).
* In Definition 2.6 (`\label{def2.6}`, lines 184–190), `IsCompatible04` records the standard
  Mantica–Molinari fourth-slot cyclic identity while `IsCompatibleLiteral04` records the printed
  first-slot cyclic identity; `isCompatible04_iff_literal_of_pairSymm` proves their equivalence for
  `R` and `C` (whereas `P` is not pair-symmetric; see `PureRadiationErrata.lean` and
  `Papers/arxiv-1703.10734/README.md`).
* In Definition 2.8 (lines 202–209), the second right-hand term prints `Ω(X₁) D(X₁, X₂, X₃, X₄)`
  in place of Tamássy–Binh's `Ω(X₁) D(X, X₂, X₃, X₄)`; `IsWeaklyDSymmetricWith` uses the standard
  Tamássy–Binh definition.

All declarations hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Metric-Only Geometric Structure Predicates -/

section ManifoldBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A `(0, 2)`-tensor field `Z` is covariantly constant (`Z`-symmetric) if `∇Z = 0`. -/
def IsSymmetric02 (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x v x₁ x₂, covDeriv02 g Z x v x₁ x₂ = 0

@[simp, grind =] theorem isSymmetric02_iff
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsSymmetric02 g Z ↔ ∀ x v x₁ x₂, covDeriv02 g Z x v x₁ x₂ = 0 := by rfl

/-- A `(0, 2)`-tensor field `B` is of Codazzi type if `(∇_{x₁} B)(x₂, x₃) = (∇_{x₂} B)(x₁, x₃)`
for all tangent vectors `x₁, x₂, x₃`. -/
def IsCodazziBilin (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x x₁ x₂ x₃, covDeriv02 g B x x₁ x₂ x₃ = covDeriv02 g B x x₂ x₁ x₃

@[simp, grind =] theorem isCodazziBilin_iff
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCodazziBilin g B ↔ ∀ x x₁ x₂ x₃, covDeriv02 g B x x₁ x₂ x₃ = covDeriv02 g B x x₂ x₁ x₃ := by
  rfl

/-- A `(0, 2)`-tensor field `B` is cyclic parallel if
`(∇_{x₁} B)(x₂, x₃) + (∇_{x₂} B)(x₃, x₁) + (∇_{x₃} B)(x₁, x₂) = 0` for all `x₁, x₂, x₃`. -/
def IsCyclicParallelSumBilin (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x x₁ x₂ x₃,
    covDeriv02 g B x x₁ x₂ x₃ + covDeriv02 g B x x₂ x₃ x₁ + covDeriv02 g B x x₃ x₁ x₂ = 0

@[simp, grind =] theorem isCyclicParallelSumBilin_iff
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCyclicParallelSumBilin g B ↔
      ∀ x x₁ x₂ x₃,
        covDeriv02 g B x x₁ x₂ x₃ + covDeriv02 g B x x₂ x₃ x₁ +
          covDeriv02 g B x x₃ x₁ x₂ = 0 := by
  rfl

theorem IsSymmetric02.isCodazziBilin {B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (h : IsSymmetric02 g B) : IsCodazziBilin g B := fun x x₁ x₂ x₃ ↦ by
  rw [h x x₁ x₂ x₃, h x x₂ x₁ x₃]

theorem IsSymmetric02.isCyclicParallelSumBilin
    {B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (h : IsSymmetric02 g B) : IsCyclicParallelSumBilin g B := fun x x₁ x₂ x₃ ↦ by
  rw [h x x₁ x₂ x₃, h x x₂ x₃ x₁, h x x₃ x₁ x₂]; ring

/-- `(M, g)` is `H`-semisymmetric with respect to a `(0, 4)`-tensor `D` if `D · H = 0`. -/
def IsSemisymmetric04 (D H : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∀ x, deszcz04 g x (D x) (H x) = 0

@[simp, grind =] theorem isSemisymmetric04_iff (D H : (x : M) → Tensor04 (TangentSpace I x)) :
    IsSemisymmetric04 g D H ↔ ∀ x, deszcz04 g x (D x) (H x) = 0 := by rfl

/-- `(M, g)` is `Z`-semisymmetric with respect to a `(0, 4)`-tensor `D` if `D · Z = 0`. -/
def IsSemisymmetric02 (D : (x : M) → Tensor04 (TangentSpace I x))
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x, deszcz02 g x (D x) (Z x) = 0

@[simp, grind =] theorem isSemisymmetric02_iff (D : (x : M) → Tensor04 (TangentSpace I x))
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsSemisymmetric02 g D Z ↔ ∀ x, deszcz02 g x (D x) (Z x) = 0 := by rfl

/-- `(M, g)` is `H`-pseudosymmetric with respect to `k ≥ 2` `(0, 4)`-tensors `Dᵢ` and scalar
coefficients `cᵢ` if `(∑ᵢ cᵢ Dᵢ) · H = 0`. -/
def IsPseudosymmetricCombination04 {k : ℕ} (_hk : 2 ≤ k) (c : Fin k → M → ℝ)
    (D : Fin k → (x : M) → Tensor04 (TangentSpace I x))
    (H : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∀ x, deszcz04 g x (∑ i, c i x • D i x) (H x) = 0

@[simp, grind =] theorem isPseudosymmetricCombination04_iff {k : ℕ} (hk : 2 ≤ k)
    (c : Fin k → M → ℝ) (D : Fin k → (x : M) → Tensor04 (TangentSpace I x))
    (H : (x : M) → Tensor04 (TangentSpace I x)) :
    IsPseudosymmetricCombination04 g hk c D H ↔
      ∀ x, deszcz04 g x (∑ i, c i x • D i x) (H x) = 0 := by rfl

/-- First-slot cyclic `D`-compatibility of a `(0, 2)`-tensor field `B`:
`D(ℰ x₁, u, x₂, x₃) + D(ℰ x₂, u, x₃, x₁) + D(ℰ x₃, u, x₁, x₂) = 0`. -/
def IsCompatibleLiteral04 (D : (x : M) → Tensor04 (TangentSpace I x))
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x x₁ u x₂ x₃,
    D x (metricEndo g x (B x) x₁) u x₂ x₃ + D x (metricEndo g x (B x) x₂) u x₃ x₁ +
      D x (metricEndo g x (B x) x₃) u x₁ x₂ = 0

/-- Mantica–Molinari fourth-slot cyclic `D`-compatibility of a `(0, 2)`-tensor field `B`:
`D(x₂, x₃, u, ℰ x₁) + D(x₃, x₁, u, ℰ x₂) + D(x₁, x₂, u, ℰ x₃) = 0`. -/
def IsCompatible04 (D : (x : M) → Tensor04 (TangentSpace I x))
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∀ x x₁ u x₂ x₃,
    D x x₂ x₃ u (metricEndo g x (B x) x₁) + D x x₃ x₁ u (metricEndo g x (B x) x₂) +
      D x x₁ x₂ u (metricEndo g x (B x) x₃) = 0

@[simp, grind =] theorem isCompatibleLiteral04_iff (D : (x : M) → Tensor04 (TangentSpace I x))
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCompatibleLiteral04 g D B ↔
      ∀ x x₁ u x₂ x₃,
        D x (metricEndo g x (B x) x₁) u x₂ x₃ + D x (metricEndo g x (B x) x₂) u x₃ x₁ +
          D x (metricEndo g x (B x) x₃) u x₁ x₂ = 0 := by rfl

@[simp, grind =] theorem isCompatible04_iff (D : (x : M) → Tensor04 (TangentSpace I x))
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCompatible04 g D B ↔
      ∀ x x₁ u x₂ x₃,
        D x x₂ x₃ u (metricEndo g x (B x) x₁) + D x x₃ x₁ u (metricEndo g x (B x) x₂) +
          D x x₁ x₂ u (metricEndo g x (B x) x₃) = 0 := by rfl

/-- For any `(0, 4)`-tensor `D` satisfying pair-interchange symmetry and first-pair skew-symmetry,
Mantica–Molinari `D`-compatibility coincides with first-slot cyclic compatibility. -/
theorem isCompatible04_iff_literal_of_pairSymm {D : (x : M) → Tensor04 (TangentSpace I x)}
    {B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (hswap : ∀ x a b c d, D x a b c d = D x c d a b)
    (hskew : ∀ x a b c d, D x a b c d = -D x b a c d) :
    IsCompatible04 g D B ↔ IsCompatibleLiteral04 g D B := by
  have hrel (x a u b c) : D x b c u a = -D x a u b c := by
    rw [hswap x b c u a, hskew x u a b c]
  constructor
  · intro h x x₁ u x₂ x₃
    have h' := h x x₁ u x₂ x₃
    rw [hrel x _ u x₂ x₃, hrel x _ u x₃ x₁, hrel x _ u x₁ x₂] at h'
    linarith
  · intro h x x₁ u x₂ x₃
    rw [hrel x _ u x₂ x₃, hrel x _ u x₃ x₁, hrel x _ u x₁ x₂]
    have h' := h x x₁ u x₂ x₃
    linarith

/-- A 1-form field `π₀` is `D`-compatible if `π₀ ⊗ π₀` is `D`-compatible. -/
def IsOneFormCompatible04 (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  IsCompatible04 g D (fun x ↦ oneFormTensorProduct (π₀ x) (π₀ x))

@[simp, grind =] theorem isOneFormCompatible04_iff (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsOneFormCompatible04 g D π₀ ↔
      IsCompatible04 g D (fun x ↦ oneFormTensorProduct (π₀ x) (π₀ x)) := by rfl

/-- `(M, g)` is weakly `Z`-symmetric with associated 1-form triple `(π₀, Ω, Θ)` if
`(∇_v Z)(x₁, x₂) = π₀(v) Z(x₁, x₂) + Ω(x₁) Z(v, x₂) + Θ(x₂) Z(x₁, v)` on `{x | Z_x ≠ 0}`. -/
def IsWeaklyZSymmetricWith (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (π₀ Ω Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, Z x ≠ 0 → ∀ v x₁ x₂,
    covDeriv02 g Z x v x₁ x₂ = π₀ x v * Z x x₁ x₂ + Ω x x₁ * Z x v x₂ + Θ x x₂ * Z x x₁ v

@[simp, grind =] theorem isWeaklyZSymmetricWith_iff
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (π₀ Ω Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsWeaklyZSymmetricWith g Z π₀ Ω Θ ↔
      ∀ x, Z x ≠ 0 → ∀ v x₁ x₂,
        covDeriv02 g Z x v x₁ x₂ =
          π₀ x v * Z x x₁ x₂ + Ω x x₁ * Z x v x₂ + Θ x x₂ * Z x x₁ v := by rfl

/-- `(M, g)` is weakly `Z`-symmetric if there exist 1-forms `(π₀, Ω, Θ)` satisfying
`IsWeaklyZSymmetricWith g Z π₀ Ω Θ`. -/
def IsWeaklyZSymmetric (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∃ π₀ Ω Θ, IsWeaklyZSymmetricWith g Z π₀ Ω Θ

theorem isWeaklyZSymmetric_def (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsWeaklyZSymmetric g Z ↔ ∃ π₀ Ω Θ, IsWeaklyZSymmetricWith g Z π₀ Ω Θ := by rfl

/-- `(M, g)` is Chaki pseudo `Z`-symmetric if it is weakly `Z`-symmetric with solution
`(2 π₀, π₀, π₀)`. -/
def IsChakiPseudoZSymmetric (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
    IsWeaklyZSymmetricWith g Z (fun x ↦ (2 : ℝ) • π₀ x) π₀ π₀

theorem isChakiPseudoZSymmetric_def (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsChakiPseudoZSymmetric g Z ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
        IsWeaklyZSymmetricWith g Z (fun x ↦ (2 : ℝ) • π₀ x) π₀ π₀ := by rfl

/-- `(M, g)` is `Z`-recurrent if `∇_v Z = π₀(v) Z` on `{x | Z_x ≠ 0}` for some 1-form field
`π₀`. -/
def IsZRecurrent (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, Z x ≠ 0 →
    ∀ v x₁ x₂, covDeriv02 g Z x v x₁ x₂ = π₀ x v * Z x x₁ x₂

@[simp, grind =] theorem isZRecurrent_iff
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsZRecurrent g Z ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, Z x ≠ 0 →
        ∀ v x₁ x₂, covDeriv02 g Z x v x₁ x₂ = π₀ x v * Z x x₁ x₂ := by rfl

theorem IsZRecurrent.isWeaklyZSymmetric {Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)}
    (h : IsZRecurrent g Z) : IsWeaklyZSymmetric g Z := by
  obtain ⟨π₀, hπ⟩ := h
  exact ⟨π₀, 0, 0, fun x hx v x₁ x₂ ↦ by simp [hπ x hx v x₁ x₂]⟩

/-- The 1-forms `Λ_{(Z)l}` associated to a `(0, 2)`-tensor `Z` are recurrent with 1-form `π₀` if
`(∇_{x₁} Z)(x₂, u) - (∇_{x₂} Z)(x₁, u) = π₀(x₁) Z(x₂, u) - π₀(x₂) Z(x₁, u)`. -/
def AreOneFormsRecurrentWith (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x x₁ x₂ u,
    covDeriv02 g Z x x₁ x₂ u - covDeriv02 g Z x x₂ x₁ u =
      π₀ x x₁ * Z x x₂ u - π₀ x x₂ * Z x x₁ u

@[simp, grind =] theorem areOneFormsRecurrentWith_iff
    (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    AreOneFormsRecurrentWith g Z π₀ ↔
      ∀ x x₁ x₂ u,
        covDeriv02 g Z x x₁ x₂ u - covDeriv02 g Z x x₂ x₁ u =
          π₀ x x₁ * Z x x₂ u - π₀ x x₂ * Z x x₁ u := by rfl

/-- The 1-forms `Λ_{(Z)l}` associated to `Z` are recurrent if there exists an associated 1-form
`π₀` satisfying `AreOneFormsRecurrentWith g Z π₀`. -/
def AreOneFormsRecurrent (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) : Prop :=
  ∃ π₀, AreOneFormsRecurrentWith g Z π₀

theorem areOneFormsRecurrent_def (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    AreOneFormsRecurrent g Z ↔ ∃ π₀, AreOneFormsRecurrentWith g Z π₀ := by rfl

end ManifoldBasic

/-! ### 2. Venzi Spaces -/

section VenziGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A 1-form field `Θ` is a Venzi 1-form for a `(0, 4)`-tensor field `D` if
`Θ(x₁) D(x₂, x₃, x₄, x₅) + Θ(x₂) D(x₃, x₁, x₄, x₅) + Θ(x₃) D(x₁, x₂, x₄, x₅) = 0`. -/
def IsVenziOneForm (_g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x))
    (Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x x₁ x₂ x₃ x₄ x₅,
    Θ x x₁ * D x x₂ x₃ x₄ x₅ + Θ x x₂ * D x x₃ x₁ x₄ x₅ + Θ x x₃ * D x x₁ x₂ x₄ x₅ = 0

@[simp, grind =] theorem isVenziOneForm_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x))
    (Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsVenziOneForm g D Θ ↔
      ∀ x x₁ x₂ x₃ x₄ x₅,
        Θ x x₁ * D x x₂ x₃ x₄ x₅ + Θ x x₂ * D x x₃ x₁ x₄ x₅ +
          Θ x x₃ * D x x₁ x₂ x₄ x₅ = 0 := by rfl

/-- Real submodule `ℒ(M)` of all Venzi 1-forms for a `(0, 4)`-tensor field `D`. -/
def venziSpace (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x)) :
    Submodule ℝ ((x : M) → TangentSpace I x →ₗ[ℝ] ℝ) where
  carrier := {Θ | IsVenziOneForm g D Θ}
  zero_mem' := fun _ _ _ _ _ _ ↦ by simp
  add_mem' := fun {Θ₁ Θ₂} h₁ h₂ x x₁ x₂ x₃ x₄ x₅ ↦ by
    have a := h₁ x x₁ x₂ x₃ x₄ x₅; have b := h₂ x x₁ x₂ x₃ x₄ x₅
    simp only [Pi.add_apply, LinearMap.add_apply]; linarith
  smul_mem' := fun c {Θ} h x x₁ x₂ x₃ x₄ x₅ ↦ by
    have a := h x x₁ x₂ x₃ x₄ x₅
    simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; linear_combination c * a

@[simp, grind =] theorem mem_venziSpace_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x))
    (Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    Θ ∈ venziSpace g D ↔ IsVenziOneForm g D Θ := by rfl

/-- `(M, g)` is a `D`-space in the sense of Venzi if `dim_ℝ ℒ(M) ≥ 1`. -/
def IsVenziSpace (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  1 ≤ Module.rank ℝ (venziSpace g D)

theorem isVenziSpace_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsVenziSpace g D ↔ 1 ≤ Module.rank ℝ (venziSpace g D) := by rfl

@[simp, grind =] theorem isVenziSpace_iff_exists_ne_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsVenziSpace g D ↔ ∃ Θ, Θ ≠ 0 ∧ IsVenziOneForm g D Θ := by
  rw [isVenziSpace_def, Cardinal.one_le_iff_pos]
  refine ⟨fun h ↦ ?_, fun ⟨Θ, hne, hΘ⟩ ↦ ?_⟩
  · obtain ⟨Θ, hΘ, hne⟩ := exists_mem_ne_zero_of_rank_pos h
    exact ⟨Θ, hne, hΘ⟩
  · have : Nontrivial ↥(venziSpace g D) :=
      ⟨⟨⟨Θ, hΘ⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
    exact rank_pos

end VenziGeneral

/-! ### 3. Curvature-Restricted Structures on `(M, g)` -/

section ManifoldCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Mantica–Molinari Riemann compatibility coincides with first-slot cyclic compatibility. -/
theorem isCompatible04_riemann_iff_literal
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCompatible04 g (riemannTensor04 g) B ↔ IsCompatibleLiteral04 g (riemannTensor04 g) B :=
  isCompatible04_iff_literal_of_pairSymm g
    (fun x a b c d ↦ riemannTensor04_swap_pairs g x a b c d)
    (fun x a b c d ↦ riemannTensor04_antisymm_first g x a b c d)

/-- Mantica–Molinari Weyl conformal compatibility coincides with first-slot cyclic compatibility. -/
theorem isCompatible04_conformal_iff_literal
    (B : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) :
    IsCompatible04 g (conformalCurvature04 g) B ↔
      IsCompatibleLiteral04 g (conformalCurvature04 g) B :=
  isCompatible04_iff_literal_of_pairSymm g
    (fun x a b c d ↦ conformalCurvature04_swap_pairs g x a b c d)
    (fun x a b c d ↦ conformalCurvature04_antisymm_first g x a b c d)

/-- A `(0, 4)`-tensor field `D` is covariantly constant (`D`-symmetric) if `∇D = 0`. -/
def IsSymmetric04 (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∀ x, covDeriv04 g D x = 0

/-- A semi-Riemannian manifold is locally symmetric if `∇R = 0`. -/
def IsLocallySymmetric : Prop := IsSymmetric04 g (riemannTensor04 g)

/-- A semi-Riemannian manifold is Ricci symmetric if `∇S = 0`. -/
def IsRicciSymmetric : Prop := IsSymmetric02 g (ricciTensor02 g)

/-- A semi-Riemannian manifold is conformally symmetric if `∇C = 0`. -/
def IsConformallySymmetric : Prop := IsSymmetric04 g (conformalCurvature04 g)

@[simp, grind =] theorem isSymmetric04_iff (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsSymmetric04 g D ↔ ∀ x, covDeriv04 g D x = 0 := by rfl

@[simp, grind =] theorem isLocallySymmetric_iff :
    IsLocallySymmetric g ↔ ∀ x, covDeriv04 g (riemannTensor04 g) x = 0 := by rfl

@[simp, grind =] theorem isRicciSymmetric_iff :
    IsRicciSymmetric g ↔ ∀ x v x₁ x₂, covDeriv02 g (ricciTensor02 g) x v x₁ x₂ = 0 := by rfl

@[simp, grind =] theorem isConformallySymmetric_iff :
    IsConformallySymmetric g ↔ ∀ x, covDeriv04 g (conformalCurvature04 g) x = 0 := by rfl

/-- A semi-Riemannian manifold is semisymmetric if `R · R = 0`. -/
def IsSemisymmetricManifold : Prop :=
  IsSemisymmetric04 g (riemannTensor04 g) (riemannTensor04 g)

/-- A semi-Riemannian manifold is Ricci generalized pseudosymmetric if `R · R = Q(S, R)`. -/
def IsRicciGeneralizedPseudosymmetric : Prop :=
  ∀ x, deszcz04 g x (riemannTensor04 g x) (riemannTensor04 g x) =
    tachibanaQ04 (ricciTensor02 g x) (riemannTensor04 g x)

@[simp, grind =] theorem isSemisymmetricManifold_iff :
    IsSemisymmetricManifold g ↔
      ∀ x, deszcz04 g x (riemannTensor04 g x) (riemannTensor04 g x) = 0 := by rfl

@[simp, grind =] theorem isRicciGeneralizedPseudosymmetric_iff :
    IsRicciGeneralizedPseudosymmetric g ↔
      ∀ x, deszcz04 g x (riemannTensor04 g x) (riemannTensor04 g x) =
        tachibanaQ04 (ricciTensor02 g x) (riemannTensor04 g x) := by rfl

/-- A semi-Riemannian manifold is Einstein if `S = α g` for some scalar function `α : M → ℝ`. -/
def IsEinstein : Prop :=
  ∃ α : M → ℝ, ∀ x, ricciTensor02 g x = α x • (g x).toBilinForm

/-- A semi-Riemannian manifold is `k`-quasi-Einstein if at each point `x`, `rank(S - α g) ≤ k` for
some scalar `α ∈ ℝ`. -/
def IsKQuasiEinstein (k : ℕ) : Prop :=
  ∀ x : M, ∃ α : ℝ, bilinRank (ricciTensor02 g x - α • (g x).toBilinForm) ≤ k

/-- A semi-Riemannian manifold is quasi-Einstein if at each point `x`, `rank(S - α g) ≤ 1` for some
scalar `α ∈ ℝ`. -/
def IsQuasiEinstein : Prop := IsKQuasiEinstein g 1

/-- A semi-Riemannian manifold is 2-quasi-Einstein if at each point `x`, `rank(S - α g) ≤ 2` for
some scalar `α ∈ ℝ`. -/
def IsTwoQuasiEinstein : Prop := IsKQuasiEinstein g 2

/-- A semi-Riemannian manifold is 3-quasi-Einstein if at each point `x`, `rank(S - α g) ≤ 3` for
some scalar `α ∈ ℝ`. -/
def IsThreeQuasiEinstein : Prop := IsKQuasiEinstein g 3

/-- A semi-Riemannian manifold is Ricci simple if at each point `x`, `rank(S) ≤ 1`. -/
def IsRicciSimple : Prop :=
  ∀ x : M, bilinRank (ricciTensor02 g x) ≤ 1

@[simp, grind =] theorem isEinstein_iff :
    IsEinstein g ↔ ∃ α : M → ℝ, ∀ x, ricciTensor02 g x = α x • (g x).toBilinForm := by rfl

@[simp, grind =] theorem isKQuasiEinstein_iff (k : ℕ) :
    IsKQuasiEinstein g k ↔
      ∀ x : M, ∃ α : ℝ, bilinRank (ricciTensor02 g x - α • (g x).toBilinForm) ≤ k := by rfl

theorem isQuasiEinstein_def : IsQuasiEinstein g ↔ IsKQuasiEinstein g 1 := by rfl

@[simp, grind =] theorem isQuasiEinstein_iff :
    IsQuasiEinstein g ↔
      ∀ x : M, ∃ α : ℝ, bilinRank (ricciTensor02 g x - α • (g x).toBilinForm) ≤ 1 := by rfl

theorem isTwoQuasiEinstein_def : IsTwoQuasiEinstein g ↔ IsKQuasiEinstein g 2 := by rfl

@[simp, grind =] theorem isTwoQuasiEinstein_iff :
    IsTwoQuasiEinstein g ↔
      ∀ x : M, ∃ α : ℝ, bilinRank (ricciTensor02 g x - α • (g x).toBilinForm) ≤ 2 := by rfl

theorem isThreeQuasiEinstein_def : IsThreeQuasiEinstein g ↔ IsKQuasiEinstein g 3 := by rfl

@[simp, grind =] theorem isThreeQuasiEinstein_iff :
    IsThreeQuasiEinstein g ↔
      ∀ x : M, ∃ α : ℝ, bilinRank (ricciTensor02 g x - α • (g x).toBilinForm) ≤ 3 := by rfl

@[simp, grind =] theorem isRicciSimple_iff :
    IsRicciSimple g ↔ ∀ x : M, bilinRank (ricciTensor02 g x) ≤ 1 := by rfl

/-- A semi-Riemannian manifold satisfies `Ein(2)` if `S² + c₁ S + c₂ g = 0` for scalar functions
`c₁, c₂ : M → ℝ`. -/
def IsEin2 : Prop :=
  ∃ c₁ c₂ : M → ℝ, ∀ x,
    tensorLevel g x (ricciTensor02 g x) 2 + c₁ x • ricciTensor02 g x +
      c₂ x • (g x).toBilinForm = 0

/-- A semi-Riemannian manifold satisfies `Ein(3)` if `S³ + c₃ S² + c₄ S + c₅ g = 0` for scalar
functions `c₃, c₄, c₅ : M → ℝ`. -/
def IsEin3 : Prop :=
  ∃ c₃ c₄ c₅ : M → ℝ, ∀ x,
    tensorLevel g x (ricciTensor02 g x) 3 + c₃ x • tensorLevel g x (ricciTensor02 g x) 2 +
      c₄ x • ricciTensor02 g x + c₅ x • (g x).toBilinForm = 0

/-- A semi-Riemannian manifold satisfies `Ein(4)` if
`S⁴ + c₆ S³ + c₇ S² + c₈ S + c₉ g = 0` for scalar functions `c₆, c₇, c₈, c₉ : M → ℝ`. -/
def IsEin4 : Prop :=
  ∃ c₆ c₇ c₈ c₉ : M → ℝ, ∀ x,
    tensorLevel g x (ricciTensor02 g x) 4 + c₆ x • tensorLevel g x (ricciTensor02 g x) 3 +
      c₇ x • tensorLevel g x (ricciTensor02 g x) 2 + c₈ x • ricciTensor02 g x +
      c₉ x • (g x).toBilinForm = 0

@[simp, grind =] theorem isEin2_iff :
    IsEin2 g ↔ ∃ c₁ c₂ : M → ℝ, ∀ x,
      tensorLevel g x (ricciTensor02 g x) 2 + c₁ x • ricciTensor02 g x +
        c₂ x • (g x).toBilinForm = 0 := by rfl

@[simp, grind =] theorem isEin3_iff :
    IsEin3 g ↔ ∃ c₃ c₄ c₅ : M → ℝ, ∀ x,
      tensorLevel g x (ricciTensor02 g x) 3 + c₃ x • tensorLevel g x (ricciTensor02 g x) 2 +
        c₄ x • ricciTensor02 g x + c₅ x • (g x).toBilinForm = 0 := by rfl

@[simp, grind =] theorem isEin4_iff :
    IsEin4 g ↔ ∃ c₆ c₇ c₈ c₉ : M → ℝ, ∀ x,
      tensorLevel g x (ricciTensor02 g x) 4 + c₆ x • tensorLevel g x (ricciTensor02 g x) 3 +
        c₇ x • tensorLevel g x (ricciTensor02 g x) 2 + c₈ x • ricciTensor02 g x +
        c₉ x • (g x).toBilinForm = 0 := by rfl

/-- `(M, g)` is super generalized recurrent with associated 1-forms `(π₀, Ω, Θ, ω₀)` if
`∇R = π₀ ⊗ R + Ω ⊗ (S ∧ S) + Θ ⊗ (g ∧ S) + ω₀ ⊗ (g ∧ g)` on the locus where `R ≠ 0` and at least
one of `S ∧ S` or `g ∧ S` is nonzero. -/
def IsSuperGeneralizedRecurrentWith (π₀ Ω Θ ω₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, riemannTensor04 g x ≠ 0 →
    (LinearMap.BilinForm.kulkarniNomizu (ricciTensor02 g x) (ricciTensor02 g x) ≠ 0 ∨
      LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) ≠ 0) →
    ∀ v, covDeriv04 g (riemannTensor04 g) x v =
      π₀ x v • riemannTensor04 g x +
        Ω x v • LinearMap.BilinForm.kulkarniNomizu (ricciTensor02 g x) (ricciTensor02 g x) +
        Θ x v • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) +
        ω₀ x v • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm

@[simp, grind =] theorem isSuperGeneralizedRecurrentWith_iff
    (π₀ Ω Θ ω₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsSuperGeneralizedRecurrentWith g π₀ Ω Θ ω₀ ↔
      ∀ x, riemannTensor04 g x ≠ 0 →
        (LinearMap.BilinForm.kulkarniNomizu (ricciTensor02 g x) (ricciTensor02 g x) ≠ 0 ∨
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) ≠ 0) →
        ∀ v, covDeriv04 g (riemannTensor04 g) x v =
          π₀ x v • riemannTensor04 g x +
            Ω x v • LinearMap.BilinForm.kulkarniNomizu (ricciTensor02 g x) (ricciTensor02 g x) +
            Θ x v • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) +
            ω₀ x v • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by
  rfl

/-- `(M, g)` is super generalized recurrent if there exist associated 1-forms `(π₀, Ω, Θ, ω₀)`
satisfying `IsSuperGeneralizedRecurrentWith g π₀ Ω Θ ω₀`. -/
def IsSuperGeneralizedRecurrent : Prop :=
  ∃ π₀ Ω Θ ω₀, IsSuperGeneralizedRecurrentWith g π₀ Ω Θ ω₀

theorem isSuperGeneralizedRecurrent_def :
    IsSuperGeneralizedRecurrent g ↔
      ∃ π₀ Ω Θ ω₀, IsSuperGeneralizedRecurrentWith g π₀ Ω Θ ω₀ := by rfl

/-- `(M, g)` is recurrent if `∇_v R = π₀(v) R` on `{x | R_x ≠ 0}` for some 1-form field `π₀`. -/
def IsRecurrentManifold : Prop :=
  ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, riemannTensor04 g x ≠ 0 →
    ∀ v, covDeriv04 g (riemannTensor04 g) x v = π₀ x v • riemannTensor04 g x

@[simp, grind =] theorem isRecurrentManifold_iff :
    IsRecurrentManifold g ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, riemannTensor04 g x ≠ 0 →
        ∀ v, covDeriv04 g (riemannTensor04 g) x v = π₀ x v • riemannTensor04 g x := by rfl

/-- `(M, g)` is weakly generalized recurrent if it is super generalized recurrent with
`Θ = ω₀ = 0`. -/
def IsWeaklyGeneralizedRecurrent : Prop :=
  ∃ π₀ Ω, IsSuperGeneralizedRecurrentWith g π₀ Ω 0 0

theorem isWeaklyGeneralizedRecurrent_def :
    IsWeaklyGeneralizedRecurrent g ↔
      ∃ π₀ Ω, IsSuperGeneralizedRecurrentWith g π₀ Ω 0 0 := by rfl

/-- `(M, g)` is hyper generalized recurrent if it is super generalized recurrent with
`Ω = ω₀ = 0`. -/
def IsHyperGeneralizedRecurrent : Prop :=
  ∃ π₀ Θ, IsSuperGeneralizedRecurrentWith g π₀ 0 Θ 0

theorem isHyperGeneralizedRecurrent_def :
    IsHyperGeneralizedRecurrent g ↔
      ∃ π₀ Θ, IsSuperGeneralizedRecurrentWith g π₀ 0 Θ 0 := by rfl

/-- `(M, g)` is weakly `D`-symmetric with associated 1-form 5-tuple `(π₀, Ω, Ωbar, Θ, Θbar)` if
`(∇_v D)(x₁, x₂, x₃, x₄) = π₀(v) D(x₁, x₂, x₃, x₄) + Ω(x₁) D(v, x₂, x₃, x₄) + ...` on
`{x | R_x ≠ 0}`. -/
def IsWeaklyDSymmetricWith (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ Ω Ωbar Θ Θbar : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, riemannTensor04 g x ≠ 0 → ∀ v x₁ x₂ x₃ x₄,
    covDeriv04 g D x v x₁ x₂ x₃ x₄ =
      π₀ x v * D x x₁ x₂ x₃ x₄ + Ω x x₁ * D x v x₂ x₃ x₄ + Ωbar x x₂ * D x x₁ v x₃ x₄ +
        Θ x x₃ * D x x₁ x₂ v x₄ + Θbar x x₄ * D x x₁ x₂ x₃ v

@[simp, grind =] theorem isWeaklyDSymmetricWith_iff (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ Ω Ωbar Θ Θbar : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsWeaklyDSymmetricWith g D π₀ Ω Ωbar Θ Θbar ↔
      ∀ x, riemannTensor04 g x ≠ 0 → ∀ v x₁ x₂ x₃ x₄,
        covDeriv04 g D x v x₁ x₂ x₃ x₄ =
          π₀ x v * D x x₁ x₂ x₃ x₄ + Ω x x₁ * D x v x₂ x₃ x₄ + Ωbar x x₂ * D x x₁ v x₃ x₄ +
            Θ x x₃ * D x x₁ x₂ v x₄ + Θbar x x₄ * D x x₁ x₂ x₃ v := by rfl

/-- `(M, g)` is weakly `D`-symmetric if there exist 1-forms `(π₀, Ω, Ωbar, Θ, Θbar)` satisfying
`IsWeaklyDSymmetricWith g D π₀ Ω Ωbar Θ Θbar`. -/
def IsWeaklyDSymmetric (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∃ π₀ Ω Ωbar Θ Θbar, IsWeaklyDSymmetricWith g D π₀ Ω Ωbar Θ Θbar

theorem isWeaklyDSymmetric_def (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsWeaklyDSymmetric g D ↔
      ∃ π₀ Ω Ωbar Θ Θbar, IsWeaklyDSymmetricWith g D π₀ Ω Ωbar Θ Θbar := by rfl

/-- `(M, g)` is Chaki `D`-pseudosymmetric if it is weakly `D`-symmetric with solution
`(2 π₀, π₀, π₀, π₀, π₀)`. -/
def IsChakiDPseudosymmetric (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
    IsWeaklyDSymmetricWith g D (fun x ↦ (2 : ℝ) • π₀ x) π₀ π₀ π₀ π₀

theorem isChakiDPseudosymmetric_def (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsChakiDPseudosymmetric g D ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ,
        IsWeaklyDSymmetricWith g D (fun x ↦ (2 : ℝ) • π₀ x) π₀ π₀ π₀ π₀ := by rfl

theorem IsChakiDPseudosymmetric.isWeaklyDSymmetric {D : (x : M) → Tensor04 (TangentSpace I x)}
    (h : IsChakiDPseudosymmetric g D) : IsWeaklyDSymmetric g D := by
  obtain ⟨π₀, hπ⟩ := h
  exact ⟨fun x ↦ (2 : ℝ) • π₀ x, π₀, π₀, π₀, π₀, hπ⟩

/-- `(M, g)` is `D`-recurrent for a `(0, 4)`-tensor field `D` if `∇_v D = π₀(v) D` on
`{x | D_x ≠ 0}` for some 1-form field `π₀`. -/
def IsDRecurrent (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, D x ≠ 0 →
    ∀ v, covDeriv04 g D x v = π₀ x v • D x

@[simp, grind =] theorem isDRecurrent_iff (D : (x : M) → Tensor04 (TangentSpace I x)) :
    IsDRecurrent g D ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, D x ≠ 0 →
        ∀ v, covDeriv04 g D x v = π₀ x v • D x := by rfl

/-- `(M, g)` is Ricci recurrent if it is `S`-recurrent. -/
def IsRicciRecurrent : Prop := IsZRecurrent g (ricciTensor02 g)

theorem isRicciRecurrent_def : IsRicciRecurrent g ↔ IsZRecurrent g (ricciTensor02 g) := by rfl

@[simp, grind =] theorem isRicciRecurrent_iff :
    IsRicciRecurrent g ↔
      ∃ π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ, ∀ x, ricciTensor02 g x ≠ 0 →
        ∀ v x₁ x₂, covDeriv02 g (ricciTensor02 g) x v x₁ x₂ =
          π₀ x v * ricciTensor02 g x x₁ x₂ := by rfl

/-- `(M, g)` is weakly cyclic Ricci symmetric with associated 1-form triple `(π₀, Ω, Θ)` if
`(∇_v S)(x₁, x₂) + (∇_{x₁} S)(v, x₂) + (∇_{x₂} S)(x₁, v) = π₀(v) S(x₁, x₂) + Ω(x₁) S(v, x₂) +
Θ(x₂) S(x₁, v)`. -/
def IsWeaklyCyclicRicciSymmetricWith (π₀ Ω Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x v x₁ x₂,
    covDeriv02 g (ricciTensor02 g) x v x₁ x₂ + covDeriv02 g (ricciTensor02 g) x x₁ v x₂ +
      covDeriv02 g (ricciTensor02 g) x x₂ x₁ v =
    π₀ x v * ricciTensor02 g x x₁ x₂ + Ω x x₁ * ricciTensor02 g x v x₂ +
      Θ x x₂ * ricciTensor02 g x x₁ v

@[simp, grind =] theorem isWeaklyCyclicRicciSymmetricWith_iff
    (π₀ Ω Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    IsWeaklyCyclicRicciSymmetricWith g π₀ Ω Θ ↔
      ∀ x v x₁ x₂,
        covDeriv02 g (ricciTensor02 g) x v x₁ x₂ + covDeriv02 g (ricciTensor02 g) x x₁ v x₂ +
          covDeriv02 g (ricciTensor02 g) x x₂ x₁ v =
        π₀ x v * ricciTensor02 g x x₁ x₂ + Ω x x₁ * ricciTensor02 g x v x₂ +
          Θ x x₂ * ricciTensor02 g x x₁ v := by rfl

/-- `(M, g)` is weakly cyclic Ricci symmetric if there exist 1-forms `(π₀, Ω, Θ)` satisfying
`IsWeaklyCyclicRicciSymmetricWith g π₀ Ω Θ`. -/
def IsWeaklyCyclicRicciSymmetric : Prop :=
  ∃ π₀ Ω Θ, IsWeaklyCyclicRicciSymmetricWith g π₀ Ω Θ

theorem isWeaklyCyclicRicciSymmetric_def :
    IsWeaklyCyclicRicciSymmetric g ↔ ∃ π₀ Ω Θ, IsWeaklyCyclicRicciSymmetricWith g π₀ Ω Θ := by
  rfl

/-- If the Ricci tensor is nowhere zero on `M`, weak Ricci symmetry with solution `(π₀, Ω, Θ)`
implies weak cyclic Ricci symmetry with solution
`(π₀ + Ω + Θ, π₀ + (2 : ℝ) • Ω, π₀ + (2 : ℝ) • Θ)`. -/
theorem IsWeaklyZSymmetricWith.isWeaklyCyclicRicciSymmetricWith
    {π₀ Ω Θ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ}
    (h : IsWeaklyZSymmetricWith g (ricciTensor02 g) π₀ Ω Θ)
    (hS : ∀ x, ricciTensor02 g x ≠ 0) :
    IsWeaklyCyclicRicciSymmetricWith g (π₀ + Ω + Θ) (π₀ + (2 : ℝ) • Ω) (π₀ + (2 : ℝ) • Θ) := by
  intro x v x₁ x₂
  have h1 := h x (hS x) v x₁ x₂
  have h2 := h x (hS x) x₁ v x₂
  have h3 := h x (hS x) x₂ x₁ v
  have hs1 := (ricciTensor02_isSymm g x).eq v x₂
  have hs2 := (ricciTensor02_isSymm g x).eq x₁ v
  have hs3 := (ricciTensor02_isSymm g x).eq x₁ x₂
  simp only [Pi.add_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [h1, h2, h3, hs1, hs2, hs3]
  ring

/-- The curvature 2-forms `Ω_{(D)l}^m` associated to a `(0, 4)`-tensor field `D` are recurrent with
1-form `π₀` if
`(∇_{x₁} D)(x₂, x₃, u, v) + (∇_{x₂} D)(x₃, x₁, u, v) + (∇_{x₃} D)(x₁, x₂, u, v) =
π₀(x₁) D(x₂, x₃, u, v) + π₀(x₂) D(x₃, x₁, u, v) + π₀(x₃) D(x₁, x₂, u, v)`. -/
def AreCurvatureTwoFormsRecurrentWith (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ x x₁ x₂ x₃ u v,
    covDeriv04 g D x x₁ x₂ x₃ u v + covDeriv04 g D x x₂ x₃ x₁ u v +
      covDeriv04 g D x x₃ x₁ x₂ u v =
    π₀ x x₁ * D x x₂ x₃ u v + π₀ x x₂ * D x x₃ x₁ u v + π₀ x x₃ * D x x₁ x₂ u v

@[simp, grind =] theorem areCurvatureTwoFormsRecurrentWith_iff
    (D : (x : M) → Tensor04 (TangentSpace I x))
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    AreCurvatureTwoFormsRecurrentWith g D π₀ ↔
      ∀ x x₁ x₂ x₃ u v,
        covDeriv04 g D x x₁ x₂ x₃ u v + covDeriv04 g D x x₂ x₃ x₁ u v +
          covDeriv04 g D x x₃ x₁ x₂ u v =
        π₀ x x₁ * D x x₂ x₃ u v + π₀ x x₂ * D x x₃ x₁ u v + π₀ x x₃ * D x x₁ x₂ u v := by rfl

/-- The curvature 2-forms `Ω_{(D)l}^m` associated to `D` are recurrent if there exists an
associated 1-form `π₀` satisfying `AreCurvatureTwoFormsRecurrentWith g D π₀`. -/
def AreCurvatureTwoFormsRecurrent (D : (x : M) → Tensor04 (TangentSpace I x)) : Prop :=
  ∃ π₀, AreCurvatureTwoFormsRecurrentWith g D π₀

theorem areCurvatureTwoFormsRecurrent_def (D : (x : M) → Tensor04 (TangentSpace I x)) :
    AreCurvatureTwoFormsRecurrent g D ↔ ∃ π₀, AreCurvatureTwoFormsRecurrentWith g D π₀ := by rfl

/-- By the second Bianchi identity, the Riemann curvature 2-forms `Ω_{(R)l}^m` are recurrent with
1-form `π₀` if and only if `π₀` is a Venzi 1-form for `R`. -/
theorem areCurvatureTwoFormsRecurrentWith_riemann_iff_isVenziOneForm
    (π₀ : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) :
    AreCurvatureTwoFormsRecurrentWith g (riemannTensor04 g) π₀ ↔
      IsVenziOneForm g (riemannTensor04 g) π₀ := by
  refine ⟨fun h x x₁ x₂ x₃ x₄ x₅ ↦ ?_, fun h x x₁ x₂ x₃ u v ↦ ?_⟩
  · have hrec := h x x₁ x₂ x₃ x₄ x₅
    rw [covDeriv04_riemannTensor04_cyclic g x x₁ x₂ x₃ x₄ x₅] at hrec
    exact hrec.symm
  · rw [covDeriv04_riemannTensor04_cyclic g x x₁ x₂ x₃ u v, h x x₁ x₂ x₃ u v]

/-- `(M, g)` is an `R`-space in the sense of Venzi if and only if its Riemann curvature 2-forms
`Ω_{(R)l}^m` are recurrent with a nonzero associated 1-form. -/
theorem isVenziSpace_riemann_iff_exists_recurrent_ne_zero :
    IsVenziSpace g (riemannTensor04 g) ↔
      ∃ π₀, π₀ ≠ 0 ∧ AreCurvatureTwoFormsRecurrentWith g (riemannTensor04 g) π₀ := by
  rw [isVenziSpace_iff_exists_ne_zero]
  exact exists_congr fun π₀ ↦ and_congr_right fun _ ↦
    (areCurvatureTwoFormsRecurrentWith_riemann_iff_isVenziOneForm g π₀).symm

end ManifoldCurvature

end Papers.arxiv_1703_10734
