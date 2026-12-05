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

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tensoriality

/-!
# Semi-Riemannian Curvature Tensors, Operators, and Covariant Derivatives

General smooth semi-Riemannian tensor calculus, curvature tensors, general-relativity matter-field
predicates, Deszcz and Tachibana algebraic derivations, and Levi-Civita covariant derivatives of
`(0, 1)`-, `(0, 2)`-, and `(0, 4)`-tensor fields for `arXiv:1703.10734v1`.

## Main declarations

* `Papers.«arxiv-1703.10734».Tensor04`, `Papers.«arxiv-1703.10734».Tensor06`,
  `Papers.«arxiv-1703.10734».oneFormTensorProduct`, `Papers.«arxiv-1703.10734».bilinRank`,
  `Papers.«arxiv-1703.10734».tachibanaQ02`, `Papers.«arxiv-1703.10734».tachibanaQ04`
* `Papers.«arxiv-1703.10734».gaussianCurvature04`, `Papers.«arxiv-1703.10734».metricEndo`,
  `Papers.«arxiv-1703.10734».tensorLevel`, `Papers.«arxiv-1703.10734».IsNullOneForm`,
  `Papers.«arxiv-1703.10734».RepresentsGeneralizedPpWave`
* `Papers.«arxiv-1703.10734».curvatureEndo04`, `Papers.«arxiv-1703.10734».deszcz02`,
  `Papers.«arxiv-1703.10734».deszcz04`, `Papers.«arxiv-1703.10734».deszcz13`,
  `Papers.«arxiv-1703.10734».deszcz11`
* `Papers.«arxiv-1703.10734».riemannOp`, `Papers.«arxiv-1703.10734».riemannTensor04`,
  `Papers.«arxiv-1703.10734».ricciTensor02`, `Papers.«arxiv-1703.10734».ricciEndo`,
  `Papers.«arxiv-1703.10734».scalarCurv`, `Papers.«arxiv-1703.10734».conformalCurvature04`,
  `Papers.«arxiv-1703.10734».concircularCurvature04`,
  `Papers.«arxiv-1703.10734».conharmonicCurvature04`,
  `Papers.«arxiv-1703.10734».projectiveCurvature04`
* `Papers.«arxiv-1703.10734».energyMomentumTensor`,
  `Papers.«arxiv-1703.10734».RepresentsPureRadiation`,
  `Papers.«arxiv-1703.10734».RepresentsPerfectFluid`
* `Papers.«arxiv-1703.10734».covDeriv01`, `Papers.«arxiv-1703.10734».covDeriv02`,
  `Papers.«arxiv-1703.10734».covDeriv04`, `Papers.«arxiv-1703.10734».covDeriv04_riemannTensor04`,
  `Papers.«arxiv-1703.10734».covDeriv04_riemannTensor04_cyclic`,
  `Papers.«arxiv-1703.10734».divTensor04`

## Source correspondence

`main.tex` (`arXiv:1703.10734v1`):
* Section 1 (`\label{intro}`, lines 74–85, 290–295, 497): curvature conventions, pure radiation
  `\label{prc}`, perfect fluid `\label{pfc}`, Einstein field equation for zero cosmological
  constant, and generalized pp-wave spacetimes.
* Section 2 (`\label{preli}`, lines 122–154): Kulkarni–Nomizu product, `k`-th level symmetric
  `(0, 2)`-tensors `A^k`, curvature tensors `C, W, K, 𝔊, P`, and operators `D · H` and `Q(A, H)`.

## Formalization Notes

None in the definitions of this module; see `Papers/arxiv-1703.10734/README.md`
(`## Formalization Notes`) for statement discrepancies in downstream sections. All declarations
hold under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_1703_10734

/-! ### 1. Algebraic Tensor Abbreviations and Multilinear Constructors -/

/-- Quadrilinear real-valued `(0, 4)`-tensors on a real vector space `V`. -/
abbrev Tensor04 (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

/-- Hexalinear real-valued `(0, 6)`-tensors on a real vector space `V`. -/
abbrev Tensor06 (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ

section Algebraic
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Tensor product `η₁ ⊗ η₂` of two linear 1-forms as the bilinear form `(u, v) ↦ η₁ u * η₂ v`. -/
def oneFormTensorProduct (η₁ η₂ : V →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ η₁ u * η₂ v)
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring)

theorem oneFormTensorProduct_def (η₁ η₂ : V →ₗ[ℝ] ℝ) :
    oneFormTensorProduct η₁ η₂ = LinearMap.mk₂ ℝ (fun u v ↦ η₁ u * η₂ v)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp; ring) := by rfl

@[simp, grind =] theorem oneFormTensorProduct_apply (η₁ η₂ : V →ₗ[ℝ] ℝ) (u v : V) :
    oneFormTensorProduct η₁ η₂ u v = η₁ u * η₂ v := by rfl

theorem oneFormTensorProduct_isSymm (η : V →ₗ[ℝ] ℝ) : (oneFormTensorProduct η η).IsSymm :=
  ⟨fun u v ↦ mul_comm (η u) (η v)⟩

/-- Algebraic rank `finrank ℝ (range B)` of a bilinear form `B` on a real vector space `V`
(intended for finite-dimensional tangent spaces). -/
def bilinRank (B : LinearMap.BilinForm ℝ V) : ℕ :=
  Module.finrank ℝ (LinearMap.range B)

theorem bilinRank_def (B : LinearMap.BilinForm ℝ V) :
    bilinRank B = Module.finrank ℝ (LinearMap.range B) := by rfl

theorem bilinRank_le_of_range_le [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    {S : Submodule ℝ (V →ₗ[ℝ] ℝ)} (hS : LinearMap.range B ≤ S) :
    bilinRank B ≤ Module.finrank ℝ S :=
  Submodule.finrank_mono hS

/-- Bundle a quadrilinear real-valued function on `V` into a `Tensor04 V`. -/
def mkTensor04 (f : V → V → V → V → ℝ)
    (h1a : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (h1s : ∀ (r : ℝ) a b c d, f (r • a) b c d = r * f a b c d)
    (h2a : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (h2s : ∀ (r : ℝ) a b c d, f a (r • b) c d = r * f a b c d)
    (h3a : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (h3s : ∀ (r : ℝ) a b c d, f a b (r • c) d = r * f a b c d)
    (h4a : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (h4s : ∀ (r : ℝ) a b c d, f a b c (r • d) = r * f a b c d) : Tensor04 V :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ LinearMap.mk₂ ℝ (fun c d ↦ f a b c d)
      (h3a a b) (fun r c d ↦ h3s r a b c d) (h4a a b) (fun r c d ↦ h4s r a b c d))
    (fun a₁ a₂ b ↦ LinearMap.ext₂ fun c d ↦ h1a a₁ a₂ b c d)
    (fun r a b ↦ LinearMap.ext₂ fun c d ↦ h1s r a b c d)
    (fun a b₁ b₂ ↦ LinearMap.ext₂ fun c d ↦ h2a a b₁ b₂ c d)
    (fun r a b ↦ LinearMap.ext₂ fun c d ↦ h2s r a b c d)

@[simp, grind =] theorem mkTensor04_apply (f : V → V → V → V → ℝ)
    (h1a : ∀ a₁ a₂ b c d, f (a₁ + a₂) b c d = f a₁ b c d + f a₂ b c d)
    (h1s : ∀ (r : ℝ) a b c d, f (r • a) b c d = r * f a b c d)
    (h2a : ∀ a b₁ b₂ c d, f a (b₁ + b₂) c d = f a b₁ c d + f a b₂ c d)
    (h2s : ∀ (r : ℝ) a b c d, f a (r • b) c d = r * f a b c d)
    (h3a : ∀ a b c₁ c₂ d, f a b (c₁ + c₂) d = f a b c₁ d + f a b c₂ d)
    (h3s : ∀ (r : ℝ) a b c d, f a b (r • c) d = r * f a b c d)
    (h4a : ∀ a b c d₁ d₂, f a b c (d₁ + d₂) = f a b c d₁ + f a b c d₂)
    (h4s : ∀ (r : ℝ) a b c d, f a b c (r • d) = r * f a b c d) (a b c d : V) :
    mkTensor04 f h1a h1s h2a h2s h3a h3s h4a h4s a b c d = f a b c d := by rfl

/-- Bundle a hexalinear real-valued function on `V` into a `Tensor06 V`. -/
def mkTensor06 (f : V → V → V → V → V → V → ℝ)
    (h1a : ∀ a₁ a₂ b c d u v, f (a₁ + a₂) b c d u v = f a₁ b c d u v + f a₂ b c d u v)
    (h1s : ∀ (r : ℝ) a b c d u v, f (r • a) b c d u v = r * f a b c d u v)
    (h2a : ∀ a b₁ b₂ c d u v, f a (b₁ + b₂) c d u v = f a b₁ c d u v + f a b₂ c d u v)
    (h2s : ∀ (r : ℝ) a b c d u v, f a (r • b) c d u v = r * f a b c d u v)
    (h3a : ∀ a b c₁ c₂ d u v, f a b (c₁ + c₂) d u v = f a b c₁ d u v + f a b c₂ d u v)
    (h3s : ∀ (r : ℝ) a b c d u v, f a b (r • c) d u v = r * f a b c d u v)
    (h4a : ∀ a b c d₁ d₂ u v, f a b c (d₁ + d₂) u v = f a b c d₁ u v + f a b c d₂ u v)
    (h4s : ∀ (r : ℝ) a b c d u v, f a b c (r • d) u v = r * f a b c d u v)
    (h5a : ∀ a b c d u₁ u₂ v, f a b c d (u₁ + u₂) v = f a b c d u₁ v + f a b c d u₂ v)
    (h5s : ∀ (r : ℝ) a b c d u v, f a b c d (r • u) v = r * f a b c d u v)
    (h6a : ∀ a b c d u v₁ v₂, f a b c d u (v₁ + v₂) = f a b c d u v₁ + f a b c d u v₂)
    (h6s : ∀ (r : ℝ) a b c d u v, f a b c d u (r • v) = r * f a b c d u v) : Tensor06 V :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ mkTensor04 (fun c d u v ↦ f a b c d u v)
      (h3a a b) (fun r c d u v ↦ h3s r a b c d u v)
      (h4a a b) (fun r c d u v ↦ h4s r a b c d u v)
      (h5a a b) (fun r c d u v ↦ h5s r a b c d u v)
      (h6a a b) (fun r c d u v ↦ h6s r a b c d u v))
    (fun a₁ a₂ b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
      LinearMap.ext₂ fun u v ↦ h1a a₁ a₂ b c d u v)
    (fun r a b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
      LinearMap.ext₂ fun u v ↦ h1s r a b c d u v)
    (fun a b₁ b₂ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
      LinearMap.ext₂ fun u v ↦ h2a a b₁ b₂ c d u v)
    (fun r a b ↦ LinearMap.ext fun c ↦ LinearMap.ext fun d ↦
      LinearMap.ext₂ fun u v ↦ h2s r a b c d u v)

@[simp, grind =] theorem mkTensor06_apply (f : V → V → V → V → V → V → ℝ)
    (h1a : ∀ a₁ a₂ b c d u v, f (a₁ + a₂) b c d u v = f a₁ b c d u v + f a₂ b c d u v)
    (h1s : ∀ (r : ℝ) a b c d u v, f (r • a) b c d u v = r * f a b c d u v)
    (h2a : ∀ a b₁ b₂ c d u v, f a (b₁ + b₂) c d u v = f a b₁ c d u v + f a b₂ c d u v)
    (h2s : ∀ (r : ℝ) a b c d u v, f a (r • b) c d u v = r * f a b c d u v)
    (h3a : ∀ a b c₁ c₂ d u v, f a b (c₁ + c₂) d u v = f a b c₁ d u v + f a b c₂ d u v)
    (h3s : ∀ (r : ℝ) a b c d u v, f a b (r • c) d u v = r * f a b c d u v)
    (h4a : ∀ a b c d₁ d₂ u v, f a b c (d₁ + d₂) u v = f a b c d₁ u v + f a b c d₂ u v)
    (h4s : ∀ (r : ℝ) a b c d u v, f a b c (r • d) u v = r * f a b c d u v)
    (h5a : ∀ a b c d u₁ u₂ v, f a b c d (u₁ + u₂) v = f a b c d u₁ v + f a b c d u₂ v)
    (h5s : ∀ (r : ℝ) a b c d u v, f a b c d (r • u) v = r * f a b c d u v)
    (h6a : ∀ a b c d u v₁ v₂, f a b c d u (v₁ + v₂) = f a b c d u v₁ + f a b c d u v₂)
    (h6s : ∀ (r : ℝ) a b c d u v, f a b c d u (r • v) = r * f a b c d u v) (a b c d u v : V) :
    mkTensor06 f h1a h1s h2a h2s h3a h3s h4a h4s h5a h5s h6a h6s a b c d u v = f a b c d u v := by
  rfl

/-- Tachibana operator `Q(A, Z)` acting on a `(0, 2)`-tensor `Z` to produce a `(0, 4)`-tensor. -/
def tachibanaQ02 (A Z : LinearMap.BilinForm ℝ V) : Tensor04 V :=
  mkTensor04
    (fun x₁ x₂ u v ↦ A u x₁ * Z v x₂ + A u x₂ * Z x₁ v - A v x₁ * Z u x₂ - A v x₂ * Z x₁ u)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem tachibanaQ02_apply (A Z : LinearMap.BilinForm ℝ V) (x₁ x₂ u v : V) :
    tachibanaQ02 A Z x₁ x₂ u v =
      A u x₁ * Z v x₂ + A u x₂ * Z x₁ v - A v x₁ * Z u x₂ - A v x₂ * Z x₁ u := by rfl

/-- Tachibana operator `Q(A, H)` acting on a `(0, 4)`-tensor `H` to produce a `(0, 6)`-tensor. -/
def tachibanaQ04 (A : LinearMap.BilinForm ℝ V) (H : Tensor04 V) : Tensor06 V :=
  mkTensor06
    (fun x₁ x₂ x₃ x₄ u v ↦
      A u x₁ * H v x₂ x₃ x₄ + A u x₂ * H x₁ v x₃ x₄ +
        A u x₃ * H x₁ x₂ v x₄ + A u x₄ * H x₁ x₂ x₃ v -
      A v x₁ * H u x₂ x₃ x₄ - A v x₂ * H x₁ u x₃ x₄ -
        A v x₃ * H x₁ x₂ u x₄ - A v x₄ * H x₁ x₂ x₃ u)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem tachibanaQ04_apply (A : LinearMap.BilinForm ℝ V) (H : Tensor04 V)
    (x₁ x₂ x₃ x₄ u v : V) :
    tachibanaQ04 A H x₁ x₂ x₃ x₄ u v =
      A u x₁ * H v x₂ x₃ x₄ + A u x₂ * H x₁ v x₃ x₄ +
        A u x₃ * H x₁ x₂ v x₄ + A u x₄ * H x₁ x₂ x₃ v -
      A v x₁ * H u x₂ x₃ x₄ - A v x₂ * H x₁ u x₃ x₄ -
        A v x₃ * H x₁ x₂ u x₄ - A v x₄ * H x₁ x₂ x₃ u := by rfl

end Algebraic

/-! ### 2. Metric Operators, Deszcz Derivations, and Lower-Order Covariant Derivatives -/

section ManifoldNoFinDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The Gaussian curvature `(0, 4)`-tensor `𝔊 = (1 / 2) (g ∧ g)`. -/
def gaussianCurvature04 (x : M) : Tensor04 (TangentSpace I x) :=
  (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm

theorem gaussianCurvature04_def (x : M) :
    gaussianCurvature04 g x =
      (1 / 2 : ℝ) • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by
  rfl

@[simp, grind =] theorem gaussianCurvature04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    gaussianCurvature04 g x x₁ x₂ x₃ x₄ = (1 / 2 : ℝ) *
      LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm x₁ x₂ x₃ x₄ := by rfl

end ManifoldNoFinDim

section ManifoldBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Endomorphism `𝒜` associated to a `(0, 2)`-tensor `A` via `g(𝒜 X, Y) = A(X, Y)`. -/
def metricEndo (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x) A

theorem metricEndo_def (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    metricEndo g x A = (g x).toBilinForm.metricOp (g.nondegenerate x) A := by rfl

@[simp, grind =] theorem apply_metricEndo_apply (x : M)
    (A : LinearMap.BilinForm ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    g x (metricEndo g x A u) v = A u v := by
  rw [metricEndo_def]
  exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x) A u v

/-- The `k`-th level `(0, 2)`-tensor `A^k` associated to `A`, with `A^0 = g` and
`A^k(X, Y) = A(𝒜^{k-1} X, Y)` for `k ≥ 1`. -/
def tensorLevel (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ℕ → LinearMap.BilinForm ℝ (TangentSpace I x)
  | 0 => (g x).toBilinForm
  | k + 1 => A.compLeft (metricEndo g x A ^ k)

@[simp, grind =] theorem tensorLevel_zero (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    tensorLevel g x A 0 = (g x).toBilinForm := by rfl

@[simp, grind =] theorem tensorLevel_succ (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x))
    (k : ℕ) : tensorLevel g x A (k + 1) = A.compLeft (metricEndo g x A ^ k) := by rfl

@[grind =] theorem tensorLevel_one (x : M) (A : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    tensorLevel g x A 1 = A := by ext u v; simp [tensorLevel]

@[grind =] theorem tensorLevel_two_apply (x : M)
    (A : LinearMap.BilinForm ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    tensorLevel g x A 2 u v = A (metricEndo g x A u) v := by simp [tensorLevel]

@[grind =] theorem tensorLevel_three_apply (x : M)
    (A : LinearMap.BilinForm ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    tensorLevel g x A 3 u v = A (metricEndo g x A (metricEndo g x A u)) v := by
  simp [tensorLevel, pow_succ, mul_apply_eq_comp]

@[grind =] theorem tensorLevel_four_apply (x : M)
    (A : LinearMap.BilinForm ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    tensorLevel g x A 4 u v = A (metricEndo g x A (metricEndo g x A (metricEndo g x A u))) v := by
  simp [tensorLevel, pow_succ, mul_apply_eq_comp]

/-- A 1-form `η` at `x` is null (lightlike) if its metric dual vector `η♯` is lightlike. -/
def IsNullOneForm (x : M) (η : TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  IsLightlikeVector g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) η)

theorem isNullOneForm_def (x : M) (η : TangentSpace I x →ₗ[ℝ] ℝ) :
    IsNullOneForm g x η ↔
      IsLightlikeVector g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) η) := by rfl

@[simp, grind =] theorem isNullOneForm_iff (x : M) (η : TangentSpace I x →ₗ[ℝ] ℝ) :
    IsNullOneForm g x η ↔
      g x ((g x).toBilinForm.metricSharp (g.nondegenerate x) η)
        ((g x).toBilinForm.metricSharp (g.nondegenerate x) η) = 0 ∧ η ≠ 0 := by
  rw [isNullOneForm_def, isLightlikeVector_iff]
  refine and_congr_right fun _ ↦ ⟨fun h hη ↦ h (by simp [hη]), fun h hsharp ↦ ?_⟩
  exact h (((g x).toBilinForm.metricSharp (g.nondegenerate x)).map_eq_zero_iff.mp hsharp)

/-- A semi-Riemannian manifold `(M, g)` represents a generalized pp-wave if it admits a smooth
covariantly constant lightlike vector field `X`. -/
def RepresentsGeneralizedPpWave : Prop :=
  ∃ X : (x : M) → TangentSpace I x,
    CMDiff ∞ (T% X) ∧ (∀ x, IsLightlikeVector g x (X x)) ∧
      ∀ x u, g.leviCivitaConnection X x u = 0

theorem representsGeneralizedPpWave_def :
    RepresentsGeneralizedPpWave g ↔
      ∃ X : (x : M) → TangentSpace I x,
        CMDiff ∞ (T% X) ∧ (∀ x, IsLightlikeVector g x (X x)) ∧
          ∀ x u, g.leviCivitaConnection X x u = 0 := by rfl

/-- `(1, 3)` operator `𝒟` associated to a `(0, 4)`-tensor `D` via
`g(𝒟(x₁, x₂) x₃, x₄) = D(x₁, x₂, x₃, x₄)`. -/
def curvatureEndo04 (x : M) (D : Tensor04 (TangentSpace I x)) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  let sharp := ((g x).toBilinForm.metricSharp (g.nondegenerate x)).toLinearMap
  LinearMap.mk₂ ℝ (fun x₁ x₂ ↦ sharp.comp (D x₁ x₂))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

@[simp, grind =] theorem apply_curvatureEndo04_apply (x : M) (D : Tensor04 (TangentSpace I x))
    (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    g x (curvatureEndo04 g x D x₁ x₂ x₃) x₄ = D x₁ x₂ x₃ x₄ :=
  LinearMap.BilinForm.apply_metricSharp_apply (g x).toBilinForm (g.nondegenerate x)
    (D x₁ x₂ x₃) x₄

/-- Deszcz derivation `D · Z` of a `(0, 2)`-tensor `Z` by a `(0, 4)`-tensor `D`. -/
def deszcz02 (x : M) (D : Tensor04 (TangentSpace I x))
    (Z : LinearMap.BilinForm ℝ (TangentSpace I x)) : Tensor04 (TangentSpace I x) :=
  mkTensor04
    (fun x₁ x₂ u v ↦
      -Z (curvatureEndo04 g x D u v x₁) x₂ - Z x₁ (curvatureEndo04 g x D u v x₂))
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem deszcz02_apply (x : M) (D : Tensor04 (TangentSpace I x))
    (Z : LinearMap.BilinForm ℝ (TangentSpace I x)) (x₁ x₂ u v : TangentSpace I x) :
    deszcz02 g x D Z x₁ x₂ u v =
      -Z (curvatureEndo04 g x D u v x₁) x₂ - Z x₁ (curvatureEndo04 g x D u v x₂) := by rfl

/-- Deszcz derivation `D · H` of a `(0, 4)`-tensor `H` by a `(0, 4)`-tensor `D`. -/
def deszcz04 (x : M) (D H : Tensor04 (TangentSpace I x)) : Tensor06 (TangentSpace I x) :=
  mkTensor06
    (fun x₁ x₂ x₃ x₄ u v ↦
      -H (curvatureEndo04 g x D u v x₁) x₂ x₃ x₄ - H x₁ (curvatureEndo04 g x D u v x₂) x₃ x₄ -
        H x₁ x₂ (curvatureEndo04 g x D u v x₃) x₄ - H x₁ x₂ x₃ (curvatureEndo04 g x D u v x₄))
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem deszcz04_apply (x : M) (D H : Tensor04 (TangentSpace I x))
    (x₁ x₂ x₃ x₄ u v : TangentSpace I x) :
    deszcz04 g x D H x₁ x₂ x₃ x₄ u v =
      -H (curvatureEndo04 g x D u v x₁) x₂ x₃ x₄ - H x₁ (curvatureEndo04 g x D u v x₂) x₃ x₄ -
        H x₁ x₂ (curvatureEndo04 g x D u v x₃) x₄ -
        H x₁ x₂ x₃ (curvatureEndo04 g x D u v x₄) := by rfl

/-- Deszcz derivation `D · T` of a `(1, 3)`-tensor `T` by a `(0, 4)`-tensor `D`. -/
def deszcz13 (x : M) (D : Tensor04 (TangentSpace I x))
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x₁ x₂ x₃ u v : TangentSpace I x) : TangentSpace I x :=
  LinearMap.endoDeriv13 (curvatureEndo04 g x D u v) T x₁ x₂ x₃

theorem deszcz13_def (x : M) (D : Tensor04 (TangentSpace I x))
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x₁ x₂ x₃ u v : TangentSpace I x) :
    deszcz13 g x D T x₁ x₂ x₃ u v =
      LinearMap.endoDeriv13 (curvatureEndo04 g x D u v) T x₁ x₂ x₃ := by rfl

@[simp, grind =] theorem deszcz13_apply (x : M) (D : Tensor04 (TangentSpace I x))
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x₁ x₂ x₃ u v : TangentSpace I x) :
    deszcz13 g x D T x₁ x₂ x₃ u v =
      curvatureEndo04 g x D u v (T x₁ x₂ x₃) - T (curvatureEndo04 g x D u v x₁) x₂ x₃ -
        T x₁ (curvatureEndo04 g x D u v x₂) x₃ - T x₁ x₂ (curvatureEndo04 g x D u v x₃) :=
  LinearMap.endoDeriv13_apply (curvatureEndo04 g x D u v) T x₁ x₂ x₃

/-- Deszcz derivation `D · A` of a `(1, 1)`-endomorphism `A` by a `(0, 4)`-tensor `D`. -/
def deszcz11 (x : M) (D : Tensor04 (TangentSpace I x))
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x₁ u v : TangentSpace I x) : TangentSpace I x :=
  curvatureEndo04 g x D u v (A x₁) - A (curvatureEndo04 g x D u v x₁)

theorem deszcz11_def (x : M) (D : Tensor04 (TangentSpace I x))
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x₁ u v : TangentSpace I x) :
    deszcz11 g x D A x₁ u v =
      curvatureEndo04 g x D u v (A x₁) - A (curvatureEndo04 g x D u v x₁) := by rfl

@[simp, grind =] theorem deszcz11_apply (x : M) (D : Tensor04 (TangentSpace I x))
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x₁ u v : TangentSpace I x) :
    deszcz11 g x D A x₁ u v =
      curvatureEndo04 g x D u v (A x₁) - A (curvatureEndo04 g x D u v x₁) := by rfl

/-- Covariant derivative `(∇_v Z)(x₁, x₂)` of a `(0, 2)`-tensor field `Z`, with direction `v`
placed first. -/
def covDeriv02 (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M)
    (v x₁ x₂ : TangentSpace I x) : ℝ :=
  g.leviCivitaConnection.derivBilinearTensor (fun y ↦ (Z y).toContinuousBilinearMap) x x₁ x₂ v

theorem covDeriv02_def (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) (x : M)
    (v x₁ x₂ : TangentSpace I x) :
    covDeriv02 g Z x v x₁ x₂ =
      g.leviCivitaConnection.derivBilinearTensor (fun y ↦ (Z y).toContinuousBilinearMap)
        x x₁ x₂ v := by rfl

theorem covDeriv02_apply (Z : (x : M) → LinearMap.BilinForm ℝ (TangentSpace I x)) {x : M}
    (hZ : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (T% τ) x → MDiffAt (fun y ↦ Z y (σ y) (τ y)) x)
    {σ τ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x)
    (v : TangentSpace I x) :
    covDeriv02 g Z x v (σ x) (τ x) =
      mvfderiv I (fun y ↦ Z y (σ y) (τ y)) x v -
        Z x (g.leviCivitaConnection σ x v) (τ x) - Z x (σ x) (g.leviCivitaConnection τ x v) :=
  g.leviCivitaConnection.derivBilinearTensor_apply hZ hσ hτ v

private def covDeriv01Aux (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ)
    (σ : Π y : M, TangentSpace I y) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  mvfderiv I (fun y ↦ η y (σ y)) x - (η x).toContinuousLinearMap ∘L g.leviCivitaConnection σ x

private theorem tensorialAt_covDeriv01Aux (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) {x : M}
    (hη : ∀ ⦃σ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (fun y ↦ η y (σ y)) x) :
    TensorialAt I E (covDeriv01Aux g η · x) x where
  smul {f σ} hf hσ := by
    ext v
    have hfun : (fun y ↦ η y ((f • σ) y)) = fun y ↦ f y * η y (σ y) := funext fun y ↦ by simp
    simp only [covDeriv01Aux, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', smul_apply, hfun, mvfderiv_fun_mul hf (hη hσ),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz hσ hf, add_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    ring
  add {σ σ'} hσ hσ' := by
    ext v
    have hfun : (fun y ↦ η y ((σ + σ') y)) = fun y ↦ η y (σ y) + η y (σ' y) :=
      funext fun y ↦ by simp
    simp only [covDeriv01Aux, sub_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', add_apply, hfun, mvfderiv_fun_add (hη hσ) (hη hσ'),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.add hσ hσ', map_add]
    ring

/-- Covariant derivative `(∇_v η)(x₁)` of a 1-form field `η`, with direction `v` placed first. -/
def covDeriv01 (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) (x : M)
    (v x₁ : TangentSpace I x) : ℝ := by
  classical
  exact if hη : ∀ ⦃σ : Π y : M, TangentSpace I y⦄,
      MDiffAt (T% σ) x → MDiffAt (fun y ↦ η y (σ y)) x
    then TensorialAt.mkHom (covDeriv01Aux g η · x) x (tensorialAt_covDeriv01Aux g η hη) x₁ v
    else 0

theorem covDeriv01_apply (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ) {x : M}
    (hη : ∀ ⦃σ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (fun y ↦ η y (σ y)) x)
    {σ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    covDeriv01 g η x v (σ x) =
      mvfderiv I (fun y ↦ η y (σ y)) x v - η x (g.leviCivitaConnection σ x v) := by
  classical
  simp only [covDeriv01, dite_eq_left hη, TensorialAt.mkHom_apply _ hσ, covDeriv01Aux, sub_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

end ManifoldBasic

/-! ### 3. Curvature Tensors, Energy-Momentum Tensor, and `(0, 4)` Covariant Derivatives -/

section ManifoldCurvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Smoothness instance for the Levi-Civita connection of a smooth nondegenerate metric `g`. -/
local instance instContMDiffCovariantDerivativeLeviCivita :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- `(1, 3)` Riemann–Christoffel curvature operator `ℛ` in the Eisenhart / Yano–Kon sign
convention (`ℛ(u, v) w = -R(u, v) w`). -/
def riemannOp (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  -g.leviCivitaConnection.curvatureTensor x

theorem riemannOp_def (x : M) :
    riemannOp g x = -g.leviCivitaConnection.curvatureTensor x := by rfl

@[simp, grind =] theorem riemannOp_apply (x : M) (u v w : TangentSpace I x) :
    riemannOp g x u v w = -g.leviCivitaConnection.curvatureTensor x u v w := by rfl

/-- `(0, 4)` Riemann–Christoffel curvature tensor `R(x₁, x₂, x₃, x₄) = g(ℛ(x₁, x₂) x₃, x₄)`. -/
def riemannTensor04 (x : M) : Tensor04 (TangentSpace I x) :=
  mkTensor04 (fun x₁ x₂ x₃ x₄ ↦ g x (riemannOp g x x₁ x₂ x₃) x₄)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp)

@[simp, grind =] theorem riemannTensor04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    riemannTensor04 g x x₁ x₂ x₃ x₄ = g x (riemannOp g x x₁ x₂ x₃) x₄ := by rfl

theorem riemannTensor04_antisymm_first (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    riemannTensor04 g x x₁ x₂ x₃ x₄ = -riemannTensor04 g x x₂ x₁ x₃ x₄ := by
  simp only [riemannTensor04_apply, riemannOp_apply,
    g.leviCivitaConnection.curvatureTensor_antisymm x x₁ x₂, LinearMap.neg_apply, neg_neg,
    map_neg, neg_apply]

theorem riemannTensor04_antisymm_last (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    riemannTensor04 g x x₁ x₂ x₃ x₄ = -riemannTensor04 g x x₁ x₂ x₄ x₃ := by
  have h := g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg x
    x₁ x₂ x₃ x₄
  simp only [riemannTensor04_apply, riemannOp_apply, map_neg, neg_apply]
  rw [h, g.apply_comm x]

theorem riemannTensor04_swap_pairs (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    riemannTensor04 g x x₁ x₂ x₃ x₄ = riemannTensor04 g x x₃ x₄ x₁ x₂ := by
  simp only [riemannTensor04_apply, riemannOp_apply, map_neg, neg_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs x x₁ x₂ x₃ x₄]

theorem riemannTensor04_cyclic_eq_zero (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    riemannTensor04 g x x₁ x₂ x₃ x₄ + riemannTensor04 g x x₂ x₃ x₁ x₄ +
      riemannTensor04 g x x₃ x₁ x₂ x₄ = 0 := by
  have h := g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x x₁ x₂ x₃
  have hg := congrArg (fun v ↦ -(g x v x₄)) h
  simp only [map_add, map_zero, add_apply, zero_apply, neg_zero] at hg
  simp only [riemannTensor04_apply, riemannOp_apply, map_neg, neg_apply]
  linarith

theorem curvatureEndo04_riemannTensor04 (x : M) :
    curvatureEndo04 g x (riemannTensor04 g x) = riemannOp g x := by
  ext x₁ x₂ x₃
  have h := (LinearMap.BilinForm.eq_metricSharp_iff (g.nondegenerate x)
    (curvatureEndo04 g x (riemannTensor04 g x) x₁ x₂ x₃)
    ((g x).toBilinForm (riemannOp g x x₁ x₂ x₃))).2 (fun x₄ ↦ by simp)
  exact h.trans (LinearMap.BilinForm.metricSharp_toDual_apply (g x).toBilinForm
    (g.nondegenerate x) (riemannOp g x x₁ x₂ x₃))

/-- `(0, 2)` Ricci tensor `S(u, v) = tr(w ↦ ℛ(w, u) v) = -Ric(u, v)`. -/
def ricciTensor02 (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  -g.leviCivitaConnection.ricciTensor x

theorem ricciTensor02_def (x : M) :
    ricciTensor02 g x = -g.leviCivitaConnection.ricciTensor x := by rfl

@[simp, grind =] theorem ricciTensor02_apply (x : M) (u v : TangentSpace I x) :
    ricciTensor02 g x u v = -g.leviCivitaConnection.ricciTensor x u v := by rfl

theorem ricciTensor02_isSymm (x : M) : (ricciTensor02 g x).IsSymm :=
  ⟨fun u v ↦ by
    simp only [ricciTensor02_apply,
      g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v]⟩

/-- `(1, 1)` Ricci endomorphism `𝒮` satisfying `g(𝒮 u, v) = S(u, v)`. -/
def ricciEndo (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  -g.ricciOp g.leviCivitaConnection x

theorem ricciEndo_def (x : M) : ricciEndo g x = -g.ricciOp g.leviCivitaConnection x := by rfl

@[simp, grind =] theorem ricciEndo_apply (x : M) (u : TangentSpace I x) :
    ricciEndo g x u = -g.ricciOp g.leviCivitaConnection x u := by rfl

theorem apply_ricciEndo_apply (x : M) (u v : TangentSpace I x) :
    g x (ricciEndo g x u) v = ricciTensor02 g x u v := by
  simp [ricciEndo_apply, ricciTensor02_apply]

/-- Scalar curvature `κ = tr_g S = -scalarCurvature`. -/
def scalarCurv (x : M) : ℝ := -g.scalarCurvature g.leviCivitaConnection x

theorem scalarCurv_def (x : M) :
    scalarCurv g x = -g.scalarCurvature g.leviCivitaConnection x := by rfl

theorem metricEndo_ricciTensor02 (x : M) :
    metricEndo g x (ricciTensor02 g x) = ricciEndo g x := by
  rw [metricEndo_def, ricciTensor02_def, ricciEndo_def,
    LinearMap.BilinForm.metricOp_neg, ContMDiffNondegenerateMetric.ricciOp_def]

/-- Weyl conformal curvature `(0, 4)`-tensor
`C = R - (n - 2)⁻¹ (g ∧ S) + (κ / (2 (n - 2) (n - 1))) (g ∧ g)`. -/
def conformalCurvature04 (x : M) : Tensor04 (TangentSpace I x) :=
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let gB := (g x).toBilinForm
  riemannTensor04 g x - (n - 2)⁻¹ • LinearMap.BilinForm.kulkarniNomizu gB (ricciTensor02 g x) +
    (scalarCurv g x / (2 * (n - 2) * (n - 1))) • LinearMap.BilinForm.kulkarniNomizu gB gB

theorem conformalCurvature04_def (x : M) :
    conformalCurvature04 g x =
      riemannTensor04 g x -
        (((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x)) +
        (scalarCurv g x /
          (2 * ((Module.finrank ℝ E : ℝ) - 2) * ((Module.finrank ℝ E : ℝ) - 1))) •
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

@[simp, grind =] theorem conformalCurvature04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conformalCurvature04 g x x₁ x₂ x₃ x₄ =
      riemannTensor04 g x x₁ x₂ x₃ x₄ -
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) x₁ x₂ x₃ x₄ +
        (scalarCurv g x /
          (2 * ((Module.finrank ℝ E : ℝ) - 2) * ((Module.finrank ℝ E : ℝ) - 1))) *
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm x₁ x₂ x₃ x₄ := by
  rfl

theorem conformalCurvature04_antisymm_first (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conformalCurvature04 g x x₁ x₂ x₃ x₄ = -conformalCurvature04 g x x₂ x₁ x₃ x₄ := by
  simp only [conformalCurvature04_apply]
  rw [riemannTensor04_antisymm_first g x x₁ x₂ x₃ x₄,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_first _ _ x₁ x₂ x₃ x₄,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_first _ _ x₁ x₂ x₃ x₄]
  ring

theorem conformalCurvature04_antisymm_last (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conformalCurvature04 g x x₁ x₂ x₃ x₄ = -conformalCurvature04 g x x₁ x₂ x₄ x₃ := by
  simp only [conformalCurvature04_apply]
  rw [riemannTensor04_antisymm_last g x x₁ x₂ x₃ x₄,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_last _ _ x₁ x₂ x₃ x₄,
    LinearMap.BilinForm.kulkarniNomizu_antisymm_last _ _ x₁ x₂ x₃ x₄]
  ring

theorem conformalCurvature04_swap_pairs (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conformalCurvature04 g x x₁ x₂ x₃ x₄ = conformalCurvature04 g x x₃ x₄ x₁ x₂ := by
  have hg : (g x).toBilinForm.IsSymm := ⟨fun u v ↦ g.apply_comm x u v⟩
  simp only [conformalCurvature04_apply]
  rw [riemannTensor04_swap_pairs g x x₁ x₂ x₃ x₄,
    hg.kulkarniNomizu_swap_pairs (ricciTensor02_isSymm g x) x₁ x₂ x₃ x₄,
    hg.kulkarniNomizu_swap_pairs hg x₁ x₂ x₃ x₄]

theorem conformalCurvature04_cyclic_eq_zero (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conformalCurvature04 g x x₁ x₂ x₃ x₄ + conformalCurvature04 g x x₂ x₃ x₁ x₄ +
      conformalCurvature04 g x x₃ x₁ x₂ x₄ = 0 := by
  have hg : (g x).toBilinForm.IsSymm := ⟨fun u v ↦ g.apply_comm x u v⟩
  have hR := riemannTensor04_cyclic_eq_zero g x x₁ x₂ x₃ x₄
  have h1 := hg.kulkarniNomizu_cyclic_eq_zero (ricciTensor02_isSymm g x) x₁ x₂ x₃ x₄
  have h2 := hg.kulkarniNomizu_cyclic_eq_zero hg x₁ x₂ x₃ x₄
  simp only [conformalCurvature04_apply]
  linear_combination hR - ((Module.finrank ℝ E : ℝ) - 2)⁻¹ * h1 +
    (scalarCurv g x /
      (2 * ((Module.finrank ℝ E : ℝ) - 2) * ((Module.finrank ℝ E : ℝ) - 1))) * h2

/-- Concircular curvature `(0, 4)`-tensor `W = R - (κ / (2 n (n - 1))) (g ∧ g)`. -/
def concircularCurvature04 (x : M) : Tensor04 (TangentSpace I x) :=
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  let gB := (g x).toBilinForm
  riemannTensor04 g x -
    (scalarCurv g x / (2 * n * (n - 1))) • LinearMap.BilinForm.kulkarniNomizu gB gB

theorem concircularCurvature04_def (x : M) :
    concircularCurvature04 g x =
      riemannTensor04 g x -
        (scalarCurv g x / (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) •
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm := by rfl

@[simp, grind =] theorem concircularCurvature04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    concircularCurvature04 g x x₁ x₂ x₃ x₄ =
      riemannTensor04 g x x₁ x₂ x₃ x₄ -
        (scalarCurv g x / (2 * (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1))) *
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (g x).toBilinForm x₁ x₂ x₃ x₄ := by
  rfl

/-- Conharmonic curvature `(0, 4)`-tensor `K = R - (n - 2)⁻¹ (g ∧ S)`. -/
def conharmonicCurvature04 (x : M) : Tensor04 (TangentSpace I x) :=
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  riemannTensor04 g x -
    (n - 2)⁻¹ • LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x)

theorem conharmonicCurvature04_def (x : M) :
    conharmonicCurvature04 g x =
      riemannTensor04 g x -
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x) := by rfl

@[simp, grind =] theorem conharmonicCurvature04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    conharmonicCurvature04 g x x₁ x₂ x₃ x₄ =
      riemannTensor04 g x x₁ x₂ x₃ x₄ -
        ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
          LinearMap.BilinForm.kulkarniNomizu (g x).toBilinForm (ricciTensor02 g x)
            x₁ x₂ x₃ x₄ := by
  rfl

/-- Projective curvature `(0, 4)`-tensor
`P(x₁, x₂, x₃, x₄) = R(x₁, x₂, x₃, x₄) - (n - 1)⁻¹ (g(x₁, x₄) S(x₂, x₃) - g(x₂, x₄) S(x₁, x₃))`.
-/
def projectiveCurvature04 (x : M) : Tensor04 (TangentSpace I x) :=
  let c : ℝ := ((Module.finrank ℝ E : ℝ) - 1)⁻¹
  mkTensor04
    (fun x₁ x₂ x₃ x₄ ↦
      riemannTensor04 g x x₁ x₂ x₃ x₄ -
        c * (g x x₁ x₄ * ricciTensor02 g x x₂ x₃ - g x x₂ x₄ * ricciTensor02 g x x₁ x₃))
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)
    (fun _ _ _ _ _ ↦ by simp; ring) (fun _ _ _ _ _ ↦ by simp; ring)

@[simp, grind =] theorem projectiveCurvature04_apply (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    projectiveCurvature04 g x x₁ x₂ x₃ x₄ =
      riemannTensor04 g x x₁ x₂ x₃ x₄ -
        ((Module.finrank ℝ E : ℝ) - 1)⁻¹ *
          (g x x₁ x₄ * ricciTensor02 g x x₂ x₃ - g x x₂ x₄ * ricciTensor02 g x x₁ x₃) := by rfl

theorem projectiveCurvature04_antisymm_first (x : M) (x₁ x₂ x₃ x₄ : TangentSpace I x) :
    projectiveCurvature04 g x x₁ x₂ x₃ x₄ = -projectiveCurvature04 g x x₂ x₁ x₃ x₄ := by
  simp only [projectiveCurvature04_apply]
  rw [riemannTensor04_antisymm_first g x x₁ x₂ x₃ x₄]
  ring

theorem concircularCurvature04_eq_riemann_of_scalarCurv_eq_zero {x : M} (h : scalarCurv g x = 0) :
    concircularCurvature04 g x = riemannTensor04 g x := by
  ext x₁ x₂ x₃ x₄; simp [h]

theorem conformalCurvature04_eq_conharmonic_of_scalarCurv_eq_zero {x : M}
    (h : scalarCurv g x = 0) : conformalCurvature04 g x = conharmonicCurvature04 g x := by
  rw [conformalCurvature04_def, conharmonicCurvature04_def, h]; simp

/-- Energy-momentum tensor `T = (c⁴ / (8 π G)) (S - (κ / 2) g)` for zero cosmological constant. -/
def energyMomentumTensor (c G_grav : ℝ) (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (c ^ 4 / (8 * Real.pi * G_grav)) •
    (ricciTensor02 g x - (scalarCurv g x / 2) • (g x).toBilinForm)

theorem energyMomentumTensor_def (c G_grav : ℝ) (x : M) :
    energyMomentumTensor g c G_grav x =
      (c ^ 4 / (8 * Real.pi * G_grav)) •
        (ricciTensor02 g x - (scalarCurv g x / 2) • (g x).toBilinForm) := by rfl

@[simp, grind =] theorem energyMomentumTensor_apply (c G_grav : ℝ) (x : M)
    (u v : TangentSpace I x) :
    energyMomentumTensor g c G_grav x u v =
      (c ^ 4 / (8 * Real.pi * G_grav)) *
        (ricciTensor02 g x u v - (scalarCurv g x / 2) * g x u v) := by rfl

/-- A spacetime `(M, g)` represents a pure radiation field if `T = ρ (η ⊗ η)` for a scalar
radiation density `ρ` and a null 1-form field `η`. -/
def RepresentsPureRadiation (c G_grav : ℝ) : Prop :=
  ∃ (ρ : M → ℝ) (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ),
    (∀ x, IsNullOneForm g x (η x)) ∧
      ∀ x, energyMomentumTensor g c G_grav x = ρ x • oneFormTensorProduct (η x) (η x)

theorem representsPureRadiation_def (c G_grav : ℝ) :
    RepresentsPureRadiation g c G_grav ↔
      ∃ (ρ : M → ℝ) (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ),
        (∀ x, IsNullOneForm g x (η x)) ∧
          ∀ x, energyMomentumTensor g c G_grav x = ρ x • oneFormTensorProduct (η x) (η x) := by
  rfl

/-- A spacetime `(M, g)` represents a perfect fluid if `T = (ρ + p) (η ⊗ η) + p g` for scalar
energy density `ρ`, isotropic pressure `p`, and nowhere-zero 1-form field `η`. -/
def RepresentsPerfectFluid (c G_grav : ℝ) : Prop :=
  ∃ (ρ p_iso : M → ℝ) (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ),
    (∀ x, η x ≠ 0) ∧
      ∀ x, energyMomentumTensor g c G_grav x =
        (ρ x + p_iso x) • oneFormTensorProduct (η x) (η x) + p_iso x • (g x).toBilinForm

theorem representsPerfectFluid_def (c G_grav : ℝ) :
    RepresentsPerfectFluid g c G_grav ↔
      ∃ (ρ p_iso : M → ℝ) (η : (x : M) → TangentSpace I x →ₗ[ℝ] ℝ),
        (∀ x, η x ≠ 0) ∧
          ∀ x, energyMomentumTensor g c G_grav x =
            (ρ x + p_iso x) • oneFormTensorProduct (η x) (η x) + p_iso x • (g x).toBilinForm := by
  rfl

private def covDeriv04Aux (D : (x : M) → Tensor04 (TangentSpace I x))
    (X₁ X₂ X₃ X₄ : Π y : M, TangentSpace I y) (x : M) (v : TangentSpace I x) : ℝ :=
  mvfderiv I (fun y ↦ D y (X₁ y) (X₂ y) (X₃ y) (X₄ y)) x v -
    D x (g.leviCivitaConnection X₁ x v) (X₂ x) (X₃ x) (X₄ x) -
    D x (X₁ x) (g.leviCivitaConnection X₂ x v) (X₃ x) (X₄ x) -
    D x (X₁ x) (X₂ x) (g.leviCivitaConnection X₃ x v) (X₄ x) -
    D x (X₁ x) (X₂ x) (X₃ x) (g.leviCivitaConnection X₄ x v)

omit [T2Space M] in
private theorem covDeriv04Aux_add_slot {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {A A' B C F : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hA' : CMDiff ∞ (T% A')) (hB : CMDiff ∞ (T% B))
    (hC : CMDiff ∞ (T% C)) (hF : CMDiff ∞ (T% F)) :
    covDeriv04Aux g D (A + A') B C F x =
      covDeriv04Aux g D A B C F x + covDeriv04Aux g D A' B C F x := funext fun v ↦ by
  have hsum : (fun y ↦ D y ((A + A') y) (B y) (C y) (F y)) =
      fun y ↦ D y (A y) (B y) (C y) (F y) + D y (A' y) (B y) (C y) (F y) := funext fun y ↦ by simp
  rw [Pi.add_apply]
  simp only [covDeriv04Aux]
  rw [hsum, mvfderiv_fun_add (hD hA hB hC hF) (hD hA' hB hC hF),
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (hA.mdifferentiableAt (by simp)) (hA'.mdifferentiableAt (by simp))]
  simp only [Pi.add_apply, add_apply, map_add, LinearMap.add_apply]
  ring

omit [T2Space M] in
private theorem covDeriv04Aux_smul_slot {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {f : M → ℝ} {A B C F : Π y : M, TangentSpace I y} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (hF : CMDiff ∞ (T% F)) :
    covDeriv04Aux g D (f • A) B C F x = f x • covDeriv04Aux g D A B C F x := funext fun v ↦ by
  have hsm : (fun y ↦ D y ((f • A) y) (B y) (C y) (F y)) =
      fun y ↦ f y * D y (A y) (B y) (C y) (F y) := funext fun y ↦ by simp
  simp only [Pi.smul_apply, smul_eq_mul, covDeriv04Aux]
  rw [hsm, mvfderiv_fun_mul (hf.mdifferentiableAt (by simp)) (hD hA hB hC hF),
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      (hA.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))]
  simp only [Pi.smul_apply', add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private def rot04 (D : (x : M) → Tensor04 (TangentSpace I x)) (x : M) :
    Tensor04 (TangentSpace I x) :=
  mkTensor04 (fun a b c d ↦ D x d a b c)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)

omit [T2Space M] in
private theorem covDeriv04Aux_rot (D : (x : M) → Tensor04 (TangentSpace I x))
    (A B C F : Π y : M, TangentSpace I y) (x : M) :
    covDeriv04Aux g (rot04 D) B C F A x = covDeriv04Aux g D A B C F x := funext fun v ↦ by
  simp only [covDeriv04Aux, rot04, mkTensor04, LinearMap.mk₂_apply]; ring

private theorem covDeriv04Aux_congr_first {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {A A' B C F : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hA' : CMDiff ∞ (T% A'))
    (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C)) (hF : CMDiff ∞ (T% F)) (e : A x = A' x) :
    covDeriv04Aux g D A B C F x = covDeriv04Aux g D A' B C F x :=
  TauCeti.Manifold.eq_of_contMDiff_tensorial (G := E) (W := TangentSpace I)
    (fun U ↦ covDeriv04Aux g D U B C F x) x
    (fun hU hU' ↦ covDeriv04Aux_add_slot g hD hU hU' hB hC hF)
    (fun hf hU ↦ covDeriv04Aux_smul_slot g hD hf hU hB hC hF) hA hA' e

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem rot04_diff {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x) :
    ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ rot04 D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x :=
  fun _ _ _ _ h1 h2 h3 h4 ↦ hD h4 h1 h2 h3

private theorem covDeriv04Aux_congr {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {X₁ X₁' X₂ X₂' X₃ X₃' X₄ X₄' : Π y : M, TangentSpace I y}
    (h1 : CMDiff ∞ (T% X₁)) (h1' : CMDiff ∞ (T% X₁'))
    (h2 : CMDiff ∞ (T% X₂)) (h2' : CMDiff ∞ (T% X₂'))
    (h3 : CMDiff ∞ (T% X₃)) (h3' : CMDiff ∞ (T% X₃'))
    (h4 : CMDiff ∞ (T% X₄)) (h4' : CMDiff ∞ (T% X₄'))
    (e1 : X₁ x = X₁' x) (e2 : X₂ x = X₂' x) (e3 : X₃ x = X₃' x) (e4 : X₄ x = X₄' x) :
    covDeriv04Aux g D X₁ X₂ X₃ X₄ x = covDeriv04Aux g D X₁' X₂' X₃' X₄' x := by
  have hR1 := rot04_diff hD; have hR2 := rot04_diff hR1; have hR3 := rot04_diff hR2
  calc covDeriv04Aux g D X₁ X₂ X₃ X₄ x
      = covDeriv04Aux g D X₁' X₂ X₃ X₄ x := covDeriv04Aux_congr_first g hD h1 h1' h2 h3 h4 e1
    _ = covDeriv04Aux g (rot04 D) X₂ X₃ X₄ X₁' x := (covDeriv04Aux_rot g D X₁' X₂ X₃ X₄ x).symm
    _ = covDeriv04Aux g (rot04 D) X₂' X₃ X₄ X₁' x :=
        covDeriv04Aux_congr_first g hR1 h2 h2' h3 h4 h1' e2
    _ = covDeriv04Aux g (rot04 (rot04 D)) X₃ X₄ X₁' X₂' x :=
        (covDeriv04Aux_rot g (rot04 D) X₂' X₃ X₄ X₁' x).symm
    _ = covDeriv04Aux g (rot04 (rot04 D)) X₃' X₄ X₁' X₂' x :=
        covDeriv04Aux_congr_first g hR2 h3 h3' h4 h1' h2' e3
    _ = covDeriv04Aux g (rot04 (rot04 (rot04 D))) X₄ X₁' X₂' X₃' x :=
        (covDeriv04Aux_rot g (rot04 (rot04 D)) X₃' X₄ X₁' X₂' x).symm
    _ = covDeriv04Aux g (rot04 (rot04 (rot04 D))) X₄' X₁' X₂' X₃' x :=
        covDeriv04Aux_congr_first g hR3 h4 h4' h1' h2' h3' e4
    _ = covDeriv04Aux g D X₁' X₂' X₃' X₄' x := by
        rw [covDeriv04Aux_rot, covDeriv04Aux_rot, covDeriv04Aux_rot]

private def covDeriv04Val (D : (x : M) → Tensor04 (TangentSpace I x))
    (x : M) (v x₁ x₂ x₃ x₄ : TangentSpace I x) : ℝ :=
  covDeriv04Aux g D
    (Classical.choose (exists_contMDiff_section_eq I E ∞ x₁))
    (Classical.choose (exists_contMDiff_section_eq I E ∞ x₂))
    (Classical.choose (exists_contMDiff_section_eq I E ∞ x₃))
    (Classical.choose (exists_contMDiff_section_eq I E ∞ x₄)) x v

private theorem covDeriv04Val_eq {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {X₁ X₂ X₃ X₄ : Π y : M, TangentSpace I y}
    (h1 : CMDiff ∞ (T% X₁)) (h2 : CMDiff ∞ (T% X₂))
    (h3 : CMDiff ∞ (T% X₃)) (h4 : CMDiff ∞ (T% X₄)) (v : TangentSpace I x) :
    covDeriv04Val g D x v (X₁ x) (X₂ x) (X₃ x) (X₄ x) = covDeriv04Aux g D X₁ X₂ X₃ X₄ x v :=
  congrFun (covDeriv04Aux_congr g hD
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₁ x))).1 h1
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₂ x))).1 h2
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₃ x))).1 h3
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₄ x))).1 h4
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₁ x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₂ x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₃ x))).2
    (Classical.choose_spec (exists_contMDiff_section_eq I E ∞ (X₄ x))).2) v

private theorem covDeriv04Val_add1 {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    (v a₁ a₂ b c d : TangentSpace I x) :
    covDeriv04Val g D x v (a₁ + a₂) b c d =
      covDeriv04Val g D x v a₁ b c d + covDeriv04Val g D x v a₂ b c d := by
  obtain ⟨A₁, hA₁, rfl⟩ := exists_contMDiff_section_eq I E ∞ a₁
  obtain ⟨A₂, hA₂, rfl⟩ := exists_contMDiff_section_eq I E ∞ a₂
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨F, hF, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have h := covDeriv04Val_eq g hD (hA₁.add_section hA₂) hB hC hF v
  rw [Pi.add_apply] at h
  rw [h, covDeriv04Val_eq g hD hA₁ hB hC hF v, covDeriv04Val_eq g hD hA₂ hB hC hF v]
  exact congrFun (covDeriv04Aux_add_slot g hD hA₁ hA₂ hB hC hF) v

private theorem covDeriv04Val_smul1 {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    (v : TangentSpace I x) (r : ℝ) (a b c d : TangentSpace I x) :
    covDeriv04Val g D x v (r • a) b c d = r * covDeriv04Val g D x v a b c d := by
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨F, hF, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  have h := covDeriv04Val_eq g hD ((contMDiff_const (c := r)).smul_section hA) hB hC hF v
  rw [Pi.smul_apply'] at h
  rw [h, covDeriv04Val_eq g hD hA hB hC hF v]
  exact congrFun (covDeriv04Aux_smul_slot g hD (contMDiff_const (c := r)) hA hB hC hF) v

private theorem covDeriv04Val_rot {D : (x : M) → Tensor04 (TangentSpace I x)} {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    (v a b c d : TangentSpace I x) :
    covDeriv04Val g (rot04 D) x v b c d a = covDeriv04Val g D x v a b c d := by
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  obtain ⟨F, hF, rfl⟩ := exists_contMDiff_section_eq I E ∞ d
  rw [covDeriv04Val_eq g (rot04_diff hD) hB hC hF hA v, covDeriv04Val_eq g hD hA hB hC hF v]
  exact congrFun (covDeriv04Aux_rot g D A B C F x) v

/-- Covariant derivative `∇D` of a `(0, 4)`-tensor field `D` at `x`, sending
`(v, x₁, x₂, x₃, x₄)` to `(∇_v D)(x₁, x₂, x₃, x₄)`. -/
def covDeriv04 (D : (x : M) → Tensor04 (TangentSpace I x)) (x : M) :
    TangentSpace I x →ₗ[ℝ] Tensor04 (TangentSpace I x) := by
  classical
  exact if hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x then
    have hR1 := rot04_diff hD; have hR2 := rot04_diff hR1; have hR3 := rot04_diff hR2
    { toFun := fun v ↦ mkTensor04 (covDeriv04Val g D x v)
        (fun a₁ a₂ b c d ↦ covDeriv04Val_add1 g hD v a₁ a₂ b c d)
        (fun r a b c d ↦ covDeriv04Val_smul1 g hD v r a b c d)
        (fun a b₁ b₂ c d ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hD]
          exact covDeriv04Val_add1 g hR1 v b₁ b₂ c d a)
        (fun r a b c d ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hD]
          exact covDeriv04Val_smul1 g hR1 v r b c d a)
        (fun a b c₁ c₂ d ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1]
          exact covDeriv04Val_add1 g hR2 v c₁ c₂ d a b)
        (fun r a b c d ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1]
          exact covDeriv04Val_smul1 g hR2 v r c d a b)
        (fun a b c d₁ d₂ ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1, ← covDeriv04Val_rot g hR2,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1, ← covDeriv04Val_rot g hR2,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1, ← covDeriv04Val_rot g hR2]
          exact covDeriv04Val_add1 g hR3 v d₁ d₂ a b c)
        (fun r a b c d ↦ by
          rw [← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1, ← covDeriv04Val_rot g hR2,
            ← covDeriv04Val_rot g hD, ← covDeriv04Val_rot g hR1, ← covDeriv04Val_rot g hR2]
          exact covDeriv04Val_smul1 g hR3 v r d a b c)
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
        LinearMap.ext₂ fun c d ↦ by
          simp only [mkTensor04, LinearMap.mk₂_apply, LinearMap.add_apply,
            covDeriv04Val, covDeriv04Aux, map_add]; ring
      map_smul' := fun r v ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
        LinearMap.ext₂ fun c d ↦ by
          simp only [mkTensor04, LinearMap.mk₂_apply, LinearMap.smul_apply, RingHom.id_apply,
            smul_eq_mul, covDeriv04Val, covDeriv04Aux, map_smul]; ring }
  else 0

theorem covDeriv04_apply (D : (x : M) → Tensor04 (TangentSpace I x)) {x : M}
    (hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ D y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x)
    {X₁ X₂ X₃ X₄ : Π y : M, TangentSpace I y}
    (h1 : CMDiff ∞ (T% X₁)) (h2 : CMDiff ∞ (T% X₂))
    (h3 : CMDiff ∞ (T% X₃)) (h4 : CMDiff ∞ (T% X₄)) (v : TangentSpace I x) :
    covDeriv04 g D x v (X₁ x) (X₂ x) (X₃ x) (X₄ x) =
      mvfderiv I (fun y ↦ D y (X₁ y) (X₂ y) (X₃ y) (X₄ y)) x v -
        D x (g.leviCivitaConnection X₁ x v) (X₂ x) (X₃ x) (X₄ x) -
        D x (X₁ x) (g.leviCivitaConnection X₂ x v) (X₃ x) (X₄ x) -
        D x (X₁ x) (X₂ x) (g.leviCivitaConnection X₃ x v) (X₄ x) -
        D x (X₁ x) (X₂ x) (X₃ x) (g.leviCivitaConnection X₄ x v) := by
  classical
  simp only [covDeriv04, dite_eq_left hD, LinearMap.coe_mk, AddHom.coe_mk, mkTensor04,
    LinearMap.mk₂_apply]
  exact covDeriv04Val_eq g hD h1 h2 h3 h4 v

/-- The covariant derivative of the `(0, 4)` Riemann–Christoffel curvature tensor coincides with
the negative metric-lowered covariant derivative of the `(1, 3)` Levi-Civita curvature tensor. -/
theorem covDeriv04_riemannTensor04 (x : M) (v x₁ x₂ x₃ x₄ : TangentSpace I x) :
    covDeriv04 g (riemannTensor04 g) x v x₁ x₂ x₃ x₄ =
      -g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x v x₁ x₂ x₃)
        x₄ := by
  have hD : ∀ ⦃Y₁ Y₂ Y₃ Y₄ : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y₁) → CMDiff ∞ (T% Y₂) → CMDiff ∞ (T% Y₃) → CMDiff ∞ (T% Y₄) →
      MDiffAt (fun y ↦ riemannTensor04 g y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) x := by
    intro Y₁ Y₂ Y₃ Y₄ h1 h2 h3 h4
    have hfun : (fun y ↦ riemannTensor04 g y (Y₁ y) (Y₂ y) (Y₃ y) (Y₄ y)) =
        fun y ↦ -(g y (g.leviCivitaConnection.curvatureOperator Y₁ Y₂ Y₃ y) (Y₄ y)) :=
      funext fun y ↦ by
        simp only [riemannTensor04_apply, riemannOp_apply, map_neg, neg_apply,
          g.leviCivitaConnection.curvatureTensor_apply y h1 h2 h3]
    rw [hfun]
    have hcurv : MDiffAt (T% (g.leviCivitaConnection.curvatureOperator Y₁ Y₂ Y₃)) x :=
      (contMDiff_curvatureOperator g.leviCivitaConnection h1 h2 h3).mdifferentiable (by simp) x
    exact (g.mdifferentiableAt_apply hcurv (h4.mdifferentiable (by simp) x)).neg
  obtain ⟨X₁, h1, rfl⟩ := exists_contMDiff_section_eq I E ∞ x₁
  obtain ⟨X₂, h2, rfl⟩ := exists_contMDiff_section_eq I E ∞ x₂
  obtain ⟨X₃, h3, rfl⟩ := exists_contMDiff_section_eq I E ∞ x₃
  obtain ⟨X₄, h4, rfl⟩ := exists_contMDiff_section_eq I E ∞ x₄
  rw [covDeriv04_apply g (riemannTensor04 g) hD h1 h2 h3 h4 v,
    g.leviCivitaConnection.derivCurvatureTensor_apply g.leviCivitaConnection x v h1 h2 h3]
  have hcurv : MDiffAt (T% (g.leviCivitaConnection.curvatureOperator X₁ X₂ X₃)) x :=
    (contMDiff_curvatureOperator g.leviCivitaConnection h1 h2 h3).mdifferentiable (by simp) x
  have hfun : (fun y ↦ riemannTensor04 g y (X₁ y) (X₂ y) (X₃ y) (X₄ y)) =
      fun y ↦ -(g y (g.leviCivitaConnection.curvatureOperator X₁ X₂ X₃ y) (X₄ y)) :=
    funext fun y ↦ by
      simp only [riemannTensor04_apply, riemannOp_apply, map_neg, neg_apply,
        g.leviCivitaConnection.curvatureTensor_apply y h1 h2 h3]
  rw [hfun, mvfderiv_fun_neg, neg_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      hcurv (h4.mdifferentiable (by simp) x) v]
  simp only [riemannTensor04_apply, riemannOp_apply, map_sub, map_neg, sub_apply, neg_apply,
    g.leviCivitaConnection.curvatureTensor_apply x h1 h2 h3]
  ring

/-- Second Bianchi identity for the `(0, 4)` Riemann–Christoffel curvature tensor:
`(∇_{x₁} R)(x₂, x₃, u, w) + (∇_{x₂} R)(x₃, x₁, u, w) + (∇_{x₃} R)(x₁, x₂, u, w) = 0`. -/
theorem covDeriv04_riemannTensor04_cyclic (x : M) (x₁ x₂ x₃ u w : TangentSpace I x) :
    covDeriv04 g (riemannTensor04 g) x x₁ x₂ x₃ u w +
      covDeriv04 g (riemannTensor04 g) x x₂ x₃ x₁ u w +
      covDeriv04 g (riemannTensor04 g) x x₃ x₁ x₂ u w = 0 := by
  have h := g.leviCivitaConnection.derivCurvatureTensor_cyclic_eq_zero g.leviCivitaConnection
    g.isLeviCivitaConnection_leviCivitaConnection.torsion x x₁ x₂ x₃
  have hg := congrArg (fun L ↦ -(g x (L u) w)) h
  simp only [LinearMap.add_apply, LinearMap.zero_apply, map_add, map_zero, add_apply, zero_apply,
    neg_zero] at hg
  simp only [covDeriv04_riemannTensor04]
  linarith

/-- Basis-free divergence `(div D)(x₁, x₂, x₃)` of a `(0, 4)`-tensor field `D`, contracting the
covariant-differentiation slot against the fourth tensor slot via `g`. -/
def divTensor04 (D : (x : M) → Tensor04 (TangentSpace I x)) (x : M)
    (x₁ x₂ x₃ : TangentSpace I x) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x)
    (LinearMap.mk₂ ℝ (fun u w ↦ covDeriv04 g D x u x₁ x₂ x₃ w)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))

theorem divTensor04_def (D : (x : M) → Tensor04 (TangentSpace I x)) (x : M)
    (x₁ x₂ x₃ : TangentSpace I x) :
    divTensor04 g D x x₁ x₂ x₃ =
      (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ covDeriv04 g D x u x₁ x₂ x₃ w)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) := by rfl

theorem divTensor04_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : (x : M) → Tensor04 (TangentSpace I x)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (x₁ x₂ x₃ : TangentSpace I x) :
    divTensor04 g D x x₁ x₂ x₃ =
      ∑ i, covDeriv04 g D x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)
        x₁ x₂ x₃ (b i) :=
  LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (g x).toBilinForm (g.nondegenerate x) _ b

end ManifoldCurvature

end Papers.arxiv_1703_10734
