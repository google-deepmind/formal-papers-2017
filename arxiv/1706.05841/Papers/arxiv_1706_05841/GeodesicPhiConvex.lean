module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Absos
Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, "Some results on \varphi-convex functions and
geodesic \varphi-convex functions", arXiv:1706.05841 (v1), https://arxiv.org/abs/1706.05841.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1706_05841.PhiConvexBasic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization

/-!
# Geodesic $\varphi$-Convex and $\varphi$-Preinvex Functions on Riemannian Manifolds

This module defines totally convex subsets, geodesically convex functions, geodesic $\varphi$-convex
functions, geodesic invex sets, and geodesic $\varphi$-preinvex functions on genuine Riemannian
manifolds using TauCeti's canonical `TauCeti.Manifold.IsGeodesicCurveOn` Levi-Civita geodesic API,
and proves the core structural properties from Section 2 and Section 4 of Shaikh, Iqbal, and Mondal
(`arXiv:1706.05841v1`).

## Main declarations

* `Papers.arxiv_1706_05841.IsTotallyConvex`: a nonempty subset $A \subseteq M$ containing every
  Levi-Civita geodesic segment $\gamma : [0, 1] \to M$ with endpoints in $A$ (Definition 2.6).
* `Papers.arxiv_1706_05841.GeodesicConvexOn`,
  `Papers.arxiv_1706_05841.StrictGeodesicConvexOn`: geodesically convex and strictly geodesically
  convex functions on $A$ (Definition 2.7).
* `Papers.arxiv_1706_05841.GeodesicPhiConvexOn`,
  `Papers.arxiv_1706_05841.StrictGeodesicPhiConvexOn`: geodesic $\varphi$-convex and strictly
  geodesic $\varphi$-convex functions on $A$ (Definition 2.8).
* `Papers.arxiv_1706_05841.IsGeodesicInvexSet`,
  `Papers.arxiv_1706_05841.GeodesicEtaPreinvexOn`,
  `Papers.arxiv_1706_05841.GeodesicPhiPreinvexOn`: geodesic invex sets with respect to $\eta$,
  geodesic $\eta$-preinvex functions, and geodesic $\varphi$-preinvex functions
  (Definitions 2.9–2.11).
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iff_comp_phiConvexOn`: characterization along
  geodesics (Theorem 4.1).
* `Papers.arxiv_1706_05841.GeodesicConvexOn.comp_phiConvexOn`,
  `Papers.arxiv_1706_05841.GeodesicConvexOn.comp_strictPhiConvexOn`: composition with a
  non-decreasing (strictly) $\varphi$-convex function (Theorem 4.2 and Remark).
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_sum`: nonnegative linear combinations for
  nonnegatively linear $\varphi$ (Theorem 4.3).
* `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.mvfderiv_le`,
  `Papers.arxiv_1706_05841.StrictGeodesicPhiConvexOn.mvfderiv_ne_of_antisymmetric`: differential
  characterization (Section 2 Remark, forward direction) and strict antisymmetric differential
  separation (Theorem 4.11).
* `Papers.arxiv_1706_05841.GeodesicPhiPreinvexOn.comp_gPreinvexOn`: composition of a geodesic
  $\varphi$-preinvex function with a non-decreasing $G$-preinvex function (Theorem 4.12).

## Source correspondence

* Section 2, Definition 2.6: `Papers.arxiv_1706_05841.IsTotallyConvex`.
* Section 2, Definition 2.7: `Papers.arxiv_1706_05841.GeodesicConvexOn`,
  `Papers.arxiv_1706_05841.StrictGeodesicConvexOn`.
* Section 2, Definition 2.8: `Papers.arxiv_1706_05841.GeodesicPhiConvexOn`,
  `Papers.arxiv_1706_05841.StrictGeodesicPhiConvexOn`.
* Section 2, Remark (after Definition 2.8):
  `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.mvfderiv_le`.
* Section 2, Definitions 2.9–2.11: `Papers.arxiv_1706_05841.IsGeodesicInvexSet`,
  `Papers.arxiv_1706_05841.GeodesicEtaPreinvexOn`,
  `Papers.arxiv_1706_05841.GeodesicPhiPreinvexOn`.
* Section 4, Theorem 4.1: `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iff_comp_phiConvexOn`.
* Section 4, Theorem 4.2 and Remark:
  `Papers.arxiv_1706_05841.GeodesicConvexOn.comp_phiConvexOn`,
  `Papers.arxiv_1706_05841.GeodesicConvexOn.comp_strictPhiConvexOn`.
* Section 4, Theorem 4.3: `Papers.arxiv_1706_05841.geodesicPhiConvexOn_sum`.
* Section 4, Theorem 4.11:
  `Papers.arxiv_1706_05841.StrictGeodesicPhiConvexOn.mvfderiv_ne_of_antisymmetric`,
  `Papers.arxiv_1706_05841.mvfderiv_ne_of_strict_mvfderiv_lt_of_antisymmetric`.
* Section 4, Theorem 4.12: `Papers.arxiv_1706_05841.GeodesicPhiPreinvexOn.comp_gPreinvexOn`.

## Formalization notes

* Section 2 Remark (after Definition 2.8): the converse direction
  ($df_x(\dot\alpha_{xy}(0)) \le \varphi(f(y), f(x))$ implies geodesic $\varphi$-convexity) does
  not hold for general bifunctions $\varphi$, even on $\mathbb{R}$; a counterexample is proved in
  `Papers/arxiv_1706_05841/ErrataWitnesses.lean`. The valid forward implication is proved here.
* Section 4, Theorem 4.2 Remark: strict $\varphi$-convexity of $g$ requires $f(x) \ne f(y)$ for
  distinct endpoints (for constant $f$, $g \circ f$ is constant); we state the exact repaired
  hypothesis in `comp_strictPhiConvexOn` and include a counterexample for constant $f$ in
  `ErrataWitnesses.lean`.
* Section 4, Theorem 4.11: although the paper's proof cites the strict differential inequality from
  Section 2, Theorem 4.11 itself holds unconditionally for any differentiable strictly geodesic
  $\varphi$-convex function with antisymmetric $\varphi$ (passing to $t \to 1^-$ along $\gamma$ and
  its reversal forces $\varphi(f(\gamma(1)), f(\gamma(0))) = f(\gamma(1)) - f(\gamma(0))$, making
  $f \circ \gamma$ strictly convex on $[0, 1]$ with strictly increasing end slopes). Both the
  unconditional theorem `StrictGeodesicPhiConvexOn.mvfderiv_ne_of_antisymmetric` and the direct
  differential version are proved here.
* Section 4, Theorem 4.12: the statement writes `f : S → ℝ` geodesic $\varphi$-convex and concludes
  `g ∘ f : I → ℝ` is geodesic $\psi$-convex, whereas the proof and domain typing refer to
  `f : S → ℝ` geodesic $\varphi$-preinvex and `g ∘ f : S → ℝ` geodesic $\psi$-preinvex with respect
  to $\eta$ and $\psi$ (with $g$ $G$-preinvex with respect to $\varphi$ and $\psi$).
-/

@[expose] public section

namespace Papers.arxiv_1706_05841

open Bundle Convex Filter Manifold Set TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-! ### Totally convex sets and geodesic convexity definitions -/

variable (I) in
/-- A subset `A ⊆ M` of a Riemannian manifold is *totally convex* (in the sense of Udrişte) if it
is nonempty and contains every Levi-Civita geodesic segment `γ : [0, 1] → M` whose endpoints
`γ 0, γ 1` lie in `A`. -/
def IsTotallyConvex (A : Set M) : Prop :=
  A.Nonempty ∧
    ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → MapsTo γ (Icc (0 : ℝ) 1) A

/-- Definitional unfolding of `IsTotallyConvex`. -/
theorem isTotallyConvex_def (A : Set M) :
    IsTotallyConvex I A =
      (A.Nonempty ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → MapsTo γ (Icc (0 : ℝ) 1) A) := rfl

@[simp, grind =]
theorem isTotallyConvex_iff (A : Set M) :
    IsTotallyConvex I A ↔
      A.Nonempty ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → MapsTo γ (Icc (0 : ℝ) 1) A :=
  Iff.rfl

/-- The whole manifold `Set.univ` is totally convex whenever `M` is nonempty. -/
theorem isTotallyConvex_univ [Nonempty M] : IsTotallyConvex I (univ : Set M) :=
  ⟨univ_nonempty, fun _ _ _ _ _ _ ↦ mem_univ _⟩

variable (I) in
/-- A function `f : M → ℝ` on a totally convex set `A ⊆ M` is *geodesically convex* (in the
sense of Udrişte) if `f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1)` along every Levi-Civita geodesic
segment `γ : [0, 1] → M` with endpoints in `A`. -/
def GeodesicConvexOn (A : Set M) (f : M → ℝ) : Prop :=
  IsTotallyConvex I A ∧
    ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1)

/-- Definitional unfolding of `GeodesicConvexOn`. -/
theorem geodesicConvexOn_def (A : Set M) (f : M → ℝ) :
    GeodesicConvexOn I A f =
      (IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
            f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1)) := rfl

@[simp, grind =]
theorem geodesicConvexOn_iff (A : Set M) (f : M → ℝ) :
    GeodesicConvexOn I A f ↔
      IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
            f (γ t) ≤ (1 - t) * f (γ 0) + t * f (γ 1) :=
  Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` on a totally convex set `A ⊆ M` is *strictly geodesically convex* if
`f (γ t) < (1 - t) * f (γ 0) + t * f (γ 1)` for every geodesic segment `γ : [0, 1] → M` with
distinct endpoints `γ 0 ≠ γ 1` in `A` and every `t ∈ (0, 1)`. -/
def StrictGeodesicConvexOn (A : Set M) (f : M → ℝ) : Prop :=
  IsTotallyConvex I A ∧
    ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (γ t) < (1 - t) * f (γ 0) + t * f (γ 1)

/-- Definitional unfolding of `StrictGeodesicConvexOn`. -/
theorem strictGeodesicConvexOn_def (A : Set M) (f : M → ℝ) :
    StrictGeodesicConvexOn I A f =
      (IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
            f (γ t) < (1 - t) * f (γ 0) + t * f (γ 1)) := rfl

@[simp, grind =]
theorem strictGeodesicConvexOn_iff (A : Set M) (f : M → ℝ) :
    StrictGeodesicConvexOn I A f ↔
      IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
            f (γ t) < (1 - t) * f (γ 0) + t * f (γ 1) :=
  Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` on a totally convex set `A ⊆ M` is *geodesic $\varphi$-convex* if
`f (γ t) ≤ f (γ 0) + t * φ (f (γ 1)) (f (γ 0))` along every Levi-Civita geodesic segment
`γ : [0, 1] → M` with endpoints in `A` and every `t ∈ [0, 1]`. -/
def GeodesicPhiConvexOn (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) : Prop :=
  IsTotallyConvex I A ∧
    ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f (γ t) ≤ f (γ 0) + t * φ (f (γ 1)) (f (γ 0))

/-- Definitional unfolding of `GeodesicPhiConvexOn`. -/
theorem geodesicPhiConvexOn_def (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) :
    GeodesicPhiConvexOn I φ A f =
      (IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
            f (γ t) ≤ f (γ 0) + t * φ (f (γ 1)) (f (γ 0))) := rfl

@[simp, grind =]
theorem geodesicPhiConvexOn_iff (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) :
    GeodesicPhiConvexOn I φ A f ↔
      IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
            f (γ t) ≤ f (γ 0) + t * φ (f (γ 1)) (f (γ 0)) :=
  Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` on a totally convex set `A ⊆ M` is *strictly geodesic $\varphi$-convex*
if `f (γ t) < f (γ 0) + t * φ (f (γ 1)) (f (γ 0))` along every geodesic segment `γ : [0, 1] → M`
with distinct endpoints `γ 0 ≠ γ 1` in `A` and `t ∈ (0, 1)`. -/
def StrictGeodesicPhiConvexOn (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) : Prop :=
  IsTotallyConvex I A ∧
    ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
      γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
        f (γ t) < f (γ 0) + t * φ (f (γ 1)) (f (γ 0))

/-- Definitional unfolding of `StrictGeodesicPhiConvexOn`. -/
theorem strictGeodesicPhiConvexOn_def (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) :
    StrictGeodesicPhiConvexOn I φ A f =
      (IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
            f (γ t) < f (γ 0) + t * φ (f (γ 1)) (f (γ 0))) := rfl

@[simp, grind =]
theorem strictGeodesicPhiConvexOn_iff (φ : ℝ → ℝ → ℝ) (A : Set M) (f : M → ℝ) :
    StrictGeodesicPhiConvexOn I φ A f ↔
      IsTotallyConvex I A ∧
        ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
          γ 0 ∈ A → γ 1 ∈ A → γ 0 ≠ γ 1 → ∀ ⦃t : ℝ⦄, t ∈ Ioo (0 : ℝ) 1 →
            f (γ t) < f (γ 0) + t * φ (f (γ 1)) (f (γ 0)) :=
  Iff.rfl

/-- For `φ(x, y) = x - y`, geodesic $\varphi$-convexity coincides with geodesic convexity. -/
theorem geodesicPhiConvexOn_sub_iff {A : Set M} {f : M → ℝ} :
    GeodesicPhiConvexOn I (fun x y ↦ x - y) A f ↔ GeodesicConvexOn I A f := by
  constructor
  · rintro ⟨hA, hf⟩
    refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
    have h := hf hγ h0 h1 ht
    linarith
  · rintro ⟨hA, hf⟩
    refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
    have h := hf hγ h0 h1 ht
    linarith

/-! ### Differential inequality and strict endpoint separation -/

/-- Directional derivative bound for a geodesic $\varphi$-convex function: if `f : M → ℝ` is
geodesic $\varphi$-convex on `A` and manifold-differentiable at `γ 0`, then for any geodesic
segment `γ : [0, 1] → M` with endpoints in `A`, `df_{γ 0} (γ'(0)) ≤ φ (f (γ 1)) (f (γ 0))`. -/
theorem GeodesicPhiConvexOn.mvfderiv_le {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hf : GeodesicPhiConvexOn I φ A f) {γ : ℝ → M}
    (hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1)) (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A)
    (hdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ 0)) :
    mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0) ≤ φ (f (γ 1)) (f (γ 0)) := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hvel : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc (0 : ℝ) 1) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0)) :=
    hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableOn 0 h0_mem)
  have hcomp : HasDerivWithinAt (f ∘ γ)
      (mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0)) (Icc (0 : ℝ) 1) 0 :=
    hasDerivWithinAt_comp_curve hdiff hvel
  have hslope : Tendsto (slope (f ∘ γ) 0)
      (𝓝[Icc (0 : ℝ) 1 \ {0}] 0)
      (𝓝 (mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0))) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hcomp
  have hsub : 𝓝[Ioo (0 : ℝ) 1] 0 ≤ 𝓝[Icc (0 : ℝ) 1 \ {0}] 0 :=
    nhdsWithin_mono 0 fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩
  have htend : Tendsto (slope (f ∘ γ) 0) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0))) :=
    hslope.mono_left hsub
  have hneBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩)
  have hle : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, slope (f ∘ γ) 0 t ≤ φ (f (γ 1)) (f (γ 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero]
    have h := hf.2 hγ h0 h1 ⟨ht.1.le, ht.2.le⟩
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  exact le_of_tendsto htend hle

/-- Reversing a geodesic segment `γ : [0, 1] → M` via `t ↦ γ (1 - t)` produces a geodesic segment
on `[0, 1]`. -/
theorem isGeodesicCurveOn_reverse {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1)) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ γ (1 - t)) (Icc (0 : ℝ) 1) := by
  have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp := hγ.comp_affine (-1) 1 (uniqueDiffOn_Icc zero_lt_one) hmaps
  exact hcomp.congr fun t _ ↦ by
    simp only [Function.comp_apply]
    congr 1
    ring

/-- Differential of `f` along the initial velocity of the reversed geodesic `t ↦ γ (1 - t)` at `0`
equals the negative of the differential of `f` along `γ'(1)`. -/
theorem mvfderiv_reverse_zero {f : M → ℝ} {γ : ℝ → M}
    (hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1)) :
    mvfderiv I f (γ (1 - 0)) (curveVelocityWithin I (fun t : ℝ ↦ γ (1 - t)) (Icc (0 : ℝ) 1) 0) =
      -(mvfderiv I f (γ 1) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 1)) := by
  set τ : ℝ → ℝ := fun t ↦ 1 - t
  have hmaps : MapsTo τ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hderiv : HasDerivWithinAt τ (-1 : ℝ) (Icc (0 : ℝ) 1) 0 := by
    have h0 : HasDerivAt τ (0 - 1 : ℝ) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ))
    simpa only [zero_sub] using h0.hasDerivWithinAt
  have hτ0 : τ 0 = 1 := sub_zero 1
  have hdiff1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc (0 : ℝ) 1) (τ 0) := by
    rw [hτ0]
    exact hγ.mdifferentiableOn 1 ⟨zero_le_one, le_rfl⟩
  have hvel := curveVelocityWithin_comp (I := I) hderiv hmaps hdiff1
    (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  change mvfderiv I f (γ (τ 0)) (curveVelocityWithin I (γ ∘ τ) (Icc (0 : ℝ) 1) 0) = _
  rw [hvel, neg_one_smul, map_neg, hτ0]

/-- Endpoint differential separation from the strict directional differential inequality: if
`f : M → ℝ` satisfies `df_{γ 0} (γ'(0)) < φ (f (γ 1)) (f (γ 0))` along every geodesic segment
`γ : [0, 1] → M` with distinct endpoints in `A`, and `φ` is antisymmetric (`φ x y = -φ y x`),
then for any geodesic segment `γ : [0, 1] → M` with distinct endpoints `γ 0 ≠ γ 1` in `A`,
`df_{γ 0} (γ'(0)) ≠ df_{γ 1} (γ'(1))`. -/
theorem mvfderiv_ne_of_strict_mvfderiv_lt_of_antisymmetric
    {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hφ : IsAntisymmetricBifunction φ)
    (hstrict : ∀ ⦃δ : ℝ → M⦄, IsGeodesicCurveOn I δ (Icc (0 : ℝ) 1) →
      δ 0 ∈ A → δ 1 ∈ A → δ 0 ≠ δ 1 →
      mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0) < φ (f (δ 1)) (f (δ 0)))
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1))
    (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A) (hne : γ 0 ≠ γ 1) :
    mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0) ≠
      mvfderiv I f (γ 1) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 1) := by
  have hfwd := hstrict hγ h0 h1 hne
  have hrev_geo : IsGeodesicCurveOn I (fun t : ℝ ↦ γ (1 - t)) (Icc (0 : ℝ) 1) :=
    isGeodesicCurveOn_reverse hγ
  have hrev := hstrict hrev_geo (by simpa using h1) (by simpa using h0) (by simpa using hne.symm)
  rw [mvfderiv_reverse_zero hγ] at hrev
  simp only [sub_self, sub_zero] at hrev
  have hanti : φ (f (γ 0)) (f (γ 1)) = -φ (f (γ 1)) (f (γ 0)) := hφ (f (γ 0)) (f (γ 1))
  intro heq
  linarith

/-- Helper: for any geodesic segment `δ : [0, 1] → M` with distinct endpoints `δ 0 ≠ δ 1` in `A`,
if `f` is strictly geodesic `φ`-convex on `A` with antisymmetric `φ` and `f` is differentiable at
`δ 0` and `δ 1`, then `φ (f (δ 1)) (f (δ 0)) = f (δ 1) - f (δ 0)` and
`df_{δ 0} (δ'(0)) ≤ f (δ 1) - f (δ 0)`. -/
private theorem StrictGeodesicPhiConvexOn.phi_eq_sub_and_mvfderiv_le
    {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hf : StrictGeodesicPhiConvexOn I φ A f) (hφ : IsAntisymmetricBifunction φ)
    {δ : ℝ → M} (hδ : IsGeodesicCurveOn I δ (Icc (0 : ℝ) 1))
    (h0 : δ 0 ∈ A) (h1 : δ 1 ∈ A) (hne : δ 0 ≠ δ 1)
    (hd0 : MDifferentiableAt I 𝓘(ℝ, ℝ) f (δ 0))
    (hd1 : MDifferentiableAt I 𝓘(ℝ, ℝ) f (δ 1)) :
    φ (f (δ 1)) (f (δ 0)) = f (δ 1) - f (δ 0) ∧
      mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0) ≤ f (δ 1) - f (δ 0) := by
  have hneBot1 : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hneBot0 : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hcont1 : ContinuousWithinAt (f ∘ δ) (Icc (0 : ℝ) 1) 1 :=
    hd1.continuousAt.comp_continuousWithinAt (hδ.continuousOn 1 ⟨zero_le_one, le_rfl⟩)
  have hcont0 : ContinuousWithinAt (f ∘ δ) (Icc (0 : ℝ) 1) 0 :=
    hd0.continuousAt.comp_continuousWithinAt (hδ.continuousOn 0 ⟨le_rfl, zero_le_one⟩)
  have hlim1 : f (δ 1) ≤ f (δ 0) + φ (f (δ 1)) (f (δ 0)) := by
    have ht1 : Tendsto (f ∘ δ) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (f (δ 1))) :=
      hcont1.mono Ioo_subset_Icc_self
    have hrhs1 : Tendsto (fun t : ℝ ↦ f (δ 0) + t * φ (f (δ 1)) (f (δ 0)))
        (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (f (δ 0) + 1 * φ (f (δ 1)) (f (δ 0)))) :=
      tendsto_const_nhds.add
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds)
    have hle : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ),
        (f ∘ δ) t ≤ f (δ 0) + t * φ (f (δ 1)) (f (δ 0)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hf.2 hδ h0 h1 hne ht).le
    simpa only [one_mul] using le_of_tendsto_of_tendsto ht1 hrhs1 hle
  have hrev_geo : IsGeodesicCurveOn I (fun t : ℝ ↦ δ (1 - t)) (Icc (0 : ℝ) 1) :=
    isGeodesicCurveOn_reverse hδ
  have hlim0 : f (δ 0) ≤ f (δ 1) + φ (f (δ 0)) (f (δ 1)) := by
    have ht0 : Tendsto (fun t : ℝ ↦ f (δ (1 - t))) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (f (δ 0))) := by
      have hsub_tend : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[Ioo (0 : ℝ) 1] 1)
          (𝓝[Icc (0 : ℝ) 1] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have h : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
            ((continuous_const (y := (1 : ℝ))).sub continuous_id).tendsto 1
          rw [sub_self] at h
          exact tendsto_nhdsWithin_of_tendsto_nhds h
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact hcont0.tendsto.comp hsub_tend
    have hrhs0 : Tendsto (fun t : ℝ ↦ f (δ 1) + t * φ (f (δ 0)) (f (δ 1)))
        (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (f (δ 1) + 1 * φ (f (δ 0)) (f (δ 1)))) :=
      tendsto_const_nhds.add
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds)
    have hle : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (1 : ℝ),
        f (δ (1 - t)) ≤ f (δ 1) + t * φ (f (δ 0)) (f (δ 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h :=
        (hf.2 hrev_geo (by simpa using h1) (by simpa using h0) (by simpa using hne.symm) ht).le
      simpa only [sub_zero, sub_self] using h
    simpa only [one_mul] using le_of_tendsto_of_tendsto ht0 hrhs0 hle
  have hφ_eq : φ (f (δ 1)) (f (δ 0)) = f (δ 1) - f (δ 0) := by
    linarith [hφ (f (δ 0)) (f (δ 1))]
  refine ⟨hφ_eq, ?_⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hvel : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I δ (Icc (0 : ℝ) 1) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0)) :=
    hasMFDerivWithinAt_curveVelocityWithin (hδ.mdifferentiableOn 0 h0_mem)
  have hcomp : HasDerivWithinAt (f ∘ δ)
      (mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0)) (Icc (0 : ℝ) 1) 0 :=
    hasDerivWithinAt_comp_curve hd0 hvel
  have hslope : Tendsto (slope (f ∘ δ) 0) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0))) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 fun t ht ↦ ⟨⟨ht.1.le, ht.2.le⟩, ht.1.ne'⟩)
  have hle : ∀ᶠ t : ℝ in 𝓝[Ioo (0 : ℝ) 1] 0, slope (f ∘ δ) 0 t ≤ f (δ 1) - f (δ 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, sub_zero]
    have h := (hf.2 hδ h0 h1 hne ht).le
    rw [hφ_eq] at h
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  exact le_of_tendsto hslope hle

/-- Unconditional endpoint differential separation: if `f : M → ℝ` is differentiable on `A` and
strictly geodesic $\varphi$-convex on `A` with antisymmetric `φ` (`φ x y = -φ y x`), then for
every geodesic segment `γ : [0, 1] → M` with distinct endpoints `γ 0 ≠ γ 1` in `A`,
`df_{γ 0} (γ'(0)) ≠ df_{γ 1} (γ'(1))` (in fact `df_{γ 0} (γ'(0)) < df_{γ 1} (γ'(1))`). -/
theorem StrictGeodesicPhiConvexOn.mvfderiv_ne_of_antisymmetric
    {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hf : StrictGeodesicPhiConvexOn I φ A f) (hφ : IsAntisymmetricBifunction φ)
    (hdiff : ∀ x ∈ A, MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1))
    (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ A) (hne : γ 0 ≠ γ 1) :
    mvfderiv I f (γ 0) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 0) ≠
      mvfderiv I f (γ 1) (curveVelocityWithin I γ (Icc (0 : ℝ) 1) 1) := by
  refine mvfderiv_ne_of_strict_mvfderiv_lt_of_antisymmetric hφ (fun δ hδ hd0 hd1 hdne ↦ ?_)
    hγ h0 h1 hne
  obtain ⟨hφ_eq, _⟩ := hf.phi_eq_sub_and_mvfderiv_le hφ hδ hd0 hd1 hdne
    (hdiff _ hd0) (hdiff _ hd1)
  rw [hφ_eq]
  -- Find `s ∈ (0, 1)` with `δ s ≠ δ 0` (either `s = 1 / 2` when `f (δ 0) = f (δ 1)`, or by IVT on
  -- `f ∘ δ` when `f (δ 0) ≠ f (δ 1)`).
  have hcont_fδ : ContinuousOn (f ∘ δ) (Icc (0 : ℝ) 1) := fun t ht ↦
    (hdiff (δ t) (hf.1.2 hδ hd0 hd1 ht)).continuousAt.comp_continuousWithinAt (hδ.continuousOn t ht)
  have hex_s : ∃ s ∈ Ioo (0 : ℝ) 1, δ s ≠ δ 0 := by
    by_cases hfeq : f (δ 0) = f (δ 1)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun heq ↦ ?_⟩
      have hmid := hf.2 hδ hd0 hd1 hdne (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
      rw [hφ_eq, heq, hfeq] at hmid
      linarith
    · rcases lt_or_gt_of_ne hfeq with hlt | hgt
      · have hivt := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont_fδ
        have hmem : (f (δ 0) + f (δ 1)) / 2 ∈ Icc (f (δ 0)) (f (δ 1)) :=
          ⟨by linarith, by linarith⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := hivt hmem
        simp only [Function.comp_apply] at hs_eq
        have hs0 : s ≠ 0 := by intro rfl; linarith
        have hs1 : s ≠ 1 := by intro rfl; linarith
        refine ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hs0.symm, lt_of_le_of_ne hs_mem.2 hs1⟩, fun heq ↦ ?_⟩
        rw [heq] at hs_eq
        linarith
      · have hivt := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont_fδ
        have hmem : (f (δ 0) + f (δ 1)) / 2 ∈ Icc (f (δ 1)) (f (δ 0)) :=
          ⟨by linarith, by linarith⟩
        obtain ⟨s, hs_mem, hs_eq⟩ := hivt hmem
        simp only [Function.comp_apply] at hs_eq
        have hs0 : s ≠ 0 := by intro rfl; linarith
        have hs1 : s ≠ 1 := by intro rfl; linarith
        refine ⟨s, ⟨lt_of_le_of_ne hs_mem.1 hs0.symm, lt_of_le_of_ne hs_mem.2 hs1⟩, fun heq ↦ ?_⟩
        rw [heq] at hs_eq
        linarith
  obtain ⟨s, hs, hδs_ne⟩ := hex_s
  have hδsA : δ s ∈ A := hf.1.2 hδ hd0 hd1 ⟨hs.1.le, hs.2.le⟩
  -- Restrict `δ` to `[0, s]` via `σ(u) = δ(s * u)`.
  set σ : ℝ → M := δ ∘ fun u : ℝ ↦ s * u
  have hmaps_σ : MapsTo (fun u : ℝ ↦ s * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun u hu ↦
    ⟨mul_nonneg hs.1.le hu.1,
      (mul_le_mul_of_nonneg_left hu.2 hs.1.le).trans (by linarith [hs.2.le])⟩
  have hσ_geo : IsGeodesicCurveOn I σ (Icc (0 : ℝ) 1) := by
    have h := hδ.comp_affine s 0 (uniqueDiffOn_Icc zero_lt_one)
      (fun u hu ↦ by simpa using hmaps_σ hu)
    exact h.congr fun u _ ↦ by simp [σ]
  have hσ0 : σ 0 = δ 0 := by simp [σ]
  have hσ1 : σ 1 = δ s := by simp [σ]
  have hσ_ne : σ 0 ≠ σ 1 := by rw [hσ0, hσ1]; exact hδs_ne.symm
  obtain ⟨_, hσ_le⟩ := hf.phi_eq_sub_and_mvfderiv_le hφ hσ_geo (hσ0 ▸ hd0) (hσ1 ▸ hδsA) hσ_ne
    (hdiff _ (hσ0 ▸ hd0)) (hdiff _ (hσ1 ▸ hδsA))
  -- Compute `df_{σ 0}(σ'(0)) = s * df_{δ 0}(δ'(0))`.
  have hderiv_su : HasDerivWithinAt (fun u : ℝ ↦ s * u) s (Icc (0 : ℝ) 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul s).hasDerivWithinAt
  have hvel_σ := curveVelocityWithin_comp (I := I) hderiv_su hmaps_σ
    (by simpa [mul_zero] using hδ.mdifferentiableOn 0 ⟨le_rfl, zero_le_one⟩)
    (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)
  have hdf_σ : mvfderiv I f (σ 0) (curveVelocityWithin I σ (Icc (0 : ℝ) 1) 0) =
      s * mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0) := by
    change mvfderiv I f (δ (s * 0))
      (curveVelocityWithin I (δ ∘ fun u : ℝ ↦ s * u) (Icc (0 : ℝ) 1) 0) = _
    rw [hvel_σ, map_smul, smul_eq_mul]
    congr 3
    exact mul_zero s
  rw [hdf_σ, hσ0, hσ1] at hσ_le
  -- Combine `s * df_{δ 0}(δ'(0)) ≤ f (δ s) - f (δ 0)` with the strict inequality at `s`:
  -- `f (δ s) < f (δ 0) + s * (f (δ 1) - f (δ 0))`.
  have hstrict_s := hf.2 hδ hd0 hd1 hdne hs
  rw [hφ_eq] at hstrict_s
  have hmul_lt : s * mvfderiv I f (δ 0) (curveVelocityWithin I δ (Icc (0 : ℝ) 1) 0) <
      s * (f (δ 1) - f (δ 0)) := by linarith
  exact lt_of_mul_lt_mul_left hmul_lt hs.1.le

/-! ### Restriction along geodesics, compositions, and nonnegative combinations -/

/-- Characterization of geodesic $\varphi$-convexity along geodesic segments: on a totally convex
set `A ⊆ M`, a function `f : M → ℝ` is geodesic $\varphi$-convex if and only if for every geodesic
segment `γ : [0, 1] → M` with endpoints in `A`, the composition `f ∘ γ` is $\varphi$-convex on
`[0, 1]`. -/
theorem geodesicPhiConvexOn_iff_comp_phiConvexOn {φ : ℝ → ℝ → ℝ} {A : Set M}
    (hA : IsTotallyConvex I A) {f : M → ℝ} :
    GeodesicPhiConvexOn I φ A f ↔
      ∀ ⦃γ : ℝ → M⦄, IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) →
        γ 0 ∈ A → γ 1 ∈ A → PhiConvexOn φ (Icc (0 : ℝ) 1) (f ∘ γ) := by
  constructor
  · intro hf γ hγ h0 h1 t₂ t₁ ht₂ ht₁ s hs
    -- Reparametrize `γ` linearly from `t₁` to `t₂`: `δ(u) = γ(u * t₂ + (1 - u) * t₁)`.
    set δ : ℝ → M := γ ∘ fun u : ℝ ↦ (t₂ - t₁) * u + t₁
    have hmaps : MapsTo (fun u : ℝ ↦ (t₂ - t₁) * u + t₁) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro u hu
      constructor
      · nlinarith [ht₁.1, ht₂.1, hu.1, hu.2]
      · nlinarith [ht₁.2, ht₂.2, hu.1, hu.2]
    have hδ : IsGeodesicCurveOn I δ (Icc (0 : ℝ) 1) :=
      hγ.comp_affine (t₂ - t₁) t₁ (uniqueDiffOn_Icc zero_lt_one) hmaps
    have hδ0 : δ 0 = γ t₁ := by simp [δ]
    have hδ1 : δ 1 = γ t₂ := by simp [δ]
    have hδ0A : δ 0 ∈ A := hδ0 ▸ hA.2 hγ h0 h1 ht₁
    have hδ1A : δ 1 ∈ A := hδ1 ▸ hA.2 hγ h0 h1 ht₂
    have hineq := hf.2 hδ hδ0A hδ1A hs
    rw [hδ0, hδ1] at hineq
    have harg : (t₂ - t₁) * s + t₁ = s * t₂ + (1 - s) * t₁ := by ring
    simpa only [δ, Function.comp_apply, harg] using hineq
  · intro hcomp
    refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
    have h := hcomp hγ h0 h1 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
      (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) ht
    simpa [Function.comp_apply] using h

/-- Composition with a monotone $\varphi$-convex function: if `f : M → ℝ` is geodesically convex on
a totally convex set `A ⊆ M` and `g : ℝ → ℝ` is monotone (non-decreasing) and $\varphi$-convex on
a convex set `J ⊆ ℝ` containing `f '' A`, then `g ∘ f` is geodesic $\varphi$-convex on `A`. -/
theorem GeodesicConvexOn.comp_phiConvexOn {φ : ℝ → ℝ → ℝ} {A : Set M} {J : Set ℝ}
    {f : M → ℝ} {g : ℝ → ℝ}
    (hf : GeodesicConvexOn I A f) (hJ : Convex ℝ J) (hsub : f '' A ⊆ J)
    (hg_mono : MonotoneOn g J) (hg_phi : PhiConvexOn φ J g) :
    GeodesicPhiConvexOn I φ A (g ∘ f) := by
  refine ⟨hf.1, fun γ hγ h0 h1 t ht ↦ ?_⟩
  have hγt : γ t ∈ A := hf.1.2 hγ h0 h1 ht
  have hfx : f (γ 0) ∈ J := hsub ⟨γ 0, h0, rfl⟩
  have hfy : f (γ 1) ∈ J := hsub ⟨γ 1, h1, rfl⟩
  have hft : f (γ t) ∈ J := hsub ⟨γ t, hγt, rfl⟩
  have hcomb_mem : t * f (γ 1) + (1 - t) * f (γ 0) ∈ J := by
    simpa [smul_eq_mul] using hJ hfy hfx ht.1 (sub_nonneg.mpr ht.2) (by ring : t + (1 - t) = 1)
  have h1_le : f (γ t) ≤ t * f (γ 1) + (1 - t) * f (γ 0) := by
    linarith [hf.2 hγ h0 h1 ht]
  calc
    (g ∘ f) (γ t) = g (f (γ t)) := rfl
    _ ≤ g (t * f (γ 1) + (1 - t) * f (γ 0)) := hg_mono hft hcomb_mem h1_le
    _ ≤ g (f (γ 0)) + t * φ (g (f (γ 1))) (g (f (γ 0))) := hg_phi hfy hfx ht

/-- Strict composition with an injective geodesically convex function: if `f : M → ℝ` is
geodesically convex and injective on `A` (so `f (γ 0) ≠ f (γ 1)` whenever `γ 0 ≠ γ 1`), and
`g : ℝ → ℝ` is non-decreasing and strictly $\varphi$-convex on a convex set `J ⊇ f '' A`, then
`g ∘ f` is strictly geodesic $\varphi$-convex on `A`. -/
theorem GeodesicConvexOn.comp_strictPhiConvexOn {φ : ℝ → ℝ → ℝ} {A : Set M} {J : Set ℝ}
    {f : M → ℝ} {g : ℝ → ℝ}
    (hf : GeodesicConvexOn I A f) (hJ : Convex ℝ J) (hsub : f '' A ⊆ J)
    (hinj : InjOn f A) (hg_mono : MonotoneOn g J) (hg_strict : StrictPhiConvexOn φ J g) :
    StrictGeodesicPhiConvexOn I φ A (g ∘ f) := by
  refine ⟨hf.1, fun γ hγ h0 h1 hne t ht ↦ ?_⟩
  have hγt : γ t ∈ A := hf.1.2 hγ h0 h1 ⟨ht.1.le, ht.2.le⟩
  have hfx : f (γ 0) ∈ J := hsub ⟨γ 0, h0, rfl⟩
  have hfy : f (γ 1) ∈ J := hsub ⟨γ 1, h1, rfl⟩
  have hft : f (γ t) ∈ J := hsub ⟨γ t, hγt, rfl⟩
  have hcomb_mem : t * f (γ 1) + (1 - t) * f (γ 0) ∈ J := by
    simpa [smul_eq_mul] using
      hJ hfy hfx ht.1.le (sub_nonneg.mpr ht.2.le) (by ring : t + (1 - t) = 1)
  have h1_le : f (γ t) ≤ t * f (γ 1) + (1 - t) * f (γ 0) := by
    linarith [hf.2 hγ h0 h1 ⟨ht.1.le, ht.2.le⟩]
  have hfne : f (γ 1) ≠ f (γ 0) := fun heq ↦ hne (hinj h1 h0 heq).symm
  calc
    (g ∘ f) (γ t) = g (f (γ t)) := rfl
    _ ≤ g (t * f (γ 1) + (1 - t) * f (γ 0)) := hg_mono hft hcomb_mem h1_le
    _ < g (f (γ 0)) + t * φ (g (f (γ 1))) (g (f (γ 0))) := hg_strict hfy hfx hfne ht

/-- Nonnegative linear combinations of geodesic $\varphi$-convex functions: if `φ` is nonnegatively
linear and `f i : M → ℝ` are geodesic $\varphi$-convex functions on a totally convex set
`A ⊆ M`, then any nonnegative finite linear combination `x ↦ ∑ i ∈ s, lam i * f i x` is geodesic
$\varphi$-convex on `A`. -/
theorem geodesicPhiConvexOn_sum {ι : Type*} {φ : ℝ → ℝ → ℝ} {A : Set M}
    (hA : IsTotallyConvex I A) (hφ : IsNonnegLinear φ)
    (s : Finset ι) (lam : ι → ℝ) (f : ι → M → ℝ)
    (hlam : ∀ i ∈ s, 0 ≤ lam i) (hf : ∀ i ∈ s, GeodesicPhiConvexOn I φ A (f i)) :
    GeodesicPhiConvexOn I φ A (fun x ↦ ∑ i ∈ s, lam i * f i x) := by
  refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
  calc
    ∑ i ∈ s, lam i * f i (γ t)
        ≤ ∑ i ∈ s, lam i * (f i (γ 0) + t * φ (f i (γ 1)) (f i (γ 0))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          exact mul_le_mul_of_nonneg_left ((hf i hi).2 hγ h0 h1 ht) (hlam i hi)
    _ = (∑ i ∈ s, lam i * f i (γ 0)) + t * (∑ i ∈ s, lam i * φ (f i (γ 1)) (f i (γ 0))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i ∈ s, lam i * f i (γ 0)) +
          t * φ (∑ i ∈ s, lam i * f i (γ 1)) (∑ i ∈ s, lam i * f i (γ 0)) := by
          rw [hφ.map_sum_mul s lam (fun i ↦ f i (γ 1)) (fun i ↦ f i (γ 0)) hlam]

/-! ### Geodesic invex sets and geodesic $\varphi$-preinvex functions -/

variable (I) in
/-- A nonempty subset `S ⊆ M` of a Riemannian manifold is a *geodesic invex set* with respect to
`η : M → Π y : M, TangentSpace I y` (in the sense of Barani–Pouryayevali) if for every
`x, y ∈ S` there exists a unique geodesic segment `γ : [0, 1] → M` (up to agreement on `[0, 1]`)
starting at `γ 0 = y` with initial velocity `γ'(0) = η x y`, and every such geodesic segment
stays in `S`. -/
def IsGeodesicInvexSet (η : M → Π y : M, TangentSpace I y) (S : Set M) : Prop :=
  S.Nonempty ∧
    ∀ ⦃x y : M⦄, x ∈ S → y ∈ S →
      (∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) ∧
        MapsTo γ (Icc (0 : ℝ) 1) S) ∧
      (∀ ⦃γ₁ γ₂ : ℝ → M⦄,
        IsGeodesicCurveOnFrom I γ₁ (Icc (0 : ℝ) 1) y (η x y) →
        IsGeodesicCurveOnFrom I γ₂ (Icc (0 : ℝ) 1) y (η x y) →
        EqOn γ₁ γ₂ (Icc (0 : ℝ) 1))

/-- Definitional unfolding of `IsGeodesicInvexSet`. -/
theorem isGeodesicInvexSet_def (η : M → Π y : M, TangentSpace I y) (S : Set M) :
    IsGeodesicInvexSet I η S =
      (S.Nonempty ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S →
          (∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) ∧
            MapsTo γ (Icc (0 : ℝ) 1) S) ∧
          (∀ ⦃γ₁ γ₂ : ℝ → M⦄,
            IsGeodesicCurveOnFrom I γ₁ (Icc (0 : ℝ) 1) y (η x y) →
            IsGeodesicCurveOnFrom I γ₂ (Icc (0 : ℝ) 1) y (η x y) →
            EqOn γ₁ γ₂ (Icc (0 : ℝ) 1))) := rfl

@[simp, grind =]
theorem isGeodesicInvexSet_iff (η : M → Π y : M, TangentSpace I y) (S : Set M) :
    IsGeodesicInvexSet I η S ↔
      S.Nonempty ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S →
          (∃ γ : ℝ → M, IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) ∧
            MapsTo γ (Icc (0 : ℝ) 1) S) ∧
          (∀ ⦃γ₁ γ₂ : ℝ → M⦄,
            IsGeodesicCurveOnFrom I γ₁ (Icc (0 : ℝ) 1) y (η x y) →
            IsGeodesicCurveOnFrom I γ₂ (Icc (0 : ℝ) 1) y (η x y) →
            EqOn γ₁ γ₂ (Icc (0 : ℝ) 1)) :=
  Iff.rfl

/-- Every geodesic segment in a geodesic invex set `S` starting at `y ∈ S` with initial velocity
`η x y` (for `x ∈ S`) remains in `S` on `[0, 1]`. -/
theorem IsGeodesicInvexSet.mapsTo {η : M → Π y : M, TangentSpace I y} {S : Set M}
    (hS : IsGeodesicInvexSet I η S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {γ : ℝ → M} (hγ : IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y)) :
    MapsTo γ (Icc (0 : ℝ) 1) S := by
  obtain ⟨⟨γ₀, hγ₀, hmaps⟩, huniq⟩ := hS.2 hx hy
  intro t ht
  rw [huniq hγ hγ₀ ht]
  exact hmaps ht

variable (I) in
/-- A function `f : M → ℝ` on a geodesic invex set `S` with respect to `η` is *geodesic
$\eta$-preinvex* (in the sense of Barani–Pouryayevali) if
`f (γ t) ≤ t * f x + (1 - t) * f y` for all `x, y ∈ S`, `t ∈ [0, 1]`, and the geodesic
`γ : [0, 1] → M` starting at `y` with initial velocity `η x y`. -/
def GeodesicEtaPreinvexOn (η : M → Π y : M, TangentSpace I y) (S : Set M) (f : M → ℝ) : Prop :=
  IsGeodesicInvexSet I η S ∧
    ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
      IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
      ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ t * f x + (1 - t) * f y

/-- Definitional unfolding of `GeodesicEtaPreinvexOn`. -/
theorem geodesicEtaPreinvexOn_def (η : M → Π y : M, TangentSpace I y) (S : Set M) (f : M → ℝ) :
    GeodesicEtaPreinvexOn I η S f =
      (IsGeodesicInvexSet I η S ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
          IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
          ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ t * f x + (1 - t) * f y) := rfl

@[simp, grind =]
theorem geodesicEtaPreinvexOn_iff (η : M → Π y : M, TangentSpace I y) (S : Set M) (f : M → ℝ) :
    GeodesicEtaPreinvexOn I η S f ↔
      IsGeodesicInvexSet I η S ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
          IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
          ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ t * f x + (1 - t) * f y :=
  Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` on a geodesic invex set `S` with respect to `η` is *geodesic
$\varphi$-preinvex* with respect to `η` and `φ` if `f (γ t) ≤ f y + t * φ (f x) (f y)` for all
`x, y ∈ S`, `t ∈ [0, 1]`, and the geodesic `γ : [0, 1] → M` starting at `y` with initial velocity
`η x y`. -/
def GeodesicPhiPreinvexOn (η : M → Π y : M, TangentSpace I y) (φ : ℝ → ℝ → ℝ)
    (S : Set M) (f : M → ℝ) : Prop :=
  IsGeodesicInvexSet I η S ∧
    ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
      IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
      ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f y + t * φ (f x) (f y)

/-- Definitional unfolding of `GeodesicPhiPreinvexOn`. -/
theorem geodesicPhiPreinvexOn_def (η : M → Π y : M, TangentSpace I y) (φ : ℝ → ℝ → ℝ)
    (S : Set M) (f : M → ℝ) :
    GeodesicPhiPreinvexOn I η φ S f =
      (IsGeodesicInvexSet I η S ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
          IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
          ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f y + t * φ (f x) (f y)) := rfl

@[simp, grind =]
theorem geodesicPhiPreinvexOn_iff (η : M → Π y : M, TangentSpace I y) (φ : ℝ → ℝ → ℝ)
    (S : Set M) (f : M → ℝ) :
    GeodesicPhiPreinvexOn I η φ S f ↔
      IsGeodesicInvexSet I η S ∧
        ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → ∀ ⦃γ : ℝ → M⦄,
          IsGeodesicCurveOnFrom I γ (Icc (0 : ℝ) 1) y (η x y) →
          ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 → f (γ t) ≤ f y + t * φ (f x) (f y) :=
  Iff.rfl

/-- For `φ(x, y) = x - y`, geodesic $\varphi$-preinvexity reduces to geodesic $\eta$-preinvexity. -/
theorem geodesicPhiPreinvexOn_sub_iff {η : M → Π y : M, TangentSpace I y} {S : Set M} {f : M → ℝ} :
    GeodesicPhiPreinvexOn I η (fun x y ↦ x - y) S f ↔ GeodesicEtaPreinvexOn I η S f := by
  constructor
  · rintro ⟨hS, hf⟩
    refine ⟨hS, fun x y hx hy γ hγ t ht ↦ ?_⟩
    linarith [hf hx hy hγ ht]
  · rintro ⟨hS, hf⟩
    refine ⟨hS, fun x y hx hy γ hγ t ht ↦ ?_⟩
    linarith [hf hx hy hγ ht]

/-- Composition of a geodesic $\varphi$-preinvex function with a non-decreasing $G$-preinvex
function: let `S ⊆ M` be a geodesic invex set with respect to `η`. If `f : M → ℝ` is geodesic
$\varphi$-preinvex on `S` with respect to `η` and `φ`, and `g : ℝ → ℝ` is non-decreasing and
$G$-preinvex with respect to `φ` and `ψ` on a set `J ⊆ ℝ` containing `f '' S`, then `g ∘ f` is
geodesic $\psi$-preinvex on `S` with respect to `η` and `ψ`. -/
theorem GeodesicPhiPreinvexOn.comp_gPreinvexOn
    {η : M → Π y : M, TangentSpace I y} {φ ψ : ℝ → ℝ → ℝ} {S : Set M} {J : Set ℝ}
    {f : M → ℝ} {g : ℝ → ℝ}
    (hf : GeodesicPhiPreinvexOn I η φ S f) (hsub : f '' S ⊆ J)
    (hg_mono : MonotoneOn g J) (hg_pre : IsGPreinvexOn φ ψ J g) :
    GeodesicPhiPreinvexOn I η ψ S (g ∘ f) := by
  refine ⟨hf.1, fun x y hx hy γ hγ t ht ↦ ?_⟩
  have hγt : γ t ∈ S := hf.1.mapsTo hx hy hγ ht
  have hfx : f x ∈ J := hsub ⟨x, hx, rfl⟩
  have hfy : f y ∈ J := hsub ⟨y, hy, rfl⟩
  have hft : f (γ t) ∈ J := hsub ⟨γ t, hγt, rfl⟩
  have hinv_mem : f y + t * φ (f x) (f y) ∈ J := by
    simpa [smul_eq_mul] using hg_pre.1 hfx hfy ht
  have hf_le : f (γ t) ≤ f y + t * φ (f x) (f y) := hf.2 hx hy hγ ht
  have hg_le : g (f y + t * φ (f x) (f y)) ≤ g (f y) + t * ψ (g (f x)) (g (f y)) := by
    simpa [smul_eq_mul] using hg_pre.2 hfx hfy ht
  exact (hg_mono hft hinv_mem hf_le).trans hg_le

end

end Papers.arxiv_1706_05841
