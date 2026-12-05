module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Absos
Ali Shaikh, Akhlad Iqbal, and Chandan Kumar Mondal, "Some results on \varphi-convex functions and
geodesic \varphi-convex functions", arXiv:1706.05841 (v1), https://arxiv.org/abs/1706.05841.
Original paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1706_05841.GeodesicPhiConvex
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

/-!
# Diffeomorphism Transport, Continuity, Limits, and Local Minima for Geodesic $\varphi$-Convexity

This module formalizes the geometric and analytic results of Section 4 of Shaikh, Iqbal, and Mondal
(`arXiv:1706.05841v1`):

* **Theorem 4.4 (diffeomorphism transport)**: given a diffeomorphism $F : M \to N$ and a smooth
  Riemannian metric $g$ on $M$, transporting the metric forward along $F^{-1}$ (i.e., equipping $N$
  with the pushforward metric $(F^{-1})^* g$, whose Levi-Civita connection is $F_* \nabla$) makes
  $F$ a Riemannian isometry, preserves total convexity of $A \subseteq M$, and makes
  $f \circ F^{-1}$ geodesic $\varphi$-convex on $F(A)$.
* **Theorem 4.5 (Euclidean continuity)**: if $f : B \to \mathbb{R}$ is geodesic
  $\varphi$-convex on a convex set $B \subseteq E$ in a finite-dimensional real inner product space
  and $\varphi$ is bounded above on $f(B) \times f(B)$, then $f$ is locally Lipschitz and hence
  continuous on $\mathrm{Int}(B)$.
* **Proposition 4.6 (supremum of a sequence)**: for sequentially upper bounded $\varphi$, the
  pointwise supremum of a pointwise bounded-above sequence of geodesic $\varphi$-convex functions is
  geodesic $\varphi$-convex.
* **Theorem 4.7 (local minimum criterion)**: if a geodesic $\varphi$-convex function on a complete
  Riemannian manifold attains a local minimum at an interior point $x_0 \in \mathrm{Int}(A)$, then
  $\varphi(f(x), f(x_0)) \ge 0$ for all $x \in A$.
* **Theorem 4.8 (manifold continuity)**: interior continuity of geodesic $\varphi$-convex
  functions on any smooth Hausdorff boundaryless Riemannian manifold when $\varphi$ is bounded
  above on $f(A) \times f(A)$.
* **Propositions 4.9 and 4.10 (pointwise limits and series of bifunctions)**: geodesic
  $\varphi$-convexity is preserved under pointwise convergence $\varphi_n \to \varphi$ and under
  convergent series $\sum_n \varphi_n = \varphi$ from nonempty partial sums.

## Main declarations

* `Papers.arxiv_1706_05841.pushforwardMetric_isTotallyConvex_image`,
  `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.comp_symm_pushforwardMetric`: Theorem 4.4 via
  `TauCeti.WithMetric` and `Bundle.ContMDiffRiemannianMetric.pullback`.
* `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.continuousOn_interior_euclidean`: Theorem 4.5
  on a finite-dimensional real inner product space.
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_iSup_of_sequentiallyUpperBounded`: Proposition 4.6.
* `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.phi_nonneg_of_isLocalMin`: Theorem 4.7 on a
  complete Riemannian manifold using TauCeti's Hopf–Rinow minimizing geodesics.
* `Papers.arxiv_1706_05841.GeodesicPhiConvexOn.continuousOn_interior`: Theorem 4.8 (unconditional
  general Riemannian manifold interior continuity via normal exponential balls).
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_of_tendsto`: Proposition 4.9.
* `Papers.arxiv_1706_05841.geodesicPhiConvexOn_of_hasSum`: Proposition 4.10.

## Source correspondence

* Section 4, Theorem 4.4: `pushforwardMetric_isTotallyConvex_image`,
  `GeodesicPhiConvexOn.comp_symm_pushforwardMetric`, `GeodesicPhiConvexOn.comp_symm_isometry`.
* Section 4, Theorem 4.5:
  `GeodesicPhiConvexOn.continuousOn_interior_euclidean`.
* Section 4, Proposition 4.6: `geodesicPhiConvexOn_iSup_of_sequentiallyUpperBounded`.
* Section 4, Theorem 4.7: `GeodesicPhiConvexOn.phi_nonneg_of_isLocalMin`.
* Section 4, Theorem 4.8: `GeodesicPhiConvexOn.continuousOn_interior`.
* Section 4, Proposition 4.9: `geodesicPhiConvexOn_of_tendsto`.
* Section 4, Proposition 4.10: `geodesicPhiConvexOn_of_hasSum`.

## Formalization notes

* Theorem 4.5: the proof writes `t * M_φ ≤ (‖y - x‖ / ε) * M_φ`, which uses
  `0 ≤ M_φ`; whenever `B` is nonempty (e.g. `Int(B) ≠ ∅`), setting `y = x` and `t = 1` in
  geodesic $\varphi$-convexity automatically yields `0 ≤ φ (f x) (f x) ≤ M_φ`, and `max M_φ 0`
  simply avoids splitting on `B.Nonempty`.
* Theorem 4.8: the paper's proof applies Theorem 4.4 to an arbitrary chart `(U, ψ)` and invokes
  Theorem 4.5 on `f ∘ ψ⁻¹`, overlooking that `ψ_* ∇` geodesics need not be Euclidean straight
  lines; nevertheless, Theorem 4.8 holds unconditionally on any smooth boundaryless Riemannian
  manifold by applying the Riemannian radial geodesic extension inside a uniformly normal
  exponential neighborhood (`GeodesicPhiConvexOn.continuousOn_interior`).
-/

@[expose] public section

namespace Papers.arxiv_1706_05841

open Bundle Convex Filter Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### Diffeomorphism and pushforward-connection invariance -/

section DiffeomorphismInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- A smooth Riemannian isometry `Φ : M → N` preserves total convexity of subsets. -/
theorem isTotallyConvex_image_isometry {A : Set M} (hA : IsTotallyConvex I A)
    (Φ : TauCeti.RiemannianIsometry I J M N) :
    IsTotallyConvex J (Φ '' A) := by
  refine ⟨hA.1.image Φ, fun γ hγ h0 h1 t ht ↦ ?_⟩
  obtain ⟨x, hx, hγ0⟩ := h0
  obtain ⟨y, hy, hγ1⟩ := h1
  have hinv_geo : IsGeodesicCurveOn I (Φ.symm ∘ γ) (Icc (0 : ℝ) 1) :=
    Φ.symm.isLocalRiemannianIsometry.isGeodesicCurveOn_comp hγ
  have hinv0 : (Φ.symm ∘ γ) 0 ∈ A := by
    simp only [Function.comp_apply, ← hγ0, Φ.symm_apply_apply]
    exact hx
  have hinv1 : (Φ.symm ∘ γ) 1 ∈ A := by
    simp only [Function.comp_apply, ← hγ1, Φ.symm_apply_apply]
    exact hy
  have hmem : (Φ.symm ∘ γ) t ∈ A := hA.2 hinv_geo hinv0 hinv1 ht
  exact ⟨(Φ.symm ∘ γ) t, hmem, Φ.apply_symm_apply (γ t)⟩

/-- Isometric transport of geodesic $\varphi$-convexity: if `f` is geodesic $\varphi$-convex on
`A` and `Φ : M → N` is a smooth Riemannian isometry, then `f ∘ Φ⁻¹` is geodesic $\varphi$-convex on
`Φ '' A`. -/
theorem GeodesicPhiConvexOn.comp_symm_isometry
    {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ} (hf : GeodesicPhiConvexOn I φ A f)
    (Φ : TauCeti.RiemannianIsometry I J M N) :
    GeodesicPhiConvexOn J φ (Φ '' A) (f ∘ Φ.symm) := by
  refine ⟨isTotallyConvex_image_isometry hf.1 Φ, fun γ hγ h0 h1 t ht ↦ ?_⟩
  obtain ⟨x, hx, hγ0⟩ := h0
  obtain ⟨y, hy, hγ1⟩ := h1
  have hinv_geo : IsGeodesicCurveOn I (Φ.symm ∘ γ) (Icc (0 : ℝ) 1) :=
    Φ.symm.isLocalRiemannianIsometry.isGeodesicCurveOn_comp hγ
  have hinv0 : (Φ.symm ∘ γ) 0 ∈ A := by
    simp only [Function.comp_apply, ← hγ0, Φ.symm_apply_apply]
    exact hx
  have hinv1 : (Φ.symm ∘ γ) 1 ∈ A := by
    simp only [Function.comp_apply, ← hγ1, Φ.symm_apply_apply]
    exact hy
  simpa only [Function.comp_apply] using hf.2 hinv_geo hinv0 hinv1 ht

end DiffeomorphismInvariance

section PushforwardMetricInvariance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- The pushforward Riemannian metric `(Φ⁻¹)^* g` on `N` along a smooth diffeomorphism
`Φ : M ≃ₘ^∞⟮I, J⟯ N`, whose Levi-Civita connection is the pushed-forward connection `Φ_* ∇`. -/
def pushforwardMetric (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).pullback
    Φ.symm (by simpa using Φ.symm.contMDiff) fun y ↦
      (Φ.symm.isInvertible_mfderiv (by simp) (x := y)).injective

/-- Definitional unfolding of `pushforwardMetric`. -/
theorem pushforwardMetric_def (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    pushforwardMetric (I := I) (J := J) Φ =
      (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)).pullback
        Φ.symm (by simpa using Φ.symm.contMDiff) fun y ↦
          (Φ.symm.isInvertible_mfderiv (by simp) (x := y)).injective := rfl

/-- Evaluation of the inner product of `pushforwardMetric Φ` at `y : N`. -/
@[simp, grind =]
theorem pushforwardMetric_inner (Φ : M ≃ₘ^∞⟮I, J⟯ N) (y : N) (v w : TangentSpace J y) :
    (pushforwardMetric (I := I) (J := J) Φ).inner y v w =
      inner ℝ (mfderiv J I Φ.symm y v) (mfderiv J I Φ.symm y w) := by
  rw [pushforwardMetric_def, ContMDiffRiemannianMetric.pullback_inner]
  exact ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner _ _ _

/-- The diffeomorphism `Φ : M ≃ₘ^∞⟮I, J⟯ N` promoted to a smooth Riemannian isometry from `M` to
`WithMetric (pushforwardMetric Φ)`, realizing `(N, Φ_* ∇)`. -/
def pushforwardRiemannianIsometry (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    TauCeti.RiemannianIsometry I J M
      (TauCeti.WithMetric (pushforwardMetric (I := I) (J := J) Φ)) := by
  set gN := pushforwardMetric (I := I) (J := J) Φ
  let Ψ : TauCeti.WithMetric gN ≃ₘ^∞⟮J, I⟯ M :=
    (TauCeti.WithMetric.diffeomorph gN ∞).trans Φ.symm
  refine
    { toDiffeomorph := Ψ.symm
      inner_mfderiv' := fun x v w ↦ ?_ }
  have hΨsymm : Ψ.symm = Φ.trans (TauCeti.WithMetric.diffeomorph gN ∞).symm := by
    ext z; rfl
  have hfn : ⇑Ψ.symm = TauCeti.WithMetric.toWithMetric gN ∘ ⇑Φ := by
    funext z
    simp [hΨsymm, Diffeomorph.coe_trans, Function.comp_apply,
      TauCeti.WithMetric.coe_diffeomorph_symm]
  have hcomp :
      mfderiv I J (TauCeti.WithMetric.toWithMetric gN ∘ ⇑Φ) x =
        (mfderiv J J (TauCeti.WithMetric.toWithMetric gN) (Φ x)).comp (mfderiv I J Φ x) :=
    mfderiv_comp x
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := gN) (Φ x)).mdifferentiableAt
      (Φ.mdifferentiable (by simp) x)
  rw [TauCeti.WithMetric.inner_def, hfn, hcomp]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  change gN.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) = inner ℝ v w
  rw [show gN = pushforwardMetric (I := I) (J := J) Φ from rfl, pushforwardMetric_inner]
  have haux : ∀ (y : M) (hy : y = x) (u₁ u₂ : TangentSpace I y),
      HEq u₁ v → HEq u₂ w → inner ℝ u₁ u₂ = inner ℝ v w := by
    rintro _ rfl u₁ u₂ hu₁ hu₂
    cases eq_of_heq hu₁
    cases eq_of_heq hu₂
    rfl
  exact haux (Φ.symm (Φ x)) (Φ.symm_apply_apply x)
    (mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x v))
    (mfderiv J I Φ.symm (Φ x) (mfderiv I J Φ x w))
    (heq_of_eq (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v))
    (heq_of_eq (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x w))

/-- Underlying diffeomorphism identity for `pushforwardRiemannianIsometry`. -/
theorem pushforwardRiemannianIsometry_def (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    (pushforwardRiemannianIsometry (I := I) (J := J) Φ).toDiffeomorph =
      Φ.trans (TauCeti.WithMetric.diffeomorph (pushforwardMetric (I := I) (J := J) Φ) ∞).symm := by
  ext x
  rfl

/-- Evaluation of `pushforwardRiemannianIsometry Φ` on points `x : M`. -/
@[simp, grind =]
theorem pushforwardRiemannianIsometry_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N) (x : M) :
    pushforwardRiemannianIsometry (I := I) (J := J) Φ x =
      TauCeti.WithMetric.toWithMetric (pushforwardMetric (I := I) (J := J) Φ) (Φ x) := by
  change (pushforwardRiemannianIsometry (I := I) (J := J) Φ).toDiffeomorph x = _
  rw [pushforwardRiemannianIsometry_def]
  simp [Diffeomorph.coe_trans, TauCeti.WithMetric.coe_diffeomorph_symm]

/-- Evaluation of `(pushforwardRiemannianIsometry Φ).symm` on points of
`WithMetric (pushforwardMetric Φ)`. -/
@[simp, grind =]
theorem pushforwardRiemannianIsometry_symm_apply (Φ : M ≃ₘ^∞⟮I, J⟯ N)
    (y : TauCeti.WithMetric (pushforwardMetric (I := I) (J := J) Φ)) :
    (pushforwardRiemannianIsometry (I := I) (J := J) Φ).symm y =
      Φ.symm (TauCeti.WithMetric.ofWithMetric y) := by
  apply (pushforwardRiemannianIsometry (I := I) (J := J) Φ).injective
  simp

variable [FiniteDimensional ℝ E]

/-- Diffeomorphism transport of total convexity: if `A ⊆ M` is totally convex and
`Φ : M ≃ₘ^∞⟮I, J⟯ N` is a smooth diffeomorphism, then the image of `A` in
`WithMetric (pushforwardMetric Φ)` (equipped with the pushed-forward connection `Φ_* ∇`) is
totally convex. -/
theorem pushforwardMetric_isTotallyConvex_image {A : Set M} (hA : IsTotallyConvex I A)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    IsTotallyConvex J ((pushforwardRiemannianIsometry (I := I) (J := J) Φ) '' A) :=
  isTotallyConvex_image_isometry hA (pushforwardRiemannianIsometry (I := I) (J := J) Φ)

/-- Diffeomorphism invariance of geodesic $\varphi$-convexity: if `f : M → ℝ` is geodesic
$\varphi$-convex on `A` and `Φ : M ≃ₘ^∞⟮I, J⟯ N` is a smooth diffeomorphism, then `f ∘ Φ⁻¹` is
geodesic $\varphi$-convex on `Φ(A)` with respect to the pushed-forward metric and Levi-Civita
connection `Φ_* ∇` on `WithMetric (pushforwardMetric Φ)`. -/
theorem GeodesicPhiConvexOn.comp_symm_pushforwardMetric
    {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ} (hf : GeodesicPhiConvexOn I φ A f)
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) :
    GeodesicPhiConvexOn J φ
      ((pushforwardRiemannianIsometry (I := I) (J := J) Φ) '' A)
      (f ∘ (pushforwardRiemannianIsometry (I := I) (J := J) Φ).symm) :=
  hf.comp_symm_isometry (pushforwardRiemannianIsometry (I := I) (J := J) Φ)

end PushforwardMetricInvariance

/-! ### Continuity on the interior of a convex set in `E` -/

section EuclideanContinuity

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every convex nonempty subset of a finite-dimensional real inner product space is totally
convex for the standard flat Riemannian metric. -/
theorem isTotallyConvex_of_convex {B : Set F} (hne : B.Nonempty) (hB : Convex ℝ B) :
    IsTotallyConvex 𝓘(ℝ, F) B := by
  refine ⟨hne, fun γ hγ h0 h1 t ht ↦ ?_⟩
  obtain ⟨p, v, hpv⟩ :=
    (isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
      isPreconnected_Icc).mp hγ
  have hp : γ 0 = p := by simpa using hpv ⟨le_rfl, zero_le_one⟩
  have hpv1 : γ 1 = p + v := by simpa using hpv ⟨zero_le_one, le_rfl⟩
  have hγt : γ t = (1 - t) • γ 0 + t • γ 1 := by
    rw [hpv ht, hp, hpv1, smul_add, sub_smul, one_smul]
    dsimp only
    abel
  rw [hγt]
  exact hB h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- A geodesic $\varphi$-convex function on a convex subset `B` of a finite-dimensional inner
product space satisfies the affine $\varphi$-convexity inequality along straight segments. -/
theorem GeodesicPhiConvexOn.apply_affine_le {φ : ℝ → ℝ → ℝ} {B : Set F} {f : F → ℝ}
    (hf : GeodesicPhiConvexOn 𝓘(ℝ, F) φ B f) {x y : F} (hx : x ∈ B) (hy : y ∈ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) • x + t • y) ≤ f x + t * φ (f y) (f x) := by
  set γ : ℝ → F := fun s ↦ x + s • (y - x)
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, F) γ (Icc (0 : ℝ) 1) :=
    (isGeodesicCurveOnFrom_add_smul x (y - x)).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  have h0 : γ 0 = x := by simp [γ]
  have h1 : γ 1 = y := by simp [γ]
  have hle := hf.2 hγ (h0 ▸ hx) (h1 ▸ hy) ht
  rw [h0, h1] at hle
  have hrew : γ t = (1 - t) • x + t • y := by
    simp only [γ, smul_sub, sub_smul, one_smul]
    abel
  rwa [hrew] at hle

/-- Euclidean interior continuity: let `B` be a subset of a finite-dimensional real inner product
space `F`, let `f : F → ℝ` be geodesic $\varphi$-convex on `B`, and suppose `φ` is bounded above
on `f '' B ×ˢ f '' B` by `M_φ`. Then `f` is locally Lipschitz on `interior B` and hence continuous
on `interior B`. -/
theorem GeodesicPhiConvexOn.continuousOn_interior_euclidean {φ : ℝ → ℝ → ℝ} {B : Set F}
    {f : F → ℝ} (hf : GeodesicPhiConvexOn 𝓘(ℝ, F) φ B f)
    (Mφ : ℝ) (hMφ : ∀ x ∈ B, ∀ y ∈ B, φ (f x) (f y) ≤ Mφ) :
    ContinuousOn f (interior B) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨a, ha⟩ ↦ ?_
  -- Find a ball `Metric.ball a h ⊆ interior B` and pick `r = h / 3`, `ε = h / 3`.
  obtain ⟨h, hh, hball⟩ := Metric.isOpen_iff.mp isOpen_interior a ha
  set r := h / 3
  set ε := h / 3
  have hr : 0 < r := by positivity
  have hε : 0 < ε := by positivity
  set M₀ := max Mφ 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right Mφ 0
  have hM₀_ge : ∀ x ∈ B, ∀ y ∈ B, φ (f x) (f y) ≤ M₀ := fun x hx y hy ↦
    (hMφ x hx y hy).trans (le_max_left Mφ 0)
  have hsub_closed : closedBall a (r + ε) ⊆ B := by
    refine (closedBall_subset_ball ?_).trans (hball.trans interior_subset)
    simp only [r, ε]; linarith
  -- Prove the Lipschitz bound `|f x - f y| ≤ (M₀ / ε) * ‖y - x‖` for `x, y ∈ closedBall a r`.
  have hhalf : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r,
      f y - f x ≤ (M₀ / ε) * ‖y - x‖ := by
    intro x hx y hy
    by_cases hxy : y = x
    · subst hxy; simp
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    set z : F := y + (ε / ‖y - x‖) • (y - x)
    set t : ℝ := ‖y - x‖ / (ε + ‖y - x‖)
    have hden_pos : 0 < ε + ‖y - x‖ := by linarith
    have ht0 : 0 ≤ t := div_nonneg hnorm_pos.le hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hz_mem : z ∈ closedBall a (r + ε) := by
      rw [mem_closedBall, dist_eq_norm]
      have hy_dist : ‖y - a‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hy
      have hz_sub : z - a = (y - a) + (ε / ‖y - x‖) • (y - x) := by simp only [z]; abel
      rw [hz_sub]
      calc
        ‖(y - a) + (ε / ‖y - x‖) • (y - x)‖
            ≤ ‖y - a‖ + ‖(ε / ‖y - x‖) • (y - x)‖ := norm_add_le _ _
        _ = ‖y - a‖ + |ε / ‖y - x‖| * ‖y - x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖y - a‖ + ε := by
              rw [abs_of_pos (div_pos hε hnorm_pos), div_mul_cancel₀ _ hnorm_pos.ne']
        _ ≤ r + ε := by linarith
    have hy_comb : (1 - t) • x + t • z = y := by
      set c : ℝ := ε / (ε + ‖y - x‖)
      have h1mt : 1 - t = c := by
        simp only [t, c]
        field_simp [hden_pos.ne']
        ring
      have htz : t * (ε / ‖y - x‖) = c := by
        simp only [t, c]
        field_simp [hden_pos.ne', hnorm_pos.ne']
      have hcoeff : c + t = 1 := by
        rw [← h1mt]
        ring
      calc
        (1 - t) • x + t • z
            = c • x + (t • y + c • (y - x)) := by
              simp only [z, h1mt, smul_add, smul_smul, htz]
        _ = (c • x + c • (y - x)) + t • y := by abel
        _ = c • (x + (y - x)) + t • y := by rw [← smul_add]
        _ = c • y + t • y := by rw [add_sub_cancel]
        _ = (c + t) • y := by rw [add_smul]
        _ = (1 : ℝ) • y := by rw [hcoeff]
        _ = y := one_smul _ _
    have hxB : x ∈ B := hsub_closed (closedBall_subset_closedBall (by linarith) hx)
    have hzB : z ∈ B := hsub_closed hz_mem
    have hle := hf.apply_affine_le hxB hzB ⟨ht0, ht1⟩
    rw [hy_comb] at hle
    have hstep1 : f y - f x ≤ t * M₀ := by
      have hφ := hM₀_ge z hzB x hxB
      have := mul_le_mul_of_nonneg_left hφ ht0
      linarith
    have ht_le : t ≤ ‖y - x‖ / ε := by
      simp only [t]
      exact div_le_div_of_nonneg_left hnorm_pos.le hε (by linarith)
    calc
      f y - f x ≤ t * M₀ := hstep1
      _ ≤ (‖y - x‖ / ε) * M₀ := mul_le_mul_of_nonneg_right ht_le hM₀_nonneg
      _ = (M₀ / ε) * ‖y - x‖ := by ring
  -- Deduce continuity at `⟨a, ha⟩` from the Lipschitz bound on `closedBall a r`.
  rw [Metric.continuousAt_iff]
  intro δ hδ
  set K := M₀ / ε
  have hK : 0 ≤ K := div_nonneg hM₀_nonneg hε.le
  refine ⟨min r (δ / (K + 1)), lt_min hr (div_pos hδ (by linarith)), fun ⟨y, hy⟩ hdist ↦ ?_⟩
  have hya : dist y a < min r (δ / (K + 1)) := by simpa [Subtype.dist_eq] using hdist
  have hy_closed : y ∈ closedBall a r := by
    rw [mem_closedBall]
    exact (lt_of_lt_of_le hya (min_le_left _ _)).le
  have ha_closed : a ∈ closedBall a r := mem_closedBall_self hr.le
  have h1 := hhalf a ha_closed y hy_closed
  have h2 := hhalf y hy_closed a ha_closed
  rw [norm_sub_rev] at h2
  simp only [Set.domRestrict_apply, Real.dist_eq, abs_lt]
  have hnorm_lt : ‖y - a‖ < δ / (K + 1) := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le hya (min_le_right _ _)
  have hK_bound : K * ‖y - a‖ < δ := by
    have hK1 : 0 < K + 1 := by linarith
    calc
      K * ‖y - a‖ ≤ (K + 1) * ‖y - a‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (δ / (K + 1)) := mul_lt_mul_of_pos_left hnorm_lt hK1
      _ = δ := mul_div_cancel₀ _ hK1.ne'
  constructor <;> linarith

end EuclideanContinuity

/-! ### Sequential suprema, limits, and series of bifunctions -/

section AnalyticProperties

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise supremum for sequentially upper bounded bifunctions: let `A ⊆ M` be totally convex,
let `φ` be sequentially upper bounded, and let `f : ℕ → M → ℝ` be a sequence of geodesic
$\varphi$-convex functions on `A` such that for each `x ∈ A`, the sequence `n ↦ f n x` is bounded
above (so `⨆ n, f n x` exists in `ℝ`). Then `x ↦ ⨆ n, f n x` is geodesic $\varphi$-convex on `A`.
-/
theorem geodesicPhiConvexOn_iSup_of_sequentiallyUpperBounded
    {φ : ℝ → ℝ → ℝ} {A : Set M} (hA : IsTotallyConvex I A)
    (hφ : IsSequentiallyUpperBounded φ) {f : ℕ → M → ℝ}
    (hf : ∀ n, GeodesicPhiConvexOn I φ A (f n))
    (hbddAbove : ∀ x ∈ A, BddAbove (range fun n ↦ f n x)) :
    GeodesicPhiConvexOn I φ A (fun x ↦ ⨆ n, f n x) := by
  refine ⟨hA, fun γ hγ h0 h1 t ht ↦ ?_⟩
  have hmono : IsNonDecreasingBifunction φ := hφ.isNonDecreasingBifunction
  refine ciSup_le fun n ↦ ?_
  calc
    f n (γ t) ≤ f n (γ 0) + t * φ (f n (γ 1)) (f n (γ 0)) := (hf n).2 hγ h0 h1 ht
    _ ≤ (⨆ k, f k (γ 0)) + t * φ (⨆ k, f k (γ 1)) (⨆ k, f k (γ 0)) :=
      add_le_add (le_ciSup (hbddAbove _ h0) n)
        (mul_le_mul_of_nonneg_left
          (hmono (le_ciSup (hbddAbove _ h1) n) (le_ciSup (hbddAbove _ h0) n)) ht.1)

/-- Pointwise limit of bifunctions: if `f : M → ℝ` is geodesic `φ n`-convex on `A` for each `n : ℕ`
and `φ n a b → φ a b` pointwise as `n → ∞`, then `f` is geodesic `φ`-convex on `A`. -/
theorem geodesicPhiConvexOn_of_tendsto {φ_seq : ℕ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {A : Set M} {f : M → ℝ}
    (hf : ∀ n, GeodesicPhiConvexOn I (φ_seq n) A f)
    (hlim : ∀ a b : ℝ, Tendsto (fun n ↦ φ_seq n a b) atTop (𝓝 (φ a b))) :
    GeodesicPhiConvexOn I φ A f := by
  refine ⟨(hf 0).1, fun γ hγ h0 h1 t ht ↦ ?_⟩
  have htend : Tendsto (fun n ↦ f (γ 0) + t * φ_seq n (f (γ 1)) (f (γ 0))) atTop
      (𝓝 (f (γ 0) + t * φ (f (γ 1)) (f (γ 0)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (hlim (f (γ 1)) (f (γ 0))))
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hf n).2 hγ h0 h1 ht)

/-- Convergent series of bifunctions: if `f : M → ℝ` is geodesic
`(∑ i ∈ Finset.range (n + 1), φ_seq i)`-convex on `A` for each `n : ℕ` and
`∑' i, φ_seq i a b = φ a b` (in the sense of `HasSum`), then `f` is geodesic `φ`-convex on `A`. -/
theorem geodesicPhiConvexOn_of_hasSum {φ_seq : ℕ → ℝ → ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    {A : Set M} {f : M → ℝ}
    (hf : ∀ n : ℕ, GeodesicPhiConvexOn I (fun a b ↦ ∑ i ∈ Finset.range (n + 1), φ_seq i a b) A f)
    (hsum : ∀ a b : ℝ, HasSum (fun i ↦ φ_seq i a b) (φ a b)) :
    GeodesicPhiConvexOn I φ A f :=
  geodesicPhiConvexOn_of_tendsto hf fun a b ↦
    (hsum a b).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

end AnalyticProperties

/-! ### Local minimum criterion on a complete Riemannian manifold -/

section LocalMinimum

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- Local minimum criterion on a complete Riemannian manifold: let `M` be a complete Riemannian
manifold, `A ⊆ M` totally convex, and `f : M → ℝ` geodesic $\varphi$-convex on `A`. If `f` attains
a local minimum at an interior point `x₀ ∈ interior A`, then `0 ≤ φ (f x) (f x₀)` for every
`x ∈ A`. -/
theorem GeodesicPhiConvexOn.phi_nonneg_of_isLocalMin {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hf : GeodesicPhiConvexOn I φ A f) {x₀ : M} (hx₀ : x₀ ∈ interior A)
    (hmin : IsLocalMin f x₀) :
    ∀ x ∈ A, 0 ≤ φ (f x) (f x₀) := by
  intro x hx
  -- By Hopf–Rinow on the complete Riemannian manifold `M`, `x₀` and `x` are joined by a
  -- Levi-Civita geodesic segment `γ : [0, 1] → M`.
  obtain ⟨v, hv_exp, _⟩ := exists_riemannianExp_eq_and_norm_eq_dist
    (I := I) (expDomain_eq_univ_of_completeSpace x₀) x
  set γ : ℝ → M := maximalGeodesic I M x₀ v
  have hmax := isGeodesicCurveOnFrom_maximalGeodesic_univ (I := I) x₀ v
  have hγ : IsGeodesicCurveOn I γ (Icc (0 : ℝ) 1) :=
    hmax.isGeodesicCurveOn.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  have hγ0 : γ 0 = x₀ := hmax.base_eq
  have hγ1 : γ 1 = x := by
    change maximalGeodesic I M x₀ v 1 = x
    simpa [riemannianExp_def] using hv_exp
  -- Since `γ` is continuous on `[0, 1]` and `γ 0 = x₀`, for sufficiently small `ξ ∈ (0, 1]`
  -- we have `f x₀ ≤ f (γ ξ)`.
  have hcont0 : ContinuousWithinAt γ (Icc (0 : ℝ) 1) 0 :=
    hγ.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  rw [ContinuousWithinAt, hγ0] at hcont0
  have hev_min : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), f x₀ ≤ f (γ t) :=
    hcont0.eventually hmin
  have hsub : 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_mono 0 Ioo_subset_Icc_self
  have hneBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩)
  have hev_mem : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hev_both : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) 1] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ f x₀ ≤ f (γ t) :=
    hev_mem.and (hev_min.filter_mono hsub)
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := hev_both.exists
  have hle := hf.2 hγ (hγ0 ▸ interior_subset hx₀) (hγ1 ▸ hx) ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  rw [hγ0, hγ1] at hle
  have hprod : 0 ≤ ξ * φ (f x) (f x₀) := by linarith
  exact nonneg_of_mul_nonneg_right hprod hξ_mem.1

end LocalMinimum

/-! ### Interior continuity on a Riemannian manifold -/

section ManifoldContinuity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Interior continuity on a Riemannian manifold: let `M` be a smooth Hausdorff boundaryless
Riemannian manifold, `A ⊆ M` totally convex, `f : M → ℝ` geodesic $\varphi$-convex on `A`, and `φ`
bounded above on `f '' A ×ˢ f '' A` by `M_φ`. Then `f` is continuous on `interior A`.

The proof works intrinsically on the curved manifold `M` using a normal exponential ball
`Metric.ball 0 s₀` at each `a ∈ interior A` (`exists_isNormalDomain_ball`): for `y = exp_a v` near
`a`, extending the radial geodesic `σ(s) = exp_a (s • u)` (with `‖u‖ = s₀ / 2`) across `[-1, 1]`
gives both `f y - f a ≤ τ * max M_φ 0` along `[0, 1]` and `f a - f y ≤ τ * max M_φ 0` along the
reversed chord from `τ` to `-1`. -/
theorem GeodesicPhiConvexOn.continuousOn_interior {φ : ℝ → ℝ → ℝ} {A : Set M} {f : M → ℝ}
    (hf : GeodesicPhiConvexOn I φ A f)
    (Mφ : ℝ) (hMφ : ∀ x ∈ A, ∀ y ∈ A, φ (f x) (f y) ≤ Mφ) :
    ContinuousOn f (interior A) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  set M₀ := max Mφ 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right Mφ 0
  have hM₀_ge : ∀ x ∈ A, ∀ y ∈ A, φ (f x) (f y) ≤ M₀ := fun x hx y hy ↦
    (hMφ x hx y hy).trans (le_max_left Mφ 0)
  obtain ⟨R, hR, hR_norm⟩ := exists_isNormalDomain_ball (I := I) (M := M) a
  have hexp_cont : ContinuousAt (riemannianExp I M a) 0 :=
    (contMDiffOn_riemannianExp a).continuousOn.continuousAt
      ((isOpen_expDomain a).mem_nhds (zero_mem_expDomain a))
  have hpre_int : (riemannianExp I M a) ⁻¹' interior A ∈ 𝓝 (0 : TangentSpace I a) := by
    refine hexp_cont.preimage_mem_nhds ?_
    rw [riemannianExp_zero]
    exact isOpen_interior.mem_nhds ha
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hpre_int
  set s₀ := min R (r₁ / 2)
  have hs₀_pos : 0 < s₀ := lt_min hR (half_pos hr₁_pos)
  have hs₀_le_R : s₀ ≤ R := min_le_left _ _
  have hnorm : IsNormalDomain I M a (Metric.ball 0 s₀) :=
    hR_norm.ball (Metric.ball_subset_ball hs₀_le_R) hs₀_pos
  have hexp_sub_A : riemannianExp I M a '' Metric.ball 0 s₀ ⊆ A := by
    rintro _ ⟨v, hv, rfl⟩
    have hv_r₁ : v ∈ Metric.ball (0 : TangentSpace I a) r₁ := by
      rw [mem_ball_zero_iff] at hv ⊢
      have : s₀ ≤ r₁ / 2 := min_le_right _ _
      linarith
    exact interior_subset (hr₁_sub hv_r₁)
  set ρ := s₀ / 2
  have hρ_pos : 0 < ρ := half_pos hs₀_pos
  have hρ_lt_s₀ : ρ < s₀ := half_lt_self hs₀_pos
  have hlog_at_a : ContinuousAt (riemannianLog I M a (Metric.ball 0 s₀)) a :=
    hnorm.continuousOn_riemannianLog.continuousAt (hnorm.isOpen_image.mem_nhds hnorm.self_mem_image)
  have hlog_self : riemannianLog I M a (Metric.ball 0 s₀) a = 0 := by
    simpa using hnorm.riemannianLog_riemannianExp hnorm.zero_mem
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set δ_v := min ρ (ρ * ε / (M₀ + 1))
  have hδ_v_pos : 0 < δ_v := lt_min hρ_pos (div_pos (mul_pos hρ_pos hε) (by linarith))
  have hball_nhds :
      Metric.ball (0 : TangentSpace I a) δ_v ∈ 𝓝 (riemannianLog I M a (Metric.ball 0 s₀) a) := by
    rw [hlog_self]
    exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_v_pos)
  filter_upwards [hnorm.image_mem_nhds, hlog_at_a hball_nhds] with y hy_im hy_log
  rw [Real.dist_eq, abs_lt]
  set v := riemannianLog I M a (Metric.ball 0 s₀) y
  have hy_eq : riemannianExp I M a v = y := riemannianExp_riemannianLog hy_im
  have hv_lt_δ : ‖v‖ < δ_v := by simpa [v, mem_ball_zero_iff] using hy_log
  by_cases hv0 : v = 0
  · have hya : y = a := by rw [← hy_eq, hv0, riemannianExp_zero]
    subst hya
    simp [hε]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hv_lt_ρ : ‖v‖ < ρ := hv_lt_δ.trans_le (min_le_left _ _)
  set u : TangentSpace I a := (ρ / ‖v‖) • v
  have hu_norm : ‖u‖ = ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ_pos hv_pos),
      div_mul_cancel₀ _ hv_pos.ne']
  have hu_ball : u ∈ Metric.ball (0 : TangentSpace I a) s₀ := by
    rw [mem_ball_zero_iff, hu_norm]
    exact hρ_lt_s₀
  have hnegu_ball : -u ∈ Metric.ball (0 : TangentSpace I a) s₀ := by
    rw [mem_ball_zero_iff, norm_neg, hu_norm]
    exact hρ_lt_s₀
  -- Show `[-1, 1] ⊆ geodesicInterval I M a u`.
  have h1_int : (1 : ℝ) ∈ geodesicInterval I M a u :=
    hnorm.mem_geodesicInterval hu_ball zero_le_one le_rfl
  have hm1_int : (-1 : ℝ) ∈ geodesicInterval I M a u := by
    rw [mem_geodesicInterval_iff_smul_mem_expDomain, neg_one_smul]
    exact hnorm.subset_expDomain hnegu_ball
  have hIcc_sub : Icc (-1 : ℝ) 1 ⊆ geodesicInterval I M a u :=
    ordConnected_geodesicInterval.out hm1_int h1_int
  set σ : ℝ → M := maximalGeodesic I M a u
  have hσ_geo : IsGeodesicCurveOn I σ (Icc (-1 : ℝ) 1) :=
    (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) a u).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) hIcc_sub
  have hσ0 : σ 0 = a :=
    (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) a u).base_eq
  have hσ_val : ∀ s : ℝ, σ s = riemannianExp I M a (s • u) := fun s ↦
    (riemannianExp_smul a u s).symm
  set τ : ℝ := ‖v‖ / ρ
  have hτ_pos : 0 < τ := div_pos hv_pos hρ_pos
  have hτ_lt1 : τ < 1 := (div_lt_one hρ_pos).mpr hv_lt_ρ
  have hτu : τ • u = v := by
    simp only [τ, u, smul_smul]
    have h1 : (‖v‖ / ρ) * (ρ / ‖v‖) = 1 := by field_simp [hρ_pos.ne', hv_pos.ne']
    rw [h1, one_smul]
  have hστ : σ τ = y := by
    rw [hσ_val τ, hτu, hy_eq]
  have haA : a ∈ A := interior_subset ha
  have hyA : y ∈ A := hexp_sub_A hy_im
  have hσ1A : σ 1 ∈ A := by
    rw [hσ_val 1, one_smul]
    exact hexp_sub_A ⟨u, hu_ball, rfl⟩
  have hσm1A : σ (-1) ∈ A := by
    rw [hσ_val (-1), neg_one_smul]
    exact hexp_sub_A ⟨-u, hnegu_ball, rfl⟩
  -- 1) Forward geodesic `σ` restricted to `[0, 1]` gives `f y - f a ≤ τ * M₀`.
  have hσ_01 : IsGeodesicCurveOn I σ (Icc (0 : ℝ) 1) :=
    hσ_geo.mono (uniqueDiffOn_Icc zero_lt_one) (Icc_subset_Icc (by norm_num) le_rfl)
  have hupper : f y - f a ≤ τ * M₀ := by
    have hle := hf.2 hσ_01 (hσ0 ▸ haA) hσ1A ⟨hτ_pos.le, hτ_lt1.le⟩
    rw [hστ, hσ0] at hle
    have hφ_le := hM₀_ge (σ 1) hσ1A a haA
    have hmul := mul_le_mul_of_nonneg_left hφ_le hτ_pos.le
    linarith
  -- 2) Reparametrize `σ` affinely from `τ` to `-1`: `γ₂(s) = σ((-1 - τ) * s + τ)` on `[0, 1]`.
  set γ₂ : ℝ → M := σ ∘ fun s : ℝ ↦ (-1 - τ) * s + τ
  have hmaps2 : MapsTo (fun s : ℝ ↦ (-1 - τ) * s + τ) (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    intro s hs
    exact ⟨by nlinarith [hs.1, hs.2, hτ_pos], by nlinarith [hs.1, hs.2, hτ_lt1]⟩
  have hγ₂_geo : IsGeodesicCurveOn I γ₂ (Icc (0 : ℝ) 1) :=
    hσ_geo.comp_affine (-1 - τ) τ (uniqueDiffOn_Icc zero_lt_one) hmaps2
  have hγ₂0 : γ₂ 0 = y := by simp [γ₂, hστ]
  have hγ₂1 : γ₂ 1 = σ (-1) := by
    simp only [γ₂, Function.comp_apply]
    congr 1
    ring
  set lam : ℝ := τ / (1 + τ)
  have hlam0 : 0 ≤ lam := div_nonneg hτ_pos.le (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hγ₂_lam : γ₂ lam = a := by
    have harg : (-1 - τ) * lam + τ = 0 := by
      simp only [lam]
      have hden : 1 + τ ≠ 0 := by linarith
      field_simp [hden]
      ring
    simp [γ₂, harg, hσ0]
  have hlower : f a - f y ≤ τ * M₀ := by
    have hle := hf.2 hγ₂_geo (hγ₂0 ▸ hyA) (hγ₂1 ▸ hσm1A) ⟨hlam0, hlam1⟩
    rw [hγ₂_lam, hγ₂0, hγ₂1] at hle
    have hφ_le := hM₀_ge (σ (-1)) hσm1A y hyA
    have hlam_le_τ : lam ≤ τ := by
      simp only [lam]
      exact div_le_self hτ_pos.le (by linarith)
    have hmul1 : lam * φ (f (σ (-1))) (f y) ≤ lam * M₀ :=
      mul_le_mul_of_nonneg_left hφ_le hlam0
    have hmul2 : lam * M₀ ≤ τ * M₀ :=
      mul_le_mul_of_nonneg_right hlam_le_τ hM₀_nonneg
    linarith
  -- Combine `τ * M₀ < ε`.
  have hτ_bound : τ * M₀ < ε := by
    have hv_lt2 : ‖v‖ < ρ * ε / (M₀ + 1) := hv_lt_δ.trans_le (min_le_right _ _)
    have hτ_lt : τ < ε / (M₀ + 1) := by
      simp only [τ]
      rw [div_lt_iff₀ hρ_pos]
      have heq : ε / (M₀ + 1) * ρ = ρ * ε / (M₀ + 1) := by ring
      linarith
    have hM1_pos : 0 < M₀ + 1 := by linarith
    calc
      τ * M₀ ≤ τ * (M₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
      _ < (ε / (M₀ + 1)) * (M₀ + 1) := mul_lt_mul_of_pos_right hτ_lt hM1_pos
      _ = ε := div_mul_cancel₀ ε hM1_pos.ne'
  constructor <;> linarith

end ManifoldContinuity

end

end Papers.arxiv_1706_05841
