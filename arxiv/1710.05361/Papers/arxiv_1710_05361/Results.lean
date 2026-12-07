module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   Akhlad Iqbal, "A note on $p^\lambda$-convex set in a complete Riemannian manifold",
   arXiv:1710.05361v2, https://arxiv.org/abs/1710.05361. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1710_05361.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Hessian.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback

/-!
# Main Results, Repaired Statements, and Euclidean Counterexamples for $p^\lambda$-Convexity

This file formalizes the main theorems, propositions, corollaries, finite-set non-convexity
remarks, Euclidean counterexamples, and repaired statements on radial contractions and
$p^\lambda$-convexity in complete Riemannian manifolds and finite-dimensional real inner-product
spaces, under standard Lean axioms, following `arXiv:1710.05361v2`.

## Main declarations

In `namespace Papers.arxiv_1710_05361`:

* Equivalence of geodesic convexity and total $p$-convexity:
  `isGeodesicallyConvex_iff_forall_exists_directionFunction_of_nonempty`,
  `isGeodesicallyConvex_iff_forall_isTotallyPConvexWith_of_nonempty`,
  `isGeodesicallyConvex_iff_forall_exists_directionFunction`,
  `isGeodesicallyConvex_iff_forall_isTotallyPConvex_of_nonempty`,
  `isGeodesicallyConvex_iff_forall_isTotallyPConvex`.
* Euclidean radial contractions, finite-set non-convexity, and repaired invariance equivalences:
  `exists_euclidean_contraction_isPLambdaConvex_not_self`,
  `isPLambdaConvex_euclideanRadialContractionSet_iff`,
  `isPLambdaConvex_iff_euclideanRadialContractionSet`,
  `exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet`,
  `isPLambdaConvex_iff_euclideanRadialContractionSet_euclidean`,
  `mem_and_exists_isPLambdaConvex_iff_euclideanRadialContractionSet`,
  `not_isPLambdaConvex_of_finite_of_one_lt_encard`,
  `not_isPLambdaConvex_of_finite_of_two_lt_encard`,
  `not_isPLambdaConvex_euclidean_of_finite_of_two_lt_encard`.
* Interior-point $p^\lambda$-convexity, locally geodesically convex balls, and unbounded
  counterexample:
  `exists_interior_mem_forall_not_isPLambdaConvex_euclidean`,
  `exists_isGeodesicallyConvex_ball`,
  `exists_isGeodesicallyConvex_ball_of_completeSpace`,
  `exists_zeta_forall_isPLambdaConvexWith_of_isBounded`,
  `exists_zeta_forall_isPLambdaConvex_of_isBounded`,
  `exists_zeta_forall_isPLambdaConvex_of_compactSpace`.
* Semigroup law for radial contractions and power stability of $p^\lambda$-convexity:
  `DirectionFunction.apply_radialContraction`, `radialContraction_comp`,
  `radialContractionSet_comp`, `IsPLambdaConvexWith.pow`, `IsPLambdaConvex.pow`,
  `exists_isPLambdaConvex_not_pow_zero`.
* Arbitrary intersections of $p^\lambda$-convex sets and strong $p^\lambda$-convexity:
  `isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic`,
  `isPLambdaConvex_iInter_of_unique_minimizingGeodesic`,
  `isPLambdaConvex_iInter_model_space`, `IsStronglyPLambdaConvexWith`,
  `IsStronglyPLambdaConvexWith.toIsPLambdaConvexWith`,
  `isStronglyPLambdaConvexWith_iInter`, `isStronglyPLambdaConvexWith_model_space_iff`.
* Geodesically convex subsets of $p^\lambda$-convex sets and Euclidean counterexamples:
  `exists_isPLambdaConvex_not_exists_subset_mem`,
  `exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion`,
  `exists_isGeodesicallyConvex_subset_of_isPLambdaConvex`,
  `exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex`.

## Source correspondence

* `p_lambda_function.tex`, Theorem 2.1 & Corollary 2.1.1 (lines 107–121):
  `isGeodesicallyConvex_iff_forall_exists_directionFunction`,
  `isGeodesicallyConvex_iff_forall_isTotallyPConvex` (and `A.Nonempty` generalizations).
* `p_lambda_function.tex`, Proposition 2.2 & finite-set remark (lines 125–130, 135):
  `exists_euclidean_contraction_isPLambdaConvex_not_self`,
  `isPLambdaConvex_euclideanRadialContractionSet_iff`,
  `exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet`,
  `not_isPLambdaConvex_of_finite_of_two_lt_encard`.
* `p_lambda_function.tex`, Proposition 2.3 (lines 136–141):
  `exists_interior_mem_forall_not_isPLambdaConvex_euclidean`,
  `exists_isGeodesicallyConvex_ball`, `exists_zeta_forall_isPLambdaConvexWith_of_isBounded`,
  `exists_zeta_forall_isPLambdaConvex_of_compactSpace`.
* `p_lambda_function.tex`, Proposition 2.4 (lines 142–145):
  `DirectionFunction.apply_radialContraction`, `radialContraction_comp`,
  `radialContractionSet_comp`.
* `p_lambda_function.tex`, Proposition 2.5 (lines 146–151, with positive-integer convention
  `1 ≤ n` matching the proof's $m$-fold composition): `IsPLambdaConvexWith.pow`,
  `IsPLambdaConvex.pow`, `exists_isPLambdaConvex_not_pow_zero`.
* `p_lambda_function.tex`, Theorem 2.6 (lines 152–157):
  `isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic`,
  `isPLambdaConvex_iInter_of_unique_minimizingGeodesic`,
  `isPLambdaConvex_iInter_model_space`, `IsStronglyPLambdaConvexWith`,
  `isStronglyPLambdaConvexWith_iInter`.
* `p_lambda_function.tex`, Theorem 2.7 (lines 158–163):
  `exists_isPLambdaConvex_not_exists_subset_mem`,
  `exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion`,
  `exists_isGeodesicallyConvex_subset_of_isPLambdaConvex`,
  `exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex`.

## Formalization notes

* Proposition 2.2 (`p_lambda_function.tex`, lines 125–130) states that in $\mathbb{R}^n$, $A$ is
  $p^\lambda$-convex for a given $p \in A$ and $\lambda \in (0, 1]$ if and only if $C_p^\lambda(A)$
  is $p^{\lambda_1}$-convex for some $\lambda_1 \in (0, 1]$. Because $C_p^\lambda$ is an affine
  bijection fixing $p$ for $\lambda \neq 0$, $C_p^\lambda(A)$ is $p^{\lambda_1}$-convex if and only
  if $A$ is $p^{\lambda_1}$-convex (`isPLambdaConvex_euclideanRadialContractionSet_iff`). Taking
  $\lambda_1 < \lambda$ allows $C_p^\lambda(A)$ to be $p^{\lambda_1}$-convex while $A$ is not
  $p^\lambda$-convex (`exists_euclidean_contraction_isPLambdaConvex_not_self`). Matching exponents
  ($\lambda_1 = \lambda$) or quantifying existentially on both sides restores the equivalence.
* Proposition 2.3 (`p_lambda_function.tex`, lines 136–141) takes $\zeta = \inf_{x \in A} \lambda_x$
  without assuming $A$ is bounded; for unbounded $A$, this infimum can be $0$ even in
  $\mathbb{R}^2$ (`exists_interior_mem_forall_not_isPLambdaConvex_euclidean`). Adding boundedness of
  $A$ (automatic when $M$ is compact) yields a uniform $\zeta \in (0, 1]$ via locally geodesically
  convex normal balls (`exists_zeta_forall_isPLambdaConvexWith_of_isBounded`).
* Theorem 2.6 (`p_lambda_function.tex`, lines 152–157) assumes each $A_i$ contains *some* minimizing
  geodesic between contracted points; when minimizing geodesics between contracted points are not
  unique (as on $\mathbb{S}^2$, formalized in `SphereExamples`), different $A_i$ can select distinct
  geodesic arcs whose intersection is disconnected. Intersection stability holds whenever minimizing
  geodesics are unique (`isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic`,
  `isPLambdaConvex_iInter_of_unique_minimizingGeodesic`, `isPLambdaConvex_iInter_model_space`) or
  under strong $p^\lambda$-convexity (`isStronglyPLambdaConvexWith_iInter`).
* Theorem 2.7 (`p_lambda_function.tex`, lines 158–163) requires $p \in A$ in order for a subset
  $V \subseteq A$ to contain $p$ (`exists_isPLambdaConvex_not_exists_subset_mem`), and the union of
  contracted pairwise segments defined in its proof need not be geodesically convex even when
  $p \in A$ (`exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion`). When $p \in A$, the
  minimizing geodesic segment from $p = \eta_p C^\lambda(p)$ to $\eta_p C^\lambda(x)$ for any
  $x \in A$ provides a geodesically convex subset $V \subseteq A$ containing $p$, which is
  nondegenerate whenever $A$ contains a point distinct from $p$
  (`exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex`).
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_1710_05361

section RiemannianManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Equivalence of geodesic convexity and total $p$-convexity -/

section Theorem21

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]

/-- From a geodesically convex set `A` and base point `p ∈ A`, construct a direction function `η`
at `p` along which `A` is totally $p$-convex. -/
private theorem exists_directionFunction_isTotallyPConvexWith_of_isGeodesicallyConvex
    {A : Set M} (hA : IsGeodesicallyConvex I A) {p : M} (hp : p ∈ A) :
    ∃ η : DirectionFunction I M p, IsTotallyPConvexWith η A := by
  classical
  have hchoice : ∀ x : M, x ∈ A →
      ∃ v ∈ minimizingInitialVelocities I M p x,
        ∃ γ : ℝ → M, TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A := by
    intro x hx
    obtain ⟨γ, hγmin, hγA⟩ := isGeodesicallyConvex_iff.1 hA hp hx
    obtain ⟨v, hv, hfrom⟩ := hγmin.exists_mem_minimizingInitialVelocities
    exact ⟨v, hv, γ, hfrom, hγA⟩
  let f : M → TangentSpace I p := fun x ↦
    if hx : x ∈ A then (hchoice x hx).choose
    else (minimizingInitialVelocities_nonempty (I := I) p x).some
  have hf : ∀ x : M, f x ∈ minimizingInitialVelocities I M p x := by
    intro x
    dsimp only [f]
    split_ifs with hx
    · exact (hchoice x hx).choose_spec.1
    · exact (minimizingInitialVelocities_nonempty (I := I) p x).some_mem
  let η : DirectionFunction I M p := ⟨f, hf⟩
  have hmemA : ∀ ⦃x⦄, x ∈ A → ∀ ⦃lam⦄, lam ∈ Set.Icc (0 : ℝ) 1 →
      radialContraction η lam x ∈ A := by
    intro x hx lam hlam
    obtain ⟨γ, hfrom, hγA⟩ := (hchoice x hx).choose_spec.2
    have hηx : η x = (hchoice x hx).choose := dite_eq_left hx
    rw [← hηx] at hfrom
    rw [← IsGeodesicCurveOnFrom.apply_eq_radialContraction η hfrom hlam]
    exact hγA lam hlam
  refine ⟨η, isTotallyPConvexWith_iff.2 ⟨⟨p, hp⟩, fun lam hlam ↦ ?_⟩⟩
  rw [isPLambdaConvexWith_iff]
  exact ⟨⟨p, hp⟩, fun _ hx _ hy ↦ isGeodesicallyConvex_iff.1 hA
    (hmemA hx (Set.Ioc_subset_Icc_self hlam)) (hmemA hy (Set.Ioc_subset_Icc_self hlam))⟩

/-- A nonempty subset `A` of a complete Riemannian manifold is geodesically convex if and only if
for every `p ∈ A` there exists a direction function `η` at `p` such that `A` is $p^\lambda$-convex
with respect to `η` for all `lam ∈ (0, 1]`. -/
theorem isGeodesicallyConvex_iff_forall_exists_directionFunction_of_nonempty
    {A : Set M} (hne : A.Nonempty) :
    IsGeodesicallyConvex I A ↔
      ∀ p ∈ A, ∃ η : DirectionFunction I M p,
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvexWith η lam A := by
  constructor
  · intro hA p hp
    obtain ⟨η, hη⟩ := exists_directionFunction_isTotallyPConvexWith_of_isGeodesicallyConvex hA hp
    exact ⟨η, (isTotallyPConvexWith_iff.1 hη).2⟩
  · intro h
    obtain ⟨p, hp⟩ := hne
    obtain ⟨η, hη⟩ := h p hp
    exact (isPLambdaConvexWith_one_iff.1 (hη 1 ⟨zero_lt_one, le_rfl⟩)).2

/-- A nonempty subset `A` of a complete Riemannian manifold is geodesically convex if and only if
for every `p ∈ A` there exists a direction function `η` at `p` such that `IsTotallyPConvexWith η A`
holds. -/
theorem isGeodesicallyConvex_iff_forall_isTotallyPConvexWith_of_nonempty
    {A : Set M} (hne : A.Nonempty) :
    IsGeodesicallyConvex I A ↔
      ∀ p ∈ A, ∃ η : DirectionFunction I M p, IsTotallyPConvexWith η A := by
  rw [isGeodesicallyConvex_iff_forall_exists_directionFunction_of_nonempty hne]
  refine forall₂_congr fun p hp ↦ exists_congr fun η ↦ ?_
  rw [isTotallyPConvexWith_iff]
  exact ⟨fun h ↦ ⟨⟨p, hp⟩, h⟩, And.right⟩

/-- A subset `A` of a complete Riemannian manifold containing more than two points (`2 < A.encard`)
is geodesically convex if and only if for every `p ∈ A` there exists a direction function `η` at `p`
such that `A` is $p^\lambda$-convex with respect to `η` for all `lam ∈ (0, 1]`. -/
theorem isGeodesicallyConvex_iff_forall_exists_directionFunction
    {A : Set M} (hA : 2 < A.encard) :
    IsGeodesicallyConvex I A ↔
      ∀ p ∈ A, ∃ η : DirectionFunction I M p,
        ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvexWith η lam A :=
  isGeodesicallyConvex_iff_forall_exists_directionFunction_of_nonempty
    (Set.encard_pos.1 (zero_lt_two.trans hA))

/-- A nonempty subset `A` of a complete Riemannian manifold is geodesically convex if and only if
it is totally $p$-convex for every `p ∈ A`. -/
theorem isGeodesicallyConvex_iff_forall_isTotallyPConvex_of_nonempty
    {A : Set M} (hne : A.Nonempty) :
    IsGeodesicallyConvex I A ↔ ∀ p ∈ A, IsTotallyPConvex I p A := by
  constructor
  · intro hA p hp
    obtain ⟨η, hη⟩ := exists_directionFunction_isTotallyPConvexWith_of_isGeodesicallyConvex hA hp
    exact hη.isTotallyPConvex
  · intro h
    obtain ⟨p, hp⟩ := hne
    have h1 := (isTotallyPConvex_iff.1 (h p hp)).2 1 ⟨zero_lt_one, le_rfl⟩
    exact (isPLambdaConvex_one_iff.1 h1).2

/-- A subset `A` of a complete Riemannian manifold containing more than two points (`2 < A.encard`)
is geodesically convex if and only if it is totally $p$-convex for every `p ∈ A`. -/
theorem isGeodesicallyConvex_iff_forall_isTotallyPConvex
    {A : Set M} (hA : 2 < A.encard) :
    IsGeodesicallyConvex I A ↔ ∀ p ∈ A, IsTotallyPConvex I p A :=
  isGeodesicallyConvex_iff_forall_isTotallyPConvex_of_nonempty
    (Set.encard_pos.1 (zero_lt_two.trans hA))

end Theorem21

/-! ### Locally geodesically convex balls and bounded interior-point $p^\lambda$-convexity -/

section WhiteheadBall

private theorem image_riemannianExp_ball_eq_metric_ball [I.Boundaryless] [IsRiemannianManifold I M]
    {p : M} {U : Set (TangentSpace I p)} (hN : TauCeti.Manifold.IsNormalDomain I M p U)
    {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.ball (0 : TangentSpace I p) ρ ⊆ U) :
    TauCeti.Manifold.riemannianExp I M p '' Metric.ball 0 ρ = Metric.ball p ρ := by
  rw [hN.image_riemannianExp_ball hsub]
  ext q
  rw [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hρ]

/-- Along any geodesic `γ` on `[0, 1]` staying inside an open set `U` where `φ` is smooth and has
nonnegative diagonal Riemannian Hessian, `φ ∘ γ` is convex on `[0, 1]`. -/
private theorem convexOn_comp_geodesic_of_hessian_nonneg {U : Set M} (hU : IsOpen U) {φ : M → ℝ}
    (hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ U) {γ : ℝ → M}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOn I γ (Set.Icc 0 1))
    (hγU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U)
    (hhess : ∀ q ∈ U, ∀ v : TangentSpace I q, 0 ≤ TauCeti.Manifold.hessian I φ q v v) :
    ConvexOn ℝ (Set.Icc 0 1) (φ ∘ γ) := by
  let f' : ℝ → ℝ := fun t ↦
    inner ℝ (TauCeti.Manifold.mgradient I φ (γ t)) (TauCeti.Manifold.curveVelocity I γ t)
  let f'' : ℝ → ℝ := fun t ↦
    TauCeti.Manifold.hessian I φ (γ t) (TauCeti.Manifold.curveVelocity I γ t)
      (TauCeti.Manifold.curveVelocity I γ t)
  have hcont : ContinuousOn (φ ∘ γ) (Set.Icc 0 1) :=
    hφ.continuousOn.comp hγ.continuousOn hγU
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc 0 1)
      hcont ?_ ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (hγ.mdifferentiableOn t htIcc).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hφt : ContMDiffAt I 𝓘(ℝ) ∞ φ (γ t) := hφ.contMDiffAt (hU.mem_nhds (hγU t htIcc))
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve (hφt.mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt)
    rw [← TauCeti.Manifold.inner_mgradient] at hd
    exact hd.hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
      (hγ.mdifferentiableOn t htIcc).mdifferentiableAt hnhds
    have hφt : ContMDiffAt I 𝓘(ℝ) ∞ φ (γ t) := hφ.contMDiffAt (hU.mem_nhds (hγU t htIcc))
    have : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hgrad : MDiffAt (T% (TauCeti.Manifold.mgradient I φ)) (γ t) :=
      (TauCeti.Manifold.contMDiffAt_mgradient (n := 1) (hφt.of_le (by simp))).mdifferentiableAt
        (by simp)
    have hV : DifferentiableAt ℝ
        (TauCeti.Manifold.sectionCoord ℝ (F := E) γ
          (fun r ↦ TauCeti.Manifold.mgradient I φ (γ r)) (γ t)) t :=
      TauCeti.Manifold.differentiableAt_sectionCoord γ _
        (hgrad.comp t hγt) (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hW : DifferentiableAt ℝ
        (TauCeti.Manifold.sectionCoord ℝ (F := E) γ
          (TauCeti.Manifold.curveVelocity I γ) (γ t)) t :=
      TauCeti.Manifold.differentiableAt_sectionCoord_curveVelocity γ
        (hγ.contMDiffOn.mono Set.Ioo_subset_Icc_self) isOpen_Ioo ht
    let cov := CovariantDerivative.leviCivitaConnection I M
    have hd := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I
        ).hasDerivAt_inner_alongCurve hγt hV hW
    have halongV : CovariantDerivative.alongCurve cov γ
        (fun r ↦ TauCeti.Manifold.mgradient I φ (γ r)) t =
          cov (TauCeti.Manifold.mgradient I φ) (γ t) (TauCeti.Manifold.curveVelocity I γ t) :=
      CovariantDerivative.alongCurve_pullback cov γ (TauCeti.Manifold.mgradient I φ)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγt) hgrad
    have halongW : CovariantDerivative.alongCurve cov γ (TauCeti.Manifold.curveVelocity I γ) t =
        0 := by
      rw [← CovariantDerivative.acceleration_def,
        ← CovariantDerivative.accelerationWithin_of_mem_nhds cov γ hnhds]
      exact hγ.accelerationWithin_eq_zero t htIcc
    rw [halongV, halongW, inner_zero_right, add_zero, ← TauCeti.Manifold.hessian_def] at hd
    exact hd.hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact hhess (γ t) (hγU t (Set.Ioo_subset_Icc_self ht)) _

/-- Near `p`, the squared norm of the Riemannian logarithm has nonnegative diagonal Hessian on a
sufficiently small metric ball `Metric.ball p δ`. -/
private theorem exists_hessian_sq_riemannianLog_nonneg [I.Boundaryless] [IsRiemannianManifold I M]
    (p : M) {R : ℝ} (hR : 0 < R)
    (hN : TauCeti.Manifold.IsNormalDomain I M p (Metric.ball 0 R)) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) R, ∀ q ∈ Metric.ball p δ, ∀ v : TangentSpace I q,
      0 ≤ TauCeti.Manifold.hessian I
        (fun y ↦ ‖TauCeti.Manifold.riemannianLog I M p (Metric.ball 0 R) y‖ ^ 2) q v v := by
  let B := Metric.ball (0 : TangentSpace I p) R
  let U := TauCeti.Manifold.riemannianExp I M p '' B
  let L := TauCeti.Manifold.riemannianLog I M p B
  let φ : M → ℝ := fun y ↦ ‖L y‖ ^ 2
  have hUopen : IsOpen U := hN.isOpen_image
  have hφ : ContMDiffOn I 𝓘(ℝ) ∞ φ U :=
    ((contDiff_norm_sq ℝ).contMDiff.contMDiffOn (s := Set.univ)).comp
      hN.contMDiffOn_riemannianLog (fun _ _ ↦ Set.mem_univ _)
  let dexp (u : TangentSpace I p) :
      TangentSpace I p →L[ℝ] TangentSpace I (TauCeti.Manifold.riemannianExp I M p u) :=
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) u).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap
  let Ψ : TangentSpace I p × TangentSpace I p → ℝ := fun z ↦
    TauCeti.Manifold.hessian I φ (TauCeti.Manifold.riemannianExp I M p z.1)
      (dexp z.1 z.2) (dexp z.1 z.2)
  have hΨ_cont : ∀ w : TangentSpace I p, ContinuousAt Ψ (0, w) := by
    intro w
    let ι : TangentSpace I p × TangentSpace I p →
        TangentBundle 𝓘(ℝ, TangentSpace I p) (TangentSpace I p) := fun z ↦
      TotalSpace.mk' (TangentSpace I p) z.1
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1).symm z.2)
    have hι : ContMDiff (𝓘(ℝ, TangentSpace I p).prod 𝓘(ℝ, TangentSpace I p))
        𝓘(ℝ, TangentSpace I p).tangent ∞ ι := by
      intro z
      rw [contMDiffAt_totalSpace_iff]
      refine ⟨contMDiffAt_fst, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
      filter_upwards with r
      rw [trivializationAt_model_space_apply]
      rfl
    have hexp0 : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞
        (TauCeti.Manifold.riemannianExp I M p) (ι (0, w)).1 :=
      TauCeti.Manifold.contMDiffAt_riemannianExp (TauCeti.Manifold.zero_mem_expDomain p)
    have htan : ContMDiffAt 𝓘(ℝ, TangentSpace I p).tangent I.tangent 0
        (tangentMap 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p)) (ι (0, w)) :=
      hexp0.contMDiffAt_tangentMap (by simp)
    let base : TangentSpace I p × TangentSpace I p → M :=
      fun z ↦ TauCeti.Manifold.riemannianExp I M p z.1
    have hP : ContMDiffAt (𝓘(ℝ, TangentSpace I p).prod 𝓘(ℝ, TangentSpace I p)) I.tangent 0
        (fun z : TangentSpace I p × TangentSpace I p ↦
          TotalSpace.mk' E (base z) (dexp z.1 z.2)) (0, w) :=
      (htan.comp (0, w) (hι.contMDiffAt.of_le (by simp))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hxU : base (0, w) ∈ U := Set.mem_image_of_mem _ hN.zero_mem
    exact (TauCeti.Manifold.contMDiffAt_hessian_pair (n := 0) (m := ∞) (k := ∞)
      (γ := base) (x := (0, w)) (by simp) (by simp) hUopen (hφ.of_le (by simp))
      hxU hP hP).continuousAt
  have hΨ_zero : ∀ w : TangentSpace I p, Ψ (0, w) = 2 * ‖w‖ ^ 2 := by
    intro w
    have haux : ∀ (q : M) (v : TangentSpace I q), p = q → HEq v w →
        TauCeti.Manifold.hessian I φ q v v = 2 * ‖w‖ ^ 2 := by
      rintro _ _ rfl hvw
      cases hvw
      have hLp : ContMDiffAt I 𝓘(ℝ, TangentSpace I p) 2 L p :=
        (hN.contMDiffOn_riemannianLog.contMDiffAt hN.image_mem_nhds).of_le (by simp)
      rw [TauCeti.Manifold.hessian_norm_sq_comp_of_eq_zero hLp hN.riemannianLog_self w w]
      have hinv : mfderiv I 𝓘(ℝ, TangentSpace I p) L (TauCeti.Manifold.riemannianExp I M p 0)
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (TauCeti.Manifold.riemannianExp I M p) 0 w) = w :=
        DFunLike.congr_fun (hN.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hN.zero_mem) w
      rw [TauCeti.Manifold.mfderiv_riemannianExp_apply_zero] at hinv
      have hcongr := DFunLike.congr_fun
        (mfderiv_congr_point (I := I) (I' := 𝓘(ℝ, TangentSpace I p)) (f := L)
          (TauCeti.Manifold.riemannianExp_zero (I := I) (M := M) p)) w
      have hmfd : mvfderiv I L p w = w := by
        rw [mvfderiv_apply_eq_mfderiv_apply]
        exact hcongr.symm.trans hinv
      rw [hmfd, real_inner_self_eq_norm_sq]
    have hdexp0 : dexp 0 w = w :=
      TauCeti.Manifold.mfderiv_riemannianExp_apply_zero (I := I) (M := M) p w
    exact haux _ _ (TauCeti.Manifold.riemannianExp_zero p).symm (heq_of_eq hdexp0)
  have hsurj : ∀ u ∈ B, ∀ v : TangentSpace I (TauCeti.Manifold.riemannianExp I M p u),
      ∃ w : TangentSpace I p, dexp u w = v :=
    fun u hu v ↦ ⟨_, DFunLike.congr_fun
      (hN.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hu) v⟩
  let S : Set (TangentSpace I p) := Metric.sphere 0 1
  have hS_compact : IsCompact S := isCompact_sphere (0 : TangentSpace I p) 1
  have hpos : ∀ w ∈ S, ∃ rw > 0,
      ∀ u ∈ Metric.ball (0 : TangentSpace I p) rw, ∀ w' ∈ Metric.ball w rw, 0 < Ψ (u, w') := by
    intro w hw
    have h2 : (0 : ℝ) < Ψ (0, w) := by
      rw [hΨ_zero w, mem_sphere_zero_iff_norm.1 hw]
      norm_num
    obtain ⟨rw, hrw, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hΨ_cont w).eventually (eventually_gt_nhds h2))
    refine ⟨rw, hrw, fun u hu w' hw' ↦ hball (u, w') ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hu hw'
  choose! rad hrad_pos hrad_Ψ using hpos
  obtain ⟨s, hsS, hcover⟩ :=
    hS_compact.elim_nhds_subcover (fun w ↦ Metric.ball w (rad w))
      (fun w hw ↦ Metric.ball_mem_nhds w (hrad_pos w hw))
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · refine ⟨R / 2, ⟨half_pos hR, half_lt_self hR⟩, fun q hq v ↦ ?_⟩
    have hV_zero : ∀ w : TangentSpace I p, w = 0 := fun w ↦ by
      by_contra hw0
      have hunit : ‖w‖⁻¹ • w ∈ S := mem_sphere_zero_iff_norm.2 <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      simpa using hcover hunit
    have hsub : Metric.ball (0 : TangentSpace I p) (R / 2) ⊆ B :=
      Metric.ball_subset_ball (half_lt_self hR).le
    rw [← image_riemannianExp_ball_eq_metric_ball hN (half_pos hR) hsub] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    obtain ⟨w, rfl⟩ := hsurj u (hsub hu) v
    rw [hV_zero w, map_zero, TauCeti.Manifold.hessian_zero_left]
  · let δ := min (R / 2) (s.inf' hs_ne rad)
    have hδ_pos : 0 < δ := lt_min (half_pos hR)
      ((Finset.lt_inf'_iff hs_ne).2 fun w hw ↦ hrad_pos w (hsS w hw))
    have hδ_lt : δ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun q hq v ↦ ?_⟩
    have hsub : Metric.ball (0 : TangentSpace I p) δ ⊆ B := Metric.ball_subset_ball hδ_lt.le
    rw [← image_riemannianExp_ball_eq_metric_ball hN hδ_pos hsub] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    obtain ⟨w, rfl⟩ := hsurj u (hsub hu) v
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [map_zero, TauCeti.Manifold.hessian_zero_left]
    · let w₀ : TangentSpace I p := ‖w‖⁻¹ • w
      have hw₀S : w₀ ∈ S := mem_sphere_zero_iff_norm.2 <| by
        dsimp only [w₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w)),
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
      obtain ⟨w₁, hw₁s, hw₀_mem⟩ := Set.mem_iUnion₂.1 (hcover hw₀S)
      have hu_rad : u ∈ Metric.ball (0 : TangentSpace I p) (rad w₁) :=
        Metric.ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le rad hw₁s)) hu
      have hΨ_pos : 0 < Ψ (u, w₀) := hrad_Ψ w₁ (hsS w₁ hw₁s) u hu_rad w₀ hw₀_mem
      have hw_scale : w = ‖w‖ • w₀ := by
        dsimp only [w₀]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
      rw [hw_scale, map_smul, TauCeti.Manifold.hessian_smul_left,
        TauCeti.Manifold.hessian_smul_right]
      exact mul_nonneg (norm_nonneg w) (mul_nonneg (norm_nonneg w) hΨ_pos.le)

/-- Around every point `p` of a boundaryless Riemannian manifold `M` and inside every radius
`r > 0`, there exists `ε ∈ (0, r)` such that every minimizing geodesic between points of
`Metric.ball p ε` remains in `Metric.ball p ε` throughout `[0, 1]`. -/
theorem exists_isGeodesicallyConvex_ball [I.Boundaryless] [IsRiemannianManifold I M]
    (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) r,
      ∀ ⦃x⦄, x ∈ Metric.ball p ε → ∀ ⦃y⦄, y ∈ Metric.ball p ε →
        ∀ ⦃γ : ℝ → M⦄, IsMinimizingGeodesic I γ x y →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball p ε := by
  obtain ⟨R, hR, hN⟩ := TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p
  obtain ⟨δ, hδ, hhess_δ⟩ := exists_hessian_sq_riemannianLog_nonneg p hR hN
  let B := Metric.ball (0 : TangentSpace I p) R
  let L := TauCeti.Manifold.riemannianLog I M p B
  let φ : M → ℝ := fun y ↦ ‖L y‖ ^ 2
  have hU_eq : TauCeti.Manifold.riemannianExp I M p '' B = Metric.ball p R :=
    image_riemannianExp_ball_eq_metric_ball hN hR Subset.rfl
  have hφ_smooth : ContMDiffOn I 𝓘(ℝ) ∞ φ (Metric.ball p δ) := by
    have hφU : ContMDiffOn I 𝓘(ℝ) ∞ φ (Metric.ball p R) := by
      rw [← hU_eq]
      exact ((contDiff_norm_sq ℝ).contMDiff.contMDiffOn (s := Set.univ)).comp
        hN.contMDiffOn_riemannianLog (fun _ _ ↦ Set.mem_univ _)
    exact hφU.mono (Metric.ball_subset_ball hδ.2.le)
  have hφ_dist : ∀ q ∈ Metric.ball p δ, φ q = dist p q ^ 2 := by
    intro q hq
    have hqR : q ∈ TauCeti.Manifold.riemannianExp I M p '' B := by
      rw [hU_eq]
      exact Metric.ball_subset_ball hδ.2.le hq
    have hnorm : dist p q = ‖L q‖ := by
      rw [dist_edist, hN.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hqR, toReal_eNorm]
    dsimp only [φ]
    rw [hnorm]
  let ε := min (δ / 4) (r / 2)
  have hε_pos : 0 < ε := lt_min (by linarith [hδ.1]) (half_pos hr)
  have hε_lt : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun x hx y hy γ hγ t ht ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hγ_δ : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Metric.ball p δ := by
    intro s hs
    rw [Metric.mem_ball, dist_comm]
    have hx_dist : dist p x < ε := by simpa [Metric.mem_ball, dist_comm] using hx
    have hy_dist : dist p y < ε := by simpa [Metric.mem_ball, dist_comm] using hy
    have hxy_dist : dist x y < 2 * ε := by
      calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
        _ = dist p x + dist p y := by rw [dist_comm x p]
        _ < ε + ε := add_lt_add hx_dist hy_dist
        _ = 2 * ε := by ring
    have hs_dist : dist x (γ s) ≤ dist x y := by
      calc dist x (γ s) = dist (γ 0) (γ s) := by rw [hγ.apply_zero]
        _ = s * dist x y := by rw [hγ.dist_eq h0 hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
        _ ≤ dist x y := mul_le_of_le_one_left dist_nonneg hs.2
    have hε4 : ε ≤ δ / 4 := min_le_left _ _
    calc dist p (γ s) ≤ dist p x + dist x (γ s) := dist_triangle p x (γ s)
      _ ≤ dist p x + dist x y := add_le_add_right hs_dist _
      _ < ε + 2 * ε := add_lt_add hx_dist hxy_dist
      _ < δ := by linarith
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (φ ∘ γ) :=
    convexOn_comp_geodesic_of_hessian_nonneg Metric.isOpen_ball hφ_smooth hγ.isGeodesicCurveOn
      hγ_δ hhess_δ
  have hineq := hconv.2 h0 h1 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Function.comp_apply,
    hγ.apply_zero, hγ.apply_one] at hineq
  rw [hφ_dist (γ t) (hγ_δ t ht), hφ_dist x (by rw [← hγ.apply_zero]; exact hγ_δ 0 h0),
    hφ_dist y (by rw [← hγ.apply_one]; exact hγ_δ 1 h1)] at hineq
  have hx_sq : dist p x ^ 2 < ε ^ 2 := by
    have hxp : dist p x < ε := by simpa [Metric.mem_ball, dist_comm] using hx
    nlinarith [dist_nonneg (x := p) (y := x)]
  have hy_sq : dist p y ^ 2 < ε ^ 2 := by
    have hyp : dist p y < ε := by simpa [Metric.mem_ball, dist_comm] using hy
    nlinarith [dist_nonneg (x := p) (y := y)]
  have ht_sq : dist p (γ t) ^ 2 < ε ^ 2 := by
    have hcomb : (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 < ε ^ 2 := by
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · simpa using hx_sq
      · have hleft : (1 - t) * dist p x ^ 2 ≤ (1 - t) * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hx_sq.le (sub_nonneg.2 ht.2)
        have hright : t * dist p y ^ 2 < t * ε ^ 2 := mul_lt_mul_of_pos_left hy_sq ht_pos
        linarith
    exact hineq.trans_lt hcomb
  rw [Metric.mem_ball, dist_comm]
  nlinarith [dist_nonneg (x := p) (y := γ t)]

/-- On a complete boundaryless Riemannian manifold `M`, every metric ball `Metric.ball p r`
(`r > 0`) contains a smaller geodesically convex metric ball `Metric.ball p ε` (`ε ∈ (0, r)`). -/
theorem exists_isGeodesicallyConvex_ball_of_completeSpace [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] (p : M) {r : ℝ} (hr : 0 < r) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) r, IsGeodesicallyConvex I (Metric.ball p ε) := by
  obtain ⟨ε, hε, hball⟩ := exists_isGeodesicallyConvex_ball (I := I) p hr
  refine ⟨ε, hε, isGeodesicallyConvex_iff.2 fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := I) x y
  exact ⟨γ, hγ, hball hx hy hγ⟩

/-- On a complete boundaryless Riemannian manifold `M`, if `A ⊆ M` is bounded and `p ∈ interior A`,
then there exists `ζ ∈ (0, 1]` such that `A` is $p^\lambda$-convex with respect to every direction
function `η` at `p` and every `lam ∈ (0, ζ]`. -/
theorem exists_zeta_forall_isPLambdaConvexWith_of_isBounded [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] {A : Set M} {p : M}
    (hbdd : Bornology.IsBounded A) (hp : p ∈ interior A) :
    ∃ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ η : DirectionFunction I M p,
      ∀ lam ∈ Set.Ioc (0 : ℝ) ζ, IsPLambdaConvexWith η lam A := by
  have hpA : p ∈ A := interior_subset hp
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨ε, hε, hconv⟩ := exists_isGeodesicallyConvex_ball_of_completeSpace (I := I) p hr
  have hεA : Metric.ball p ε ⊆ A := (Metric.ball_subset_ball hε.2.le).trans hrA
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall p
  let D := max R₀ 1
  have hD_pos : 0 < D := lt_max_of_lt_right zero_lt_one
  let ζ := min 1 (ε / (2 * D))
  have hζ_pos : 0 < ζ := lt_min zero_lt_one (div_pos hε.1 (mul_pos zero_lt_two hD_pos))
  refine ⟨ζ, ⟨hζ_pos, min_le_left _ _⟩, fun η lam hlam ↦ ?_⟩
  have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1.le, hlam.2.trans (min_le_left _ _)⟩
  have hmaps : ∀ z ∈ A, radialContraction η lam z ∈ Metric.ball p ε := by
    intro z hz
    have hzD : dist p z ≤ D := by
      rw [dist_comm]
      exact (Metric.mem_closedBall.1 (hR₀ hz)).trans (le_max_left _ _)
    have hlam_bound : lam ≤ ε / (2 * D) := hlam.2.trans (min_le_right _ _)
    rw [Metric.mem_ball, dist_comm, dist_radialContraction η hlam_Icc z]
    calc lam * dist p z ≤ (ε / (2 * D)) * D :=
          mul_le_mul hlam_bound hzD dist_nonneg (div_pos hε.1 (mul_pos zero_lt_two hD_pos)).le
      _ = ε / 2 := by field_simp [hD_pos.ne']
      _ < ε := half_lt_self hε.1
  rw [isPLambdaConvexWith_iff]
  refine ⟨⟨p, hpA⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ, hγmem⟩ := isGeodesicallyConvex_iff.1 hconv (hmaps x hx) (hmaps y hy)
  exact ⟨γ, hγ, fun t ht ↦ hεA (hγmem t ht)⟩

/-- On a complete boundaryless Riemannian manifold `M`, if `A ⊆ M` is bounded and `p ∈ interior A`,
then there exists `ζ ∈ (0, 1]` such that `A` is $p^\lambda$-convex for all `lam ∈ (0, ζ]`. -/
theorem exists_zeta_forall_isPLambdaConvex_of_isBounded [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] {A : Set M} {p : M}
    (hbdd : Bornology.IsBounded A) (hp : p ∈ interior A) :
    ∃ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) ζ, IsPLambdaConvex I p lam A := by
  obtain ⟨ζ, hζ, h⟩ := exists_zeta_forall_isPLambdaConvexWith_of_isBounded (I := I) hbdd hp
  obtain ⟨η⟩ := instNonemptyDirectionFunction (I := I) p
  exact ⟨ζ, hζ, fun lam hlam ↦ (h η lam hlam).isPLambdaConvex⟩

/-- On a compact boundaryless Riemannian manifold `M`, every subset `A ⊆ M` with an interior point
`p ∈ interior A` admits `ζ ∈ (0, 1]` such that `A` is $p^\lambda$-convex for all `lam ∈ (0, ζ]`. -/
theorem exists_zeta_forall_isPLambdaConvex_of_compactSpace [I.Boundaryless]
    [IsRiemannianManifold I M] [CompactSpace M] {A : Set M} {p : M} (hp : p ∈ interior A) :
    ∃ ζ ∈ Set.Ioc (0 : ℝ) 1, ∀ lam ∈ Set.Ioc (0 : ℝ) ζ, IsPLambdaConvex I p lam A :=
  exists_zeta_forall_isPLambdaConvex_of_isBounded (isCompact_univ.isBounded.subset (subset_univ A))
    hp

end WhiteheadBall

/-! ### Semigroup law for radial contractions and power stability -/

section Proposition24And25

variable [I.Boundaryless] [IsRiemannianManifold I M]

/-- Along any direction function `η` at `p`, the minimizing initial velocity selected at the
contracted point `radialContraction η beta x` for `beta ∈ [0, 1]` equals `beta • η x`. -/
@[simp]
theorem DirectionFunction.apply_radialContraction {p : M} (η : DirectionFunction I M p)
    {beta : ℝ} (hbeta : beta ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    η (radialContraction η beta x) = beta • η x := by
  rcases hbeta.1.eq_or_lt with rfl | hbeta_pos
  · rw [radialContraction_zero, η.apply_self, zero_smul]
  rcases hbeta.2.eq_or_lt with rfl | hbeta_lt
  · rw [radialContraction_one, one_smul]
  have hbeta_oo : beta ∈ Set.Ioo (0 : ℝ) 1 := ⟨hbeta_pos, hbeta_lt⟩
  let v : TangentSpace I p := η x
  let y : M := radialContraction η beta x
  let w : TangentSpace I p := η y
  have hseg_w : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M p w) p y :=
    (η.isMinimizingGeodesic_maximalGeodesic y).toIsGeodesicSegment
  have hseg_v : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic I M p v) p x :=
    (η.isMinimizingGeodesic_maximalGeodesic x).toIsGeodesicSegment
  have hdist_y : dist p y = beta * dist p x := dist_radialContraction η hbeta x
  let δ : ℝ → M := fun t ↦ TauCeti.Manifold.maximalGeodesic I M p w (beta⁻¹ * t)
  let γ : ℝ → M := TauCeti.Manifold.maximalGeodesic I M p v
  have hjoin : δ beta = γ beta := by
    dsimp only [δ, γ]
    rw [inv_mul_cancel₀ hbeta_pos.ne', hseg_w.target]
    exact radialContraction_eq_maximalGeodesic η beta x
  let σ : ℝ → M := fun t ↦ if t ≤ beta then δ t else γ t
  have hseg_σ : TauCeti.IsGeodesicSegment σ p x := by
    have hσ0 : σ 0 = p := by dsimp only [σ, δ]; rw [ite_eq_left hbeta.1, mul_zero, hseg_w.source]
    have hσ1 : σ 1 = x := by dsimp only [σ, γ]; rw [ite_eq_right (not_le.2 hbeta_lt), hseg_v.target]
    refine TauCeti.isGeodesicSegment_of_dist_le hσ0 hσ1 fun s hs t ht hst ↦ ?_
    have hδ_dist : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ beta →
        dist (δ a) (δ b) = (b - a) * dist p x := by
      intro a b ha hab hb
      have ha' : beta⁻¹ * a ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (inv_nonneg.2 hbeta_pos.le) ha, (inv_mul_le_iff₀ hbeta_pos).2 (by linarith)⟩
      have hb' : beta⁻¹ * b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (inv_nonneg.2 hbeta_pos.le) (ha.trans hab),
          (inv_mul_le_iff₀ hbeta_pos).2 (by linarith)⟩
      rw [hseg_w.dist_eq _ ha' _ hb', hdist_y,
        show beta⁻¹ * a - beta⁻¹ * b = -(beta⁻¹ * (b - a)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (inv_nonneg.2 hbeta_pos.le) (sub_nonneg.2 hab))]
      field_simp [hbeta_pos.ne']
    by_cases ht_le : t ≤ beta
    · dsimp only [σ]
      rw [ite_eq_left (hst.trans ht_le), ite_eq_left ht_le, hδ_dist s t hs.1 hst ht_le]
    · by_cases hs_le : s ≤ beta
      · have h1 : dist (σ s) (σ beta) = (beta - s) * dist p x := by
          dsimp only [σ]
          rw [ite_eq_left hs_le, ite_eq_left le_rfl, hδ_dist s beta hs.1 hs_le le_rfl]
        have h2 : dist (σ beta) (σ t) = (t - beta) * dist p x := by
          dsimp only [σ]
          rw [ite_eq_left le_rfl, ite_eq_right ht_le, hjoin,
            hseg_v.dist_eq beta hbeta t ht, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.2 (lt_of_not_ge ht_le).le)]
        calc dist (σ s) (σ t) ≤ dist (σ s) (σ beta) + dist (σ beta) (σ t) := dist_triangle _ _ _
          _ = (beta - s) * dist p x + (t - beta) * dist p x := by rw [h1, h2]
          _ = (t - s) * dist p x := by ring
      · dsimp only [σ]
        rw [ite_eq_right hs_le, ite_eq_right ht_le,
          hseg_v.dist_eq s hs t ht, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have hw_dom : w ∈ TauCeti.Manifold.expDomain I M p :=
    TauCeti.Manifold.mem_expDomain_of_norm_le_dist (by rw [η.riemannianExp_apply, η.norm_apply])
  have hv_dom : v ∈ TauCeti.Manifold.expDomain I M p :=
    TauCeti.Manifold.mem_expDomain_of_norm_le_dist (by rw [η.riemannianExp_apply, η.norm_apply])
  have h1_w : (1 : ℝ) ∈ TauCeti.Manifold.geodesicInterval I M p w :=
    TauCeti.Manifold.mem_expDomain_iff.1 hw_dom
  have hIcc_w : Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval I M p w :=
    TauCeti.Manifold.ordConnected_geodesicInterval.out
      TauCeti.Manifold.zero_mem_geodesicInterval h1_w
  have hIcc_v : Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval I M p v :=
    TauCeti.Manifold.ordConnected_geodesicInterval.out
      TauCeti.Manifold.zero_mem_geodesicInterval (TauCeti.Manifold.mem_expDomain_iff.1 hv_dom)
  have hmax_w := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p w
  have hmax_v := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v
  have hδ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I δ beta := by
    have hw_at_1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (TauCeti.Manifold.maximalGeodesic I M p w)
        (beta⁻¹ * beta) := by
      rw [inv_mul_cancel₀ hbeta_pos.ne']
      exact (hmax_w.isGeodesicCurveOn.mdifferentiableOn 1 h1_w).mdifferentiableAt
        (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds h1_w)
    exact hw_at_1.comp beta ((differentiableAt_id.const_mul beta⁻¹).mdifferentiableAt)
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ beta :=
    (hmax_v.isGeodesicCurveOn.mdifferentiableOn beta (hIcc_v hbeta)).mdifferentiableAt
      (TauCeti.Manifold.isOpen_geodesicInterval.mem_nhds (hIcc_v hbeta))
  have hσ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I σ beta :=
    (hseg_σ.contMDiffAt hbeta_oo).mdifferentiableAt (by simp)
  have hlift_beta : TauCeti.Manifold.curveVelocityLift I δ beta =
      TauCeti.Manifold.curveVelocityLift I γ beta :=
    TauCeti.Manifold.curveVelocityLift_eq_of_mdifferentiableAt_if_le hjoin hδ_diff hγ_diff hσ_diff
  let J := Set.Icc (0 : ℝ) beta
  have hJ_ud : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hbeta_pos
  have hmaps_J : Set.MapsTo (fun t : ℝ ↦ beta⁻¹ * t + 0) J (Set.Icc 0 1) := by
    intro t ht; dsimp only; rw [add_zero]
    exact ⟨mul_nonneg (inv_nonneg.2 hbeta_pos.le) ht.1,
      (inv_mul_le_iff₀ hbeta_pos).2 (by linarith [ht.2])⟩
  have hgeo_w01 : TauCeti.Manifold.IsGeodesicCurveOn I
      (TauCeti.Manifold.maximalGeodesic I M p w) (Set.Icc 0 1) :=
    hmax_w.isGeodesicCurveOn.mono (uniqueDiffOn_Icc zero_lt_one) hIcc_w
  have hgeo_δ : TauCeti.Manifold.IsGeodesicCurveOn I δ J :=
    (hgeo_w01.comp_affine beta⁻¹ 0 hJ_ud hmaps_J).congr fun t _ ↦ by simp [δ, Function.comp_apply]
  have hgeo_γ : TauCeti.Manifold.IsGeodesicCurveOn I γ J :=
    hmax_v.isGeodesicCurveOn.mono hJ_ud ((Set.Icc_subset_Icc le_rfl hbeta.2).trans hIcc_v)
  have hbeta_J : beta ∈ J := ⟨hbeta_pos.le, le_rfl⟩
  have h0_J : (0 : ℝ) ∈ J := ⟨le_rfl, hbeta_pos.le⟩
  have hwithin : ∀ {c : ℝ → M}, MDifferentiableAt 𝓘(ℝ, ℝ) I c beta →
      TauCeti.Manifold.curveVelocityLiftWithin I c J beta =
        TauCeti.Manifold.curveVelocityLift I c beta := fun hc ↦ by
    rw [TauCeti.Manifold.curveVelocityLiftWithin_apply, TauCeti.Manifold.curveVelocityLift_apply,
      TauCeti.Manifold.curveVelocityWithin_subset (subset_univ J) (hJ_ud beta hbeta_J)
        hc.mdifferentiableWithinAt,
      TauCeti.Manifold.curveVelocityWithin_univ]
  have hlift_within_beta :
      TauCeti.Manifold.curveVelocityLiftWithin I δ J beta =
        TauCeti.Manifold.curveVelocityLiftWithin I γ J beta := by
    rw [hwithin hδ_diff, hwithin hγ_diff, hlift_beta]
  have hlift_0 :
      TauCeti.Manifold.curveVelocityLiftWithin I δ J 0 =
        TauCeti.Manifold.curveVelocityLiftWithin I γ J 0 :=
    hgeo_δ.curveVelocityLiftWithin_eqOn hgeo_γ isPreconnected_Icc hbeta_J hlift_within_beta h0_J
  have hγ_init : TauCeti.Manifold.curveVelocityLiftWithin I γ J 0 = TotalSpace.mk' E p v := by
    rw [TauCeti.Manifold.curveVelocityLiftWithin_apply]
    exact (hmax_v.mono hJ_ud ((Set.Icc_subset_Icc le_rfl hbeta.2).trans hIcc_v) h0_J).initial_eq
  have hδ_vel : TauCeti.Manifold.curveVelocityWithin I δ J 0 =
      beta⁻¹ • TauCeti.Manifold.curveVelocityWithin I
        (TauCeti.Manifold.maximalGeodesic I M p w) (Set.Icc 0 1) (beta⁻¹ * 0) := by
    have hderiv : HasDerivWithinAt (fun t : ℝ ↦ beta⁻¹ * t) beta⁻¹ J 0 :=
      (hasDerivAt_const_mul beta⁻¹).hasDerivWithinAt
    have hmaps' : Set.MapsTo (fun t : ℝ ↦ beta⁻¹ * t) J (Set.Icc 0 1) :=
      fun t ht ↦ by simpa using hmaps_J ht
    exact TauCeti.Manifold.curveVelocityWithin_comp hderiv hmaps'
      (hgeo_w01.mdifferentiableOn _ (hmaps' h0_J)) (hJ_ud 0 h0_J)
  have hw_init :=
    (hmax_w.mono (uniqueDiffOn_Icc zero_lt_one) hIcc_w (Set.left_mem_Icc.2 zero_le_one)).initial_eq
  have hδ_init : TauCeti.Manifold.curveVelocityLiftWithin I δ J 0 =
      TotalSpace.mk' E p (beta⁻¹ • w) := by
    have haux : ∀ (q₁ q₂ : M) (u₁ : TangentSpace I q₁) (u₂ : TangentSpace I q₂),
        TotalSpace.mk' E q₁ u₁ = TotalSpace.mk' E q₂ u₂ →
        TotalSpace.mk' E q₁ (beta⁻¹ • u₁) = TotalSpace.mk' E q₂ (beta⁻¹ • u₂) := by
      rintro _ _ _ _ h
      obtain ⟨rfl, hu⟩ := TotalSpace.ext_iff.1 h
      cases hu
      rfl
    rw [TauCeti.Manifold.curveVelocityLiftWithin_apply, hδ_vel]
    dsimp only [δ]
    exact (congrArg
      (fun r : ℝ ↦ TotalSpace.mk' E (TauCeti.Manifold.maximalGeodesic I M p w r)
        (beta⁻¹ • TauCeti.Manifold.curveVelocityWithin I
          (TauCeti.Manifold.maximalGeodesic I M p w) (Set.Icc 0 1) r))
      (mul_zero beta⁻¹)).trans (haux _ _ _ _ hw_init)
  rw [hδ_init, hγ_init] at hlift_0
  have hv_eq : beta⁻¹ • w = v := TotalSpace.mk_inj.1 hlift_0
  calc w = beta • (beta⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hbeta_pos.ne', one_smul]
    _ = beta • v := by rw [hv_eq]

/-- Composition of Riemannian radial contractions with respect to the same direction function `η`
multiplies the contraction factors whenever the inner factor satisfies `beta ∈ [0, 1]`. -/
theorem radialContraction_comp {p : M} (η : DirectionFunction I M p) (lam : ℝ)
    {beta : ℝ} (hbeta : beta ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    radialContraction η lam (radialContraction η beta x) =
      radialContraction η (lam * beta) x := by
  rw [radialContraction_def, η.apply_radialContraction hbeta, smul_smul, ← radialContraction_def]

/-- Set-level composition of Riemannian radial contractions with respect to `η` for
`beta ∈ [0, 1]`. -/
theorem radialContractionSet_comp {p : M} (η : DirectionFunction I M p) (lam : ℝ)
    {beta : ℝ} (hbeta : beta ∈ Set.Icc (0 : ℝ) 1) (A : Set M) :
    radialContractionSet η lam (radialContractionSet η beta A) =
      radialContractionSet η (lam * beta) A := by
  ext z
  simp only [mem_radialContractionSet_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (radialContraction_comp η lam hbeta x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨radialContraction η beta x, ⟨x, hx, rfl⟩, radialContraction_comp η lam hbeta x⟩

/-- If `A` is $p^\lambda$-convex with respect to `η` for `lam ∈ (0, 1]`, then `A` is
$p^{\lambda^n}$-convex with respect to `η` for every positive integer `n ≥ 1`. -/
theorem IsPLambdaConvexWith.pow {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) {A : Set M} (hA : IsPLambdaConvexWith η lam A)
    {n : ℕ} (hn : 1 ≤ n) :
    IsPLambdaConvexWith η (lam ^ n) A := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    rw [isPLambdaConvexWith_iff]
    refine ⟨hA.nonempty, fun x hx y hy ↦ ?_⟩
    obtain ⟨γ, hγ, hmem⟩ := (isPLambdaConvexWith_iff.1 ih).2
      (hA.radialContraction_mem hx) (hA.radialContraction_mem hy)
    rw [radialContraction_comp η (lam ^ (k + 1)) hlam_Icc x,
      radialContraction_comp η (lam ^ (k + 1)) hlam_Icc y, ← pow_succ] at hγ
    exact ⟨γ, hγ, hmem⟩

/-- If `A` is $p^\lambda$-convex for `lam ∈ (0, 1]`, then `A` is $p^{\lambda^n}$-convex for every
positive integer `n ≥ 1`. -/
theorem IsPLambdaConvex.pow {p : M} {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) {A : Set M}
    (hA : IsPLambdaConvex I p lam A) {n : ℕ} (hn : 1 ≤ n) :
    IsPLambdaConvex I p (lam ^ n) A := by
  obtain ⟨η, hη⟩ := isPLambdaConvex_iff.1 hA
  exact (hη.pow hlam hn).isPLambdaConvex

end Proposition24And25

/-! ### Arbitrary intersections of $p^\lambda$-convex sets and strong $p^\lambda$-convexity -/

section RiemannianInter

/-- Arbitrary nonempty intersections of sets that are $p^\lambda$-convex with respect to a common
direction function `η` remain $p^\lambda$-convex with respect to `η` whenever minimizing geodesics
between contracted points of the intersection are unique. -/
theorem isPLambdaConvexWith_iInter_of_unique_minimizingGeodesic [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] {ι : Sort*} {p : M}
    {η : DirectionFunction I M p} {lam : ℝ} {A : ι → Set M}
    (hA : ∀ i, IsPLambdaConvexWith η lam (A i)) (hne : (⋂ i, A i).Nonempty)
    (huniq : ∀ x ∈ ⋂ i, A i, ∀ y ∈ ⋂ i, A i, ∀ γ₁ γ₂ : ℝ → M,
      IsMinimizingGeodesic I γ₁ (radialContraction η lam x) (radialContraction η lam y) →
      IsMinimizingGeodesic I γ₂ (radialContraction η lam x) (radialContraction η lam y) →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 1)) :
    IsPLambdaConvexWith η lam (⋂ i, A i) := by
  rw [isPLambdaConvexWith_iff]
  refine ⟨hne, fun x hx y hy ↦ ?_⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨γ, hγ, _⟩ := (isPLambdaConvexWith_iff.1 (hA i₀)).2
      (Set.mem_iInter.1 hx i₀) (Set.mem_iInter.1 hy i₀)
    refine ⟨γ, hγ, fun t ht ↦ Set.mem_iInter.2 fun i ↦ ?_⟩
    obtain ⟨γᵢ, hγᵢ, hmemᵢ⟩ := (isPLambdaConvexWith_iff.1 (hA i)).2
      (Set.mem_iInter.1 hx i) (Set.mem_iInter.1 hy i)
    rw [huniq x hx y hy γ γᵢ hγ hγᵢ ht]
    exact hmemᵢ t ht
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := I)
      (radialContraction η lam x) (radialContraction η lam y)
    exact ⟨γ, hγ, fun _ _ ↦ Set.mem_iInter.2 fun i ↦ (IsEmpty.false i).elim⟩

/-- Arbitrary nonempty intersections of $p^\lambda$-convex sets (`lam ∈ [0, 1]`) remain
$p^\lambda$-convex whenever minimizing geodesics on `[0, 1]` from `p` to each point of `⋂ i, A i`
and between contracted points of `⋂ i, A i` are unique up to `Set.EqOn` on `[0, 1]`. -/
theorem isPLambdaConvex_iInter_of_unique_minimizingGeodesic [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] {ι : Sort*} {p : M} {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) {A : ι → Set M}
    (hA : ∀ i, IsPLambdaConvex I p lam (A i)) (hne : (⋂ i, A i).Nonempty)
    (huniq_base : ∀ x ∈ ⋂ i, A i, ∀ γ₁ γ₂ : ℝ → M,
      IsMinimizingGeodesic I γ₁ p x → IsMinimizingGeodesic I γ₂ p x →
      Set.EqOn γ₁ γ₂ (Set.Icc 0 1))
    (huniq_seg : ∀ (η : DirectionFunction I M p), ∀ x ∈ ⋂ i, A i, ∀ y ∈ ⋂ i, A i,
      ∀ γ₁ γ₂ : ℝ → M,
        IsMinimizingGeodesic I γ₁ (radialContraction η lam x) (radialContraction η lam y) →
        IsMinimizingGeodesic I γ₂ (radialContraction η lam x) (radialContraction η lam y) →
        Set.EqOn γ₁ γ₂ (Set.Icc 0 1)) :
    IsPLambdaConvex I p lam (⋂ i, A i) := by
  obtain ⟨η⟩ := instNonemptyDirectionFunction (I := I) p
  have hrad_eq : ∀ (η' : DirectionFunction I M p), ∀ z ∈ ⋂ i, A i,
      radialContraction η' lam z = radialContraction η lam z := fun η' z hz ↦ by
    rw [radialContraction_eq_maximalGeodesic, radialContraction_eq_maximalGeodesic]
    exact huniq_base z hz _ _ (η'.isMinimizingGeodesic_maximalGeodesic z)
      (η.isMinimizingGeodesic_maximalGeodesic z) hlam
  refine isPLambdaConvex_iff.2 ⟨η, isPLambdaConvexWith_iff.2 ⟨hne, fun x hx y hy ↦ ?_⟩⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    obtain ⟨η₀, hη₀⟩ := isPLambdaConvex_iff.1 (hA i₀)
    obtain ⟨γ, hγ, _⟩ := (isPLambdaConvexWith_iff.1 hη₀).2
      (Set.mem_iInter.1 hx i₀) (Set.mem_iInter.1 hy i₀)
    rw [hrad_eq η₀ x hx, hrad_eq η₀ y hy] at hγ
    refine ⟨γ, hγ, fun t ht ↦ Set.mem_iInter.2 fun i ↦ ?_⟩
    obtain ⟨ηᵢ, hηᵢ⟩ := isPLambdaConvex_iff.1 (hA i)
    obtain ⟨γᵢ, hγᵢ, hmemᵢ⟩ := (isPLambdaConvexWith_iff.1 hηᵢ).2
      (Set.mem_iInter.1 hx i) (Set.mem_iInter.1 hy i)
    rw [hrad_eq ηᵢ x hx, hrad_eq ηᵢ y hy] at hγᵢ
    rw [huniq_seg η x hx y hy γ γᵢ hγ hγᵢ ht]
    exact hmemᵢ t ht
  · have : IsEmpty ι := not_nonempty_iff.1 hι
    obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := I)
      (radialContraction η lam x) (radialContraction η lam y)
    exact ⟨γ, hγ, fun _ _ ↦ Set.mem_iInter.2 fun i ↦ (IsEmpty.false i).elim⟩

/-- Strong $p^\lambda$-convexity of `A ⊆ M` with respect to `η`: `A` is nonempty and *every*
length-minimizing geodesic on `[0, 1]` between `radialContraction η lam x` and
`radialContraction η lam y` for `x, y ∈ A` stays in `A` on `[0, 1]`. -/
def IsStronglyPLambdaConvexWith {p : M} (η : DirectionFunction I M p) (lam : ℝ)
    (A : Set M) : Prop :=
  A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃γ : ℝ → M⦄,
    IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A

/-- Defining formula for `IsStronglyPLambdaConvexWith`. -/
theorem isStronglyPLambdaConvexWith_def {p : M} (η : DirectionFunction I M p) (lam : ℝ)
    (A : Set M) :
    IsStronglyPLambdaConvexWith η lam A =
      (A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃γ : ℝ → M⦄,
        IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A) := by rfl

/-- Logical unfolding of `IsStronglyPLambdaConvexWith`. -/
@[grind =]
theorem isStronglyPLambdaConvexWith_iff {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    {A : Set M} :
    IsStronglyPLambdaConvexWith η lam A ↔
      A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A → ∀ ⦃γ : ℝ → M⦄,
        IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) →
          ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A := by rfl

/-- Every strongly $p^\lambda$-convex set is nonempty. -/
theorem IsStronglyPLambdaConvexWith.nonempty {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    {A : Set M} (hA : IsStronglyPLambdaConvexWith η lam A) : A.Nonempty := hA.1

/-- The whole manifold `Set.univ` is strongly $p^\lambda$-convex with respect to every direction
function `η` at `p`. -/
@[simp]
theorem isStronglyPLambdaConvexWith_univ {p : M} (η : DirectionFunction I M p) (lam : ℝ) :
    IsStronglyPLambdaConvexWith η lam (Set.univ : Set M) :=
  ⟨⟨p, Set.mem_univ p⟩, fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩

/-- On a complete boundaryless Riemannian manifold, strong $p^\lambda$-convexity with respect to `η`
implies $p^\lambda$-convexity with respect to `η`. -/
theorem IsStronglyPLambdaConvexWith.toIsPLambdaConvexWith [I.Boundaryless]
    [IsRiemannianManifold I M] [CompleteSpace M] {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    {A : Set M} (hA : IsStronglyPLambdaConvexWith η lam A) :
    IsPLambdaConvexWith η lam A := by
  rw [isPLambdaConvexWith_iff]
  refine ⟨hA.1, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := I)
    (radialContraction η lam x) (radialContraction η lam y)
  exact ⟨γ, hγ, hA.2 hx hy hγ⟩

/-- Arbitrary nonempty intersections of strongly $p^\lambda$-convex sets with respect to a common
direction function `η` are strongly $p^\lambda$-convex with respect to `η`. -/
theorem isStronglyPLambdaConvexWith_iInter {ι : Sort*} {p : M} {η : DirectionFunction I M p}
    {lam : ℝ} {A : ι → Set M} (hA : ∀ i, IsStronglyPLambdaConvexWith η lam (A i))
    (hne : (⋂ i, A i).Nonempty) :
    IsStronglyPLambdaConvexWith η lam (⋂ i, A i) :=
  ⟨hne, fun _ hx _ hy _ hγ t ht ↦
    Set.mem_iInter.2 fun i ↦
      (hA i).2 (Set.mem_iInter.1 hx i) (Set.mem_iInter.1 hy i) hγ t ht⟩

end RiemannianInter

/-! ### Geodesically convex subsets of $p^\lambda$-convex sets -/

section RepairedTheorem27

variable [I.Boundaryless] [IsRiemannianManifold I M]

/-- Given `p ∈ A`, `x ∈ A`, and `IsPLambdaConvexWith η lam A`, the image of a minimizing geodesic on
`[0, 1]` from `p = radialContraction η lam p` to `radialContraction η lam x` is a geodesically
convex subset `V ⊆ A` containing both `p` and `radialContraction η lam x`. -/
private theorem exists_geodesicallyConvex_subset_mem_radialContraction {p : M}
    {η : DirectionFunction I M p} {lam : ℝ} {A : Set M} (hp : p ∈ A) {x : M} (hx : x ∈ A)
    (hA : IsPLambdaConvexWith η lam A) :
    ∃ V : Set M, V ⊆ A ∧ p ∈ V ∧ radialContraction η lam x ∈ V ∧ IsGeodesicallyConvex I V := by
  obtain ⟨γ, hγ, hmem⟩ := (isPLambdaConvexWith_iff.1 hA).2 hp hx
  rw [radialContraction_self] at hγ
  exact ⟨γ '' Set.Icc 0 1, Set.image_subset_iff.2 hmem,
    ⟨0, Set.left_mem_Icc.2 zero_le_one, hγ.apply_zero⟩,
    ⟨1, Set.right_mem_Icc.2 zero_le_one, hγ.apply_one⟩,
    hγ.isGeodesicallyConvex_image_Icc⟩

/-- For every $p^\lambda$-convex subset `A` of a boundaryless Riemannian manifold `M` containing
its base point `p ∈ A`, there exists a geodesically convex subset `V ⊆ A` with `p ∈ V`. -/
theorem exists_isGeodesicallyConvex_subset_of_isPLambdaConvex {p : M} {lam : ℝ} {A : Set M}
    (hp : p ∈ A) (hA : IsPLambdaConvex I p lam A) :
    ∃ V : Set M, V ⊆ A ∧ p ∈ V ∧ IsGeodesicallyConvex I V := by
  obtain ⟨η, hη⟩ := isPLambdaConvex_iff.1 hA
  obtain ⟨x, hx⟩ := hη.nonempty
  obtain ⟨V, hVA, hpV, -, hVconv⟩ := exists_geodesicallyConvex_subset_mem_radialContraction hp hx hη
  exact ⟨V, hVA, hpV, hVconv⟩

/-- If `A ⊆ M` is $p^\lambda$-convex with `p ∈ A`, `lam ∈ (0, 1]`, and `A` contains a point `x ≠ p`,
then there exists a nondegenerate geodesically convex subset `V ⊆ A` containing `p` with
`1 < V.encard`. -/
theorem exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex {p : M} {lam : ℝ}
    {A : Set M} (hp : p ∈ A) (hlam : lam ∈ Set.Ioc (0 : ℝ) 1)
    (hA : IsPLambdaConvex I p lam A) (hx : ∃ x ∈ A, x ≠ p) :
    ∃ V : Set M, V ⊆ A ∧ p ∈ V ∧ IsGeodesicallyConvex I V ∧ 1 < V.encard := by
  obtain ⟨η, hη⟩ := isPLambdaConvex_iff.1 hA
  obtain ⟨x, hxA, hxp⟩ := hx
  obtain ⟨V, hVA, hpV, hyV, hVconv⟩ :=
    exists_geodesicallyConvex_subset_mem_radialContraction hp hxA hη
  have hyp : radialContraction η lam x ≠ p := by
    intro heq
    have hd := dist_radialContraction η (Set.Ioc_subset_Icc_self hlam) x
    rw [heq, dist_self] at hd
    linarith [mul_pos hlam.1 (dist_pos.2 hxp.symm)]
  exact ⟨V, hVA, hpV, hVconv,
    Set.one_lt_encard_iff.2 ⟨p, radialContraction η lam x, hpV, hyV, hyp.symm⟩⟩

end RepairedTheorem27

end RiemannianManifold

/-! ### Euclidean radial contraction equivalences, finite-set remark, and counterexamples -/

section EuclideanAndModelSpace

private theorem euclideanRadialContraction_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    {p : F} {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (euclideanRadialContraction p lam) := by
  intro x y hxy
  rw [euclideanRadialContraction_def, euclideanRadialContraction_def] at hxy
  have hinv := congrArg (fun z : F ↦ lam⁻¹ • z) (add_right_cancel hxy)
  simpa [smul_smul, inv_mul_cancel₀ hlam] using hinv

private theorem euclideanRadialContraction_comm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (p : F) (lam₁ lam₂ : ℝ) (x : F) :
    euclideanRadialContraction p lam₁ (euclideanRadialContraction p lam₂ x) =
      euclideanRadialContraction p lam₂ (euclideanRadialContraction p lam₁ x) := by
  rw [euclideanRadialContraction_comp, euclideanRadialContraction_comp, mul_comm]

private theorem mem_euclideanRadialContractionSet_self_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    {p : F} {lam : ℝ} (hlam : lam ≠ 0) {A : Set F} :
    p ∈ euclideanRadialContractionSet p lam A ↔ p ∈ A := by
  rw [mem_euclideanRadialContractionSet_iff]
  refine ⟨fun ⟨x, hx, hxp⟩ ↦ ?_, fun hp ↦ ⟨p, hp, euclideanRadialContraction_self p lam⟩⟩
  rwa [← euclideanRadialContraction_injective hlam
    (hxp.trans (euclideanRadialContraction_self p lam).symm)]

section InnerProduct

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- In a finite-dimensional real inner-product space `F`, for any nonzero contraction factor
`lam ≠ 0` and any exponent `lam₁ : ℝ`, the contracted set `euclideanRadialContractionSet p lam A`
is $p^{\lambda_1}$-convex if and only if `A` itself is $p^{\lambda_1}$-convex. -/
theorem isPLambdaConvex_euclideanRadialContractionSet_iff {p : F} {lam : ℝ} (hlam : lam ≠ 0)
    (lam₁ : ℝ) (A : Set F) :
    IsPLambdaConvex 𝓘(ℝ, F) p lam₁ (euclideanRadialContractionSet p lam A) ↔
      IsPLambdaConvex 𝓘(ℝ, F) p lam₁ A := by
  rw [isPLambdaConvex_model_space_iff, isPLambdaConvex_model_space_iff,
    euclideanRadialContractionSet_eq_image, Set.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h x hx y hy z hz ↦ ?_, ?_⟩
  · have hw : euclideanRadialContraction p lam z ∈
        segment ℝ
          (euclideanRadialContraction p lam₁ (euclideanRadialContraction p lam x))
          (euclideanRadialContraction p lam₁ (euclideanRadialContraction p lam y)) := by
      rw [euclideanRadialContraction_comm p lam₁ lam x,
        euclideanRadialContraction_comm p lam₁ lam y,
        ← euclideanRadialContractionSet_segment, mem_euclideanRadialContractionSet_iff]
      exact ⟨z, hz, rfl⟩
    obtain ⟨u, huA, huEq⟩ := h (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) hw
    rwa [← euclideanRadialContraction_injective hlam huEq]
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    rw [euclideanRadialContraction_comm p lam₁ lam x,
      euclideanRadialContraction_comm p lam₁ lam y,
      ← euclideanRadialContractionSet_segment, mem_euclideanRadialContractionSet_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact Set.mem_image_of_mem _ (h hx hy hw)

/-- In a finite-dimensional real inner-product space `F`, for `lam ≠ 0`, `A` is $p^\lambda$-convex
if and only if `euclideanRadialContractionSet p lam A` is $p^\lambda$-convex. -/
theorem isPLambdaConvex_iff_euclideanRadialContractionSet {p : F} {lam : ℝ} (hlam : lam ≠ 0)
    {A : Set F} :
    IsPLambdaConvex 𝓘(ℝ, F) p lam A ↔
      IsPLambdaConvex 𝓘(ℝ, F) p lam (euclideanRadialContractionSet p lam A) :=
  (isPLambdaConvex_euclideanRadialContractionSet_iff hlam lam A).symm

/-- In a finite-dimensional real inner-product space `F`, for any `lam ∈ (0, 1]`, `A` is
$p^\mu$-convex for some `μ ∈ (0, 1]` if and only if `euclideanRadialContractionSet p lam A` is
$p^{\lambda_1}$-convex for some `lam₁ ∈ (0, 1]`. -/
theorem exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet {p : F} {lam : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) {A : Set F} :
    (∃ μ ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvex 𝓘(ℝ, F) p μ A) ↔
      (∃ lam₁ ∈ Set.Ioc (0 : ℝ) 1,
        IsPLambdaConvex 𝓘(ℝ, F) p lam₁ (euclideanRadialContractionSet p lam A)) :=
  exists_congr fun μ ↦ and_congr_right fun _ ↦
    (isPLambdaConvex_euclideanRadialContractionSet_iff hlam.1.ne' μ A).symm

/-- No finite subset of a finite-dimensional real inner-product space `F` with `1 < A.encard` is
$p^\lambda$-convex for any `p : F` and `lam ∈ (0, 1]`. -/
theorem not_isPLambdaConvex_of_finite_of_one_lt_encard {A : Set F} (hfin : A.Finite)
    (hcard : 1 < A.encard) (p : F) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex 𝓘(ℝ, F) p lam A := by
  intro hconv
  obtain ⟨x, y, hx, hy, hxy⟩ := Set.one_lt_encard_iff.1 hcard
  let u := euclideanRadialContraction p lam x
  let v := euclideanRadialContraction p lam y
  have huv : u ≠ v := fun heq ↦ hxy (euclideanRadialContraction_injective hlam.1.ne' heq)
  have hseg : segment ℝ u v ⊆ A := (isPLambdaConvex_model_space_iff.1 hconv).2 hx hy
  let g : ℝ → F := fun t ↦ (1 - t) • u + t • v
  have hginj : Function.Injective g := by
    intro s t hst
    have hdiff : (t - s) • (v - u) = 0 := by
      calc (t - s) • (v - u) = ((1 - t) • u + t • v) - ((1 - s) • u + s • v) := by module
        _ = g t - g s := rfl
        _ = 0 := sub_eq_zero.2 hst.symm
    rcases smul_eq_zero.1 hdiff with hts0 | hvu0
    · exact (sub_eq_zero.1 hts0).symm
    · exact (huv (sub_eq_zero.1 hvu0).symm).elim
  have hinf : (segment ℝ u v).Infinite := by
    rw [segment_eq_image]
    exact (Set.Icc_infinite zero_lt_one).image hginj.injOn
  exact hinf (hfin.subset hseg)

/-- No finite subset of a finite-dimensional real inner-product space `F` containing more than two
points (`2 < A.encard`) is $p^\lambda$-convex for any `p : F` and `lam ∈ (0, 1]`. -/
theorem not_isPLambdaConvex_of_finite_of_two_lt_encard {A : Set F} (hfin : A.Finite)
    (hcard : 2 < A.encard) (p : F) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex 𝓘(ℝ, F) p lam A :=
  not_isPLambdaConvex_of_finite_of_one_lt_encard hfin ((by norm_num : (1 : ℕ∞) < 2).trans hcard)
    p hlam

/-- In a finite-dimensional real inner-product space `F`, arbitrary nonempty intersections of
$p^\lambda$-convex sets are $p^\lambda$-convex. -/
theorem isPLambdaConvex_iInter_model_space {ι : Sort*} {p : F} {lam : ℝ} {A : ι → Set F}
    (hA : ∀ i, IsPLambdaConvex 𝓘(ℝ, F) p lam (A i)) (hne : (⋂ i, A i).Nonempty) :
    IsPLambdaConvex 𝓘(ℝ, F) p lam (⋂ i, A i) := by
  rw [isPLambdaConvex_model_space_iff]
  refine ⟨hne, fun x hx y hy z hz ↦ Set.mem_iInter.2 fun i ↦ ?_⟩
  exact (isPLambdaConvex_model_space_iff.1 (hA i)).2
    (Set.mem_iInter.1 hx i) (Set.mem_iInter.1 hy i) hz

/-- In a finite-dimensional real inner-product space `F`, strong $p^\lambda$-convexity coincides
with $p^\lambda$-convexity. -/
@[simp]
theorem isStronglyPLambdaConvexWith_model_space_iff {p : F}
    (η : DirectionFunction 𝓘(ℝ, F) F p) (lam : ℝ) (A : Set F) :
    IsStronglyPLambdaConvexWith η lam A ↔ IsPLambdaConvex 𝓘(ℝ, F) p lam A := by
  rw [isStronglyPLambdaConvexWith_iff, isPLambdaConvex_model_space_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [radialContraction_eq_euclideanRadialContraction, isMinimizingGeodesic_model_space_iff,
    segment_eq_image]
  constructor
  · rintro h _ ⟨t, ht, rfl⟩
    exact h (Set.eqOn_refl _ _) t ht
  · intro h γ heq t ht
    rw [heq ht]
    exact h ⟨t, ht, rfl⟩

end InnerProduct

/-- In `EuclideanSpace ℝ (Fin n)`, for any `lam ∈ (0, 1]`, `A` is $p^\lambda$-convex if and only if
`euclideanRadialContractionSet p lam A` is $p^\lambda$-convex. -/
theorem isPLambdaConvex_iff_euclideanRadialContractionSet_euclidean {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam A ↔
      IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam
        (euclideanRadialContractionSet p lam A) :=
  isPLambdaConvex_iff_euclideanRadialContractionSet hlam.1.ne'

/-- In `EuclideanSpace ℝ (Fin n)`, for any `lam ∈ (0, 1]`, `p ∈ A` and `A` is $p^\mu$-convex for
some `μ ∈ (0, 1]` if and only if `p ∈ euclideanRadialContractionSet p lam A` and
`euclideanRadialContractionSet p lam A` is $p^{\lambda_1}$-convex for some `lam₁ ∈ (0, 1]`. -/
theorem mem_and_exists_isPLambdaConvex_iff_euclideanRadialContractionSet {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    (p ∈ A ∧ ∃ μ ∈ Set.Ioc (0 : ℝ) 1,
        IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p μ A) ↔
      (p ∈ euclideanRadialContractionSet p lam A ∧ ∃ lam₁ ∈ Set.Ioc (0 : ℝ) 1,
        IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam₁
          (euclideanRadialContractionSet p lam A)) :=
  and_congr (mem_euclideanRadialContractionSet_self_iff hlam.1.ne').symm
    (exists_isPLambdaConvex_iff_exists_euclideanRadialContractionSet hlam)

/-- In `EuclideanSpace ℝ (Fin n)`, no finite subset containing more than two points
(`2 < A.encard`) is $p^\lambda$-convex for any `p` and `lam ∈ (0, 1]`. -/
theorem not_isPLambdaConvex_euclidean_of_finite_of_two_lt_encard {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hfin : A.Finite) (hcard : 2 < A.encard)
    (p : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam A :=
  not_isPLambdaConvex_of_finite_of_two_lt_encard hfin hcard p hlam

/-- Counterexample in $\mathbb{R}^n$ (`n ≥ 1`) showing that $C_p^\lambda(A)$ can be
$p^{\lambda_1}$-convex for some $\lambda_1 \in (0, 1]$ even when $A$ is not $p^\lambda$-convex:
for `A = closedBall 0 1 ∪ {4 • e₀}`, `p = 0`, `lam = 1`, and `lam₁ = 1 / 4`, the contracted set
`euclideanRadialContractionSet 0 1 A = A` is $0^{1/4}$-convex, while `A` is not $0^1$-convex. -/
theorem exists_euclidean_contraction_isPLambdaConvex_not_self (n : ℕ) [NeZero n] :
    ∃ (A : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) (lam lam₁ : ℝ),
      p ∈ A ∧ lam ∈ Set.Ioc (0 : ℝ) 1 ∧ lam₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam₁
        (euclideanRadialContractionSet p lam A) ∧
      ¬ IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p lam A := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1 ∪ {(4 : ℝ) • e₀}
  have hpA : (0 : EuclideanSpace ℝ (Fin n)) ∈ A := Or.inl (Metric.mem_closedBall_self zero_le_one)
  refine ⟨A, 0, 1, 1 / 4, hpA, ⟨zero_lt_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [euclideanRadialContractionSet_one, isPLambdaConvex_model_space_iff]
    refine ⟨⟨0, hpA⟩, fun x hx y hy ↦ ?_⟩
    have hball : ∀ z ∈ A,
        euclideanRadialContraction 0 (1 / 4) z ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro z hz
      rw [euclideanRadialContraction_def, smul_zero, add_zero, mem_closedBall_zero_iff,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rcases hz with hz | rfl
      · linarith [mem_closedBall_zero_iff.1 hz]
      · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he₀]; norm_num
    exact ((convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).segment_subset
      (hball x hx) (hball y hy)).trans Set.subset_union_left
  · intro hconv
    have hseg := (isPLambdaConvex_model_space_iff.1 hconv).2 hpA (Or.inr rfl)
    rw [euclideanRadialContraction_one, euclideanRadialContraction_one] at hseg
    have hmid : (2 : ℝ) • e₀ ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin n)) ((4 : ℝ) • e₀) := by
      rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩; module
    have hnorm2 : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀, mul_one]
    rcases hseg hmid with hball | heq
    · rw [mem_closedBall_zero_iff, hnorm2] at hball; linarith
    · rw [Set.mem_singleton_iff] at heq
      have hnorm4 : ‖(4 : ℝ) • e₀‖ = 4 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), he₀, mul_one]
      have h24 : (2 : ℝ) = 4 := hnorm2.symm.trans ((congrArg norm heq).trans hnorm4)
      norm_num at h24

/-- Sharpness of `1 ≤ n` in power stability of $p^\lambda$-convexity: there exist a subset `A` of
`EuclideanSpace ℝ (Fin 1)`, `p ∈ A`, and `lam ∈ (0, 1]` such that `A` is $p^\lambda$-convex, yet
`A` is not $p^{\lambda^0}$-convex (`lam ^ 0 = 1`). -/
theorem exists_isPLambdaConvex_not_pow_zero :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (p : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      p ∈ A ∧ lam ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p lam A ∧
      ¬ IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p (lam ^ 0) A := by
  obtain ⟨A, p, lam₀, lam₁, hp, hlam₀, hlam₁, hconv₁, hnot₀⟩ :=
    exists_euclidean_contraction_isPLambdaConvex_not_self 1
  have hconv₁' := (isPLambdaConvex_euclideanRadialContractionSet_iff hlam₀.1.ne' lam₁ A).1 hconv₁
  refine ⟨A, p, lam₁, hp, hlam₁, hconv₁', ?_⟩
  rw [pow_zero]
  intro hconv_one
  have hconv_A := isGeodesicallyConvex_model_space_iff.1 (isPLambdaConvex_one_iff.1 hconv_one).2
  have hc : ∀ z ∈ A, euclideanRadialContraction p lam₀ z ∈ A := fun z hz ↦ by
    refine hconv_A.segment_subset hp hz ?_
    rw [segment_eq_image, euclideanRadialContraction_def]
    exact ⟨lam₀, Set.Ioc_subset_Icc_self hlam₀, by module⟩
  exact hnot₀ (isPLambdaConvex_model_space_iff.2
    ⟨⟨p, hp⟩, fun x hx y hy ↦ hconv_A.segment_subset (hc x hx) (hc y hy)⟩)

/-- Unbounded counterexample in $\mathbb{R}^2$ showing that `p ∈ interior A` alone does not imply
existence of `ζ ∈ (0, 1]` with `A` $p^\lambda$-convex on `(0, ζ]`: taking `p = 0` and `A` equal to
the open unit disk together with both coordinate axes, `0 ∈ interior A`, yet for every
`lam ∈ (0, 1]` the points `(4 / lam, 0)` and `(0, 4 / lam)` in `A` contract to `(4, 0)` and
`(0, 4)`, whose midpoint `(2, 2)` lies outside `A`. -/
theorem exists_interior_mem_forall_not_isPLambdaConvex_euclidean :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      p ∈ interior A ∧
      ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        ¬ IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p lam A := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball 0 1 ∪ {v | v 1 = 0} ∪ {v | v 0 = 0}
  have hp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior A :=
    interior_maximal (fun _ hz ↦ Or.inl (Or.inl hz)) Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  refine ⟨A, 0, hp, fun lam hlam hconv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) := (4 / lam) • e₀
  let y : EuclideanSpace ℝ (Fin 2) := (4 / lam) • e₁
  have hxA : x ∈ A := Or.inl (Or.inr (by simp [x, e₀]))
  have hyA : y ∈ A := Or.inr (by simp [y, e₁])
  have hc_vec : ∀ v : EuclideanSpace ℝ (Fin 2),
      euclideanRadialContraction 0 lam ((4 / lam) • v) = (4 : ℝ) • v := fun v ↦ by
    rw [euclideanRadialContraction_def, smul_zero, add_zero, smul_smul,
      mul_div_cancel₀ _ hlam.1.ne']
  have hseg := (isPLambdaConvex_model_space_iff.1 hconv).2 hxA hyA
  rw [hc_vec e₀, hc_vec e₁] at hseg
  let m : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ + (2 : ℝ) • e₁
  have hm_seg : m ∈ segment ℝ ((4 : ℝ) • e₀) ((4 : ℝ) • e₁) := by
    rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩; dsimp only [m]; module
  have hm0 : m 0 = 2 := by simp [m, e₀, e₁]
  have hm1 : m 1 = 2 := by simp [m, e₀, e₁]
  rcases hseg hm_seg with (hmball | hm_ax1) | hm_ax0
  · rw [Metric.mem_ball, dist_zero_right] at hmball
    have hsq : ‖m‖ ^ 2 = 8 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hm0, hm1]
      norm_num
    nlinarith [norm_nonneg m]
  · change m 1 = 0 at hm_ax1; linarith
  · change m 0 = 0 at hm_ax0; linarith

/-- Counterexample in $\mathbb{R}^1$ when `p ∉ A`: for `p = 0`, `lam = 1`, and `A = [1, 2]`, `A` is
$0^1$-convex, yet no subset `V ⊆ A` can contain `p = 0`. -/
theorem exists_isPLambdaConvex_not_exists_subset_mem :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 1))) (p : EuclideanSpace ℝ (Fin 1)) (lam : ℝ),
      lam ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) p lam A ∧
      ¬ ∃ V : Set (EuclideanSpace ℝ (Fin 1)),
        V ⊆ A ∧ p ∈ V ∧ IsGeodesicallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) V := by
  let A : Set (EuclideanSpace ℝ (Fin 1)) := {u | u 0 ∈ Set.Icc (1 : ℝ) 2}
  have hconv : Convex ℝ A := by
    intro u (hu : 1 ≤ u 0 ∧ u 0 ≤ 2) v (hv : 1 ≤ v 0 ∧ v 0 ≤ 2) a b ha hb hab
    change (a • u + b • v) 0 ∈ Set.Icc (1 : ℝ) 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨A, 0, 1, ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
  · rw [isPLambdaConvex_one_iff, isGeodesicallyConvex_model_space_iff]
    exact ⟨⟨EuclideanSpace.single 0 1, by simp [A]⟩, hconv⟩
  · rintro ⟨V, hVA, hpV, -⟩
    have h0A : (0 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := hVA hpV
    norm_num at h0A

/-- Counterexample in $\mathbb{R}^2$ showing that even when `p ∈ A` and `A` is $p^\lambda$-convex,
the union of contracted pairwise segments
`⋃ x ∈ A, ⋃ y ∈ A, segment ℝ (euclideanRadialContraction p lam x)
  (euclideanRadialContraction p lam y)`
need not be geodesically convex. -/
theorem exists_isPLambdaConvex_mem_not_convex_pairwiseSegmentUnion :
    ∃ (A : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      p ∈ A ∧ lam ∈ Set.Ioc (0 : ℝ) 1 ∧
      IsPLambdaConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p lam A ∧
      ¬ IsGeodesicallyConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (⋃ x ∈ A, ⋃ y ∈ A,
          segment ℝ (euclideanRadialContraction p lam x)
            (euclideanRadialContraction p lam y)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀0 : e₀ 0 = 1 := by simp [e₀]
  have he₀1 : e₀ 1 = 0 := by simp [e₀]
  have he₁0 : e₁ 0 = 0 := by simp [e₁]
  have he₁1 : e₁ 1 = 1 := by simp [e₁]
  let T₂ : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 2}
  let T₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 + u 1 ≤ 1}
  have hT₁_sub : T₁ ⊆ T₂ := fun _ ⟨h0, h1, hs⟩ ↦ ⟨h0, h1, by linarith⟩
  let A : Set (EuclideanSpace ℝ (Fin 2)) := T₂ ∪ {(4 : ℝ) • e₀, (4 : ℝ) • e₁}
  have hpA : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A := Or.inl (by simp [T₂])
  have hT₂_conv : Convex ℝ T₂ := by
    intro u ⟨hu0, hu1, hus⟩ v ⟨hv0, hv1, hvs⟩ a b ha hb hab
    change 0 ≤ (a • u + b • v) 0 ∧ 0 ≤ (a • u + b • v) 1 ∧
      (a • u + b • v) 0 + (a • u + b • v) 1 ≤ 2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hcontract_T₂ : ∀ x ∈ A, euclideanRadialContraction 0 (1 / 2) x ∈ T₂ ∧
      (euclideanRadialContraction 0 (1 / 2) x ∈ T₁ ∨
        euclideanRadialContraction 0 (1 / 2) x = (2 : ℝ) • e₀ ∨
        euclideanRadialContraction 0 (1 / 2) x = (2 : ℝ) • e₁) := by
    intro x hx
    rw [euclideanRadialContraction_def, smul_zero, add_zero]
    rcases hx with ⟨hx0, hx1, hxs⟩ | (rfl | rfl)
    · have hxT₁ : (1 / 2 : ℝ) • x ∈ T₁ := by
        change 0 ≤ ((1 / 2 : ℝ) • x) 0 ∧ 0 ≤ ((1 / 2 : ℝ) • x) 1 ∧
          ((1 / 2 : ℝ) • x) 0 + ((1 / 2 : ℝ) • x) 1 ≤ 1
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨by linarith, by linarith, by linarith⟩
      exact ⟨hT₁_sub hxT₁, Or.inl hxT₁⟩
    · have h2 : (1 / 2 : ℝ) • ((4 : ℝ) • e₀) = (2 : ℝ) • e₀ := by rw [smul_smul]; norm_num
      rw [h2]
      exact ⟨by simp [T₂, he₀0, he₀1], Or.inr (Or.inl rfl)⟩
    · have h2 : (1 / 2 : ℝ) • ((4 : ℝ) • e₁) = (2 : ℝ) • e₁ := by rw [smul_smul]; norm_num
      rw [h2]
      exact ⟨by simp [T₂, he₁0, he₁1], Or.inr (Or.inr rfl)⟩
  refine ⟨A, 0, 1 / 2, hpA, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isPLambdaConvex_model_space_iff]
    exact ⟨⟨0, hpA⟩, fun x hx y hy ↦
      (hT₂_conv.segment_subset (hcontract_T₂ x hx).1 (hcontract_T₂ y hy).1).trans
        Set.subset_union_left⟩
  · intro hV_conv
    rw [isGeodesicallyConvex_model_space_iff] at hV_conv
    let V := ⋃ x ∈ A, ⋃ y ∈ A,
      segment ℝ (euclideanRadialContraction 0 (1 / 2) x)
        (euclideanRadialContraction 0 (1 / 2) y)
    have hq_mem : ∀ e : EuclideanSpace ℝ (Fin 2), (4 : ℝ) • e ∈ A → (9 / 5 : ℝ) • e ∈ V :=
      fun e heA ↦ Set.mem_iUnion₂.2 ⟨0, hpA, Set.mem_iUnion₂.2 ⟨(4 : ℝ) • e, heA, by
        rw [euclideanRadialContraction_self, euclideanRadialContraction_def, smul_zero, add_zero,
          segment_eq_image]
        exact ⟨9 / 10, ⟨by norm_num, by norm_num⟩, by module⟩⟩⟩
    let m : EuclideanSpace ℝ (Fin 2) := (9 / 10 : ℝ) • e₀ + (9 / 10 : ℝ) • e₁
    have hm_seg : m ∈ segment ℝ ((9 / 5 : ℝ) • e₀) ((9 / 5 : ℝ) • e₁) := by
      rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩; dsimp only [m]; module
    have hmV : m ∈ V := hV_conv.segment_subset
      (hq_mem e₀ (Or.inr (Or.inl rfl))) (hq_mem e₁ (Or.inr (Or.inr rfl))) hm_seg
    obtain ⟨x, hxA, hmy⟩ := Set.mem_iUnion₂.1 hmV
    obtain ⟨y, hyA, a, b, ha, hb, hab, hm_eq⟩ := Set.mem_iUnion₂.1 hmy
    have hm0 : a * (euclideanRadialContraction 0 (1 / 2) x) 0 +
        b * (euclideanRadialContraction 0 (1 / 2) y) 0 = 9 / 10 := by
      simpa [m, he₀0, he₁0] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hm_eq
    have hm1 : a * (euclideanRadialContraction 0 (1 / 2) x) 1 +
        b * (euclideanRadialContraction 0 (1 / 2) y) 1 = 9 / 10 := by
      simpa [m, he₀1, he₁1] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hm_eq
    have hno_T₁_vert : ∀ (u w : EuclideanSpace ℝ (Fin 2)) (c d : ℝ),
        0 ≤ c → 0 ≤ d → c + d = 1 → u ∈ T₁ →
        (w = (2 : ℝ) • e₀ ∨ w = (2 : ℝ) • e₁) →
        c * u 0 + d * w 0 = 9 / 10 → c * u 1 + d * w 1 = 9 / 10 → False := by
      rintro u w c d hc hd hcd ⟨hu0, hu1, hus⟩ (rfl | rfl) h0 h1
      · simp only [PiLp.smul_apply, smul_eq_mul, he₀0, he₀1] at h0 h1
        nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul, he₁0, he₁1] at h0 h1
        nlinarith
    rcases (hcontract_T₂ x hxA).2 with huT₁ | hu_vert
    · rcases (hcontract_T₂ y hyA).2 with hwT₁ | hw_vert
      · obtain ⟨_, _, hus⟩ := huT₁
        obtain ⟨_, _, hws⟩ := hwT₁
        nlinarith
      · exact hno_T₁_vert _ _ a b ha hb hab huT₁ hw_vert hm0 hm1
    · rcases (hcontract_T₂ y hyA).2 with hwT₁ | hw_vert
      · exact hno_T₁_vert _ _ b a hb ha (by linarith) hwT₁ hu_vert (by linarith) (by linarith)
      · have hus : (euclideanRadialContraction 0 (1 / 2) x) 0 +
            (euclideanRadialContraction 0 (1 / 2) x) 1 = 2 := by
          rcases hu_vert with heq | heq <;> rw [heq] <;> simp [he₀0, he₀1, he₁0, he₁1]
        have hws : (euclideanRadialContraction 0 (1 / 2) y) 0 +
            (euclideanRadialContraction 0 (1 / 2) y) 1 = 2 := by
          rcases hw_vert with heq | heq <;> rw [heq] <;> simp [he₀0, he₀1, he₁0, he₁1]
        nlinarith

end EuclideanAndModelSpace

end Papers.arxiv_1710_05361

end
