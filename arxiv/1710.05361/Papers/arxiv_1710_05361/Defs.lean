module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Chandan Kumar Mondal,
   Akhlad Iqbal, "A note on $p^\lambda$-convex set in a complete Riemannian manifold",
   arXiv:1710.05361v1, https://arxiv.org/abs/1710.05361. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Connected.PathConnected
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Topology.MetricSpace.Length
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-!
# Radial Contraction and $p^\lambda$-Convexity on Riemannian Manifolds

This file develops the foundational definitions and basic properties for radial contractions,
direction functions, geodesic convexity, $p^\lambda$-convexity, and total $p$-convexity on smooth
boundaryless Riemannian manifolds and finite-dimensional real inner-product spaces, in Lean with
standard axioms, following `arXiv:1710.05361v1`.

## Main declarations

In `namespace Papers.arxiv_1710_05361`:

* `IsMinimizingGeodesic`: length-minimizing geodesic curves on `[0, 1]`
  (`IsMinimizingGeodesic.symm`, `IsMinimizingGeodesic.subsegment`,
  `isMinimizingGeodesic_maximalGeodesic`, `exists_isMinimizingGeodesic`).
* `minimizingInitialVelocities` and `DirectionFunction`: minimizing initial velocities $G_p^x$
  (`mem_minimizingInitialVelocities_iff`, `minimizingInitialVelocities_nonempty`) and direction
  functions $\eta_p : M \to T_p M$ (`instNonemptyDirectionFunction`).
* `IsGeodesicallyConvex`: geodesic convexity (`IsMinimizingGeodesic.isGeodesicallyConvex_image_Icc`,
  `IsGeodesicallyConvex.isPathConnected`).
* `radialContraction`, `radialContractionSet`, `euclideanRadialContraction`, and
  `euclideanRadialContractionSet`: Riemannian and Euclidean $\lambda$-radial contractions
  (`IsGeodesicCurveOnFrom.apply_eq_radialContraction`, `dist_radialContraction`,
  `instUniqueDirectionFunctionModelSpace`, `euclideanRadialContractionSet_segment`,
  `isMinimizingGeodesic_model_space_iff`, `isGeodesicallyConvex_model_space_iff`).
* `IsPLambdaConvexWith`, `IsPLambdaConvex`, `IsTotallyPConvexWith`, and `IsTotallyPConvex`:
  $p^\lambda$-convexity and total $p$-convexity (`isPLambdaConvexWith_one_iff`,
  `isPLambdaConvex_one_iff`, `isPLambdaConvex_model_space_iff`).

## Source correspondence

* Section 2, lines 59–64 & 135: `IsMinimizingGeodesic`, `exists_isMinimizingGeodesic`,
  `minimizingInitialVelocities`, `DirectionFunction`, `IsGeodesicallyConvex`,
  `IsGeodesicallyConvex.isPathConnected`.
* Section 2, Definitions 2.2–2.3 & lines 65–83: `radialContraction`, `radialContractionSet`,
  `IsGeodesicCurveOnFrom.apply_eq_radialContraction`, `euclideanRadialContraction`,
  `euclideanRadialContractionSet`, `euclideanDirectionFunction`,
  `euclideanRadialContractionSet_segment`.
* Section 2, Definitions 2.4–2.5 (lines 100–106): `IsPLambdaConvexWith`, `IsPLambdaConvex`,
  `IsTotallyPConvexWith`, `IsTotallyPConvex`, `isPLambdaConvex_one_iff`,
  `isPLambdaConvex_model_space_iff`.
-/

public noncomputable section

open Bundle Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_1710_05361

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Minimizing geodesic curves -/

variable (I) in
/-- A curve `γ : ℝ → M` is a length-minimizing geodesic from `x` to `y` on `[0, 1]` if it satisfies
the Riemannian geodesic equation on `[0, 1]`, starts at `x`, ends at `y`, and has Riemannian path
length equal to `edist x y`. -/
structure IsMinimizingGeodesic (γ : ℝ → M) (x y : M) : Prop where
  /-- The curve is a Riemannian geodesic on `[0, 1]`. -/
  isGeodesicCurveOn : TauCeti.Manifold.IsGeodesicCurveOn I γ (Set.Icc 0 1)
  /-- The curve starts at `x` at parameter `0`. -/
  apply_zero : γ 0 = x
  /-- The curve reaches `y` at parameter `1`. -/
  apply_one : γ 1 = y
  /-- The Riemannian path length of `γ` on `[0, 1]` realizes the extended distance `edist x y`. -/
  pathELength_eq_edist : Manifold.pathELength I γ 0 1 = edist x y

/-- Unfolding characterization of `IsMinimizingGeodesic`. -/
@[grind =]
theorem isMinimizingGeodesic_iff {γ : ℝ → M} {x y : M} :
    IsMinimizingGeodesic I γ x y ↔
      TauCeti.Manifold.IsGeodesicCurveOn I γ (Set.Icc 0 1) ∧
        γ 0 = x ∧ γ 1 = y ∧ Manifold.pathELength I γ 0 1 = edist x y :=
  ⟨fun h ↦ ⟨h.isGeodesicCurveOn, h.apply_zero, h.apply_one, h.pathELength_eq_edist⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Being a minimizing geodesic on `[0, 1]` depends only on the values of the curve on `[0, 1]`. -/
theorem IsMinimizingGeodesic.congr {γ γ' : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) (heq : Set.EqOn γ' γ (Set.Icc 0 1)) :
    IsMinimizingGeodesic I γ' x y where
  isGeodesicCurveOn := h.isGeodesicCurveOn.congr heq
  apply_zero := (heq (Set.left_mem_Icc.2 zero_le_one)).trans h.apply_zero
  apply_one := (heq (Set.right_mem_Icc.2 zero_le_one)).trans h.apply_one
  pathELength_eq_edist := (Manifold.pathELength_congr heq).trans h.pathELength_eq_edist

/-- The constant curve at `x` is a minimizing geodesic from `x` to `x`. -/
@[simp]
theorem isMinimizingGeodesic_const (x : M) :
    IsMinimizingGeodesic I (fun _ : ℝ ↦ x) x x where
  isGeodesicCurveOn := TauCeti.Manifold.isGeodesicCurveOn_const (uniqueDiffOn_Icc zero_lt_one) x
  apply_zero := rfl
  apply_one := rfl
  pathELength_eq_edist := by
    have hgeo := TauCeti.Manifold.isGeodesicCurveOn_const (I := I)
      (s := Set.Icc (0 : ℝ) 1) (uniqueDiffOn_Icc zero_lt_one) x
    rw [hgeo.pathELength_eq isPreconnected_Icc (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) (Set.left_mem_Icc.2 zero_le_one)]
    simp

/-- Every minimizing geodesic is continuous on `[0, 1]`. -/
theorem IsMinimizingGeodesic.continuousOn {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) : ContinuousOn γ (Set.Icc 0 1) :=
  h.isGeodesicCurveOn.continuousOn

/-- The initial speed of a minimizing geodesic on `[0, 1]` equals `dist x y`. -/
theorem IsMinimizingGeodesic.norm_curveVelocityWithin_zero {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) :
    ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) 0‖ = dist x y := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hlen := h.isGeodesicCurveOn.pathELength_eq isPreconnected_Icc h0 h1 h0
  rw [h.pathELength_eq_edist, sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm,
    edist_dist] at hlen
  exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) dist_nonneg).1 hlen.symm

section Subsegment

variable [IsRiemannianManifold I M]

/-- Every minimizing geodesic on `[0, 1]` is a metric geodesic segment parametrized proportionally
to arclength. -/
theorem IsMinimizingGeodesic.toIsGeodesicSegment {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) : TauCeti.IsGeodesicSegment γ x y := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  refine TauCeti.isGeodesicSegment_of_dist_le h.apply_zero h.apply_one fun s hs t ht hst ↦ ?_
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc s t) :=
    (h.isGeodesicCurveOn.contMDiffOn.mono (Set.Icc_subset_Icc hs.1 ht.2)).of_le (by norm_num)
  have hed : edist (γ s) (γ t) ≤ ENNReal.ofReal ((t - s) * dist x y) := by
    calc edist (γ s) (γ t)
        ≤ Manifold.pathELength I γ s t := TauCeti.IsRiemannianManifold.edist_le_pathELength hsm hst
      _ = ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) 0‖ₑ *
            ENNReal.ofReal (t - s) :=
          h.isGeodesicCurveOn.pathELength_eq isPreconnected_Icc hs ht h0
      _ = ENNReal.ofReal ((t - s) * dist x y) := by
          rw [← ofReal_norm, h.norm_curveVelocityWithin_zero, mul_comm,
            ENNReal.ofReal_mul (sub_nonneg.2 hst)]
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 hst) dist_nonneg)).1 hed

/-- Along a minimizing geodesic on `[0, 1]`, `dist (γ s) (γ t) = |s - t| * dist x y`. -/
theorem IsMinimizingGeodesic.dist_eq {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    dist (γ s) (γ t) = |s - t| * dist x y :=
  h.toIsGeodesicSegment.dist_eq s hs t ht

/-- Affine reparametrization of a minimizing geodesic onto any pair of parameters `s, t ∈ [0, 1]`
(including `t < s` and `t = s`) yields a minimizing geodesic from `γ s` to `γ t`. -/
theorem IsMinimizingGeodesic.subsegment {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) {s t : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMinimizingGeodesic I (fun τ ↦ γ ((1 - τ) * s + τ * t)) (γ s) (γ t) := by
  let φ : ℝ → ℝ := fun τ ↦ (t - s) * τ + s
  have hφ_eq : ∀ τ : ℝ, (1 - τ) * s + τ * t = φ τ := fun τ ↦ by dsimp [φ]; ring
  have hmaps : Set.MapsTo φ (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro τ hτ
    rw [← hφ_eq τ]
    exact ⟨by nlinarith [hs.1, ht.1, hτ.1, hτ.2], by nlinarith [hs.2, ht.2, hτ.1, hτ.2]⟩
  have hgeoφ : TauCeti.Manifold.IsGeodesicCurveOn I (γ ∘ φ) (Set.Icc 0 1) :=
    h.isGeodesicCurveOn.comp_affine (t - s) s (uniqueDiffOn_Icc zero_lt_one) hmaps
  refine ⟨hgeoφ.congr fun τ _ ↦ congrArg γ (hφ_eq τ), by simp, by simp, ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hderiv : HasDerivWithinAt φ (t - s) (Set.Icc 0 1) 0 :=
    ((hasDerivAt_const_mul (t - s)).add_const s).hasDerivWithinAt
  have hvel : TauCeti.Manifold.curveVelocityWithin I (γ ∘ φ) (Set.Icc 0 1) 0 =
      (t - s) • TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) (φ 0) :=
    TauCeti.Manifold.curveVelocityWithin_comp hderiv hmaps
      (h.isGeodesicCurveOn.mdifferentiableOn (φ 0) (hmaps h0))
      (uniqueDiffOn_Icc zero_lt_one 0 h0)
  have hnorm_s : ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) (φ 0)‖ = dist x y := by
    rw [show φ 0 = s by simp [φ],
      h.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_Icc hs h0]
    exact h.norm_curveVelocityWithin_zero
  rw [Manifold.pathELength_congr (γ' := γ ∘ φ) fun τ _ ↦ congrArg γ (hφ_eq τ),
    hgeoφ.pathELength_eq isPreconnected_Icc h0 h1 h0, sub_zero, ENNReal.ofReal_one, mul_one,
    ← ofReal_norm, hvel, norm_smul, Real.norm_eq_abs, hnorm_s, abs_sub_comm,
    ← h.dist_eq hs ht, edist_dist]

/-- Reversing a minimizing geodesic from `x` to `y` yields a minimizing geodesic from `y` to `x`. -/
theorem IsMinimizingGeodesic.symm {γ : ℝ → M} {x y : M}
    (h : IsMinimizingGeodesic I γ x y) :
    IsMinimizingGeodesic I (fun t ↦ γ (1 - t)) y x := by
  have hsub := h.subsegment (Set.right_mem_Icc.2 zero_le_one) (Set.left_mem_Icc.2 zero_le_one)
  rw [h.apply_one, h.apply_zero] at hsub
  exact hsub.congr fun t _ ↦ congrArg γ (by ring)

end Subsegment

section BoundarylessGeodesic

variable [I.Boundaryless]

/-- Every geodesic on `[0, 1]` with initial data `(p, v)` has `[0, 1]` contained in its maximal
geodesic interval, without assuming completeness of `M`. -/
private theorem isGeodesicCurveOnFrom_Icc_subset_geodesicInterval {γ : ℝ → M} {p : M}
    {v : TangentSpace I p} (hγ : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v) :
    Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval I M p v := by
  have hIoo : TauCeti.Manifold.IsGeodesicCurveOn I γ (Set.Ioo 0 1) :=
    hγ.isGeodesicCurveOn.mono (uniqueDiffOn_Ioo 0 1) Set.Ioo_subset_Icc_self
  obtain ⟨c, hc, d, hd, δ, hδ, heq⟩ :=
    hIoo.exists_isGeodesicCurveOn_Ioo_of_continuousOn_Icc zero_lt_one
      hγ.isGeodesicCurveOn.continuousOn
  have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo c d := fun t ht ↦ ⟨hc.trans_le ht.1, ht.2.trans_lt hd⟩
  have h0Ioo : (0 : ℝ) ∈ Set.Ioo c d := hsub h0Icc
  have hev : δ =ᶠ[𝓝[Set.Icc 0 1] 0] γ := Filter.eventually_inf_principal.2
    (Filter.Eventually.of_forall fun t ht ↦ heq ht)
  have hlift₁ : TauCeti.Manifold.curveVelocityLiftWithin I δ (Set.Icc 0 1) 0 =
      TauCeti.Manifold.curveVelocityLiftWithin I γ (Set.Icc 0 1) 0 :=
    hev.curveVelocityLiftWithin_eq (heq h0Icc)
  have hvel₂ : TauCeti.Manifold.curveVelocityWithin I δ (Set.Icc 0 1) 0 =
      TauCeti.Manifold.curveVelocityWithin I δ (Set.Ioo c d) 0 :=
    TauCeti.Manifold.curveVelocityWithin_subset hsub (uniqueDiffOn_Icc zero_lt_one 0 h0Icc)
      (hδ.mdifferentiableOn 0 h0Ioo)
  have hδFrom : TauCeti.Manifold.IsGeodesicCurveOnFrom I δ (Set.Ioo c d) p v := by
    refine ⟨hδ, h0Ioo, ?_⟩
    rw [← hvel₂, ← TauCeti.Manifold.curveVelocityLiftWithin_apply, hlift₁,
      TauCeti.Manifold.curveVelocityLiftWithin_apply]
    exact hγ.initial_eq
  exact hsub.trans hδFrom.subset_geodesicInterval

/-- Every geodesic on `[0, 1]` with initial data `(p, v)` agrees on `[0, 1]` with
`maximalGeodesic I M p v`. -/
private theorem isGeodesicCurveOnFrom_eqOn_maximalGeodesic_Icc {γ : ℝ → M} {p : M}
    {v : TangentSpace I p} (hγ : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v) :
    Set.EqOn (TauCeti.Manifold.maximalGeodesic I M p v) γ (Set.Icc 0 1) :=
  hγ.eqOn_maximalGeodesic_of_subset isPreconnected_Icc
    (isGeodesicCurveOnFrom_Icc_subset_geodesicInterval hγ)

/-- If `riemannianExp I M p v = x` and `‖v‖ = dist p x`, then `maximalGeodesic I M p v` is a
minimizing geodesic from `p` to `x`. -/
theorem isMinimizingGeodesic_maximalGeodesic {p x : M} {v : TangentSpace I p}
    (hexp : TauCeti.Manifold.riemannianExp I M p v = x) (hnorm : ‖v‖ = dist p x) :
    IsMinimizingGeodesic I (TauCeti.Manifold.maximalGeodesic I M p v) p x := by
  have hvdom : v ∈ TauCeti.Manifold.expDomain I M p :=
    TauCeti.Manifold.mem_expDomain_of_norm_le_dist (by rw [hexp, hnorm])
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval I M p v :=
    TauCeti.Manifold.ordConnected_geodesicInterval.out
      TauCeti.Manifold.zero_mem_geodesicInterval (TauCeti.Manifold.mem_expDomain_iff.1 hvdom)
  refine ⟨?_, TauCeti.Manifold.maximalGeodesic_zero p v, ?_, ?_⟩
  · exact (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn.mono
      (uniqueDiffOn_Icc zero_lt_one) hsub
  · rwa [← TauCeti.Manifold.riemannianExp_def]
  · rw [TauCeti.Manifold.pathELength_maximalGeodesic
        (hsub (Set.left_mem_Icc.2 zero_le_one)) (hsub (Set.right_mem_Icc.2 zero_le_one)),
      sub_zero, ENNReal.ofReal_one, mul_one, ← ofReal_norm, hnorm, edist_dist]

/-- On a complete Riemannian manifold, any two points are joined by a minimizing geodesic. -/
theorem exists_isMinimizingGeodesic [IsRiemannianManifold I M] [CompleteSpace M] (x y : M) :
    ∃ γ : ℝ → M, IsMinimizingGeodesic I γ x y := by
  obtain ⟨v, hvy, hnorm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) x) y
  exact ⟨TauCeti.Manifold.maximalGeodesic I M x v, isMinimizingGeodesic_maximalGeodesic hvy hnorm⟩

end BoundarylessGeodesic

/-! ### Minimizing initial velocities -/

variable (I M) in
/-- The set $G_p^x \subseteq T_p M$ of initial velocities at `p` of length-minimizing geodesics
from `p` to `x`. -/
def minimizingInitialVelocities (p x : M) : Set (TangentSpace I p) :=
  { v : TangentSpace I p | ∃ γ : ℝ → M,
    IsMinimizingGeodesic I γ p x ∧ TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v }

/-- Defining formula for `minimizingInitialVelocities`. -/
theorem minimizingInitialVelocities_def (p x : M) :
    minimizingInitialVelocities I M p x =
      { v : TangentSpace I p | ∃ γ : ℝ → M,
        IsMinimizingGeodesic I γ p x ∧
          TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v } := by rfl

/-- Every minimizing geodesic from `p` to `x` has an initial velocity in
`minimizingInitialVelocities I M p x`. -/
theorem IsMinimizingGeodesic.exists_mem_minimizingInitialVelocities {γ : ℝ → M} {p x : M}
    (hγ : IsMinimizingGeodesic I γ p x) :
    ∃ v ∈ minimizingInitialVelocities I M p x,
      TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p v := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have hp : γ 0 = p := hγ.apply_zero
  subst hp
  let v := TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) 0
  have hfrom : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) (γ 0) v :=
    hγ.isGeodesicCurveOn.isGeodesicCurveOnFrom h0
  exact ⟨v, ⟨γ, hγ, hfrom⟩, hfrom⟩

/-- A tangent vector `v ∈ T_p M` belongs to `minimizingInitialVelocities I M p x` if and only if
`riemannianExp I M p v = x` and `‖v‖ = dist p x`. -/
@[simp, grind =]
theorem mem_minimizingInitialVelocities_iff [I.Boundaryless] {p x : M} {v : TangentSpace I p} :
    v ∈ minimizingInitialVelocities I M p x ↔
      TauCeti.Manifold.riemannianExp I M p v = x ∧ ‖v‖ = dist p x := by
  constructor
  · rintro ⟨γ, hmin, hfrom⟩
    have heq := isGeodesicCurveOnFrom_eqOn_maximalGeodesic_Icc hfrom
    have hexp : TauCeti.Manifold.riemannianExp I M p v = x := by
      rw [TauCeti.Manifold.riemannianExp_def, heq (Set.right_mem_Icc.2 zero_le_one),
        hmin.apply_one]
    have hvnorm : ‖TauCeti.Manifold.curveVelocityWithin I γ (Set.Icc 0 1) 0‖ = ‖v‖ :=
      congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hfrom.initial_eq
    exact ⟨hexp, hvnorm.symm.trans hmin.norm_curveVelocityWithin_zero⟩
  · rintro ⟨hexp, hnorm⟩
    have hvdom : v ∈ TauCeti.Manifold.expDomain I M p :=
      TauCeti.Manifold.mem_expDomain_of_norm_le_dist (by rw [hexp, hnorm])
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval I M p v :=
      TauCeti.Manifold.ordConnected_geodesicInterval.out
        TauCeti.Manifold.zero_mem_geodesicInterval (TauCeti.Manifold.mem_expDomain_iff.1 hvdom)
    exact ⟨TauCeti.Manifold.maximalGeodesic I M p v,
      isMinimizingGeodesic_maximalGeodesic hexp hnorm,
      (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic p v).mono
        (uniqueDiffOn_Icc zero_lt_one) hsub (Set.left_mem_Icc.2 zero_le_one)⟩

/-- On a complete Riemannian manifold, the set of minimizing initial velocities from `p` to `x`
is nonempty. -/
theorem minimizingInitialVelocities_nonempty [I.Boundaryless] [IsRiemannianManifold I M]
    [CompleteSpace M] (p x : M) :
    (minimizingInitialVelocities I M p x).Nonempty := by
  obtain ⟨v, hexp, hnorm⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := I) p) x
  exact ⟨v, mem_minimizingInitialVelocities_iff.2 ⟨hexp, hnorm⟩⟩

/-- The only minimizing initial velocity from `p` to `p` is the zero tangent vector. -/
@[simp]
theorem minimizingInitialVelocities_self [I.Boundaryless] (p : M) :
    minimizingInitialVelocities I M p p = {0} := by
  ext v
  simp +contextual [mem_minimizingInitialVelocities_iff]

/-! ### Direction functions -/

variable (I M) in
/-- A direction function at `p ∈ M` assigns to each point `x ∈ M` an initial velocity
`η x ∈ G_p^x` of a length-minimizing geodesic from `p` to `x`. -/
structure DirectionFunction (p : M) where
  /-- The underlying map `M → T_p M`. -/
  toFun : M → TangentSpace I p
  /-- Every value `toFun x` is a minimizing initial velocity from `p` to `x`. -/
  apply_mem : ∀ x : M, toFun x ∈ minimizingInitialVelocities I M p x

instance instDFunLikeDirectionFunction {p : M} :
    DFunLike (DirectionFunction I M p) M (fun _ ↦ TangentSpace I p) where
  coe := DirectionFunction.toFun
  coe_injective η₁ η₂ h := by cases η₁; cases η₂; congr

namespace DirectionFunction

/-- Two direction functions at `p` are equal if they agree at every point of `M`. -/
@[ext]
theorem ext {p : M} {η₁ η₂ : DirectionFunction I M p} (h : ∀ x, η₁ x = η₂ x) : η₁ = η₂ :=
  DFunLike.ext η₁ η₂ h

/-- Coercion of a constructed `DirectionFunction` to a function. -/
@[simp]
theorem coe_mk {p : M} (f : M → TangentSpace I p)
    (hf : ∀ x, f x ∈ minimizingInitialVelocities I M p x) :
    ⇑(DirectionFunction.mk f hf) = f := rfl

/-- Applying a direction function at `x` yields a minimizing initial velocity from `p` to `x`. -/
theorem apply_mem_minimizingInitialVelocities {p : M} (η : DirectionFunction I M p) (x : M) :
    η x ∈ minimizingInitialVelocities I M p x :=
  η.apply_mem x

/-- Every direction function at `p` vanishes at the base point `p`. -/
@[simp]
theorem apply_self [I.Boundaryless] {p : M} (η : DirectionFunction I M p) : η p = 0 := by
  have h := η.apply_mem p
  rwa [minimizingInitialVelocities_self, Set.mem_singleton_iff] at h

/-- The exponential map at `p` sends `η x` to `x`. -/
@[simp]
theorem riemannianExp_apply [I.Boundaryless] {p : M} (η : DirectionFunction I M p) (x : M) :
    TauCeti.Manifold.riemannianExp I M p (η x) = x :=
  (mem_minimizingInitialVelocities_iff.1 (η.apply_mem x)).1

/-- The Riemannian norm of `η x` equals the distance `dist p x`. -/
@[simp]
theorem norm_apply [I.Boundaryless] {p : M} (η : DirectionFunction I M p) (x : M) :
    ‖η x‖ = dist p x :=
  (mem_minimizingInitialVelocities_iff.1 (η.apply_mem x)).2

/-- For every direction function `η` at `p`, the maximal geodesic with initial velocity `η x`
is a minimizing geodesic from `p` to `x`. -/
@[simp]
theorem isMinimizingGeodesic_maximalGeodesic [I.Boundaryless] {p : M}
    (η : DirectionFunction I M p) (x : M) :
    IsMinimizingGeodesic I (TauCeti.Manifold.maximalGeodesic I M p (η x)) p x :=
  Papers.arxiv_1710_05361.isMinimizingGeodesic_maximalGeodesic
    (η.riemannianExp_apply x) (η.norm_apply x)

end DirectionFunction

/-- On a complete Riemannian manifold, at least one direction function exists at every base point
`p`. -/
instance instNonemptyDirectionFunction [I.Boundaryless] [IsRiemannianManifold I M]
    [CompleteSpace M] (p : M) : Nonempty (DirectionFunction I M p) := by
  classical
  exact ⟨⟨fun x ↦ (minimizingInitialVelocities_nonempty (I := I) p x).some,
    fun x ↦ (minimizingInitialVelocities_nonempty (I := I) p x).some_mem⟩⟩

/-! ### Geodesic convexity -/

variable (I) in
/-- A subset `A` of a Riemannian manifold `M` is geodesically convex if every pair of points
`x, y ∈ A` can be joined by a length-minimizing geodesic `γ` on `[0, 1]` whose image on `[0, 1]`
lies entirely in `A`. -/
def IsGeodesicallyConvex (A : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
    ∃ γ : ℝ → M, IsMinimizingGeodesic I γ x y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A

/-- Defining formula for `IsGeodesicallyConvex`. -/
theorem isGeodesicallyConvex_def (A : Set M) :
    IsGeodesicallyConvex I A =
      (∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
        ∃ γ : ℝ → M, IsMinimizingGeodesic I γ x y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A) := by rfl

/-- Logical unfolding of `IsGeodesicallyConvex`. -/
@[grind =]
theorem isGeodesicallyConvex_iff {A : Set M} :
    IsGeodesicallyConvex I A ↔
      ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
        ∃ γ : ℝ → M, IsMinimizingGeodesic I γ x y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A := by rfl

/-- The empty set is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_empty : IsGeodesicallyConvex I (∅ : Set M) :=
  fun _ hx ↦ False.elim hx

/-- Every singleton subset is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_singleton (x : M) : IsGeodesicallyConvex I ({x} : Set M) := by
  intro a ha b hb
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]
  exact ⟨fun _ ↦ x, isMinimizingGeodesic_const x, fun _ _ ↦ rfl⟩

/-- On a complete Riemannian manifold, `Set.univ` is geodesically convex. -/
@[simp]
theorem isGeodesicallyConvex_univ [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M] :
    IsGeodesicallyConvex I (Set.univ : Set M) :=
  fun x _ y _ ↦
    let ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := I) x y
    ⟨γ, hγ, fun _ _ ↦ Set.mem_univ _⟩

/-- The image of `[0, 1]` under any minimizing geodesic is geodesically convex. -/
theorem IsMinimizingGeodesic.isGeodesicallyConvex_image_Icc [IsRiemannianManifold I M]
    {γ : ℝ → M} {x y : M} (hγ : IsMinimizingGeodesic I γ x y) :
    IsGeodesicallyConvex I (γ '' Set.Icc 0 1) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  refine ⟨fun τ ↦ γ ((1 - τ) * s + τ * t), hγ.subsegment hs ht, fun τ hτ ↦ ⟨_, ?_, rfl⟩⟩
  exact ⟨by nlinarith [hs.1, ht.1, hτ.1, hτ.2], by nlinarith [hs.2, ht.2, hτ.1, hτ.2]⟩

/-- Every nonempty geodesically convex subset of a Riemannian manifold is path-connected. -/
theorem IsGeodesicallyConvex.isPathConnected {A : Set M}
    (hA : IsGeodesicallyConvex I A) (hne : A.Nonempty) : IsPathConnected A := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, fun {y} hy ↦ ?_⟩
  obtain ⟨γ, hγ, hmem⟩ := hA hx hy
  exact JoinedIn.ofLine hγ.continuousOn hγ.apply_zero hγ.apply_one (Set.image_subset_iff.2 hmem)

/-! ### Riemannian $\lambda$-radial contraction -/

/-- The Riemannian $\lambda$-radial contraction of `x` based at `p` with respect to a direction
function `η` at `p`, defined by $\eta_p C^\lambda(x) = \exp_p(\lambda \eta_p(x))$. -/
def radialContraction {p : M} (η : DirectionFunction I M p) (lam : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp I M p (lam • η x)

/-- The $\lambda$-radial contraction of a subset `A ⊆ M` based at `p` with respect to `η`. -/
def radialContractionSet {p : M} (η : DirectionFunction I M p) (lam : ℝ) (A : Set M) : Set M :=
  { y : M | ∃ x ∈ A, radialContraction η lam x = y }

/-- Defining formula for `radialContraction`. -/
theorem radialContraction_def {p : M} (η : DirectionFunction I M p) (lam : ℝ) (x : M) :
    radialContraction η lam x = TauCeti.Manifold.riemannianExp I M p (lam • η x) := by rfl

/-- `radialContraction` agrees with evaluation at parameter `lam` along the maximal geodesic from
`p` with initial velocity `η x`. -/
theorem radialContraction_eq_maximalGeodesic [I.Boundaryless] {p : M}
    (η : DirectionFunction I M p) (lam : ℝ) (x : M) :
    radialContraction η lam x = TauCeti.Manifold.maximalGeodesic I M p (η x) lam :=
  TauCeti.Manifold.riemannianExp_smul p (η x) lam

/-- Defining formula for `radialContractionSet`. -/
theorem radialContractionSet_def {p : M} (η : DirectionFunction I M p) (lam : ℝ) (A : Set M) :
    radialContractionSet η lam A = { y : M | ∃ x ∈ A, radialContraction η lam x = y } := by rfl

/-- `radialContractionSet η lam A` is the image of `A` under `radialContraction η lam`. -/
theorem radialContractionSet_eq_image {p : M} (η : DirectionFunction I M p)
    (lam : ℝ) (A : Set M) :
    radialContractionSet η lam A = radialContraction η lam '' A := by rfl

/-- Membership in `radialContractionSet η lam A`. -/
@[simp, grind =]
theorem mem_radialContractionSet_iff {p : M} {η : DirectionFunction I M p} {lam : ℝ} {A : Set M}
    {y : M} :
    y ∈ radialContractionSet η lam A ↔ ∃ x ∈ A, radialContraction η lam x = y := by rfl

/-- At `lam = 0`, the radial contraction collapses every point to the base point `p`. -/
@[simp]
theorem radialContraction_zero [I.Boundaryless] {p : M} (η : DirectionFunction I M p) (x : M) :
    radialContraction η 0 x = p := by simp [radialContraction]

/-- At `lam = 1`, the radial contraction is the identity map. -/
@[simp]
theorem radialContraction_one [I.Boundaryless] {p : M} (η : DirectionFunction I M p) (x : M) :
    radialContraction η 1 x = x := by simp [radialContraction]

/-- The radial contraction fixes the base point `p` for every `lam : ℝ`. -/
@[simp]
theorem radialContraction_self [I.Boundaryless] {p : M} (η : DirectionFunction I M p) (lam : ℝ) :
    radialContraction η lam p = p := by simp [radialContraction]

/-- At `lam = 1`, set radial contraction leaves every subset `A` unchanged. -/
@[simp]
theorem radialContractionSet_one [I.Boundaryless] {p : M} (η : DirectionFunction I M p)
    (A : Set M) : radialContractionSet η 1 A = A := by ext y; simp

/-- For `lam ∈ [0, 1]`, the distance from `p` to `radialContraction η lam x` scales by `lam`. -/
theorem dist_radialContraction [I.Boundaryless] [IsRiemannianManifold I M] {p : M}
    (η : DirectionFunction I M p) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (x : M) :
    dist p (radialContraction η lam x) = lam * dist p x := by
  have hmin : dist p (TauCeti.Manifold.riemannianExp I M p (η x)) = ‖η x‖ := by
    rw [η.riemannianExp_apply, η.norm_apply]
  rw [radialContraction_def, TauCeti.Manifold.dist_riemannianExp_smul_eq_norm hmin hlam,
    norm_smul, Real.norm_of_nonneg hlam.1, η.norm_apply]

/-- Geodesic well-definedness of `radialContraction`: any geodesic `γ` on `[0, 1]` starting at `p`
with initial velocity `η x` satisfies `γ lam = radialContraction η lam x` for all
`lam ∈ [0, 1]`. -/
theorem IsGeodesicCurveOnFrom.apply_eq_radialContraction [I.Boundaryless] {p : M}
    (η : DirectionFunction I M p) {x : M} {γ : ℝ → M}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOnFrom I γ (Set.Icc 0 1) p (η x))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    γ lam = radialContraction η lam x := by
  rw [radialContraction_eq_maximalGeodesic]
  exact (isGeodesicCurveOnFrom_eqOn_maximalGeodesic_Icc hγ hlam).symm

/-! ### $p^\lambda$-convexity and total $p$-convexity -/

/-- A subset `A ⊆ M` is $p^\lambda$-convex with respect to a direction function `η` at `p` if `A`
is nonempty and, for every pair of points `x, y ∈ A`, there exists a length-minimizing geodesic on
`[0, 1]` from `radialContraction η lam x` to `radialContraction η lam y` whose image on `[0, 1]`
lies in `A`. -/
def IsPLambdaConvexWith {p : M} (η : DirectionFunction I M p) (lam : ℝ) (A : Set M) : Prop :=
  A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
    ∃ γ : ℝ → M,
      IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A

variable (I) in
/-- A subset `A ⊆ M` is $p^\lambda$-convex if it is $p^\lambda$-convex with respect to some
direction function `η` at `p`. -/
def IsPLambdaConvex (p : M) (lam : ℝ) (A : Set M) : Prop :=
  ∃ η : DirectionFunction I M p, IsPLambdaConvexWith η lam A

/-- A subset `A ⊆ M` is totally $p$-convex with respect to a fixed direction function `η` at `p` if
`A` is nonempty and $p^\lambda$-convex with respect to `η` for every `lam ∈ (0, 1]`. -/
def IsTotallyPConvexWith {p : M} (η : DirectionFunction I M p) (A : Set M) : Prop :=
  A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvexWith η lam A

variable (I) in
/-- A subset `A ⊆ M` is totally $p$-convex if `A` is nonempty and $p^\lambda$-convex for every
`lam ∈ (0, 1]`. -/
def IsTotallyPConvex (p : M) (A : Set M) : Prop :=
  A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvex I p lam A

/-- Defining formula for `IsPLambdaConvexWith`. -/
theorem isPLambdaConvexWith_def {p : M} (η : DirectionFunction I M p) (lam : ℝ) (A : Set M) :
    IsPLambdaConvexWith η lam A =
      (A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
        ∃ γ : ℝ → M,
          IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A) := by rfl

/-- Logical unfolding of `IsPLambdaConvexWith`. -/
@[grind =]
theorem isPLambdaConvexWith_iff {p : M} {η : DirectionFunction I M p} {lam : ℝ} {A : Set M} :
    IsPLambdaConvexWith η lam A ↔
      A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
        ∃ γ : ℝ → M,
          IsMinimizingGeodesic I γ (radialContraction η lam x) (radialContraction η lam y) ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ A := by rfl

/-- Defining formula for `IsPLambdaConvex`. -/
theorem isPLambdaConvex_def (p : M) (lam : ℝ) (A : Set M) :
    IsPLambdaConvex I p lam A =
      (∃ η : DirectionFunction I M p, IsPLambdaConvexWith η lam A) := by rfl

/-- Logical unfolding of `IsPLambdaConvex`. -/
@[grind =]
theorem isPLambdaConvex_iff {p : M} {lam : ℝ} {A : Set M} :
    IsPLambdaConvex I p lam A ↔
      ∃ η : DirectionFunction I M p, IsPLambdaConvexWith η lam A := by rfl

/-- Defining formula for `IsTotallyPConvexWith`. -/
theorem isTotallyPConvexWith_def {p : M} (η : DirectionFunction I M p) (A : Set M) :
    IsTotallyPConvexWith η A =
      (A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvexWith η lam A) := by rfl

/-- Logical unfolding of `IsTotallyPConvexWith`. -/
@[grind =]
theorem isTotallyPConvexWith_iff {p : M} {η : DirectionFunction I M p} {A : Set M} :
    IsTotallyPConvexWith η A ↔
      A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvexWith η lam A := by rfl

/-- Defining formula for `IsTotallyPConvex`. -/
theorem isTotallyPConvex_def (p : M) (A : Set M) :
    IsTotallyPConvex I p A =
      (A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvex I p lam A) := by rfl

/-- Logical unfolding of `IsTotallyPConvex`. -/
@[grind =]
theorem isTotallyPConvex_iff {p : M} {A : Set M} :
    IsTotallyPConvex I p A ↔
      A.Nonempty ∧ ∀ lam ∈ Set.Ioc (0 : ℝ) 1, IsPLambdaConvex I p lam A := by rfl

/-- Every set that is $p^\lambda$-convex with respect to `η` is nonempty. -/
theorem IsPLambdaConvexWith.nonempty {p : M} {η : DirectionFunction I M p} {lam : ℝ} {A : Set M}
    (hA : IsPLambdaConvexWith η lam A) : A.Nonempty := hA.1

/-- Every $p^\lambda$-convex set is nonempty. -/
theorem IsPLambdaConvex.nonempty {p : M} {lam : ℝ} {A : Set M}
    (hA : IsPLambdaConvex I p lam A) : A.Nonempty :=
  let ⟨_, hη⟩ := hA; hη.nonempty

/-- $p^\lambda$-convexity with respect to a specific direction function `η` implies
`IsPLambdaConvex`. -/
theorem IsPLambdaConvexWith.isPLambdaConvex {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    {A : Set M} (hA : IsPLambdaConvexWith η lam A) : IsPLambdaConvex I p lam A := ⟨η, hA⟩

/-- Total $p$-convexity with respect to a specific direction function `η` implies
`IsTotallyPConvex`. -/
theorem IsTotallyPConvexWith.isTotallyPConvex {p : M} {η : DirectionFunction I M p} {A : Set M}
    (hA : IsTotallyPConvexWith η A) : IsTotallyPConvex I p A :=
  ⟨hA.1, fun lam hlam ↦ ⟨η, hA.2 lam hlam⟩⟩

/-- If `A` is $p^\lambda$-convex with respect to `η`, then `A` is invariant under
`radialContraction η lam`. -/
theorem IsPLambdaConvexWith.radialContraction_mem {p : M} {η : DirectionFunction I M p} {lam : ℝ}
    {A : Set M} (hA : IsPLambdaConvexWith η lam A) {x : M} (hx : x ∈ A) :
    radialContraction η lam x ∈ A := by
  obtain ⟨γ, hγ, hmem⟩ := hA.2 hx hx
  rw [← hγ.apply_zero]
  exact hmem 0 (Set.left_mem_Icc.2 zero_le_one)

/-- If `A` is $p^\lambda$-convex with respect to `η`, then `radialContractionSet η lam A ⊆ A`. -/
theorem IsPLambdaConvexWith.radialContractionSet_subset {p : M} {η : DirectionFunction I M p}
    {lam : ℝ} {A : Set M} (hA : IsPLambdaConvexWith η lam A) :
    radialContractionSet η lam A ⊆ A := by
  rintro y ⟨x, hx, rfl⟩
  exact hA.radialContraction_mem hx

/-- At `lam = 1`, $p^1$-convexity with respect to `η` is equivalent to nonemptiness together with
geodesic convexity. -/
@[simp]
theorem isPLambdaConvexWith_one_iff [I.Boundaryless] {p : M} {η : DirectionFunction I M p}
    {A : Set M} :
    IsPLambdaConvexWith η 1 A ↔ A.Nonempty ∧ IsGeodesicallyConvex I A := by
  simp [IsPLambdaConvexWith, IsGeodesicallyConvex]

/-- On a complete Riemannian manifold, $p^1$-convexity is equivalent to nonemptiness together with
geodesic convexity. -/
@[simp]
theorem isPLambdaConvex_one_iff [I.Boundaryless] [IsRiemannianManifold I M] [CompleteSpace M]
    {p : M} {A : Set M} :
    IsPLambdaConvex I p 1 A ↔ A.Nonempty ∧ IsGeodesicallyConvex I A := by
  constructor
  · rintro ⟨η, hη⟩
    exact isPLambdaConvexWith_one_iff.1 hη
  · intro h
    obtain ⟨η⟩ := instNonemptyDirectionFunction (I := I) p
    exact ⟨η, isPLambdaConvexWith_one_iff.2 h⟩

end Riemannian

/-! ### Euclidean $\lambda$-radial contraction and inner-product model spaces -/

section EuclideanModule

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The Euclidean $\lambda$-radial contraction of `x` based at `p`, defined by
$C_p^\lambda(x) = \lambda x + (1 - \lambda) p$. -/
def euclideanRadialContraction (p : F) (lam : ℝ) (x : F) : F :=
  lam • x + (1 - lam) • p

/-- The Euclidean $\lambda$-radial contraction of a subset `A ⊆ F` based at `p`. -/
def euclideanRadialContractionSet (p : F) (lam : ℝ) (A : Set F) : Set F :=
  { y : F | ∃ x ∈ A, lam • x + (1 - lam) • p = y }

/-- Defining formula for `euclideanRadialContraction`. -/
theorem euclideanRadialContraction_def (p : F) (lam : ℝ) (x : F) :
    euclideanRadialContraction p lam x = lam • x + (1 - lam) • p := by rfl

/-- Defining formula for `euclideanRadialContractionSet`. -/
theorem euclideanRadialContractionSet_def (p : F) (lam : ℝ) (A : Set F) :
    euclideanRadialContractionSet p lam A =
      { y : F | ∃ x ∈ A, lam • x + (1 - lam) • p = y } := by rfl

/-- `euclideanRadialContractionSet p lam A` is the image of `A` under
`euclideanRadialContraction p lam`. -/
theorem euclideanRadialContractionSet_eq_image (p : F) (lam : ℝ) (A : Set F) :
    euclideanRadialContractionSet p lam A = euclideanRadialContraction p lam '' A := by rfl

/-- Membership in `euclideanRadialContractionSet p lam A`. -/
@[simp, grind =]
theorem mem_euclideanRadialContractionSet_iff {p : F} {lam : ℝ} {A : Set F} {y : F} :
    y ∈ euclideanRadialContractionSet p lam A ↔
      ∃ x ∈ A, euclideanRadialContraction p lam x = y := by rfl

/-- At `lam = 0`, the Euclidean radial contraction collapses every point to `p`. -/
@[simp]
theorem euclideanRadialContraction_zero (p x : F) :
    euclideanRadialContraction p 0 x = p := by simp [euclideanRadialContraction]

/-- At `lam = 1`, the Euclidean radial contraction is the identity map. -/
@[simp]
theorem euclideanRadialContraction_one (p x : F) :
    euclideanRadialContraction p 1 x = x := by simp [euclideanRadialContraction]

/-- The Euclidean radial contraction fixes the base point `p` for every `lam : ℝ`. -/
@[simp]
theorem euclideanRadialContraction_self (p : F) (lam : ℝ) :
    euclideanRadialContraction p lam p = p := by unfold euclideanRadialContraction; module

/-- At `lam = 1`, Euclidean set radial contraction leaves `A` unchanged. -/
@[simp]
theorem euclideanRadialContractionSet_one (p : F) (A : Set F) :
    euclideanRadialContractionSet p 1 A = A := by
  ext y; simp [euclideanRadialContractionSet_eq_image]

/-- Composition of Euclidean radial contractions based at `p` multiplies the contraction factors. -/
theorem euclideanRadialContraction_comp (p : F) (lam beta : ℝ) (x : F) :
    euclideanRadialContraction p lam (euclideanRadialContraction p beta x) =
      euclideanRadialContraction p (lam * beta) x := by unfold euclideanRadialContraction; module

/-- The Euclidean $\lambda$-radial contraction of the closed segment `[x, y]` is the closed segment
joining `euclideanRadialContraction p lam x` and `euclideanRadialContraction p lam y`. -/
theorem euclideanRadialContractionSet_segment (p : F) (lam : ℝ) (x y : F) :
    euclideanRadialContractionSet p lam (segment ℝ x y) =
      segment ℝ (euclideanRadialContraction p lam x) (euclideanRadialContraction p lam y) := by
  ext z
  simp only [mem_euclideanRadialContractionSet_iff, segment, Set.mem_ofPred_eq,
    euclideanRadialContraction_def]
  constructor
  · rintro ⟨w, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    calc a • (lam • x + (1 - lam) • p) + b • (lam • y + (1 - lam) • p)
        = lam • (a • x + b • y) + (a + b) • ((1 - lam) • p) := by module
      _ = lam • (a • x + b • y) + (1 - lam) • p := by rw [hab, one_smul]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    calc lam • (a • x + b • y) + (1 - lam) • p
        = lam • (a • x + b • y) + (a + b) • ((1 - lam) • p) := by rw [hab, one_smul]
      _ = a • (lam • x + (1 - lam) • p) + b • (lam • y + (1 - lam) • p) := by module

end EuclideanModule

section InnerProductModelSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- In a finite-dimensional real inner-product space `F`, the unique minimizing initial velocity
from `p` to `x` is `x - p` viewed in `TangentSpace 𝓘(ℝ, F) p`. -/
@[simp]
theorem minimizingInitialVelocities_model_space (p x : F) :
    minimizingInitialVelocities 𝓘(ℝ, F) F p x =
      {(NormedSpace.fromTangentSpace p).symm (x - p)} := by
  ext v
  rw [mem_minimizingInitialVelocities_iff, Set.mem_singleton_iff,
    TauCeti.Manifold.riemannianExp_model_space]
  constructor
  · rintro ⟨hexp, -⟩
    exact (NormedSpace.fromTangentSpace p).eq_symm_apply.2 (eq_sub_of_add_eq' hexp)
  · rintro rfl
    rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel,
      norm_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      dist_comm, dist_eq_norm]
    exact ⟨rfl, rfl⟩

/-- The canonical direction function at `p` on a finite-dimensional real inner-product space `F`,
sending `x` to `x - p` in `TangentSpace 𝓘(ℝ, F) p`. -/
def euclideanDirectionFunction (p : F) : DirectionFunction 𝓘(ℝ, F) F p where
  toFun x := (NormedSpace.fromTangentSpace p).symm (x - p)
  apply_mem x := by simp

/-- Evaluation of `euclideanDirectionFunction p` at `x`. -/
@[simp]
theorem euclideanDirectionFunction_apply (p x : F) :
    euclideanDirectionFunction p x = (NormedSpace.fromTangentSpace p).symm (x - p) := by rfl

/-- In a finite-dimensional real inner-product space `F`, the direction function at `p` is
unique. -/
instance instUniqueDirectionFunctionModelSpace (p : F) :
    Unique (DirectionFunction 𝓘(ℝ, F) F p) where
  default := euclideanDirectionFunction p
  uniq η := by
    ext x
    have hx := η.apply_mem x
    rwa [minimizingInitialVelocities_model_space, Set.mem_singleton_iff] at hx

/-- On a finite-dimensional real inner-product space `F`, the Riemannian radial contraction with
respect to any direction function at `p` coincides with `euclideanRadialContraction p`. -/
theorem radialContraction_eq_euclideanRadialContraction {p : F}
    (η : DirectionFunction 𝓘(ℝ, F) F p) (lam : ℝ) (x : F) :
    radialContraction η lam x = euclideanRadialContraction p lam x := by
  rw [Subsingleton.elim η (euclideanDirectionFunction p), radialContraction_def,
    TauCeti.Manifold.riemannianExp_model_space, euclideanDirectionFunction_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply, euclideanRadialContraction_def]
  module

/-- On a finite-dimensional real inner-product space `F`, the Riemannian set radial contraction
coincides with `euclideanRadialContractionSet p`. -/
theorem radialContractionSet_eq_euclideanRadialContractionSet {p : F}
    (η : DirectionFunction 𝓘(ℝ, F) F p) (lam : ℝ) (A : Set F) :
    radialContractionSet η lam A = euclideanRadialContractionSet p lam A := by
  ext y
  simp [radialContraction_eq_euclideanRadialContraction]

/-- In a finite-dimensional real inner-product space `F`, a curve `γ` is a minimizing geodesic from
`x` to `y` on `[0, 1]` if and only if it agrees on `[0, 1]` with `t ↦ (1 - t) • x + t • y`. -/
theorem isMinimizingGeodesic_model_space_iff {γ : ℝ → F} {x y : F} :
    IsMinimizingGeodesic 𝓘(ℝ, F) γ x y ↔
      Set.EqOn γ (fun t : ℝ ↦ (1 - t) • x + t • y) (Set.Icc 0 1) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  constructor
  · intro h
    obtain ⟨q, v, hqv⟩ := (TauCeti.Manifold.isGeodesicCurveOn_iff_exists_eqOn_add_smul
      (uniqueDiffOn_Icc zero_lt_one) isPreconnected_Icc).1 h.isGeodesicCurveOn
    have hq : q = x := by
      have hq0 : γ 0 = q + (0 : ℝ) • v := hqv h0
      rw [h.apply_zero, zero_smul, add_zero] at hq0
      exact hq0.symm
    have hv : v = y - x := by
      have hv1 : γ 1 = q + (1 : ℝ) • v := hqv h1
      rw [h.apply_one, hq, one_smul] at hv1
      exact eq_sub_of_add_eq' hv1.symm
    intro t ht
    change γ t = (1 - t) • x + t • y
    rw [hqv ht]
    dsimp only
    rw [hq, hv]
    module
  · intro heq
    have hline : Set.EqOn γ (fun t : ℝ ↦ x + t • (y - x)) (Set.Icc 0 1) :=
      fun t ht ↦ (heq ht).trans (by module)
    have hgeo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, F) γ (Set.Icc 0 1) :=
      (TauCeti.Manifold.isGeodesicCurveOn_iff_exists_eqOn_add_smul
        (uniqueDiffOn_Icc zero_lt_one) isPreconnected_Icc).2 ⟨x, y - x, hline⟩
    have hcongr : Set.EqOn γ (⇑(ContinuousAffineMap.lineMap (R := ℝ) x y)) (Set.Icc 0 1) := by
      intro t ht
      rw [heq ht, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
    refine ⟨hgeo, ?_, ?_, ?_⟩
    · simpa using heq h0
    · simpa using heq h1
    · rw [Manifold.pathELength_congr hcongr, TauCeti.Manifold.pathELength_lineMap,
        eDist_eq_eNorm_sub]

/-- In a finite-dimensional real inner-product space `F`, geodesic convexity coincides with
ordinary convexity over `ℝ`. -/
theorem isGeodesicallyConvex_model_space_iff {A : Set F} :
    IsGeodesicallyConvex 𝓘(ℝ, F) A ↔ Convex ℝ A := by
  rw [convex_iff_segment_subset]
  constructor
  · intro hA x hx y hy z hz
    obtain ⟨γ, hγ, hmem⟩ := hA hx hy
    have heq := isMinimizingGeodesic_model_space_iff.1 hγ
    rw [segment_eq_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    have hgt : γ t = (1 - t) • x + t • y := heq ht
    simpa only [hgt] using hmem t ht
  · intro hA x hx y hy
    refine ⟨fun t : ℝ ↦ (1 - t) • x + t • y,
      isMinimizingGeodesic_model_space_iff.2 (Set.eqOn_refl _ _), fun t ht ↦ ?_⟩
    apply hA hx hy
    rw [segment_eq_image]
    exact ⟨t, ht, rfl⟩

/-- In a finite-dimensional real inner-product space `F`, `IsPLambdaConvex 𝓘(ℝ, F) p lam A` holds
if and only if `A` is nonempty and contains the closed line segment between the Euclidean
$\lambda$-radial contractions of every pair of points in `A`. -/
theorem isPLambdaConvex_model_space_iff {p : F} {lam : ℝ} {A : Set F} :
    IsPLambdaConvex 𝓘(ℝ, F) p lam A ↔
      A.Nonempty ∧ ∀ ⦃x⦄, x ∈ A → ∀ ⦃y⦄, y ∈ A →
        segment ℝ (euclideanRadialContraction p lam x)
          (euclideanRadialContraction p lam y) ⊆ A := by
  rw [isPLambdaConvex_iff, Unique.exists_iff, isPLambdaConvexWith_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ ?_
  simp only [radialContraction_eq_euclideanRadialContraction, isMinimizingGeodesic_model_space_iff,
    segment_eq_image]
  constructor
  · rintro ⟨γ, heq, hmem⟩ _ ⟨t, ht, rfl⟩
    have hgt : γ t = (1 - t) • euclideanRadialContraction p lam x +
        t • euclideanRadialContraction p lam y := heq ht
    simpa only [hgt] using hmem t ht
  · exact fun hseg ↦ ⟨_, Set.eqOn_refl _ _, fun t ht ↦ hseg ⟨t, ht, rfl⟩⟩

end InnerProductModelSpace

end Papers.arxiv_1710_05361

end
