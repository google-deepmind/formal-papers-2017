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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_1710_05361.Defs
public import Papers.arxiv_1710_05361.Results
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Set.Card
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

/-!
# Spherical Examples and Counterexamples on the Complete Round 2-Sphere

This file constructs the complete round 2-sphere `RoundTwoSphere` equipped with its intrinsic
Riemannian metric distance (`IsRiemannianManifold (𝓡 2) RoundTwoSphere` and
`CompleteSpace RoundTwoSphere`), proves closed-form great-circle distance, minimizing geodesic,
and $\lambda$-radial contraction formulas, and formalizes all spherical examples, counterexamples,
and curved-manifold witnesses under standard Lean axioms following `arXiv:1710.05361v2`.

## Main declarations

* `RoundTwoSphere`, `roundTwoSphereMetric`, `roundTwoSphereIsometry`, `roundTwoSphereCoord`,
  `dist_roundTwoSphere_eq_arccos`, `roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg`,
  `eqOn_of_isMinimizingGeodesic_of_ne_neg`, `roundTwoSphereCoord_radialContraction_of_ne_neg`:
  complete round 2-sphere carrier, arccos distance, and non-antipodal geodesic/contraction formulas.
* `northPole`, `southPole`, `equatorX`, `equatorY`, `equatorArc`, `isMinimizingGeodesic_equatorArc`,
  `not_isGeodesicCurveOn_radialContraction_equatorArc`, `equatorArcWithNorthPole`, `equatorArcSet`,
  `not_isPLambdaConvex_equatorArcWithNorthPole`, `isPLambdaConvex_one_equatorArcSet`,
  `not_isPLambdaConvex_radialContractionSet_equatorArcSet`: equatorial-arc and contraction results.
* `closedHemisphere`, `closedPolarCap`, `disconnectedSphereSet`,
  `not_isPathConnected_disconnectedSphereSet`, `isPLambdaConvex_disconnectedSphereSet`,
  `sphereHemisphereFamily`, `exists_sphere_iInter_not_isPLambdaConvex`, `sphereCapSector₁`,
  `sphereCapSector₂`, `forall_isTotallyPConvex_closedNorthernHemisphere`,
  `exists_zeta_forall_isPLambdaConvex_closedNorthernHemisphere`,
  `isPLambdaConvex_pow_sphereCapSector₁`, `isPLambdaConvex_iInter_sphereCapSector`,
  `exists_nontrivial_isGeodesicallyConvex_subset_sphereCapSector₁`:
  disconnected $p^{1/2}$-convex set, hemisphere intersection counterexample, and curved witnesses.

## Source correspondence

* Section 2 (`p_lambda_function.tex`, lines 84–95, 131–135, 152–157):
  Example 2.1, Example 2.2, disconnected sphere example, and Theorem 2.6.

## Formalization notes

* Section 2, Example 2.2 (`arXiv:1710.05361v2`, lines 132–134): $A = \gamma_{xy}([0, 1]) \cup \{p\}$
  is not $p^\mu$-convex (`not_isPLambdaConvex_equatorArcWithNorthPole`); omitting $p$ gives
  `not_isPLambdaConvex_radialContractionSet_equatorArcSet`.
* Section 2, Theorem 2.6 (`arXiv:1710.05361v2`, lines 152–157): three closed hemispheres through
  $\{p, -p\}$ have non-$p^1$-convex intersection (`exists_sphere_iInter_not_isPLambdaConvex`).
-/
public noncomputable section
open Bundle Manifold Metric Module Set
open scoped ContDiff ENNReal Manifold Topology
namespace Papers.arxiv_1710_05361

/-! ### 1. The complete round 2-sphere carrier -/

/-- Dimension witness `finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1`. -/
theorem roundTwoSphere_finrank_fact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
attribute [local instance] roundTwoSphere_finrank_fact

/-- Analytic round Riemannian metric on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
@[expose] def roundTwoSphereMetric :
    Bundle.ContMDiffRiemannianMetric (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
  TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
/-- Defining formula for `roundTwoSphereMetric`. -/
theorem roundTwoSphereMetric_def :
    roundTwoSphereMetric = TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  rfl
/-- The round 2-sphere equipped with its intrinsic Riemannian metric. -/
@[expose] def RoundTwoSphere : Type := TauCeti.WithMetric roundTwoSphereMetric
/-- Defining formula for `RoundTwoSphere`. -/
theorem RoundTwoSphere_def : RoundTwoSphere = TauCeti.WithMetric roundTwoSphereMetric := by rfl

/-- Underlying manifold topology of `RoundTwoSphere`. -/
instance instTopologicalSpaceRoundTwoSphere : TopologicalSpace RoundTwoSphere :=
  inferInstanceAs (TopologicalSpace (TauCeti.WithMetric roundTwoSphereMetric))
/-- Stereographic charted-space structure on `RoundTwoSphere`. -/
instance instChartedSpaceRoundTwoSphere : ChartedSpace (EuclideanSpace ℝ (Fin 2)) RoundTwoSphere :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (TauCeti.WithMetric roundTwoSphereMetric))
/-- Smooth manifold structure on `RoundTwoSphere`. -/
instance instIsManifoldRoundTwoSphere (k : ℕ∞ω) : IsManifold (𝓡 2) k RoundTwoSphere :=
  inferInstanceAs (IsManifold (𝓡 2) k (TauCeti.WithMetric roundTwoSphereMetric))
/-- Round Riemannian bundle structure on `RoundTwoSphere`. -/
instance instRiemannianBundleRoundTwoSphere :
    RiemannianBundle (fun x : RoundTwoSphere ↦ TangentSpace (𝓡 2) x) :=
  inferInstanceAs
    (RiemannianBundle (fun x : TauCeti.WithMetric roundTwoSphereMetric ↦ TangentSpace (𝓡 2) x))
/-- Analyticity of the round Riemannian metric on `RoundTwoSphere`. -/
instance instIsContMDiffRiemannianBundleOmegaRoundTwoSphere :
    IsContMDiffRiemannianBundle (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
      (fun x : RoundTwoSphere ↦ TangentSpace (𝓡 2) x) :=
  inferInstanceAs (IsContMDiffRiemannianBundle (𝓡 2) ω (EuclideanSpace ℝ (Fin 2))
    (fun x : TauCeti.WithMetric roundTwoSphereMetric ↦ TangentSpace (𝓡 2) x))
/-- Smoothness ($C^\infty$) of the round Riemannian metric on `RoundTwoSphere`. -/
instance instIsContMDiffRiemannianBundleRoundTwoSphere :
    IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : RoundTwoSphere ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top
/-- Continuity of the round Riemannian metric on `RoundTwoSphere`. -/
instance instIsContinuousRiemannianBundleRoundTwoSphere :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
      (fun x : RoundTwoSphere ↦ TangentSpace (𝓡 2) x) :=
  inferInstanceAs (IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
    (fun x : TauCeti.WithMetric roundTwoSphereMetric ↦ TangentSpace (𝓡 2) x))
/-- Compactness of `RoundTwoSphere`. -/
instance instCompactSpaceRoundTwoSphere : CompactSpace RoundTwoSphere :=
  inferInstanceAs (CompactSpace (TauCeti.WithMetric roundTwoSphereMetric))
/-- Regularity (`T3Space`) of `RoundTwoSphere`. -/
instance instT3SpaceRoundTwoSphere : T3Space RoundTwoSphere :=
  (TauCeti.WithMetric.homeomorph roundTwoSphereMetric).isEmbedding.t3Space
/-- Preconnectedness of `RoundTwoSphere`. -/
instance instPreconnectedSpaceRoundTwoSphere : PreconnectedSpace RoundTwoSphere := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast
  have _ : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPathConnected_sphere (E := EuclideanSpace ℝ (Fin 3)) hrank 0
      zero_le_one).isConnected.isPreconnected
  exact DenseRange.preconnectedSpace
    (TauCeti.WithMetric.homeomorph roundTwoSphereMetric).symm.surjective.denseRange
    (TauCeti.WithMetric.homeomorph roundTwoSphereMetric).symm.continuous
/-- Intrinsic Riemannian metric-space structure on `RoundTwoSphere`. -/
instance instMetricSpaceRoundTwoSphere : MetricSpace RoundTwoSphere :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) RoundTwoSphere
/-- Compatibility between metric distance and Riemannian path lengths on `RoundTwoSphere`. -/
instance instIsRiemannianManifoldRoundTwoSphere : IsRiemannianManifold (𝓡 2) RoundTwoSphere := by
  let _ : MetricSpace RoundTwoSphere := TauCeti.MetricSpace.ofRiemannianMetric (𝓡 2) RoundTwoSphere
  infer_instance
/-- Metric completeness of `RoundTwoSphere` by compactness. -/
instance instCompleteSpaceRoundTwoSphere : CompleteSpace RoundTwoSphere := complete_of_compact

private theorem instIsContMDiffRiemannianBundleSphereInf :
    IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top
attribute [local instance] instIsContMDiffRiemannianBundleSphereInf

private def roundTwoSphereIsometryAux :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) (TauCeti.WithMetric roundTwoSphereMetric)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toDiffeomorph := TauCeti.WithMetric.diffeomorph roundTwoSphereMetric ∞
  inner_mfderiv' x v w := by
    rw [TauCeti.WithMetric.inner_def (g := roundTwoSphereMetric) x v w,
      TauCeti.WithMetric.coe_diffeomorph]; dsimp only [roundTwoSphereMetric]
    rw [TauCeti.sphereRoundMetric_inner, TauCeti.inner_tangentSpace_sphere]
/-- Smooth Riemannian isometry from `RoundTwoSphere` to the unit sphere in $\mathbb{R}^3$. -/
def roundTwoSphereIsometry :
    TauCeti.RiemannianIsometry (𝓡 2) (𝓡 2) RoundTwoSphere
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := roundTwoSphereIsometryAux

/-- Ambient coordinate vector in `EuclideanSpace ℝ (Fin 3)` of a point on `RoundTwoSphere`. -/
def roundTwoSphereCoord (x : RoundTwoSphere) : EuclideanSpace ℝ (Fin 3) :=
  (roundTwoSphereIsometry x : EuclideanSpace ℝ (Fin 3))
/-- Defining formula for `roundTwoSphereCoord`. -/
theorem roundTwoSphereCoord_def (x : RoundTwoSphere) :
    roundTwoSphereCoord x = (roundTwoSphereIsometry x : EuclideanSpace ℝ (Fin 3)) := by rfl
/-- Every point on `RoundTwoSphere` has unit Euclidean norm in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =] theorem norm_roundTwoSphereCoord (x : RoundTwoSphere) :
    ‖roundTwoSphereCoord x‖ = 1 := mem_sphere_zero_iff_norm.1 (roundTwoSphereIsometry x).2
/-- Self inner product of `roundTwoSphereCoord x` equals `1`. -/
theorem inner_roundTwoSphereCoord_self (x : RoundTwoSphere) :
    inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord x) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_roundTwoSphereCoord, one_pow]
/-- Points of `RoundTwoSphere` are uniquely determined by their ambient coordinates. -/
theorem roundTwoSphereCoord_injective : Function.Injective roundTwoSphereCoord :=
  Subtype.val_injective.comp (EquivLike.injective roundTwoSphereIsometry)
/-- Coordinate equality characterization on `RoundTwoSphere`. -/
@[simp] theorem roundTwoSphereCoord_inj {x y : RoundTwoSphere} :
    roundTwoSphereCoord x = roundTwoSphereCoord y ↔ x = y := roundTwoSphereCoord_injective.eq_iff
/-- Ambient coordinates of `roundTwoSphereIsometry.symm u`. -/
@[simp] theorem roundTwoSphereCoord_isometry_symm
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    roundTwoSphereCoord (roundTwoSphereIsometry.symm u) = (u : EuclideanSpace ℝ (Fin 3)) := by
  rw [roundTwoSphereCoord_def, roundTwoSphereIsometry.apply_symm_apply]
@[simp] private theorem vec3_zero (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := by rfl
@[simp] private theorem vec3_one (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := by rfl
private theorem vec3_two (a b c : ℝ) :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := by rfl
@[simp] private theorem cons_val_two' (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := by rfl
private theorem cons_val_mk_two (a b c : ℝ) (h : 2 < 3) :
    (![a, b, c] : Fin 3 → ℝ) ⟨2, h⟩ = c := by rfl
/-- Sum of squares of the three coordinates of `roundTwoSphereCoord x` equals `1`. -/
theorem roundTwoSphereCoord_sq_sum (x : RoundTwoSphere) :
    (roundTwoSphereCoord x) 0 ^ 2 + (roundTwoSphereCoord x) 1 ^ 2 +
      (roundTwoSphereCoord x) 2 ^ 2 = 1 := by
  have h : ‖roundTwoSphereCoord x‖ ^ 2 = 1 := by rw [norm_roundTwoSphereCoord, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs, add_assoc] using h
private theorem inner_fin_three (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]
private def mkSpherePoint (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : RoundTwoSphere :=
  roundTwoSphereIsometry.symm ⟨!₂[a, b, c], mem_sphere_zero_iff_norm.2 <| by
    have hsq : ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, cons_val_two', Real.norm_eq_abs,
        sq_abs, ← add_assoc] using h
    nlinarith [norm_nonneg (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))]⟩
private theorem roundTwoSphereCoord_mkSpherePoint (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    roundTwoSphereCoord (mkSpherePoint a b c h) = !₂[a, b, c] := by simp [mkSpherePoint]
/-- Continuity of `roundTwoSphereCoord`. -/
theorem continuous_roundTwoSphereCoord : Continuous roundTwoSphereCoord :=
  continuous_subtype_val.comp roundTwoSphereIsometry.toDiffeomorph.continuous
private theorem continuous_roundTwoSphereCoord_apply (i : Fin 3) :
    Continuous (fun z : RoundTwoSphere ↦ (roundTwoSphereCoord z) i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_roundTwoSphereCoord

/-! ### 2. Closed-form spherical distance, minimizing geodesics, and radial contractions -/

/-- The inner product of any two coordinate vectors on `RoundTwoSphere` lies in `[-1, 1]`. -/
theorem inner_roundTwoSphereCoord_mem_Icc (x y : RoundTwoSphere) :
    inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord y) ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.1 <| (abs_real_inner_le_norm _ _).trans_eq (by simp)

/-- Exact closed-form intrinsic distance on `RoundTwoSphere`:
`dist x y = Real.arccos ⟪roundTwoSphereCoord x, roundTwoSphereCoord y⟫`. -/
theorem dist_roundTwoSphere_eq_arccos (x y : RoundTwoSphere) :
    dist x y = Real.arccos (inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord y)) := by
  let u := roundTwoSphereIsometry x; let w := roundTwoSphereIsometry y
  set c : ℝ := inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3))
  have hc : c ∈ Set.Icc (-1 : ℝ) 1 := inner_roundTwoSphereCoord_mem_Icc x y
  set θ : ℝ := Real.arccos c
  have hθ_nn : 0 ≤ θ := Real.arccos_nonneg c; have hθ_pi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcosθ : Real.cos θ = c := Real.cos_arccos hc.1 hc.2
  have hsub_orth : (w : EuclideanSpace ℝ (Fin 3)) - c • (u : EuclideanSpace ℝ (Fin 3)) ∈
      (ℝ ∙ (u : EuclideanSpace ℝ (Fin 3)))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow, mul_one, sub_self]
  have hsub_norm_sq :
      ‖(w : EuclideanSpace ℝ (Fin 3)) - c • (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
        Real.sin θ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mem_sphere_zero_iff_norm.1 u.2, mem_sphere_zero_iff_norm.1 w.2, inner_smul_right,
      real_inner_comm]
    change 1 ^ 2 - 2 * (c * c) + c ^ 2 * 1 ^ 2 = Real.sin θ ^ 2
    have hsc := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at hsc; nlinarith
  have hex_q : ∃ q : (ℝ ∙ (u : EuclideanSpace ℝ (Fin 3)))ᗮ, ‖q‖ = 1 ∧
      (w : EuclideanSpace ℝ (Fin 3)) = Real.cos θ • (u : EuclideanSpace ℝ (Fin 3)) +
        Real.sin θ • (q : EuclideanSpace ℝ (Fin 3)) := by
    by_cases hsin : Real.sin θ = 0
    · have hzero : (w : EuclideanSpace ℝ (Fin 3)) - c • (u : EuclideanSpace ℝ (Fin 3)) = 0 := by
        rw [hsin, zero_pow two_ne_zero] at hsub_norm_sq
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsub_norm_sq)
      let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2
        (ne_zero_of_mem_unit_sphere u)
      exact ⟨b 0, b.orthonormal.1 0, by rw [hsin, zero_smul, add_zero, hcosθ, sub_eq_zero.1 hzero]⟩
    · have hsin_pos : 0 < Real.sin θ :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_pi) (Ne.symm hsin)
      refine ⟨⟨(Real.sin θ)⁻¹ • ((w : EuclideanSpace ℝ (Fin 3)) -
          c • (u : EuclideanSpace ℝ (Fin 3))), Submodule.smul_mem _ _ hsub_orth⟩, ?_, ?_⟩
      · rw [← Submodule.norm_coe]; dsimp only
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsin_pos.le)]
        have hnorm : ‖(w : EuclideanSpace ℝ (Fin 3)) - c • (u : EuclideanSpace ℝ (Fin 3))‖ =
            Real.sin θ := by
          nlinarith [norm_nonneg ((w : EuclideanSpace ℝ (Fin 3)) -
            c • (u : EuclideanSpace ℝ (Fin 3))), hsub_norm_sq, hsin_pos]
        rw [hnorm, inv_mul_cancel₀ hsin]
      · simp only [smul_smul, mul_inv_cancel₀ hsin, one_smul, hcosθ]; abel
  obtain ⟨q, hq_norm, hw_eq⟩ := hex_q
  let qs : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨(q : EuclideanSpace ℝ (Fin 3)), mem_sphere_zero_iff_norm.2 (by simpa using hq_norm)⟩
  have huq : inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (qs : EuclideanSpace ℝ (Fin 3)) = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 q.2
  let v₀ : TangentSpace (𝓡 2) u := (TauCeti.sphereTangentEquiv u).symm q
  have hv₀_norm : ‖v₀‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hq_norm
  have hv₀_coe : mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) u v₀ = (qs : EuclideanSpace ℝ (Fin 3)) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  let vx := mfderiv (𝓡 2) (𝓡 2) roundTwoSphereIsometry.symm u (θ • v₀)
  have hvx_norm : ‖vx‖ = θ := by
    rw [roundTwoSphereIsometry.symm.norm_mfderiv, norm_smul, Real.norm_of_nonneg hθ_nn, hv₀_norm,
      mul_one]
  have hexp_vx : TauCeti.Manifold.riemannianExp (𝓡 2) RoundTwoSphere
      (roundTwoSphereIsometry.symm u) vx = y := by
    rw [roundTwoSphereIsometry.symm.riemannianExp_mfderiv u (θ • v₀),
      TauCeti.riemannianExp_smul_eq_sphereGreatCircle u qs huq v₀ hv₀_coe θ,
      show TauCeti.sphereGreatCircle u qs huq θ = w from
        Subtype.ext ((TauCeti.coe_sphereGreatCircle u qs huq θ).trans hw_eq.symm)]
    exact roundTwoSphereIsometry.symm_apply_apply y
  have hdist_le : dist x y ≤ θ := by
    have hle := TauCeti.Manifold.dist_riemannianExp_le (roundTwoSphereIsometry.symm u) vx
    rw [hexp_vx, hvx_norm, roundTwoSphereIsometry.symm_apply_apply] at hle; exact hle
  obtain ⟨v, hv⟩ := minimizingInitialVelocities_nonempty (I := 𝓡 2) x y
  obtain ⟨hexp_v, hv_norm⟩ := mem_minimizingInitialVelocities_iff.1 hv
  have hcoe := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    inner ℝ (roundTwoSphereIsometry x : EuclideanSpace ℝ (Fin 3)) (z : EuclideanSpace ℝ (Fin 3)))
    ((roundTwoSphereIsometry.riemannianExp_mfderiv x v).trans
      (congrArg roundTwoSphereIsometry hexp_v))
  simp only [TauCeti.coe_riemannianExp_sphere, roundTwoSphereIsometry.norm_mfderiv, hv_norm,
    inner_add_right, inner_smul_right, TauCeti.inner_coe_mvfderiv_subtypeVal_sphere, mul_zero,
    add_zero, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (roundTwoSphereIsometry x).2,
    one_pow, mul_one] at hcoe
  have hcos : Real.cos (dist x y) = inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord y) := hcoe
  rw [← hcos, Real.arccos_cos dist_nonneg (hdist_le.trans hθ_pi)]
/-- Every intrinsic distance on `RoundTwoSphere` is at most `π`. -/
theorem dist_roundTwoSphere_le_pi (x y : RoundTwoSphere) : dist x y ≤ Real.pi := by
  rw [dist_roundTwoSphere_eq_arccos]; exact Real.arccos_le_pi _
/-- Cosine of the intrinsic distance on `RoundTwoSphere` equals the ambient inner product. -/
theorem cos_dist_roundTwoSphere (x y : RoundTwoSphere) :
    Real.cos (dist x y) = inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord y) := by
  have hc := inner_roundTwoSphereCoord_mem_Icc x y
  rw [dist_roundTwoSphere_eq_arccos, Real.cos_arccos hc.1 hc.2]
/-- Distance equals `π` on `RoundTwoSphere` if and only if the points are antipodal. -/
theorem dist_roundTwoSphere_eq_pi_iff (x y : RoundTwoSphere) :
    dist x y = Real.pi ↔ roundTwoSphereCoord y = -roundTwoSphereCoord x := by
  refine ⟨fun hpi ↦ ?_, fun hneg ↦ ?_⟩
  · have hcos : inner ℝ (roundTwoSphereCoord x) (roundTwoSphereCoord y) = -1 := by
      rw [← cos_dist_roundTwoSphere, hpi, Real.cos_pi]
    have hnorm : ‖roundTwoSphereCoord y + roundTwoSphereCoord x‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_roundTwoSphereCoord, norm_roundTwoSphereCoord, real_inner_comm,
        hcos]; ring
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm))
  · rw [dist_roundTwoSphere_eq_arccos, hneg, inner_neg_right, inner_roundTwoSphereCoord_self,
      Real.arccos_neg_one]
/-- Distance is strictly less than `π` iff the points are non-antipodal. -/
theorem dist_roundTwoSphere_lt_pi_iff (x y : RoundTwoSphere) :
    dist x y < Real.pi ↔ roundTwoSphereCoord y ≠ -roundTwoSphereCoord x :=
  ⟨fun hlt hneg ↦ hlt.ne ((dist_roundTwoSphere_eq_pi_iff x y).2 hneg),
    fun hne ↦ lt_of_le_of_ne (dist_roundTwoSphere_le_pi x y)
      (mt (dist_roundTwoSphere_eq_pi_iff x y).1 hne)⟩
private theorem isMinimizingGeodesic_of_sphereGreatCircle
    (u q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (huq : inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3)) = 0)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    IsMinimizingGeodesic (𝓡 2)
      (fun t : ℝ ↦ roundTwoSphereIsometry.symm (TauCeti.sphereGreatCircle u q huq (t * θ)))
      (roundTwoSphereIsometry.symm u)
      (roundTwoSphereIsometry.symm (TauCeti.sphereGreatCircle u q huq θ)) := by
  let x := roundTwoSphereIsometry.symm u
  let y := roundTwoSphereIsometry.symm (TauCeti.sphereGreatCircle u q huq θ)
  have hdist : dist x y = θ := by
    rw [dist_roundTwoSphere_eq_arccos, roundTwoSphereCoord_isometry_symm,
      roundTwoSphereCoord_isometry_symm, TauCeti.coe_sphereGreatCircle, inner_add_right,
      inner_smul_right, inner_smul_right, huq, mul_zero, add_zero, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 u.2, one_pow, mul_one, Real.arccos_cos hθ.1 hθ.2]
  let qsub : (ℝ ∙ (u : EuclideanSpace ℝ (Fin 3)))ᗮ :=
    ⟨(q : EuclideanSpace ℝ (Fin 3)), Submodule.mem_orthogonal_singleton_iff_inner_right.2 huq⟩
  let v₀ : TangentSpace (𝓡 2) u := (TauCeti.sphereTangentEquiv u).symm qsub
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, ← Submodule.norm_coe]; exact mem_sphere_zero_iff_norm.1 q.2
  have hv₀_coe : mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) u v₀ = (q : EuclideanSpace ℝ (Fin 3)) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
      LinearIsometryEquiv.apply_symm_apply]
  let vx : TangentSpace (𝓡 2) x := mfderiv (𝓡 2) (𝓡 2) roundTwoSphereIsometry.symm u (θ • v₀)
  have hvx_norm : ‖vx‖ = dist x y := by
    rw [roundTwoSphereIsometry.symm.norm_mfderiv, norm_smul, Real.norm_of_nonneg hθ.1, hv₀_norm,
      mul_one, hdist]
  have hexp_smul : ∀ t : ℝ, TauCeti.Manifold.maximalGeodesic (𝓡 2) RoundTwoSphere x vx t =
      roundTwoSphereIsometry.symm (TauCeti.sphereGreatCircle u q huq (t * θ)) := fun t ↦ by
    rw [← TauCeti.Manifold.riemannianExp_smul]
    have hsmul : t • vx = mfderiv (𝓡 2) (𝓡 2) roundTwoSphereIsometry.symm u ((t * θ) • v₀) := by
      dsimp only [vx]; rw [← map_smul, smul_smul]
    rw [hsmul, roundTwoSphereIsometry.symm.riemannianExp_mfderiv,
      TauCeti.riemannianExp_smul_eq_sphereGreatCircle u q huq v₀ hv₀_coe]
  have hexp_one : TauCeti.Manifold.riemannianExp (𝓡 2) RoundTwoSphere x vx = y := by
    rw [TauCeti.Manifold.riemannianExp_def, hexp_smul 1]; simp [y]
  exact (isMinimizingGeodesic_maximalGeodesic hexp_one hvx_norm).congr fun t _ ↦ (hexp_smul t).symm
private theorem eqOn_riemannianExp_smul_of_isGeodesicCurveOnFrom {γ : ℝ → RoundTwoSphere}
    {x : RoundTwoSphere} {v : TangentSpace (𝓡 2) x}
    (hγ : TauCeti.Manifold.IsGeodesicCurveOnFrom (𝓡 2) γ (Set.Icc 0 1) x v) :
    Set.EqOn γ (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp (𝓡 2) RoundTwoSphere x (t • v))
      (Set.Icc 0 1) := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ TauCeti.Manifold.geodesicInterval (𝓡 2) RoundTwoSphere x v := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
      TauCeti.Manifold.expDomain_eq_univ_of_completeSpace]; exact Set.subset_univ _
  intro t ht; dsimp only; rw [TauCeti.Manifold.riemannianExp_smul,
    ← hγ.eqOn_maximalGeodesic_of_subset isPreconnected_Icc hsub ht]
/-- Explicit ambient coordinate formula for any minimizing geodesic between distinct non-antipodal
points on `RoundTwoSphere`. -/
theorem roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg {γ : ℝ → RoundTwoSphere}
    {x y : RoundTwoSphere} (hγ : IsMinimizingGeodesic (𝓡 2) γ x y) (hxy : x ≠ y)
    (hne : roundTwoSphereCoord y ≠ -roundTwoSphereCoord x) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    roundTwoSphereCoord (γ t) =
      (Real.sin ((1 - t) * dist x y) / Real.sin (dist x y)) • roundTwoSphereCoord x +
        (Real.sin (t * dist x y) / Real.sin (dist x y)) • roundTwoSphereCoord y := by
  set d : ℝ := dist x y
  have hd_pos : 0 < d := dist_pos.2 hxy
  have hd_lt : d < Real.pi := (dist_roundTwoSphere_lt_pi_iff x y).2 hne
  have hsin_ne : Real.sin d ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hd_pos hd_lt).ne'
  obtain ⟨v, hv_mem, hfrom⟩ := hγ.exists_mem_minimizingInitialVelocities
  obtain ⟨hexp_v, hv_norm⟩ := mem_minimizingInitialVelocities_iff.1 hv_mem
  have hγt : γ t = TauCeti.Manifold.riemannianExp (𝓡 2) RoundTwoSphere x (t • v) :=
    eqOn_riemannianExp_smul_of_isGeodesicCurveOnFrom hfrom ht
  by_cases ht0 : t = 0
  · subst ht0; rw [hγ.apply_zero]; simp [hsin_ne]
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  let u := roundTwoSphereIsometry x
  let v' : TangentSpace (𝓡 2) u := mfderiv (𝓡 2) (𝓡 2) roundTwoSphereIsometry x v
  let V : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2)
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) u v'
  have hv'_norm : ‖v'‖ = d := (roundTwoSphereIsometry.norm_mfderiv x v).trans hv_norm
  have hy_eq : roundTwoSphereCoord y =
      Real.cos d • roundTwoSphereCoord x + (Real.sin d / d) • V := by
    have h1 := congrArg Subtype.val
      ((roundTwoSphereIsometry.riemannianExp_mfderiv x v).trans
        (congrArg roundTwoSphereIsometry hexp_v))
    simpa only [roundTwoSphereCoord_def, TauCeti.coe_riemannianExp_sphere, u, v', V, hv'_norm]
      using h1.symm
  have hV_eq :
      V = (d / Real.sin d) • (roundTwoSphereCoord y - Real.cos d • roundTwoSphereCoord x) := by
    calc V = ((d / Real.sin d) * (Real.sin d / d)) • V := by field_simp [hd_pos.ne', hsin_ne]; simp
      _ = (d / Real.sin d) • ((Real.sin d / d) • V) := mul_smul _ _ _
      _ = (d / Real.sin d) • (roundTwoSphereCoord y - Real.cos d • roundTwoSphereCoord x) := by
          rw [eq_sub_of_add_eq' hy_eq.symm]
  have hgt_eq : roundTwoSphereCoord (γ t) =
      Real.cos (t * d) • roundTwoSphereCoord x + (Real.sin (t * d) / (t * d)) • (t • V) := by
    rw [hγt]
    have ht_exp := congrArg Subtype.val (roundTwoSphereIsometry.riemannianExp_mfderiv x (t • v))
    rw [map_smul _ t v, TauCeti.coe_riemannianExp_sphere, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hv'_norm, map_smul] at ht_exp; exact ht_exp.symm
  rw [hgt_eq, hV_eq, smul_smul, smul_smul,
    show Real.sin (t * d) / (t * d) * t * (d / Real.sin d) = Real.sin (t * d) / Real.sin d by
      field_simp [ht_pos.ne', hd_pos.ne', hsin_ne], smul_sub, smul_smul]
  have hmod : Real.cos (t * d) • roundTwoSphereCoord x +
      ((Real.sin (t * d) / Real.sin d) • roundTwoSphereCoord y -
        (Real.sin (t * d) / Real.sin d * Real.cos d) • roundTwoSphereCoord x) =
      (Real.cos (t * d) - Real.sin (t * d) / Real.sin d * Real.cos d) • roundTwoSphereCoord x +
        (Real.sin (t * d) / Real.sin d) • roundTwoSphereCoord y := by module
  rw [hmod]; congr 2; rw [show (1 - t) * d = d - t * d by ring, Real.sin_sub]; field_simp [hsin_ne]

/-- Every minimizing geodesic from `x` to `x` is constant on `[0, 1]`. -/
theorem eqOn_const_of_isMinimizingGeodesic_self {γ : ℝ → RoundTwoSphere} {x : RoundTwoSphere}
    (hγ : IsMinimizingGeodesic (𝓡 2) γ x x) : Set.EqOn γ (fun _ : ℝ ↦ x) (Set.Icc 0 1) := by
  intro t ht; have hd := hγ.dist_eq (Set.left_mem_Icc.2 zero_le_one) ht
  rw [hγ.apply_zero, dist_self, mul_zero, dist_comm, dist_eq_zero] at hd; exact hd
/-- Minimizing geodesics between non-antipodal points on `RoundTwoSphere` are unique on `[0, 1]`. -/
theorem eqOn_of_isMinimizingGeodesic_of_ne_neg {γ₁ γ₂ : ℝ → RoundTwoSphere}
    {x y : RoundTwoSphere} (h₁ : IsMinimizingGeodesic (𝓡 2) γ₁ x y)
    (h₂ : IsMinimizingGeodesic (𝓡 2) γ₂ x y)
    (hne : roundTwoSphereCoord y ≠ -roundTwoSphereCoord x) : Set.EqOn γ₁ γ₂ (Set.Icc 0 1) := by
  by_cases hxy : x = y
  · subst hxy; exact fun t ht ↦ (eqOn_const_of_isMinimizingGeodesic_self h₁ ht).trans
      (eqOn_const_of_isMinimizingGeodesic_self h₂ ht).symm
  · exact fun t ht ↦ roundTwoSphereCoord_injective <|
      (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg h₁ hxy hne ht).trans
        (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg h₂ hxy hne ht).symm
/-- Explicit ambient coordinate formula for `radialContraction η lam x` for non-antipodal `x ≠ p`.
-/
theorem roundTwoSphereCoord_radialContraction_of_ne_neg {p x : RoundTwoSphere}
    (η : DirectionFunction (𝓡 2) RoundTwoSphere p) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hpx : x ≠ p) (hne : roundTwoSphereCoord x ≠ -roundTwoSphereCoord p) :
    roundTwoSphereCoord (radialContraction η lam x) =
      (Real.sin ((1 - lam) * dist p x) / Real.sin (dist p x)) • roundTwoSphereCoord p +
        (Real.sin (lam * dist p x) / Real.sin (dist p x)) • roundTwoSphereCoord x := by
  rw [radialContraction_eq_maximalGeodesic]
  exact roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg
    (η.isMinimizingGeodesic_maximalGeodesic x) (Ne.symm hpx) hne hlam
/-- Away from `-p`, `radialContraction η lam x` (`lam ∈ [0, 1]`) is independent of `η`. -/
theorem radialContraction_eq_of_ne_neg {p x : RoundTwoSphere}
    (η₁ η₂ : DirectionFunction (𝓡 2) RoundTwoSphere p) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hne : roundTwoSphereCoord x ≠ -roundTwoSphereCoord p) :
    radialContraction η₁ lam x = radialContraction η₂ lam x := by
  by_cases hpx : x = p
  · subst hpx; simp
  · exact roundTwoSphereCoord_injective <|
      (roundTwoSphereCoord_radialContraction_of_ne_neg η₁ hlam hpx hne).trans
        (roundTwoSphereCoord_radialContraction_of_ne_neg η₂ hlam hpx hne).symm
private theorem sin_coeff_nonneg {d : ℝ} (t : ℝ) (hd0 : 0 < d) (hdπ : d < Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ Real.sin ((1 - t) * d) / Real.sin d ∧ 0 ≤ Real.sin (t * d) / Real.sin d := by
  have hsin := (Real.sin_pos_of_pos_of_lt_pi hd0 hdπ).le
  exact ⟨div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg (sub_nonneg.2 ht.2) hd0.le) (by nlinarith [ht.1, hdπ])) hsin,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg ht.1 hd0.le) (by nlinarith [ht.2, hdπ])) hsin⟩

/-! ### 3. Concrete poles, equatorial arc, and non-geodesicity of $\frac{1}{2}$-contraction -/

/-- The north pole `(0, 0, 1)` on `RoundTwoSphere`. -/
def northPole : RoundTwoSphere := mkSpherePoint 0 0 1 (by norm_num)
/-- The south pole `(0, 0, -1)` on `RoundTwoSphere`. -/
def southPole : RoundTwoSphere := mkSpherePoint 0 0 (-1) (by norm_num)
/-- The equatorial point `(1, 0, 0)` on `RoundTwoSphere`. -/
def equatorX : RoundTwoSphere := mkSpherePoint 1 0 0 (by norm_num)
/-- The equatorial point `(0, 1, 0)` on `RoundTwoSphere`. -/
def equatorY : RoundTwoSphere := mkSpherePoint 0 1 0 (by norm_num)
/-- Ambient coordinate vector of `northPole`. -/
@[simp] theorem roundTwoSphereCoord_northPole : roundTwoSphereCoord northPole = !₂[0, 0, 1] :=
  roundTwoSphereCoord_mkSpherePoint 0 0 1 _
/-- Ambient coordinate vector of `southPole`. -/
@[simp] theorem roundTwoSphereCoord_southPole : roundTwoSphereCoord southPole = !₂[0, 0, -1] :=
  roundTwoSphereCoord_mkSpherePoint 0 0 (-1) _
/-- Ambient coordinate vector of `equatorX`. -/
@[simp] theorem roundTwoSphereCoord_equatorX : roundTwoSphereCoord equatorX = !₂[1, 0, 0] :=
  roundTwoSphereCoord_mkSpherePoint 1 0 0 _
/-- Ambient coordinate vector of `equatorY`. -/
@[simp] theorem roundTwoSphereCoord_equatorY : roundTwoSphereCoord equatorY = !₂[0, 1, 0] :=
  roundTwoSphereCoord_mkSpherePoint 0 1 0 _
/-- `southPole` is the antipode of `northPole` in ambient coordinates. -/
theorem roundTwoSphereCoord_southPole_eq_neg_northPole :
    roundTwoSphereCoord southPole = -roundTwoSphereCoord northPole := by ext i; fin_cases i <;> simp
/-- `equatorX` and `northPole` are distinct. -/
theorem equatorX_ne_northPole : equatorX ≠ northPole := fun h ↦ by
  have h0 := congrArg (fun z ↦ (roundTwoSphereCoord z) 0) h; simp at h0
/-- `equatorY` and `northPole` are distinct. -/
theorem equatorY_ne_northPole : equatorY ≠ northPole := fun h ↦ by
  have h1 := congrArg (fun z ↦ (roundTwoSphereCoord z) 1) h; simp at h1
/-- `equatorX` and `equatorY` are distinct. -/
theorem equatorX_ne_equatorY : equatorX ≠ equatorY := fun h ↦ by
  have h0 := congrArg (fun z ↦ (roundTwoSphereCoord z) 0) h; simp at h0
/-- `northPole` and `southPole` are distinct. -/
theorem northPole_ne_southPole : northPole ≠ southPole := fun h ↦ by
  have h2 := congrArg (fun z ↦ (roundTwoSphereCoord z) 2) h; simp at h2; norm_num at h2
/-- Distance from `northPole` to `z` equals `Real.arccos ((roundTwoSphereCoord z) 2)`. -/
theorem dist_northPole_eq_arccos (z : RoundTwoSphere) :
    dist northPole z = Real.arccos ((roundTwoSphereCoord z) 2) := by
  rw [dist_roundTwoSphere_eq_arccos, inner_fin_three]; simp
/-- Third ambient coordinate of `z` equals `Real.cos (dist northPole z)`. -/
theorem roundTwoSphereCoord_two_eq_cos_dist_northPole (z : RoundTwoSphere) :
    (roundTwoSphereCoord z) 2 = Real.cos (dist northPole z) := by
  have h := cos_dist_roundTwoSphere northPole z; rw [inner_fin_three] at h; simpa using h.symm
private theorem inner_equatorX_equatorY :
    inner ℝ (roundTwoSphereIsometry equatorX : EuclideanSpace ℝ (Fin 3))
      (roundTwoSphereIsometry equatorY : EuclideanSpace ℝ (Fin 3)) = 0 := by
  change inner ℝ (roundTwoSphereCoord equatorX) (roundTwoSphereCoord equatorY) = 0
  rw [inner_fin_three]; simp
/-- Quarter-equator great-circle arc from `equatorX` `(1, 0, 0)` to `equatorY` `(0, 1, 0)`. -/
def equatorArc (t : ℝ) : RoundTwoSphere :=
  roundTwoSphereIsometry.symm (TauCeti.sphereGreatCircle (roundTwoSphereIsometry equatorX)
    (roundTwoSphereIsometry equatorY) inner_equatorX_equatorY (t * (Real.pi / 2)))
/-- Ambient coordinates of `equatorArc t`. -/
theorem roundTwoSphereCoord_equatorArc (t : ℝ) :
    roundTwoSphereCoord (equatorArc t) =
      !₂[Real.cos (t * (Real.pi / 2)), Real.sin (t * (Real.pi / 2)), 0] := by
  ext i; rw [equatorArc, roundTwoSphereCoord_isometry_symm, TauCeti.coe_sphereGreatCircle]
  change (Real.cos (t * (Real.pi / 2)) • roundTwoSphereCoord equatorX +
    Real.sin (t * (Real.pi / 2)) • roundTwoSphereCoord equatorY) i = _
  fin_cases i <;> simp
/-- `equatorArc` starts at `equatorX` at `t = 0`. -/
@[simp] theorem equatorArc_zero : equatorArc 0 = equatorX := by
  apply roundTwoSphereCoord_injective; rw [roundTwoSphereCoord_equatorArc]
  ext i; fin_cases i <;> simp
/-- `equatorArc` reaches `equatorY` at `t = 1`. -/
@[simp] theorem equatorArc_one : equatorArc 1 = equatorY := by
  apply roundTwoSphereCoord_injective; rw [roundTwoSphereCoord_equatorArc]
  ext i; fin_cases i <;> simp
/-- Every point on `equatorArc` lies at intrinsic distance `π / 2` from `northPole`. -/
@[simp] theorem dist_northPole_equatorArc (t : ℝ) :
    dist northPole (equatorArc t) = Real.pi / 2 := by
  rw [dist_northPole_eq_arccos, roundTwoSphereCoord_equatorArc]; simp
/-- `equatorArc` is a length-minimizing geodesic from `equatorX` to `equatorY` on `[0, 1]`. -/
theorem isMinimizingGeodesic_equatorArc :
    IsMinimizingGeodesic (𝓡 2) equatorArc equatorX equatorY := by
  have h := isMinimizingGeodesic_of_sphereGreatCircle (roundTwoSphereIsometry equatorX)
    (roundTwoSphereIsometry equatorY) inner_equatorX_equatorY (Real.pi / 2)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [roundTwoSphereIsometry.symm_apply_apply, TauCeti.sphereGreatCircle_pi_div_two,
    roundTwoSphereIsometry.symm_apply_apply] at h; exact h.congr fun _ _ ↦ rfl
/-- Explicit coordinates of the $\frac{1}{2}$-radial contraction of `equatorArc t` from `northPole`.
-/
theorem roundTwoSphereCoord_radialContraction_equatorArc
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) (t : ℝ) :
    roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc t)) =
      !₂[(Real.sqrt 2 / 2) * Real.cos (t * (Real.pi / 2)),
        (Real.sqrt 2 / 2) * Real.sin (t * (Real.pi / 2)), Real.sqrt 2 / 2] := by
  have hne_p : equatorArc t ≠ northPole := fun h ↦ by
    have hd := dist_northPole_equatorArc t; rw [h, dist_self] at hd; linarith [Real.pi_pos]
  have hne_neg : roundTwoSphereCoord (equatorArc t) ≠ -roundTwoSphereCoord northPole := by
    rw [← dist_roundTwoSphere_lt_pi_iff, dist_northPole_equatorArc]; linarith [Real.pi_pos]
  rw [roundTwoSphereCoord_radialContraction_of_ne_neg η ⟨by norm_num, by norm_num⟩ hne_p hne_neg,
    dist_northPole_equatorArc, show (1 - (1 / 2 : ℝ)) * (Real.pi / 2) = Real.pi / 4 by ring,
    show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring, Real.sin_pi_div_two,
    Real.sin_pi_div_four, div_one, roundTwoSphereCoord_northPole, roundTwoSphereCoord_equatorArc]
  ext i; fin_cases i <;> simp

/-- Every point of the $\frac{1}{2}$-contracted equatorial arc has third coordinate
$\frac{\sqrt{2}}{2}$ and horizontal radius squared $\frac{1}{2} < 1$. -/
theorem roundTwoSphereCoord_radialContraction_equatorArc_sq_add_sq
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) (t : ℝ) :
    (roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc t))) 2 = Real.sqrt 2 / 2 ∧
      (roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc t))) 0 ^ 2 +
        (roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc t))) 1 ^ 2 = 1 / 2 := by
  rw [roundTwoSphereCoord_radialContraction_equatorArc, vec3_two, vec3_zero, vec3_one, mul_pow,
    mul_pow]
  have hs2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact ⟨rfl, by nlinarith [Real.cos_sq_add_sin_sq (t * (Real.pi / 2))]⟩

private theorem span_three_latitude_points_eq_top
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    Submodule.span ℝ ({roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc 0)),
      roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc 1)),
      roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc (1 / 2)))} :
        Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
  set c : ℝ := Real.sqrt 2 / 2
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc_ne : c ≠ 0 := by dsimp [c]; positivity
  have h2c_ne : 2 * c - 1 ≠ 0 := fun h ↦ by nlinarith [sub_eq_zero.1 h, hc_sq]
  set w₀ := roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc 0))
  set w₁ := roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc 1))
  set w₂ := roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc (1 / 2)))
  let S := Submodule.span ℝ ({w₀, w₁, w₂} : Set (EuclideanSpace ℝ (Fin 3)))
  have hw₀ : w₀ = !₂[c, 0, c] := by
    dsimp only [w₀]; rw [roundTwoSphereCoord_radialContraction_equatorArc]
    ext i; fin_cases i <;> simp [c]
  have hw₁ : w₁ = !₂[0, c, c] := by
    dsimp only [w₁]; rw [roundTwoSphereCoord_radialContraction_equatorArc]
    ext i; fin_cases i <;> simp [c]
  have hw₂ : w₂ = !₂[1 / 2, 1 / 2, c] := by
    dsimp only [w₂]; rw [roundTwoSphereCoord_radialContraction_equatorArc,
      show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four]; ext i; fin_cases i
    · dsimp; rw [← sq]; simpa [c] using hc_sq
    · dsimp; rw [← sq]; simpa [c] using hc_sq
    · simp [c]
  have hm₀ : w₀ ∈ S := Submodule.subset_span (by simp)
  have hm₁ : w₁ ∈ S := Submodule.subset_span (by simp)
  have hm₂ : w₂ ∈ S := Submodule.subset_span (by simp)
  have he₂ : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    rw [show (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) =
        (2 * c - 1)⁻¹ • (w₀ + w₁ - (2 * c) • w₂) from by
      rw [hw₀, hw₁, hw₂]; ext i; fin_cases i
      · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; dsimp; ring
      · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul]; dsimp; ring
      · simp [show c + c - 2 * c * c = 2 * c - 1 by nlinarith [hc_sq], h2c_ne]]
    exact S.smul_mem _ (S.sub_mem (S.add_mem hm₀ hm₁) (S.smul_mem _ hm₂))
  have he₀ : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    rw [show (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) =
        c⁻¹ • (w₀ - c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) from by
      rw [hw₀]; ext i; fin_cases i <;> simp [hc_ne]]
    exact S.smul_mem _ (S.sub_mem hm₀ (S.smul_mem _ he₂))
  have he₁ : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ S := by
    rw [show (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) =
        c⁻¹ • (w₁ - c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))) from by
      rw [hw₁]; ext i; fin_cases i <;> simp [hc_ne]]
    exact S.smul_mem _ (S.sub_mem hm₁ (S.smul_mem _ he₂))
  rw [eq_top_iff]; intro z _
  rw [show z = z 0 • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      z 1 • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) +
      z 2 • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) by ext i; fin_cases i <;> simp]
  exact S.add_mem (S.add_mem (S.smul_mem _ he₀) (S.smul_mem _ he₁)) (S.smul_mem _ he₂)

private theorem roundTwoSphereCoord_maximalGeodesic_mem_span_pair
    (p : RoundTwoSphere) (v : TangentSpace (𝓡 2) p) :
    ∃ u V : EuclideanSpace ℝ (Fin 3), ∀ t : ℝ,
      roundTwoSphereCoord (TauCeti.Manifold.maximalGeodesic (𝓡 2) RoundTwoSphere p v t) ∈
        Submodule.span ℝ ({u, V} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let q := roundTwoSphereIsometry p; let v' := mfderiv (𝓡 2) (𝓡 2) roundTwoSphereIsometry p v
  let V := mvfderiv (𝓡 2)
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) q v'
  refine ⟨roundTwoSphereCoord p, V, fun t ↦ ?_⟩
  rw [← TauCeti.Manifold.riemannianExp_smul]
  have h := congrArg Subtype.val (roundTwoSphereIsometry.riemannianExp_mfderiv p (t • v))
  rw [map_smul _ t v, TauCeti.coe_riemannianExp_sphere, map_smul, smul_smul] at h
  change (roundTwoSphereIsometry (TauCeti.Manifold.riemannianExp (𝓡 2) RoundTwoSphere p (t • v)) :
    EuclideanSpace ℝ (Fin 3)) ∈ _
  rw [← h]; exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem not_forall_latitude_mem_span_pair
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) (u V : EuclideanSpace ℝ (Fin 3))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      roundTwoSphereCoord (radialContraction η (1 / 2) (equatorArc t)) ∈
        Submodule.span ℝ ({u, V} : Set (EuclideanSpace ℝ (Fin 3)))) : False := by
  have htop_le : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤
      Submodule.span ℝ ({u, V} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [← span_three_latitude_points_eq_top η, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · exact hmem 0 ⟨le_rfl, zero_le_one⟩
    · exact hmem 1 ⟨zero_le_one, le_rfl⟩
    · exact hmem (1 / 2) ⟨by norm_num, by norm_num⟩
  have hfinrank_le :
      Module.finrank ℝ (Submodule.span ℝ ({u, V} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 := by
    classical
    have hcard := finrank_span_finset_le_card (R := ℝ) ({u, V} : Finset (EuclideanSpace ℝ (Fin 3)))
    rw [Finset.coe_pair] at hcard; exact hcard.trans Finset.card_le_two
  have h3 : 3 ≤ Module.finrank ℝ (Submodule.span ℝ ({u, V} : Set (EuclideanSpace ℝ (Fin 3)))) := by
    rw [top_le_iff.1 htop_le, finrank_top, finrank_euclideanSpace_fin]
  omega
/-- The image on `[0, 1]` of the $\frac{1}{2}$-contracted equatorial arc is not contained in the
image on `[0, 1]` of any geodesic curve on `RoundTwoSphere`. -/
theorem not_image_radialContraction_equatorArc_subset_image_geodesicCurveOn
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {β : ℝ → RoundTwoSphere}
    (hβ : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 2) β (Set.Icc 0 1)) :
    ¬ ((fun t ↦ radialContraction η (1 / 2) (equatorArc t)) '' Set.Icc 0 1 ⊆
        β '' Set.Icc 0 1) := by
  intro hsub; have hfrom := hβ.isGeodesicCurveOnFrom (Set.left_mem_Icc.2 zero_le_one)
  have heq_max := hfrom.eqOn_maximalGeodesic_of_subset isPreconnected_Icc <| by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
      TauCeti.Manifold.expDomain_eq_univ_of_completeSpace]; exact Set.subset_univ _
  obtain ⟨u, V, hspan⟩ := roundTwoSphereCoord_maximalGeodesic_mem_span_pair (β 0)
    (TauCeti.Manifold.curveVelocityWithin (𝓡 2) β (Set.Icc 0 1) 0)
  refine not_forall_latitude_mem_span_pair η u V fun t ht ↦ ?_
  obtain ⟨s, hs, hβs⟩ := hsub ⟨t, ht, rfl⟩
  dsimp only at hβs; rw [← hβs, ← heq_max hs]; exact hspan s
/-- The image on `[0, 1]` of the $\frac{1}{2}$-contracted equatorial arc is not contained in the
range of any all-time geodesic curve on `RoundTwoSphere`. -/
theorem not_image_radialContraction_equatorArc_subset_range_geodesic
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {β : ℝ → RoundTwoSphere}
    (hβ : TauCeti.Manifold.IsGeodesicCurve (𝓡 2) β) :
    ¬ ((fun t ↦ radialContraction η (1 / 2) (equatorArc t)) '' Set.Icc 0 1 ⊆ Set.range β) := by
  intro hsub; have hfrom :=
    (TauCeti.Manifold.isGeodesicCurveOn_univ.2 hβ).isGeodesicCurveOnFrom (Set.mem_univ 0)
  obtain ⟨u, V, hspan⟩ := roundTwoSphereCoord_maximalGeodesic_mem_span_pair (β 0)
    (TauCeti.Manifold.curveVelocityWithin (𝓡 2) β Set.univ 0)
  refine not_forall_latitude_mem_span_pair η u V fun t ht ↦ ?_
  obtain ⟨s, hβs⟩ := hsub ⟨t, ht, rfl⟩
  dsimp only at hβs; rw [← hβs, ← hfrom.eq_maximalGeodesic_of_univ s]; exact hspan s
/-- The $\frac{1}{2}$-radial contraction of `equatorArc` from `northPole` is not a geodesic curve on
`[0, 1]` for any direction function `η`. -/
theorem not_isGeodesicCurveOn_radialContraction_equatorArc
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    ¬ TauCeti.Manifold.IsGeodesicCurveOn (𝓡 2)
        (fun t ↦ radialContraction η (1 / 2) (equatorArc t)) (Set.Icc 0 1) :=
  fun hgeo ↦ not_image_radialContraction_equatorArc_subset_image_geodesicCurveOn η hgeo Subset.rfl

/-! ### 4. Equatorial-arc sets and non-invariance of $p^\lambda$-convexity under contraction -/

/-- The quarter-equator geodesic segment `equatorArc '' Set.Icc 0 1` on `RoundTwoSphere`. -/
def equatorArcSet : Set RoundTwoSphere := equatorArc '' Set.Icc 0 1
/-- Defining formula for `equatorArcSet`. -/
theorem equatorArcSet_def : equatorArcSet = equatorArc '' Set.Icc 0 1 := by rfl
/-- The union `equatorArc '' Set.Icc 0 1 ∪ {northPole}` of the equatorial arc with `northPole`. -/
def equatorArcWithNorthPole : Set RoundTwoSphere := equatorArc '' Set.Icc 0 1 ∪ {northPole}
/-- Defining formula for `equatorArcWithNorthPole`. -/
theorem equatorArcWithNorthPole_def :
    equatorArcWithNorthPole = equatorArc '' Set.Icc 0 1 ∪ {northPole} := by rfl
/-- `equatorX` belongs to `equatorArcSet`. -/
theorem equatorX_mem_equatorArcSet : equatorX ∈ equatorArcSet :=
  ⟨0, Set.left_mem_Icc.2 zero_le_one, equatorArc_zero⟩
/-- `equatorY` belongs to `equatorArcSet`. -/
theorem equatorY_mem_equatorArcSet : equatorY ∈ equatorArcSet :=
  ⟨1, Set.right_mem_Icc.2 zero_le_one, equatorArc_one⟩
/-- `equatorArcSet` is geodesically convex on `RoundTwoSphere`. -/
theorem isGeodesicallyConvex_equatorArcSet : IsGeodesicallyConvex (𝓡 2) equatorArcSet :=
  isMinimizingGeodesic_equatorArc.isGeodesicallyConvex_image_Icc
/-- `equatorArcSet` is $p^1$-convex with respect to every direction function at `northPole`. -/
theorem isPLambdaConvexWith_one_equatorArcSet
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η 1 equatorArcSet :=
  isPLambdaConvexWith_one_iff.2 ⟨⟨equatorX, equatorX_mem_equatorArcSet⟩,
    isGeodesicallyConvex_equatorArcSet⟩
/-- `equatorArcSet` is $p^1$-convex at `northPole`. -/
theorem isPLambdaConvex_one_equatorArcSet :
    IsPLambdaConvex (𝓡 2) northPole 1 equatorArcSet :=
  isPLambdaConvex_one_iff.2 ⟨⟨equatorX, equatorX_mem_equatorArcSet⟩,
    isGeodesicallyConvex_equatorArcSet⟩
/-- The literal set `equatorArc '' Set.Icc 0 1 ∪ {northPole}` fails to be $p^\mu$-convex at
`northPole` for every `μ ∈ (0, 1]`. -/
theorem not_isPLambdaConvex_equatorArcWithNorthPole {μ : ℝ} (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex (𝓡 2) northPole μ equatorArcWithNorthPole := by
  rw [isPLambdaConvex_iff]; rintro ⟨η, hA⟩
  obtain ⟨γ, hγ, hmem⟩ := (isPLambdaConvexWith_iff.1 hA).2 (Or.inr rfl)
    (Or.inl equatorX_mem_equatorArcSet)
  rw [radialContraction_self] at hγ
  have hd_y' : dist northPole (radialContraction η μ equatorX) = μ * (Real.pi / 2) := by
    rw [dist_radialContraction η ⟨hμ.1.le, hμ.2⟩, ← equatorArc_zero, dist_northPole_equatorArc]
  have hd_mid : dist northPole (γ (1 / 2)) = μ * Real.pi / 4 := by
    have h := hγ.dist_eq (s := 0) (t := 1 / 2) (Set.left_mem_Icc.2 zero_le_one)
      ⟨by norm_num, by norm_num⟩
    rw [hγ.apply_zero, hd_y', show |(0 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at h; linarith
  have hz2 : (roundTwoSphereCoord (γ (1 / 2))) 2 = Real.cos (μ * Real.pi / 4) := by
    rw [roundTwoSphereCoord_two_eq_cos_dist_northPole, hd_mid]
  have hcos_pos : 0 < Real.cos (μ * Real.pi / 4) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, hμ.1, hμ.2], by nlinarith [Real.pi_pos, hμ.1, hμ.2]⟩
  have hcos_lt_one : Real.cos (μ * Real.pi / 4) < 1 := by
    rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by nlinarith [Real.pi_pos, hμ.1], by nlinarith [Real.pi_pos, hμ.2]⟩
      (by nlinarith [Real.pi_pos, hμ.1])
  rcases hmem (1 / 2) ⟨by norm_num, by norm_num⟩ with ⟨t, -, hgt⟩ | hnp
  · have h0 : (roundTwoSphereCoord (γ (1 / 2))) 2 = 0 := by
      rw [← hgt, roundTwoSphereCoord_equatorArc, vec3_two]
    linarith
  · have h1 : (roundTwoSphereCoord (γ (1 / 2))) 2 = 1 := by
      rw [Set.mem_singleton_iff.1 hnp]; simp
    linarith
/-- In particular, `equatorArcWithNorthPole` is not $p^1$-convex at `northPole`. -/
theorem not_isPLambdaConvex_one_equatorArcWithNorthPole :
    ¬ IsPLambdaConvex (𝓡 2) northPole 1 equatorArcWithNorthPole :=
  not_isPLambdaConvex_equatorArcWithNorthPole ⟨zero_lt_one, le_rfl⟩
/-- `equatorArcWithNorthPole` is not totally $p$-convex at `northPole`. -/
theorem not_isTotallyPConvex_equatorArcWithNorthPole :
    ¬ IsTotallyPConvex (𝓡 2) northPole equatorArcWithNorthPole := fun htot ↦
  not_isPLambdaConvex_one_equatorArcWithNorthPole
    ((isTotallyPConvex_iff.1 htot).2 1 ⟨zero_lt_one, le_rfl⟩)
private theorem not_isPLambdaConvex_of_coord_two_eq_sqrt_two_div_two_or_one
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {B : Set RoundTwoSphere}
    (hx' : radialContraction η (1 / 2) equatorX ∈ B)
    (hy' : radialContraction η (1 / 2) equatorY ∈ B)
    (hB_coord : ∀ z ∈ B, (roundTwoSphereCoord z) 2 = Real.sqrt 2 / 2 ∨
      (roundTwoSphereCoord z) 2 = 1)
    {lam₁ : ℝ} (hlam₁ : lam₁ ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex (𝓡 2) northPole lam₁ B := by
  rw [isPLambdaConvex_iff]; rintro ⟨η', hB⟩
  let x' := radialContraction η (1 / 2) equatorX; let y' := radialContraction η (1 / 2) equatorY
  have hx'_coord : roundTwoSphereCoord x' = !₂[Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] := by
    dsimp [x']; rw [← equatorArc_zero, roundTwoSphereCoord_radialContraction_equatorArc]
    ext i; fin_cases i <;> simp
  have hy'_coord : roundTwoSphereCoord y' = !₂[0, Real.sqrt 2 / 2, Real.sqrt 2 / 2] := by
    dsimp [y']; rw [← equatorArc_one, roundTwoSphereCoord_radialContraction_equatorArc]
    ext i; fin_cases i <;> simp
  rcases lt_or_eq_of_le hlam₁.2 with hlt | rfl
  · have hz_mem : radialContraction η' lam₁ x' ∈ B := hB.radialContraction_mem hx'
    have hdx' : dist northPole x' = Real.pi / 4 := by
      dsimp [x']; rw [dist_radialContraction η ⟨by norm_num, by norm_num⟩, ← equatorArc_zero,
        dist_northPole_equatorArc]; ring
    have hz2 : (roundTwoSphereCoord (radialContraction η' lam₁ x')) 2 =
        Real.cos (lam₁ * (Real.pi / 4)) := by
      rw [roundTwoSphereCoord_two_eq_cos_dist_northPole,
        dist_radialContraction η' ⟨hlam₁.1.le, hlt.le⟩, hdx']
    have hgt : Real.sqrt 2 / 2 < Real.cos (lam₁ * (Real.pi / 4)) := by
      rw [← Real.cos_pi_div_four]; exact Real.strictAntiOn_cos
        ⟨by nlinarith [Real.pi_pos, hlam₁.1], by nlinarith [Real.pi_pos, hlt]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, hlt])
    have hlt1 : Real.cos (lam₁ * (Real.pi / 4)) < 1 := by
      rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by nlinarith [Real.pi_pos, hlam₁.1], by nlinarith [Real.pi_pos, hlt]⟩
        (by nlinarith [Real.pi_pos, hlam₁.1])
    rcases hB_coord _ hz_mem with hsq | hone <;> linarith
  · obtain ⟨γ, hγ, hmem⟩ := (isPLambdaConvexWith_iff.1 hB).2 hx' hy'
    rw [radialContraction_one, radialContraction_one] at hγ
    have hxy'_ne : x' ≠ y' := fun h ↦ by
      have h0 := congrArg (fun z ↦ (roundTwoSphereCoord z) 0) h
      rw [hx'_coord, hy'_coord, vec3_zero, vec3_zero] at h0
      linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
    have hinner : inner ℝ (roundTwoSphereCoord x') (roundTwoSphereCoord y') = 1 / 2 := by
      rw [hx'_coord, hy'_coord, inner_fin_three]
      simp only [Fin.isValue, Matrix.cons_val_zero, mul_zero, Matrix.cons_val_one, zero_mul,
        add_zero, cons_val_two', zero_add]
      rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hd_xy' : dist x' y' = Real.pi / 3 := by
      rw [dist_roundTwoSphere_eq_arccos, hinner]
      exact Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
        Real.cos_pi_div_three.symm
    have hne_neg : roundTwoSphereCoord y' ≠ -roundTwoSphereCoord x' := by
      rw [← dist_roundTwoSphere_lt_pi_iff, hd_xy']; linarith [Real.pi_pos]
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2)
      (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg hγ hxy'_ne hne_neg
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩)
    rw [hd_xy', show (1 - (1 / 2 : ℝ)) * (Real.pi / 3) = Real.pi / 6 by ring,
      show (1 / 2 : ℝ) * (Real.pi / 3) = Real.pi / 6 by ring, Real.sin_pi_div_six,
      Real.sin_pi_div_three, hx'_coord, hy'_coord] at h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cons_val_two'] at h2
    have hz2_sq : (roundTwoSphereCoord (γ (1 / 2))) 2 ^ 2 = 2 / 3 := by
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      have hz2 : (roundTwoSphereCoord (γ (1 / 2))) 2 = Real.sqrt 2 / Real.sqrt 3 := by
        rw [h2]; field_simp [hs3]; ring
      rw [hz2, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    rcases hB_coord _ (hmem (1 / 2) ⟨by norm_num, by norm_num⟩) with hsq | hone
    · have : (roundTwoSphereCoord (γ (1 / 2))) 2 ^ 2 = 1 / 2 := by
        rw [hsq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    · rw [hone] at hz2_sq; norm_num at hz2_sq
/-- Explicit description of `radialContractionSet η (1 / 2) equatorArcWithNorthPole`. -/
theorem radialContractionSet_half_equatorArcWithNorthPole
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    radialContractionSet η (1 / 2) equatorArcWithNorthPole =
      (fun t ↦ radialContraction η (1 / 2) (equatorArc t)) '' Set.Icc 0 1 ∪ {northPole} := by
  ext z; simp only [mem_radialContractionSet_iff, equatorArcWithNorthPole_def, Set.mem_union,
    Set.mem_image, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨x, (⟨t, ht, rfl⟩ | rfl), rfl⟩
    · exact Or.inl ⟨t, ht, rfl⟩
    · simp
  · rintro (⟨t, ht, rfl⟩ | rfl)
    · exact ⟨equatorArc t, Or.inl ⟨t, ht, rfl⟩, rfl⟩
    · exact ⟨northPole, Or.inr rfl, radialContraction_self η (1 / 2)⟩
/-- The $\frac{1}{2}$-radial contraction of `equatorArcWithNorthPole` is not $p^{\lambda_1}$-convex
at `northPole` for any `lam₁ ∈ (0, 1]` and any direction function `η`. -/
theorem not_isPLambdaConvex_radialContractionSet_equatorArcWithNorthPole
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {lam₁ : ℝ}
    (hlam₁ : lam₁ ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex (𝓡 2) northPole lam₁
        (radialContractionSet η (1 / 2) equatorArcWithNorthPole) := by
  refine not_isPLambdaConvex_of_coord_two_eq_sqrt_two_div_two_or_one η
    (mem_radialContractionSet_iff.2 ⟨equatorX, Or.inl equatorX_mem_equatorArcSet, rfl⟩)
    (mem_radialContractionSet_iff.2 ⟨equatorY, Or.inl equatorY_mem_equatorArcSet, rfl⟩) ?_ hlam₁
  intro z hz; rcases mem_radialContractionSet_iff.1 hz with ⟨x, (⟨t, -, rfl⟩ | rfl), rfl⟩
  · exact Or.inl (roundTwoSphereCoord_radialContraction_equatorArc_sq_add_sq η t).1
  · simp
/-- Repaired spherical counterexample: `equatorArcSet` is $p^1$-convex at `northPole`, yet its
$\frac{1}{2}$-radial contraction is not $p^{\lambda_1}$-convex for any `lam₁ ∈ (0, 1]`. -/
theorem not_isPLambdaConvex_radialContractionSet_equatorArcSet
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {lam₁ : ℝ}
    (hlam₁ : lam₁ ∈ Set.Ioc (0 : ℝ) 1) :
    ¬ IsPLambdaConvex (𝓡 2) northPole lam₁ (radialContractionSet η (1 / 2) equatorArcSet) := by
  refine not_isPLambdaConvex_of_coord_two_eq_sqrt_two_div_two_or_one η
    (mem_radialContractionSet_iff.2 ⟨equatorX, equatorX_mem_equatorArcSet, rfl⟩)
    (mem_radialContractionSet_iff.2 ⟨equatorY, equatorY_mem_equatorArcSet, rfl⟩) ?_ hlam₁
  intro z hz; rcases mem_radialContractionSet_iff.1 hz with ⟨x, ⟨t, -, rfl⟩, rfl⟩
  exact Or.inl (roundTwoSphereCoord_radialContraction_equatorArc_sq_add_sq η t).1

/-! ### 5. Closed hemispheres, strict polar caps, and a disconnected $p^{1/2}$-convex set -/

/-- Closed hemisphere on `RoundTwoSphere` with unit inward normal `u`. -/
def closedHemisphere (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Set RoundTwoSphere :=
  {z : RoundTwoSphere | 0 ≤ inner ℝ (roundTwoSphereCoord z) (u : EuclideanSpace ℝ (Fin 3))}
/-- Defining formula for `closedHemisphere`. -/
theorem closedHemisphere_def (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    closedHemisphere u =
      {z : RoundTwoSphere | 0 ≤ inner ℝ (roundTwoSphereCoord z) (u : EuclideanSpace ℝ (Fin 3))} :=
  by rfl
/-- Membership in `closedHemisphere u`. -/
@[simp, grind =] theorem mem_closedHemisphere_iff
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {z : RoundTwoSphere} :
    z ∈ closedHemisphere u ↔
      0 ≤ inner ℝ (roundTwoSphereCoord z) (u : EuclideanSpace ℝ (Fin 3)) := by rfl
/-- Every closed hemisphere on `RoundTwoSphere` is geodesically convex. -/
theorem isGeodesicallyConvex_closedHemisphere
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsGeodesicallyConvex (𝓡 2) (closedHemisphere u) := by
  rw [isGeodesicallyConvex_iff]; intro x hx y hy
  have hx0 : 0 ≤ inner ℝ (roundTwoSphereCoord x) (u : EuclideanSpace ℝ (Fin 3)) :=
    mem_closedHemisphere_iff.1 hx
  have hy0 : 0 ≤ inner ℝ (roundTwoSphereCoord y) (u : EuclideanSpace ℝ (Fin 3)) :=
    mem_closedHemisphere_iff.1 hy
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun _ ↦ x, isMinimizingGeodesic_const x, fun _ _ ↦ hx⟩
  by_cases hneg : roundTwoSphereCoord y = -roundTwoSphereCoord x
  · have hxu : inner ℝ (roundTwoSphereIsometry x : EuclideanSpace ℝ (Fin 3))
        (u : EuclideanSpace ℝ (Fin 3)) = 0 := by
      rw [← roundTwoSphereCoord_def]; rw [hneg, inner_neg_left] at hy0
      exact le_antisymm (by linarith) hx0
    have hmin_raw := isMinimizingGeodesic_of_sphereGreatCircle (roundTwoSphereIsometry x) u hxu
      Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    have hy_eq : roundTwoSphereIsometry.symm
        (TauCeti.sphereGreatCircle (roundTwoSphereIsometry x) u hxu Real.pi) = y := by
      apply roundTwoSphereCoord_injective
      rw [roundTwoSphereCoord_isometry_symm, TauCeti.coe_sphereGreatCircle, Real.cos_pi,
        Real.sin_pi, zero_smul, add_zero, neg_one_smul, hneg]; rfl
    rw [roundTwoSphereIsometry.symm_apply_apply, hy_eq] at hmin_raw
    refine ⟨_, hmin_raw, fun t ht ↦ ?_⟩
    rw [mem_closedHemisphere_iff, roundTwoSphereCoord_isometry_symm, TauCeti.coe_sphereGreatCircle,
      inner_add_left, inner_smul_left, inner_smul_left, hxu, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 u.2, one_pow, mul_one,
      RCLike.conj_to_real]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 Real.pi_pos.le)
      (mul_le_of_le_one_left Real.pi_pos.le ht.2)
  · obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := 𝓡 2) x y
    refine ⟨γ, hγ, fun t ht ↦ ?_⟩
    rw [mem_closedHemisphere_iff,
      roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg hγ hxy hneg ht, inner_add_left,
      inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
    obtain ⟨ha, hb⟩ := sin_coeff_nonneg t (dist_pos.2 hxy)
      ((dist_roundTwoSphere_lt_pi_iff x y).2 hneg) ht
    exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
/-- Closed polar cap `{z : RoundTwoSphere | c ≤ (roundTwoSphereCoord z) 2}` around `northPole`. -/
def closedPolarCap (c : ℝ) : Set RoundTwoSphere :=
  {z : RoundTwoSphere | c ≤ (roundTwoSphereCoord z) 2}
/-- Defining formula for `closedPolarCap`. -/
theorem closedPolarCap_def (c : ℝ) :
    closedPolarCap c = {z : RoundTwoSphere | c ≤ (roundTwoSphereCoord z) 2} := by rfl
/-- Membership in `closedPolarCap c`. -/
@[simp, grind =] theorem mem_closedPolarCap_iff {c : ℝ} {z : RoundTwoSphere} :
    z ∈ closedPolarCap c ↔ c ≤ (roundTwoSphereCoord z) 2 := by rfl
/-- No two points in a strict polar cap `closedPolarCap c` (`0 < c`) are antipodal. -/
theorem ne_neg_of_mem_closedPolarCap {c : ℝ} (hc : 0 < c) {x y : RoundTwoSphere}
    (hx : x ∈ closedPolarCap c) (hy : y ∈ closedPolarCap c) :
    roundTwoSphereCoord y ≠ -roundTwoSphereCoord x := by
  intro hneg; have hy2 := mem_closedPolarCap_iff.1 hy; have hx2 := mem_closedPolarCap_iff.1 hx
  rw [hneg, PiLp.neg_apply] at hy2; linarith
private theorem one_le_sin_sub_add_sin_div_sin {d t : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ (Real.sin ((1 - t) * d) + Real.sin (t * d)) / Real.sin d := by
  rw [le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hd0 hdπ), one_mul]
  rw [show Real.sin ((1 - t) * d) + Real.sin (t * d) =
      2 * Real.sin (d / 2) * Real.cos ((1 / 2 - t) * d) by
    rw [show (1 - t) * d = d / 2 + (1 / 2 - t) * d by ring,
      show t * d = d / 2 - (1 / 2 - t) * d by ring, Real.sin_add, Real.sin_sub]; ring,
    show Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) by
      conv_lhs => rw [show d = 2 * (d / 2) by ring]
      exact Real.sin_two_mul (d / 2)]
  have hs2_pos : 0 < 2 * Real.sin (d / 2) := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < d / 2)
      (by linarith : d / 2 < Real.pi); linarith
  have ht_abs : |1 / 2 - t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have habs_le : |(1 / 2 - t) * d| ≤ d / 2 := by rw [abs_mul, abs_of_pos hd0]; nlinarith
  refine mul_le_mul_of_nonneg_left ?_ hs2_pos.le
  rw [← Real.cos_abs ((1 / 2 - t) * d)]
  exact Real.antitoneOn_cos ⟨abs_nonneg _, habs_le.trans (by linarith)⟩
    ⟨by linarith, by linarith⟩ habs_le
/-- Every strict northern polar cap `closedPolarCap c` (`0 < c`) is geodesically convex. -/
theorem isGeodesicallyConvex_closedPolarCap {c : ℝ} (hc : 0 < c) :
    IsGeodesicallyConvex (𝓡 2) (closedPolarCap c) := by
  rw [isGeodesicallyConvex_iff]; intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; exact ⟨fun _ ↦ x, isMinimizingGeodesic_const x, fun _ _ ↦ hx⟩
  have hne := ne_neg_of_mem_closedPolarCap hc hx hy
  obtain ⟨γ, hγ⟩ := exists_isMinimizingGeodesic (I := 𝓡 2) x y
  refine ⟨γ, hγ, fun t ht ↦ ?_⟩; rw [mem_closedPolarCap_iff]
  have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2)
    (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg hγ hxy hne ht)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord; rw [hcoord]
  have hd_pos : 0 < dist x y := dist_pos.2 hxy
  have hd_lt : dist x y < Real.pi := (dist_roundTwoSphere_lt_pi_iff x y).2 hne
  obtain ⟨ha, hb⟩ := sin_coeff_nonneg t hd_pos hd_lt ht
  have hx2 := mem_closedPolarCap_iff.1 hx; have hy2 := mem_closedPolarCap_iff.1 hy
  calc c = c * 1 := (mul_one c).symm
    _ ≤ c * ((Real.sin ((1 - t) * dist x y) + Real.sin (t * dist x y)) /
          Real.sin (dist x y)) :=
        mul_le_mul_of_nonneg_left (one_le_sin_sub_add_sin_div_sin hd_pos hd_lt ht) hc.le
    _ = (Real.sin ((1 - t) * dist x y) / Real.sin (dist x y)) * c +
          (Real.sin (t * dist x y) / Real.sin (dist x y)) * c := by ring
    _ ≤ (Real.sin ((1 - t) * dist x y) / Real.sin (dist x y)) * (roundTwoSphereCoord x) 2 +
          (Real.sin (t * dist x y) / Real.sin (dist x y)) * (roundTwoSphereCoord y) 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
private theorem arccos_neg_half : Real.arccos (-1 / 2) = 2 * Real.pi / 3 := by
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.arccos_neg,
    Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
      Real.cos_pi_div_three.symm]; ring
/-- Every `x` with `-1 / 2 ≤ (roundTwoSphereCoord x) 2` contracts at `1 / 2` into
`closedPolarCap (1 / 2)`. -/
theorem radialContraction_half_mem_closedPolarCap_half
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {x : RoundTwoSphere}
    (hx : -1 / 2 ≤ (roundTwoSphereCoord x) 2) :
    radialContraction η (1 / 2) x ∈ closedPolarCap (1 / 2) := by
  have hd_le : dist northPole x ≤ 2 * Real.pi / 3 := by
    rw [dist_northPole_eq_arccos, ← arccos_neg_half]; exact Real.arccos_le_arccos hx
  have hd_half : dist northPole (radialContraction η (1 / 2) x) ≤ Real.pi / 3 := by
    rw [dist_radialContraction η ⟨by norm_num, by norm_num⟩]; linarith
  rw [mem_closedPolarCap_iff, roundTwoSphereCoord_two_eq_cos_dist_northPole]
  conv_lhs => rw [← Real.cos_pi_div_three]
  exact Real.antitoneOn_cos ⟨dist_nonneg, dist_roundTwoSphere_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hd_half
/-- Closed northern hemisphere `{z : RoundTwoSphere | 0 ≤ (roundTwoSphereCoord z) 2}`. -/
def closedNorthernHemisphere : Set RoundTwoSphere :=
  {z : RoundTwoSphere | 0 ≤ (roundTwoSphereCoord z) 2}
/-- Defining formula for `closedNorthernHemisphere`. -/
theorem closedNorthernHemisphere_def :
    closedNorthernHemisphere = {z : RoundTwoSphere | 0 ≤ (roundTwoSphereCoord z) 2} := by rfl
/-- Membership in `closedNorthernHemisphere`. -/
@[simp, grind =] theorem mem_closedNorthernHemisphere_iff {z : RoundTwoSphere} :
    z ∈ closedNorthernHemisphere ↔ 0 ≤ (roundTwoSphereCoord z) 2 := by rfl
/-- `closedNorthernHemisphere` coincides with `closedHemisphere (roundTwoSphereIsometry northPole)`.
-/
theorem closedNorthernHemisphere_eq_closedHemisphere :
    closedNorthernHemisphere = closedHemisphere (roundTwoSphereIsometry northPole) := by
  ext z; rw [mem_closedNorthernHemisphere_iff, mem_closedHemisphere_iff]
  change 0 ≤ (roundTwoSphereCoord z) 2 ↔
    0 ≤ inner ℝ (roundTwoSphereCoord z) (roundTwoSphereCoord northPole)
  rw [inner_fin_three]; simp
/-- `closedNorthernHemisphere` is geodesically convex on `RoundTwoSphere`. -/
theorem isGeodesicallyConvex_closedNorthernHemisphere :
    IsGeodesicallyConvex (𝓡 2) closedNorthernHemisphere := by
  rw [closedNorthernHemisphere_eq_closedHemisphere]; exact isGeodesicallyConvex_closedHemisphere _

/-- First distinct point `(\sqrt{3} / 2, 0, -1 / 2)` in the strict southern hemisphere. -/
def lowerSpherePoint₁ : RoundTwoSphere :=
  mkSpherePoint (Real.sqrt 3 / 2) 0 (-1 / 2) (by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
/-- Second distinct point `(-\sqrt{3} / 2, 0, -1 / 2)` in the strict southern hemisphere. -/
def lowerSpherePoint₂ : RoundTwoSphere :=
  mkSpherePoint (-Real.sqrt 3 / 2) 0 (-1 / 2) (by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num)
/-- Ambient coordinates of `lowerSpherePoint₁`. -/
@[simp] theorem roundTwoSphereCoord_lowerSpherePoint₁ :
    roundTwoSphereCoord lowerSpherePoint₁ = !₂[Real.sqrt 3 / 2, 0, -1 / 2] :=
  roundTwoSphereCoord_mkSpherePoint _ _ _ _
/-- Ambient coordinates of `lowerSpherePoint₂`. -/
@[simp] theorem roundTwoSphereCoord_lowerSpherePoint₂ :
    roundTwoSphereCoord lowerSpherePoint₂ = !₂[-Real.sqrt 3 / 2, 0, -1 / 2] :=
  roundTwoSphereCoord_mkSpherePoint _ _ _ _
/-- `lowerSpherePoint₁` and `lowerSpherePoint₂` are distinct. -/
theorem lowerSpherePoint₁_ne_lowerSpherePoint₂ : lowerSpherePoint₁ ≠ lowerSpherePoint₂ := fun h ↦ by
  have h0 := congrArg (fun z ↦ (roundTwoSphereCoord z) 0) h
  simp only [roundTwoSphereCoord_lowerSpherePoint₁, roundTwoSphereCoord_lowerSpherePoint₂,
    vec3_zero] at h0
  linarith [show (0 : ℝ) < Real.sqrt 3 by positivity]
/-- `lowerSpherePoint₁` lies strictly in the southern hemisphere (`z_2 < 0`). -/
theorem roundTwoSphereCoord_lowerSpherePoint₁_two_lt_zero :
    (roundTwoSphereCoord lowerSpherePoint₁) 2 < 0 := by simp; norm_num
/-- `lowerSpherePoint₂` lies strictly in the southern hemisphere (`z_2 < 0`). -/
theorem roundTwoSphereCoord_lowerSpherePoint₂_two_lt_zero :
    (roundTwoSphereCoord lowerSpherePoint₂) 2 < 0 := by simp; norm_num
/-- Disconnected subset adjoining two lower-hemisphere points to `closedNorthernHemisphere`. -/
def disconnectedSphereSet : Set RoundTwoSphere :=
  closedNorthernHemisphere ∪ {lowerSpherePoint₁, lowerSpherePoint₂}
/-- Defining formula for `disconnectedSphereSet`. -/
theorem disconnectedSphereSet_def :
    disconnectedSphereSet = closedNorthernHemisphere ∪ {lowerSpherePoint₁, lowerSpherePoint₂} :=
  by rfl
/-- `northPole` belongs to `disconnectedSphereSet`. -/
theorem northPole_mem_disconnectedSphereSet : northPole ∈ disconnectedSphereSet := Or.inl (by simp)

private theorem not_isPathConnected_of_coord_two_gap {S : Set RoundTwoSphere}
    {z₀ z₁ : RoundTwoSphere} (hz₀ : z₀ ∈ S) (hz₁ : z₁ ∈ S) {c : ℝ}
    (hc : c ∈ Set.Icc ((roundTwoSphereCoord z₀) 2) ((roundTwoSphereCoord z₁) 2))
    (hgap : ∀ z ∈ S, (roundTwoSphereCoord z) 2 ≠ c) : ¬ IsPathConnected S := by
  intro hpath; let f : RoundTwoSphere → ℝ := fun z ↦ (roundTwoSphereCoord z) 2
  have hord : OrdConnected (f '' S) := isPreconnected_iff_ordConnected.1
    (hpath.image (continuous_roundTwoSphereCoord_apply 2)).isConnected.isPreconnected
  obtain ⟨z, hz, hfz⟩ := hord.out ⟨z₀, hz₀, rfl⟩ ⟨z₁, hz₁, rfl⟩ hc; exact hgap z hz hfz
/-- `disconnectedSphereSet` is not path-connected. -/
theorem not_isPathConnected_disconnectedSphereSet : ¬ IsPathConnected disconnectedSphereSet := by
  refine not_isPathConnected_of_coord_two_gap (Or.inr (Or.inl rfl) : lowerSpherePoint₁ ∈ _)
    northPole_mem_disconnectedSphereSet (c := -1 / 4) (by simp; norm_num) ?_
  rintro z (hz_north | rfl | rfl)
  · linarith [mem_closedNorthernHemisphere_iff.1 hz_north]
  · simp; norm_num
  · simp; norm_num
/-- `disconnectedSphereSet` is not geodesically convex on `RoundTwoSphere`. -/
theorem not_isGeodesicallyConvex_disconnectedSphereSet :
    ¬ IsGeodesicallyConvex (𝓡 2) disconnectedSphereSet := fun hconv ↦
  not_isPathConnected_disconnectedSphereSet
    (hconv.isPathConnected ⟨northPole, northPole_mem_disconnectedSphereSet⟩)
/-- `disconnectedSphereSet` is $p^{1/2}$-convex at `northPole` for every direction function `η`. -/
theorem isPLambdaConvexWith_disconnectedSphereSet
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η (1 / 2) disconnectedSphereSet := by
  have hge : ∀ z ∈ disconnectedSphereSet, -1 / 2 ≤ (roundTwoSphereCoord z) 2 := by
    rintro z (hz | rfl | rfl)
    · linarith [mem_closedNorthernHemisphere_iff.1 hz]
    · simp
    · simp
  rw [isPLambdaConvexWith_iff]
  refine ⟨⟨northPole, northPole_mem_disconnectedSphereSet⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨γ, hγ, hcap⟩ := (isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_closedPolarCap
    (by norm_num))) (radialContraction_half_mem_closedPolarCap_half η (hge x hx))
    (radialContraction_half_mem_closedPolarCap_half η (hge y hy))
  exact ⟨γ, hγ, fun t ht ↦ Or.inl (mem_closedNorthernHemisphere_iff.2
    (by linarith [mem_closedPolarCap_iff.1 (hcap t ht)]))⟩
/-- `disconnectedSphereSet` is $p^{1/2}$-convex at `northPole`. -/
theorem isPLambdaConvex_disconnectedSphereSet :
    IsPLambdaConvex (𝓡 2) northPole (1 / 2) disconnectedSphereSet := by
  obtain ⟨η⟩ := instNonemptyDirectionFunction (I := 𝓡 2) northPole
  exact (isPLambdaConvexWith_disconnectedSphereSet η).isPLambdaConvex

/-! ### 6. Three $p^1$-convex hemispheres whose intersection is not $p^1$-convex -/

/-- Three equatorial unit normals `(1, 0, 0)`, `(0, 1, 0)`, and `(-\sqrt{2} / 2, -\sqrt{2} / 2, 0)`.
-/
def sphereHemisphereNormal : Fin 3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  | 0 => roundTwoSphereIsometry equatorX
  | 1 => roundTwoSphereIsometry equatorY
  | 2 => roundTwoSphereIsometry (mkSpherePoint (-Real.sqrt 2 / 2) (-Real.sqrt 2 / 2) 0 (by
      rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num))
/-- Family of three closed hemispheres on `RoundTwoSphere` containing both poles. -/
def sphereHemisphereFamily (i : Fin 3) : Set RoundTwoSphere :=
  closedHemisphere (sphereHemisphereNormal i)
/-- Defining formula for `sphereHemisphereFamily`. -/
theorem sphereHemisphereFamily_def (i : Fin 3) :
    sphereHemisphereFamily i = closedHemisphere (sphereHemisphereNormal i) := by rfl
private theorem northPole_mem_sphereHemisphereFamily (i : Fin 3) :
    northPole ∈ sphereHemisphereFamily i := by
  fin_cases i <;> simp [sphereHemisphereFamily, sphereHemisphereNormal, inner_fin_three,
    ← roundTwoSphereCoord_def, roundTwoSphereCoord_mkSpherePoint]
private theorem southPole_mem_sphereHemisphereFamily (i : Fin 3) :
    southPole ∈ sphereHemisphereFamily i := by
  fin_cases i <;> simp [sphereHemisphereFamily, sphereHemisphereNormal, inner_fin_three,
    ← roundTwoSphereCoord_def, roundTwoSphereCoord_mkSpherePoint]
/-- Each hemisphere in `sphereHemisphereFamily` is $p^1$-convex with respect to every `η`. -/
theorem isPLambdaConvexWith_sphereHemisphereFamily (i : Fin 3)
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η 1 (sphereHemisphereFamily i) :=
  isPLambdaConvexWith_one_iff.2 ⟨⟨northPole, northPole_mem_sphereHemisphereFamily i⟩,
    isGeodesicallyConvex_closedHemisphere (sphereHemisphereNormal i)⟩
/-- Each hemisphere in `sphereHemisphereFamily` is $p^1$-convex at `northPole`. -/
theorem isPLambdaConvex_sphereHemisphereFamily (i : Fin 3) :
    IsPLambdaConvex (𝓡 2) northPole 1 (sphereHemisphereFamily i) :=
  isPLambdaConvex_one_iff.2 ⟨⟨northPole, northPole_mem_sphereHemisphereFamily i⟩,
    isGeodesicallyConvex_closedHemisphere (sphereHemisphereNormal i)⟩
/-- The intersection of `sphereHemisphereFamily` equals `{northPole, southPole}`. -/
theorem iInter_sphereHemisphereFamily :
    (⋂ i : Fin 3, sphereHemisphereFamily i) = {northPole, southPole} := by
  ext z; simp only [Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have h0 : 0 ≤ (roundTwoSphereCoord z) 0 := by
      simpa [sphereHemisphereFamily, sphereHemisphereNormal, inner_fin_three,
        ← roundTwoSphereCoord_def] using hz 0
    have h1 : 0 ≤ (roundTwoSphereCoord z) 1 := by
      simpa [sphereHemisphereFamily, sphereHemisphereNormal, inner_fin_three,
        ← roundTwoSphereCoord_def] using hz 1
    have h2 : 0 ≤ (roundTwoSphereCoord z) 0 * (-Real.sqrt 2 / 2) +
        (roundTwoSphereCoord z) 1 * (-Real.sqrt 2 / 2) := by
      simpa [sphereHemisphereFamily, sphereHemisphereNormal, inner_fin_three,
        ← roundTwoSphereCoord_def, roundTwoSphereCoord_mkSpherePoint] using hz 2
    have hsum_le : (roundTwoSphereCoord z) 0 + (roundTwoSphereCoord z) 1 ≤ 0 := by
      nlinarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]
    have hz0 : (roundTwoSphereCoord z) 0 = 0 := by linarith
    have hz1 : (roundTwoSphereCoord z) 1 = 0 := by linarith
    have hz2_sq : (roundTwoSphereCoord z) 2 ^ 2 = 1 := by
      have hsq := roundTwoSphereCoord_sq_sum z; rw [hz0, hz1] at hsq; linarith
    rcases sq_eq_one_iff.1 hz2_sq with hz2_pos | hz2_neg
    · left; apply roundTwoSphereCoord_injective; ext i; fin_cases i <;> simp [hz0, hz1, hz2_pos]
    · right; apply roundTwoSphereCoord_injective; ext i; fin_cases i <;> simp [hz0, hz1, hz2_neg]
  · rintro (rfl | rfl)
    · exact northPole_mem_sphereHemisphereFamily
    · exact southPole_mem_sphereHemisphereFamily
/-- The antipodal intersection `⋂ i, sphereHemisphereFamily i` is not $p^1$-convex at `northPole`.
-/
theorem not_isPLambdaConvex_iInter_sphereHemisphereFamily :
    ¬ IsPLambdaConvex (𝓡 2) northPole 1 (⋂ i : Fin 3, sphereHemisphereFamily i) := by
  intro hconv; rw [iInter_sphereHemisphereFamily, isPLambdaConvex_one_iff] at hconv
  refine not_isPathConnected_of_coord_two_gap (Or.inr rfl : southPole ∈ _)
    (Or.inl rfl : northPole ∈ _) (c := 0) (by simp) ?_ (hconv.2.isPathConnected hconv.1)
  rintro z (rfl | rfl) <;> simp
/-- Three $p^1$-convex hemispheres containing `northPole` whose intersection is not $p^1$-convex. -/
theorem exists_sphere_iInter_not_isPLambdaConvex :
    ∃ A : Fin 3 → Set RoundTwoSphere,
      (∀ i, IsPLambdaConvex (𝓡 2) northPole 1 (A i)) ∧
      (⋂ i, A i).Nonempty ∧ northPole ∈ ⋂ i, A i ∧
      ¬ IsPLambdaConvex (𝓡 2) northPole 1 (⋂ i, A i) :=
  ⟨sphereHemisphereFamily, isPLambdaConvex_sphereHemisphereFamily,
    ⟨northPole, Set.mem_iInter.2 northPole_mem_sphereHemisphereFamily⟩,
    Set.mem_iInter.2 northPole_mem_sphereHemisphereFamily,
    not_isPLambdaConvex_iInter_sphereHemisphereFamily⟩

/-! ### 7. Curved-manifold non-vacuity witnesses and spherical sectors -/

/-- `closedNorthernHemisphere` contains strictly more than two points (`2 < encard`). -/
theorem two_lt_encard_closedNorthernHemisphere : 2 < closedNorthernHemisphere.encard := by
  have hsub : ({northPole, equatorX, equatorY} : Set RoundTwoSphere) ⊆
      closedNorthernHemisphere := by rintro z (rfl | rfl | rfl) <;> simp
  have hcard : ({northPole, equatorX, equatorY} : Set RoundTwoSphere).encard = 3 := by
    rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
    · norm_num
    · simp [equatorX_ne_equatorY]
    · simp [equatorX_ne_northPole.symm, equatorY_ne_northPole.symm]
  exact (by norm_num : (2 : ℕ∞) < 3).trans_le (hcard ▸ Set.encard_le_encard hsub)
/-- `northPole` is an interior point of `closedNorthernHemisphere`. -/
theorem northPole_mem_interior_closedNorthernHemisphere :
    northPole ∈ interior closedNorthernHemisphere := by
  rw [mem_interior]; refine ⟨Metric.ball northPole (Real.pi / 2), fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  rw [Metric.mem_ball, dist_comm] at hz
  rw [mem_closedNorthernHemisphere_iff, roundTwoSphereCoord_two_eq_cos_dist_northPole,
    ← Real.cos_pi_div_two]
  exact Real.antitoneOn_cos ⟨dist_nonneg, dist_roundTwoSphere_le_pi _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hz.le
/-- `closedNorthernHemisphere` is metrically bounded on `RoundTwoSphere`. -/
theorem isBounded_closedNorthernHemisphere : Bornology.IsBounded closedNorthernHemisphere :=
  isCompact_univ.isBounded.subset (Set.subset_univ _)
/-- First non-geodesically-convex spherical cap sector `{z | -1 / 2 ≤ z_2 ∧ 0 ≤ z_0}`. -/
def sphereCapSector₁ : Set RoundTwoSphere :=
  {z : RoundTwoSphere | -1 / 2 ≤ (roundTwoSphereCoord z) 2 ∧ 0 ≤ (roundTwoSphereCoord z) 0}
/-- Defining formula for `sphereCapSector₁`. -/
theorem sphereCapSector₁_def : sphereCapSector₁ =
    {z : RoundTwoSphere | -1 / 2 ≤ (roundTwoSphereCoord z) 2 ∧ 0 ≤ (roundTwoSphereCoord z) 0} :=
  by rfl
/-- Second non-geodesically-convex spherical cap sector `{z | -1 / 2 ≤ z_2 ∧ 0 ≤ z_1}`. -/
def sphereCapSector₂ : Set RoundTwoSphere :=
  {z : RoundTwoSphere | -1 / 2 ≤ (roundTwoSphereCoord z) 2 ∧ 0 ≤ (roundTwoSphereCoord z) 1}
/-- Defining formula for `sphereCapSector₂`. -/
theorem sphereCapSector₂_def : sphereCapSector₂ =
    {z : RoundTwoSphere | -1 / 2 ≤ (roundTwoSphereCoord z) 2 ∧ 0 ≤ (roundTwoSphereCoord z) 1} :=
  by rfl
/-- `northPole` lies in `sphereCapSector₁ ∩ sphereCapSector₂`. -/
theorem northPole_mem_sphereCapSector_inter :
    northPole ∈ sphereCapSector₁ ∩ sphereCapSector₂ := by
  simp [sphereCapSector₁_def, sphereCapSector₂_def]; norm_num
/-- `equatorX` lies in `sphereCapSector₁ ∩ sphereCapSector₂`. -/
theorem equatorX_mem_sphereCapSector_inter :
    equatorX ∈ sphereCapSector₁ ∩ sphereCapSector₂ := by
  simp [sphereCapSector₁_def, sphereCapSector₂_def]; norm_num

private theorem not_isGeodesicallyConvex_of_antipodal_midpoint {S : Set RoundTwoSphere}
    (hS : ∀ z ∈ S, -1 / 2 ≤ (roundTwoSphereCoord z) 2)
    {q₁ q₂ : RoundTwoSphere} (hq₁ : q₁ ∈ S) (hq₂ : q₂ ∈ S) (hne : q₁ ≠ q₂)
    (hinner : inner ℝ (roundTwoSphereCoord q₁) (roundTwoSphereCoord q₂) = -1 / 2)
    (hz2_sum : (roundTwoSphereCoord q₁) 2 + (roundTwoSphereCoord q₂) 2 = -1) :
    ¬ IsGeodesicallyConvex (𝓡 2) S := by
  intro hconv; obtain ⟨γ, hγ, hmem⟩ := (isGeodesicallyConvex_iff.1 hconv) hq₁ hq₂
  have hd : dist q₁ q₂ = 2 * Real.pi / 3 := by
    rw [dist_roundTwoSphere_eq_arccos, hinner, arccos_neg_half]
  have hne_neg : roundTwoSphereCoord q₂ ≠ -roundTwoSphereCoord q₁ := by
    rw [← dist_roundTwoSphere_lt_pi_iff, hd]; linarith [Real.pi_pos]
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2)
    (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg hγ hne hne_neg
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩)
  have hsin_eq : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have hsin_ne : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  rw [hd, show (1 - (1 / 2 : ℝ)) * (2 * Real.pi / 3) = Real.pi / 3 by ring,
    show (1 / 2 : ℝ) * (2 * Real.pi / 3) = Real.pi / 3 by ring, hsin_eq, div_self hsin_ne] at h2
  simp only [one_smul, PiLp.add_apply] at h2
  linarith [hS _ (hmem (1 / 2) ⟨by norm_num, by norm_num⟩), hz2_sum, h2]
/-- `sphereCapSector₁` is not geodesically convex on `RoundTwoSphere`. -/
theorem not_isGeodesicallyConvex_sphereCapSector₁ :
    ¬ IsGeodesicallyConvex (𝓡 2) sphereCapSector₁ := by
  let q₁ := mkSpherePoint 0 (Real.sqrt 3 / 2) (-1 / 2) (by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  let q₂ := mkSpherePoint 0 (-Real.sqrt 3 / 2) (-1 / 2) (by
    rw [div_pow, neg_sq, Real.sq_sqrt (by norm_num)]; norm_num)
  have hq₁_c : roundTwoSphereCoord q₁ = !₂[0, Real.sqrt 3 / 2, -1 / 2] :=
    roundTwoSphereCoord_mkSpherePoint _ _ _ _
  have hq₂_c : roundTwoSphereCoord q₂ = !₂[0, -Real.sqrt 3 / 2, -1 / 2] :=
    roundTwoSphereCoord_mkSpherePoint _ _ _ _
  refine not_isGeodesicallyConvex_of_antipodal_midpoint (q₁ := q₁) (q₂ := q₂) (fun z hz ↦ hz.1)
    (by simp [sphereCapSector₁_def, hq₁_c]) (by simp [sphereCapSector₁_def, hq₂_c])
    (fun h ↦ by
      have h1 := congrArg (fun z ↦ (roundTwoSphereCoord z) 1) h
      rw [hq₁_c, hq₂_c, vec3_one, vec3_one] at h1
      linarith [show (0 : ℝ) < Real.sqrt 3 by positivity]) ?_ (by rw [hq₁_c, hq₂_c]; simp)
  rw [hq₁_c, hq₂_c, inner_fin_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, zero_mul, Matrix.cons_val_one, zero_add,
    cons_val_two']
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
/-- `sphereCapSector₂` is not geodesically convex on `RoundTwoSphere`. -/
theorem not_isGeodesicallyConvex_sphereCapSector₂ :
    ¬ IsGeodesicallyConvex (𝓡 2) sphereCapSector₂ := by
  refine not_isGeodesicallyConvex_of_antipodal_midpoint (fun z hz ↦ hz.1)
    (q₁ := lowerSpherePoint₁) (q₂ := lowerSpherePoint₂)
    (by simp [sphereCapSector₂_def]) (by simp [sphereCapSector₂_def])
    lowerSpherePoint₁_ne_lowerSpherePoint₂ ?_ (by simp)
  rw [roundTwoSphereCoord_lowerSpherePoint₁, roundTwoSphereCoord_lowerSpherePoint₂, inner_fin_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
    cons_val_two']
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem isPLambdaConvexWith_capSectorAux (i : Fin 3)
    (hi : (roundTwoSphereCoord northPole) i = 0)
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η (1 / 2)
      {z : RoundTwoSphere |
        -1 / 2 ≤ (roundTwoSphereCoord z) 2 ∧ 0 ≤ (roundTwoSphereCoord z) i} := by
  have hcoord_nn : ∀ x : RoundTwoSphere, -1 / 2 ≤ (roundTwoSphereCoord x) 2 →
      0 ≤ (roundTwoSphereCoord x) i →
      0 ≤ (roundTwoSphereCoord (radialContraction η (1 / 2) x)) i := by
    intro x hx2 hxi; by_cases hxp : x = northPole
    · subst hxp; rw [radialContraction_self]; exact hxi
    have hne_neg : roundTwoSphereCoord x ≠ -roundTwoSphereCoord northPole := fun hneg ↦ by
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hneg; simp at h2; linarith
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i)
      (roundTwoSphereCoord_radialContraction_of_ne_neg η (lam := 1 / 2)
        ⟨by norm_num, by norm_num⟩ hxp hne_neg)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hi, mul_zero, zero_add] at hc
    rw [hc]
    obtain ⟨-, hb⟩ := sin_coeff_nonneg (1 / 2) (dist_pos.2 (Ne.symm hxp))
      ((dist_roundTwoSphere_lt_pi_iff northPole x).2 hne_neg) ⟨by norm_num, by norm_num⟩
    exact mul_nonneg hb hxi
  rw [isPLambdaConvexWith_iff]
  refine ⟨⟨northPole, by simp; norm_num, hi.symm.le⟩, fun x hx y hy ↦ ?_⟩
  have hx_cap := radialContraction_half_mem_closedPolarCap_half η hx.1
  have hy_cap := radialContraction_half_mem_closedPolarCap_half η hy.1
  have hxi' := hcoord_nn x hx.1 hx.2; have hyi' := hcoord_nn y hy.1 hy.2
  obtain ⟨γ, hγ, hcap_mem⟩ :=
    (isGeodesicallyConvex_iff.1 (isGeodesicallyConvex_closedPolarCap (by norm_num))) hx_cap hy_cap
  refine ⟨γ, hγ, fun t ht ↦ ⟨by linarith [mem_closedPolarCap_iff.1 (hcap_mem t ht)], ?_⟩⟩
  by_cases hxy' : radialContraction η (1 / 2) x = radialContraction η (1 / 2) y
  · have hγ' : IsMinimizingGeodesic (𝓡 2) γ (radialContraction η (1 / 2) x)
        (radialContraction η (1 / 2) x) := by rwa [← hxy'] at hγ
    rw [eqOn_const_of_isMinimizingGeodesic_self hγ' ht]; exact hxi'
  · have hne' := ne_neg_of_mem_closedPolarCap (by norm_num) hx_cap hy_cap
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i)
      (roundTwoSphereCoord_isMinimizingGeodesic_of_ne_neg hγ hxy' hne' ht)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hc; rw [hc]
    obtain ⟨ha, hb⟩ := sin_coeff_nonneg t (dist_pos.2 hxy')
      ((dist_roundTwoSphere_lt_pi_iff _ _).2 hne') ht
    exact add_nonneg (mul_nonneg ha hxi') (mul_nonneg hb hyi')
/-- `sphereCapSector₁` is $p^{1/2}$-convex at `northPole` for every direction function `η`. -/
theorem isPLambdaConvexWith_sphereCapSector₁
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η (1 / 2) sphereCapSector₁ := by
  rw [sphereCapSector₁_def]; exact isPLambdaConvexWith_capSectorAux 0 (by simp) η
/-- `sphereCapSector₂` is $p^{1/2}$-convex at `northPole` for every direction function `η`. -/
theorem isPLambdaConvexWith_sphereCapSector₂
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) :
    IsPLambdaConvexWith η (1 / 2) sphereCapSector₂ := by
  rw [sphereCapSector₂_def]; exact isPLambdaConvexWith_capSectorAux 1 (by simp) η
/-- `sphereCapSector₁` is $p^{1/2}$-convex at `northPole`. -/
theorem isPLambdaConvex_sphereCapSector₁ :
    IsPLambdaConvex (𝓡 2) northPole (1 / 2) sphereCapSector₁ := by
  obtain ⟨η⟩ := instNonemptyDirectionFunction (I := 𝓡 2) northPole
  exact (isPLambdaConvexWith_sphereCapSector₁ η).isPLambdaConvex
/-- `sphereCapSector₂` is $p^{1/2}$-convex at `northPole`. -/
theorem isPLambdaConvex_sphereCapSector₂ :
    IsPLambdaConvex (𝓡 2) northPole (1 / 2) sphereCapSector₂ := by
  obtain ⟨η⟩ := instNonemptyDirectionFunction (I := 𝓡 2) northPole
  exact (isPLambdaConvexWith_sphereCapSector₂ η).isPLambdaConvex
/-- For all `x, y ∈ sphereCapSector₁ ∩ sphereCapSector₂`, minimizing geodesics between
`radialContraction η (1 / 2) x` and `radialContraction η (1 / 2) y` are unique up to `Set.EqOn` on
`[0, 1]`. -/
theorem eqOn_minimizingGeodesic_radialContraction_sphereCapSector_inter
    (η : DirectionFunction (𝓡 2) RoundTwoSphere northPole) {x y : RoundTwoSphere}
    (hx : x ∈ sphereCapSector₁ ∩ sphereCapSector₂)
    (hy : y ∈ sphereCapSector₁ ∩ sphereCapSector₂) {γ₁ γ₂ : ℝ → RoundTwoSphere}
    (hγ₁ : IsMinimizingGeodesic (𝓡 2) γ₁ (radialContraction η (1 / 2) x)
      (radialContraction η (1 / 2) y))
    (hγ₂ : IsMinimizingGeodesic (𝓡 2) γ₂ (radialContraction η (1 / 2) x)
      (radialContraction η (1 / 2) y)) : Set.EqOn γ₁ γ₂ (Set.Icc 0 1) := by
  rw [sphereCapSector₁_def, sphereCapSector₂_def] at hx hy
  exact eqOn_of_isMinimizingGeodesic_of_ne_neg hγ₁ hγ₂
    (ne_neg_of_mem_closedPolarCap (by norm_num)
      (radialContraction_half_mem_closedPolarCap_half η hx.1.1)
      (radialContraction_half_mem_closedPolarCap_half η hy.1.1))

/-! ### 8. Curved-manifold instantiations of the main Riemannian results -/

/-- Curved-manifold instantiation of geodesic-to-total-$p$-convexity on `closedNorthernHemisphere`.
-/
theorem forall_isTotallyPConvex_closedNorthernHemisphere :
    ∀ p ∈ closedNorthernHemisphere, IsTotallyPConvex (𝓡 2) p closedNorthernHemisphere :=
  (isGeodesicallyConvex_iff_forall_isTotallyPConvex two_lt_encard_closedNorthernHemisphere).1
    isGeodesicallyConvex_closedNorthernHemisphere

/-- Curved-manifold instantiation of interior-point $p^\lambda$-convexity on
`closedNorthernHemisphere`. -/
theorem exists_zeta_forall_isPLambdaConvex_closedNorthernHemisphere :
    ∃ ζ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ lam ∈ Set.Ioc (0 : ℝ) ζ, IsPLambdaConvex (𝓡 2) northPole lam closedNorthernHemisphere :=
  exists_zeta_forall_isPLambdaConvex_of_isBounded isBounded_closedNorthernHemisphere
    northPole_mem_interior_closedNorthernHemisphere

/-- Curved-manifold instantiation of power stability on the non-geodesically-convex spherical sector
`sphereCapSector₁`. -/
theorem isPLambdaConvex_pow_sphereCapSector₁ {n : ℕ} (hn : 1 ≤ n) :
    IsPLambdaConvex (𝓡 2) northPole ((1 / 2 : ℝ) ^ n) sphereCapSector₁ :=
  isPLambdaConvex_sphereCapSector₁.pow ⟨by norm_num, by norm_num⟩ hn

/-- Curved-manifold instantiation of intersection stability for two non-geodesically-convex
$p^{1/2}$-convex spherical sectors on `RoundTwoSphere`. -/
theorem isPLambdaConvex_iInter_sphereCapSector :
    IsPLambdaConvex (𝓡 2) northPole (1 / 2)
      (⋂ b : Bool, cond b sphereCapSector₁ sphereCapSector₂) := by
  have hmem_inter : ∀ {z : RoundTwoSphere},
      z ∈ (⋂ b : Bool, cond b sphereCapSector₁ sphereCapSector₂) →
      z ∈ sphereCapSector₁ ∩ sphereCapSector₂ := fun hz ↦
    ⟨by simpa using Set.mem_iInter.1 hz true, by simpa using Set.mem_iInter.1 hz false⟩
  refine isPLambdaConvex_iInter_of_unique_minimizingGeodesic ⟨by norm_num, by norm_num⟩
    (fun b ↦ by cases b <;>
      [exact isPLambdaConvex_sphereCapSector₂; exact isPLambdaConvex_sphereCapSector₁])
    ⟨northPole, Set.mem_iInter.2 fun b ↦ by
      cases b <;>
        [exact northPole_mem_sphereCapSector_inter.2; exact northPole_mem_sphereCapSector_inter.1]⟩
    (fun x hx γ₁ γ₂ h₁ h₂ ↦ eqOn_of_isMinimizingGeodesic_of_ne_neg h₁ h₂ fun hneg ↦ by
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hneg
      have hx2 : -1 / 2 ≤ (roundTwoSphereCoord x) 2 :=
        (sphereCapSector₁_def ▸ (hmem_inter hx).1).1
      simp at h2; linarith)
    (fun η x hx y hy γ₁ γ₂ h₁ h₂ ↦
      eqOn_minimizingGeodesic_radialContraction_sphereCapSector_inter η
        (hmem_inter hx) (hmem_inter hy) h₁ h₂)

/-- Curved-manifold instantiation producing a nondegenerate geodesically convex subset
(`1 < encard`) containing `northPole` inside `sphereCapSector₁`. -/
theorem exists_nontrivial_isGeodesicallyConvex_subset_sphereCapSector₁ :
    ∃ V : Set RoundTwoSphere,
      V ⊆ sphereCapSector₁ ∧ northPole ∈ V ∧ IsGeodesicallyConvex (𝓡 2) V ∧ 1 < V.encard :=
  exists_nontrivial_isGeodesicallyConvex_subset_of_isPLambdaConvex
    northPole_mem_sphereCapSector_inter.1 ⟨by norm_num, by norm_num⟩
    isPLambdaConvex_sphereCapSector₁
    ⟨equatorX, equatorX_mem_sphereCapSector_inter.1, equatorX_ne_northPole⟩

end Papers.arxiv_1710_05361
end
